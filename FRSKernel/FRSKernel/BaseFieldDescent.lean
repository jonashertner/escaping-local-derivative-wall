/-
  FRSKernel/BaseFieldDescent.lean
  Pure-kernel Lean 4.36.0 machine-checked proofs for Paper 1's First Escape
  (Base-Field Descent & Malicious-Prover Multi-Round FRI at Literal Singleton Capacity):
  ZERO external dependencies (Init only), ZERO sorry, ZERO custom axioms, ZERO native_decide!

  Contents:
    Section 0: Algebraic & pure-Init list helpers.
    Section 1: Field extensions `FieldExt F K` (arbitrary characteristic: works for both prime
               fields like KoalaBear and characteristic-2 binary fields like BF64), `F`-subspaces
               `FSubspace ext`, `SubspaceDisjoint`, and `InRatioSet` with exact equivalence
               `SubspaceDisjoint U0 U1 z <-> not (InRatioSet U0 U1 z)`.
    Section 2: Unconditional Round-0 Base-Field Descent to Literal Singleton Capacity (`A = K + 1`,
               zero `N`-loss):
               - `base_field_descent_parity_check` & `base_field_descent_parity_matrix`
                 (any `F`-linear parity check map `H_S`)
               - `base_field_descent_rs` (exact RS polynomial descent over any `F`-domain `D subset F`
                 for `U0 cap (z * U1) = {0}` via constructive Vandermonde left-inverse over `F`)
               - `base_field_descent_rs_base` (base-field polynomial recovery `P0, P1 : Fin K_deg -> F`)
               - `base_field_descent_kfold` & `base_field_descent_kfold_powers` (general `k`-fold
                 batching / `k`-fold FRI whenever `1, z, ..., z^{k-1}` are `F`-linearly independent)
               - `round0_bad_challenges_le_p` (exact Round-0 bad challenge bound `|B| <= p`, zero `N`-loss)
    Section 3: Exact RatioSet Cardinality Bounds:
               - `ratioSet_U1_card_le_p_cube` (5-line projective decomposition proving
                 `|RatioSet(U1, U1)| <= p^3` for every `z0 notin F`, where `U1 = F + z0 * F`)
               - `ratioSet_U1_exact_card_eq_p_cube` (exact equality `|RatioSet(U1, U1)| = p^3`
                 whenever `1, z0, z0^2` are `F`-linearly independent, i.e., `z0 notin F union F_{p^2}`)
               - `ratioSet_self_card_le` (general `(k + 1)`-generator subspace bound
                 `|RatioSet(U, U)| <= p + (p^{k+1} - p) * geomSum p (k + 1)`, recovering `p` at `dim = 1`,
                 `p^3` at `dim = 2`, and `p + (p^4 - p)(1 + p + p^2 + p^3)` at `dim = 4` for `Ext8` R2!)
    Section 4: Theorem F1b-C (Free Sibling-`U_t`-Check Malicious-Prover Multi-Round FRI Soundness):
               - `SymFoldDomain` (symmetric 2-to-1 `F`-domain `{y_j, -y_j}`), `interleavePoly`,
                 and exact polynomial unfolding `evalPolyLt_interleave`
               - `free_sibling_check_unfolding` & `free_sibling_check_malicious_soundness`
                 (polymorphic in ANY `F`-subspace `U`, covering Round 1 `U_1`, Round 2 `U_2`, ...)
               - `theorem_f1b_c_clean_unfolding` (exact truncated `w1_clean` unfolding on `U_1`-clean `G`)
               - `theorem_f1b_c_round1_malicious_soundness` (Round `1 -> 2` malicious-prover acceptance
                 bound `2 * Acc.length <= max (2 * K_half) maxAgree1`, i.e. `<= max(R, 1 - delta)`,
                 with `<= p^3` bad challenges `z_1`)
               - `theorem_f1b_a_unmodified_sparse_descent` (unmodified FRI sparse-corruption descent
                 when corrupted Round-2 pairs `< r_2`)
               - `theorem_f1b_c_two_round_end_to_end` (full interactive Round `0 -> 1 -> 2` malicious-
                 prover FRI soundness unfolding to base-field `RS_F[D_0, 4 * K_quarter]`, exact
                 Singleton capacity `max(R, 1 - delta)` with `<= p + p^3` total bad challenges!)
               - `theorem_f1b_c_three_round_end_to_end` (full interactive Round `0 -> 1 -> 2 -> 3`
                 malicious-prover FRI soundness for `Ext8` unfolding to `RS_F[D_0, 8 * K_eighth]`)
    Section 5: Zero-Axiom Pure-Kernel Concrete zkVM Certificates (`KoalaBear.Ext4`, `Ext5`, `Ext6`,
               and `Ext8` 3-round, both exact integer bits and exact rounded hundredth-of-a-bit bounds,
               end-to-end linked to the algebraic theorems!).
-/

import FRSKernel.LinearMCAReduction
import FRSKernel.ConcreteBounds

namespace FRSKernel.BaseFieldDescent

open FRSKernel

-- =============================================================================
-- 0. Algebraic & Pure-Init List Helpers
-- =============================================================================

section Helpers

variable {K : Type} [KField K]

theorem kfield_neg_mul_neg (a b : K) :
    KField.mul (KField.neg a) (KField.neg b) = KField.mul a b := by
  rw [KField.neg_mul, KField.mul_neg, KField.neg_neg]

theorem kfield_mul_left_cancel {a b c : K} (ha : a ≠ KField.zero)
    (h : KField.mul a b = KField.mul a c) : b = c := by
  have h1 := congrArg (KField.mul (KField.inv a)) h
  rw [← KField.mul_assoc, ← KField.mul_assoc, KField.inv_mul_cancel ha,
      KField.one_mul, KField.one_mul] at h1
  exact h1

theorem kfield_mul_right_cancel {a b c : K} (hc : c ≠ KField.zero)
    (h : KField.mul a c = KField.mul b c) : a = b := by
  rw [KField.mul_comm a c, KField.mul_comm b c] at h
  exact kfield_mul_left_cancel hc h

theorem kfield_kpow_two_mul (x : K) (n : Nat) :
    KField.kpow x (2 * n) = KField.kpow (KField.mul x x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hstep, KField.kpow, KField.kpow, ih, ← KField.mul_assoc, KField.kpow]

theorem kfield_add_eq_zero_iff {a b : K} :
    KField.add a b = KField.zero ↔ a = KField.neg b := by
  constructor
  · intro h
    rw [KField.add_comm] at h
    exact KField.neg_eq_of_add_eq_zero h
  · intro h
    rw [h, KField.neg_add]

theorem evalPolyLt_add {k : Nat} (p q : Fin k → K) (x : K) :
    evalPolyLt (fun i => KField.add (p i) (q i)) x =
      KField.add (evalPolyLt p x) (evalPolyLt q x) := by
  unfold evalPolyLt
  rw [← finSum_add]
  apply finSum_congr; intro i; exact KField.right_distrib _ _ _

theorem evalPolyLt_smul {k : Nat} (c : K) (p : Fin k → K) (x : K) :
    evalPolyLt (fun i => KField.mul c (p i)) x =
      KField.mul c (evalPolyLt p x) := by
  unfold evalPolyLt
  rw [← finSum_mul_left]
  apply finSum_congr; intro i; exact KField.mul_assoc _ _ _

theorem evalPolyLt_zero {k : Nat} (x : K) :
    evalPolyLt (fun (_ : Fin k) => (KField.zero : K)) x = KField.zero := by
  unfold evalPolyLt
  rw [finSum_congr (g := fun _ => KField.zero)]
  · exact finSum_zero k
  · intro i; exact KField.zero_mul _

private theorem list_nodup_map_of_inj {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: tl, hnd => by
    have h := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, list_nodup_map_of_inj hinj h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    have hxa : x = a := hinj x a hfx
    subst hxa
    exact h.1 hx

private theorem list_nodup_take {α : Type} :
    ∀ (n : Nat) {L : List α}, L.Nodup → (L.take n).Nodup
  | 0, _, _ => List.Pairwise.nil
  | _ + 1, [], _ => List.Pairwise.nil
  | n + 1, a :: tl, hnd => by
    have h := List.nodup_cons.mp hnd
    simp only [List.take_succ_cons, List.nodup_cons]
    exact ⟨fun hm => h.1 (List.mem_of_mem_take hm), list_nodup_take n h.2⟩

private theorem list_nodup_append_of_disjoint {α : Type} :
    ∀ {L1 L2 : List α}, L1.Nodup → L2.Nodup → (∀ x, x ∈ L1 → x ∉ L2) → (L1 ++ L2).Nodup
  | [], _, _, h2, _ => h2
  | a :: tl, L2, h1, h2, hdisj => by
    have hc := List.nodup_cons.mp h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, list_nodup_append_of_disjoint hc.2 h2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with htl | hL2
    · exact hc.1 htl
    · exact hdisj a List.mem_cons_self hL2

private theorem list_nodup_flatMap {α β : Type} {f : α → List β} :
    ∀ {L : List α}, L.Nodup →
      (∀ a ∈ L, (f a).Nodup) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) →
      (L.flatMap f).Nodup
  | [], _, _, _ => List.Pairwise.nil
  | a :: tl, hnd, hEach, hDisj => by
    have hc := List.nodup_cons.mp hnd
    rw [List.flatMap_cons]
    apply list_nodup_append_of_disjoint
    · exact hEach a List.mem_cons_self
    · exact list_nodup_flatMap hc.2
        (fun x hx => hEach x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne => hDisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne)
    · intro y hya hytl
      rcases List.mem_flatMap.mp hytl with ⟨b, hb, hyb⟩
      have hne : a ≠ b := fun he => hc.1 (he ▸ hb)
      exact hDisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hne y hya hyb

private theorem list_length_flatMap_const {α β : Type} (c : Nat) (f : α → List β) :
    ∀ (L : List α), (∀ a ∈ L, (f a).length = c) → (L.flatMap f).length = L.length * c
  | [], _ => by simp
  | a :: tl, hlen => by
    rw [List.flatMap_cons, List.length_append, hlen a List.mem_cons_self,
        list_length_flatMap_const c f tl (fun x hx => hlen x (List.mem_cons_of_mem a hx)),
        List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem list_nodup_erase {α : Type} [DecidableEq α] (a : α) :
    ∀ {L : List α}, L.Nodup → (L.erase a).Nodup
  | [], _ => List.Pairwise.nil
  | x :: tl, hnd => by
    have hc := List.nodup_cons.mp hnd
    rw [List.erase_cons]
    cases hxa : (x == a)
    · simp only [Bool.false_eq_true, ite_false]
      exact List.nodup_cons.mpr ⟨fun hm => hc.1 (List.mem_of_mem_erase hm), list_nodup_erase a hc.2⟩
    · simp only [ite_true]; exact hc.2

private theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] (a : α) :
    ∀ {L : List α}, L.Nodup → a ∉ L.erase a
  | [], _ => by simp
  | x :: tl, hnd => by
    have hc := List.nodup_cons.mp hnd
    rw [List.erase_cons]
    cases hxa : (x == a)
    · simp only [Bool.false_eq_true, ite_false]
      intro hmem
      rcases List.mem_cons.mp hmem with hax | htl
      · subst hax
        have : (a == a) = true := beq_self_eq_true a
        rw [this] at hxa; cases hxa
      · exact not_mem_erase_of_nodup a hc.2 htl
    · simp only [ite_true]
      have hx : x = a := eq_of_beq hxa
      subst hx; exact hc.1

private theorem list_filter_nodup' {α : Type} (p : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | a :: tl, hnd => by
    have h := List.nodup_cons.mp hnd
    rw [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ite_false]; exact list_filter_nodup' p h.2
    · simp only [ite_true, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, list_filter_nodup' p h.2⟩

private theorem list_filter_complement_length {α : Type} (p : α → Bool) :
    ∀ (L : List α), (L.filter (fun x => !p x)).length + (L.filter p).length = L.length
  | [] => rfl
  | a :: tl => by
    have ih := list_filter_complement_length p tl
    rw [List.filter_cons, List.filter_cons]
    cases p a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      List.length_cons] <;> omega

/-- Pure-Init deduplication preserving membership and producing a `Nodup` list. -/
private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: tl =>
    let r := dedupList tl
    if a ∈ r then r else a :: r

private theorem mem_dedupList {α : Type} [DecidableEq α] (x : α) :
    ∀ (L : List α), x ∈ dedupList L ↔ x ∈ L
  | [] => by simp [dedupList]
  | a :: tl => by
    simp only [dedupList]
    by_cases ha : a ∈ dedupList tl
    · simp only [ha, ite_true]
      rw [mem_dedupList x tl]
      constructor
      · intro h; exact List.mem_cons_of_mem a h
      · intro h
        rcases List.mem_cons.mp h with rfl | htl
        · exact (mem_dedupList x tl).mp ha
        · exact htl
    · simp only [ha, ite_false, List.mem_cons, mem_dedupList x tl]

private theorem dedupList_nodup {α : Type} [DecidableEq α] :
    ∀ (L : List α), (dedupList L).Nodup
  | [] => List.Pairwise.nil
  | a :: tl => by
    simp only [dedupList]
    by_cases ha : a ∈ dedupList tl
    · simp only [ha, ite_true]; exact dedupList_nodup tl
    · simp only [ha, ite_false]
      exact List.nodup_cons.mpr ⟨ha, dedupList_nodup tl⟩

end Helpers

-- =============================================================================
-- 1. Field Extensions `FieldExt F K` and `F`-Subspaces
-- =============================================================================

/-- Minimal field extension `K / F`: any unital ring homomorphism between two `KField`s
    (arbitrary characteristic: covers prime `KoalaBear` and char-2 `BF64` uniformly).
    Injectivity and preservation of `neg`, `sub`, `inv`, `kpow`, `finSum` follow automatically. -/
structure FieldExt (F K : Type) [KField F] [KField K] where
  embed : F → K
  map_zero : embed KField.zero = KField.zero
  map_one : embed KField.one = KField.one
  map_add : ∀ a b, embed (KField.add a b) = KField.add (embed a) (embed b)
  map_mul : ∀ a b, embed (KField.mul a b) = KField.mul (embed a) (embed b)

namespace FieldExt

variable {F K : Type} [KField F] [KField K] (ext : FieldExt F K)

theorem map_neg (a : F) : ext.embed (KField.neg a) = KField.neg (ext.embed a) := by
  apply KField.neg_eq_of_add_eq_zero
  rw [← ext.map_add, KField.add_neg, ext.map_zero]

theorem map_sub (a b : F) : ext.embed (KField.sub a b) = KField.sub (ext.embed a) (ext.embed b) := by
  unfold KField.sub
  rw [ext.map_add, ext.map_neg]

theorem map_ne_zero {a : F} (ha : a ≠ KField.zero) : ext.embed a ≠ KField.zero := by
  intro h0
  have h1 : ext.embed (KField.mul a (KField.inv a)) = ext.embed KField.one := by
    rw [KField.mul_inv_cancel a ha]
  rw [ext.map_mul, h0, KField.zero_mul, ext.map_one] at h1
  exact KField.zero_ne_one h1

theorem injective {a b : F} (h : ext.embed a = ext.embed b) : a = b := by
  apply KField.sub_eq_zero.mp
  apply Classical.byContradiction
  intro hne
  have h0 : ext.embed (KField.sub a b) = KField.zero := by
    rw [ext.map_sub, h, KField.sub_self]
  exact ext.map_ne_zero hne h0

theorem map_eq_zero_iff {a : F} : ext.embed a = KField.zero ↔ a = KField.zero := by
  constructor
  · intro h; exact ext.injective (h.trans ext.map_zero.symm)
  · intro h; rw [h, ext.map_zero]

theorem map_inv (a : F) : ext.embed (KField.inv a) = KField.inv (ext.embed a) := by
  by_cases ha : a = KField.zero
  · subst ha; rw [KField.inv_zero, ext.map_zero, KField.inv_zero]
  · have hea : ext.embed a ≠ KField.zero := ext.map_ne_zero ha
    apply kfield_mul_left_cancel hea
    rw [← ext.map_mul, KField.mul_inv_cancel a ha, ext.map_one, KField.mul_inv_cancel _ hea]

theorem map_kpow (a : F) (n : Nat) :
    ext.embed (KField.kpow a n) = KField.kpow (ext.embed a) n := by
  induction n with
  | zero => exact ext.map_one
  | succ n ih => rw [KField.kpow, KField.kpow, ext.map_mul, ih]

theorem map_finSum {n : Nat} (f : Fin n → F) :
    ext.embed (finSum f) = finSum (fun i => ext.embed (f i)) := by
  induction n with
  | zero => exact ext.map_zero
  | succ n ih =>
    simp only [finSum]
    rw [ext.map_add, ih]

theorem map_evalPolyLt {k : Nat} (p : Fin k → F) (x : F) :
    ext.embed (evalPolyLt p x) = evalPolyLt (fun i => ext.embed (p i)) (ext.embed x) := by
  unfold evalPolyLt
  rw [ext.map_finSum]
  apply finSum_congr; intro i
  rw [ext.map_mul, ext.map_kpow]

end FieldExt

/-- An `F`-linear subspace of `K` (closed under `0`, `+`, and `F`-scalar multiplication). -/
structure FSubspace {F K : Type} [KField F] [KField K] (ext : FieldExt F K) where
  mem : K → Prop
  zero_mem : mem KField.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (KField.add x y)
  smul_mem : ∀ (a : F) {x}, mem x → mem (KField.mul (ext.embed a) x)

namespace FSubspace

variable {F K : Type} [KField F] [KField K] {ext : FieldExt F K} (U : FSubspace ext)

theorem neg_mem {x : K} (hx : U.mem x) : U.mem (KField.neg x) := by
  have h := U.smul_mem (KField.neg KField.one) hx
  rw [ext.map_neg, ext.map_one, KField.neg_mul, KField.one_mul] at h
  exact h

theorem sub_mem {x y : K} (hx : U.mem x) (hy : U.mem y) : U.mem (KField.sub x y) :=
  U.add_mem hx (U.neg_mem hy)

theorem finSum_mem {n : Nat} {f : Fin n → K} (hf : ∀ i, U.mem (f i)) :
    U.mem (finSum f) := by
  induction n with
  | zero => exact U.zero_mem
  | succ n ih =>
    simp only [finSum]
    exact U.add_mem (ih (fun i => hf i.castSucc)) (hf (Fin.last n))

theorem finSum_smul_mem {n : Nat} (c : Fin n → F) {f : Fin n → K} (hf : ∀ i, U.mem (f i)) :
    U.mem (finSum (fun i => KField.mul (ext.embed (c i)) (f i))) :=
  U.finSum_mem (fun i => U.smul_mem (c i) (hf i))

theorem evalPolyLt_mem {k : Nat} {p : Fin k → K} (hp : ∀ i, U.mem (p i)) (x : F) :
    U.mem (evalPolyLt p (ext.embed x)) := by
  unfold evalPolyLt
  apply U.finSum_mem
  intro i
  rw [← ext.map_kpow, KField.mul_comm]
  exact U.smul_mem (KField.kpow x i.val) (hp i)

/-- The base field `F` viewed as a 1-dimensional `F`-subspace of `K`. -/
def baseSubspace (ext : FieldExt F K) : FSubspace ext where
  mem x := ∃ a : F, x = ext.embed a
  zero_mem := ⟨KField.zero, ext.map_zero.symm⟩
  add_mem := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨KField.add a b, (ext.map_add a b).symm⟩
  smul_mem := by
    rintro c x ⟨a, rfl⟩
    exact ⟨KField.mul c a, (ext.map_mul c a).symm⟩

/-- The Round-1 2-dimensional `F`-subspace `U_1 = F + z_0 * F`. -/
def span2 (ext : FieldExt F K) (z0 : K) : FSubspace ext where
  mem x := ∃ a b : F, x = KField.add (ext.embed a) (KField.mul z0 (ext.embed b))
  zero_mem := ⟨KField.zero, KField.zero, by
    rw [ext.map_zero, KField.mul_zero, KField.add_zero]⟩
  add_mem := by
    rintro x y ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
    refine ⟨KField.add a1 a2, KField.add b1 b2, ?_⟩
    rw [ext.map_add, ext.map_add, KField.left_distrib]
    rw [KField.add_assoc, KField.add_assoc]
    congr 1
    rw [← KField.add_assoc (KField.mul z0 (ext.embed b1)),
        KField.add_comm (KField.mul z0 (ext.embed b1)) (ext.embed a2), KField.add_assoc]
  smul_mem := by
    rintro c x ⟨a, b, rfl⟩
    refine ⟨KField.mul c a, KField.mul c b, ?_⟩
    rw [ext.map_mul, ext.map_mul, KField.left_distrib]
    congr 1
    rw [← KField.mul_assoc, KField.mul_comm (ext.embed c) z0, KField.mul_assoc]

/-- The `F`-subspace spanned by any `k`-tuple `g : Fin k → K`. -/
def spanTuple (ext : FieldExt F K) {k : Nat} (g : Fin k → K) : FSubspace ext where
  mem x := ∃ c : Fin k → F, x = finSum (fun i => KField.mul (ext.embed (c i)) (g i))
  zero_mem := ⟨fun _ => KField.zero, by
    rw [finSum_congr (g := fun _ => KField.zero)]
    · exact (finSum_zero k).symm
    · intro i; rw [ext.map_zero, KField.zero_mul]⟩
  add_mem := by
    rintro x y ⟨c1, rfl⟩ ⟨c2, rfl⟩
    refine ⟨fun i => KField.add (c1 i) (c2 i), ?_⟩
    rw [← finSum_add]
    apply finSum_congr; intro i
    rw [ext.map_add, KField.right_distrib]
  smul_mem := by
    rintro a x ⟨c, rfl⟩
    refine ⟨fun i => KField.mul a (c i), ?_⟩
    rw [← finSum_mul_left]
    apply finSum_congr; intro i
    rw [ext.map_mul, KField.mul_assoc]

/-- Round-2 4-dimensional `F`-subspace `U_2 = span_F(1, z_0, z_1, z_0 * z_1)`. -/
def span4Basis (z0 z1 : K) : Fin 4 → K
  | ⟨0, _⟩ => KField.one
  | ⟨1, _⟩ => z0
  | ⟨2, _⟩ => z1
  | ⟨3, _⟩ => KField.mul z0 z1

def span4 (ext : FieldExt F K) (z0 z1 : K) : FSubspace ext :=
  spanTuple ext (span4Basis z0 z1)

private theorem finSum_four {A : Type} [KField A] (f : Fin 4 → A) :
    finSum f = KField.add (KField.add (KField.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩))
      (f ⟨2, by decide⟩)) (f ⟨3, by decide⟩) := by
  change KField.add (KField.add (KField.add (KField.add KField.zero (f ⟨0, by decide⟩))
    (f ⟨1, by decide⟩)) (f ⟨2, by decide⟩)) (f ⟨3, by decide⟩) = _
  rw [KField.zero_add]

theorem span2_subset_span4 (ext : FieldExt F K) (z0 z1 : K) {x : K}
    (hx : (span2 ext z0).mem x) : (span4 ext z0 z1).mem x := by
  rcases hx with ⟨a, b, rfl⟩
  refine ⟨fun i => match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => KField.zero
    | ⟨3, _⟩ => KField.zero, ?_⟩
  rw [finSum_four]
  simp only [span4Basis, ext.map_zero, KField.zero_mul, KField.add_zero, KField.mul_one, KField.mul_comm z0]

theorem z1_mul_span2_subset_span4 (ext : FieldExt F K) (z0 z1 : K) {x : K}
    (hx : (span2 ext z0).mem x) : (span4 ext z0 z1).mem (KField.mul z1 x) := by
  rcases hx with ⟨a, b, rfl⟩
  refine ⟨fun i => match i with
    | ⟨0, _⟩ => KField.zero
    | ⟨1, _⟩ => KField.zero
    | ⟨2, _⟩ => a
    | ⟨3, _⟩ => b, ?_⟩
  rw [finSum_four]
  simp only [span4Basis, ext.map_zero, KField.zero_mul, KField.zero_add, KField.left_distrib]
  congr 1
  · rw [KField.mul_comm]
  · rw [← KField.mul_assoc, KField.mul_comm z1 z0, KField.mul_comm (KField.mul z0 z1)]

end FSubspace

/-- Subspace disjointness condition: `U_0 + z * U_1` is direct (no nonzero `(x, y)` in `U_0 × U_1`
    satisfies `x + z * y = 0`). Equivalently, `z ∉ RatioSet(U_0, U_1)`. -/
def SubspaceDisjoint {F K : Type} [KField F] [KField K] {ext : FieldExt F K}
    (U0 U1 : FSubspace ext) (z : K) : Prop :=
  ∀ x y : K, U0.mem x → U1.mem y → KField.add x (KField.mul z y) = KField.zero →
    x = KField.zero ∧ y = KField.zero

/-- The RatioSet `RatioSet(U_0, U_1) = {z ∈ K : ∃ x ∈ U_0, y ∈ U_1 \ {0}, x = z * y}`.
    Automatically includes `0` whenever `U_1 ≠ {0}`, and equals `{0} ∪ {x / y : x ∈ U_0, y ∈ U_1 \ {0}}`. -/
def InRatioSet {F K : Type} [KField F] [KField K] {ext : FieldExt F K}
    (U0 U1 : FSubspace ext) (z : K) : Prop :=
  ∃ x y : K, U0.mem x ∧ U1.mem y ∧ y ≠ KField.zero ∧ x = KField.mul z y

/-- Exact bidirectional equivalence: `SubspaceDisjoint U0 U1 z ↔ ¬ InRatioSet U0 U1 z`. -/
theorem subspaceDisjoint_iff_not_inRatioSet {F K : Type} [KField F] [KField K]
    {ext : FieldExt F K} (U0 U1 : FSubspace ext) (z : K) :
    SubspaceDisjoint U0 U1 z ↔ ¬ InRatioSet U0 U1 z := by
  constructor
  · intro hdisj ⟨x, y, hx, hy, hyne, hxy⟩
    have hsum : KField.add x (KField.mul z (KField.neg y)) = KField.zero := by
      rw [hxy, KField.mul_neg, KField.add_neg]
    have h0 := hdisj x (KField.neg y) hx (U1.neg_mem hy) hsum
    have hy0 : y = KField.zero := by
      have := congrArg KField.neg h0.2
      rw [KField.neg_neg, KField.neg_zero] at this
      exact this
    exact hyne hy0
  · intro hnot x y hx hy hsum
    by_cases hy0 : y = KField.zero
    · subst hy0
      rw [KField.mul_zero, KField.add_zero] at hsum
      exact ⟨hsum, rfl⟩
    · exfalso
      apply hnot
      refine ⟨x, KField.neg y, hx, U1.neg_mem hy, ?_, ?_⟩
      · intro hny
        have := congrArg KField.neg hny
        rw [KField.neg_neg, KField.neg_zero] at this
        exact hy0 this
      · rw [KField.mul_neg]
        exact kfield_add_eq_zero_iff.mp hsum

/-- For nonzero `z`, `SubspaceDisjoint U0 U1 z` is equivalent to literal `U_0 ∩ (z * U_1) = {0}`. -/
theorem subspaceDisjoint_iff_inter_zero {F K : Type} [KField F] [KField K]
    {ext : FieldExt F K} (U0 U1 : FSubspace ext) {z : K} (hz : z ≠ KField.zero) :
    SubspaceDisjoint U0 U1 z ↔
      (∀ w : K, U0.mem w → (∃ y : K, U1.mem y ∧ w = KField.mul z y) → w = KField.zero) := by
  constructor
  · intro hdisj w hw ⟨y, hy, hwy⟩
    have hsum : KField.add w (KField.mul z (KField.neg y)) = KField.zero := by
      rw [hwy, KField.mul_neg, KField.add_neg]
    exact (hdisj w (KField.neg y) hw (U1.neg_mem hy) hsum).1
  · intro hinter x y hx hy hsum
    have hx_eq : x = KField.mul z (KField.neg y) := by
      rw [KField.mul_neg]; exact kfield_add_eq_zero_iff.mp hsum
    have hx0 : x = KField.zero := hinter x hx ⟨KField.neg y, U1.neg_mem hy, hx_eq⟩
    rw [hx0, KField.zero_add] at hsum
    rcases KField.mul_eq_zero hsum with hz0 | hy0
    · exact absurd hz0 hz
    · exact ⟨hx0, hy0⟩

/-- Direct-sum condition for `k` subspaces `U_0, ..., U_{k-1}` weighted by `g_0, ..., g_{k-1} ∈ K`. -/
def DirectSumSubspaces {F K : Type} [KField F] [KField K] {ext : FieldExt F K}
    {k : Nat} (U : Fin k → FSubspace ext) (g : Fin k → K) : Prop :=
  ∀ x : Fin k → K,
    (∀ j, (U j).mem (x j)) →
    finSum (fun j => KField.mul (g j) (x j)) = KField.zero →
    ∀ j, x j = KField.zero

/-- `F`-linear independence of a `k`-tuple `g : Fin k → K` inside `K`. -/
def FLinearIndep {F K : Type} [KField F] [KField K] (ext : FieldExt F K)
    {k : Nat} (g : Fin k → K) : Prop :=
  ∀ c : Fin k → F,
    finSum (fun j => KField.mul (ext.embed (c j)) (g j)) = KField.zero →
    ∀ j, c j = KField.zero

theorem directSum_of_fLinearIndep {F K : Type} [KField F] [KField K] {ext : FieldExt F K}
    {k : Nat} {g : Fin k → K} (hli : FLinearIndep ext g) :
    DirectSumSubspaces (fun _ : Fin k => FSubspace.baseSubspace ext) g := by
  intro x hx hsum
  have hchoose : ∀ j : Fin k, ∃ c : F, x j = ext.embed c := hx
  let c : Fin k → F := fun j => Classical.choose (hchoose j)
  have hc : ∀ j : Fin k, x j = ext.embed (c j) := fun j => Classical.choose_spec (hchoose j)
  have hsum' : finSum (fun j => KField.mul (ext.embed (c j)) (g j)) = KField.zero := by
    rw [← hsum]
    apply finSum_congr; intro j
    rw [hc j, KField.mul_comm]
  have hc0 := hli c hsum'
  intro j
  rw [hc j, hc0 j, ext.map_zero]

/-- For `U_0 = U_1 = F` (Round 0), `SubspaceDisjoint F F z ↔ z ∉ F`. -/
theorem baseSubspace_disjoint_iff {F K : Type} [KField F] [KField K] (ext : FieldExt F K) (z : K) :
    SubspaceDisjoint (FSubspace.baseSubspace ext) (FSubspace.baseSubspace ext) z ↔
      ∀ a : F, z ≠ ext.embed a := by
  constructor
  · intro hdisj a hza
    subst hza
    have hsum : KField.add (ext.embed (KField.neg a)) (KField.mul (ext.embed a) (ext.embed KField.one)) = KField.zero := by
      rw [ext.map_neg, ext.map_one, KField.mul_one, KField.neg_add]
    have h0 := hdisj (ext.embed (KField.neg a)) (ext.embed KField.one)
      ⟨KField.neg a, rfl⟩ ⟨KField.one, rfl⟩ hsum
    rw [ext.map_one] at h0
    exact KField.zero_ne_one h0.2.symm
  · rintro hznot x y ⟨a, rfl⟩ ⟨b, rfl⟩ hsum
    by_cases hb : b = KField.zero
    · subst hb
      rw [ext.map_zero, KField.mul_zero, KField.add_zero] at hsum
      exact ⟨hsum, ext.map_zero⟩
    · exfalso
      have hzb : z = ext.embed (KField.mul (KField.neg a) (KField.inv b)) := by
        have h1 : KField.mul z (ext.embed b) = KField.neg (ext.embed a) := by
          rw [KField.add_comm] at hsum
          exact kfield_add_eq_zero_iff.mp hsum
        have heb : ext.embed b ≠ KField.zero := ext.map_ne_zero hb
        apply kfield_mul_right_cancel heb
        rw [h1, ext.map_mul, ext.map_neg, ext.map_inv, KField.mul_assoc,
            KField.inv_mul_cancel heb, KField.mul_one]
      exact hznot _ hzb

-- =============================================================================
-- 2. SECTION 1: UNCONDITIONAL ROUND-0 BASE-FIELD DESCENT TO SINGLETON CAPACITY
-- =============================================================================

section Round0Descent

variable {F K : Type} [KField F] [KField K] {ext : FieldExt F K}

/-- **THEOREM 1A (ARBITRARY `F`-LINEAR PARITY CHECK DESCENT):**
    For ANY `F`-subspaces `U_0, U_1 ⊆ K`, ANY `z ∈ K` with `U_0 ∩ (z * U_1) = {0}`
    (`SubspaceDisjoint U_0 U_1 z`), ANY `u_0 ∈ U_0^n, u_1 ∈ U_1^n`, and ANY `F`-linear
    parity-check vector `c : Fin n → F`:
      `H_c(u_0 + z * u_1) = 0  ==>  H_c(u_0) = 0  ∧  H_c(u_1) = 0`. -/
theorem base_field_descent_parity_check {n : Nat}
    {U0 U1 : FSubspace ext} {z : K} (hdisj : SubspaceDisjoint U0 U1 z)
    (u0 u1 : Fin n → K) (hu0 : ∀ i, U0.mem (u0 i)) (hu1 : ∀ i, U1.mem (u1 i))
    (c : Fin n → F)
    (hzero : finSum (fun i => KField.mul (ext.embed (c i)) (KField.add (u0 i) (KField.mul z (u1 i)))) = KField.zero) :
    finSum (fun i => KField.mul (ext.embed (c i)) (u0 i)) = KField.zero ∧
    finSum (fun i => KField.mul (ext.embed (c i)) (u1 i)) = KField.zero := by
  have hsplit :
      finSum (fun i => KField.mul (ext.embed (c i)) (KField.add (u0 i) (KField.mul z (u1 i)))) =
        KField.add
          (finSum (fun i => KField.mul (ext.embed (c i)) (u0 i)))
          (KField.mul z (finSum (fun i => KField.mul (ext.embed (c i)) (u1 i)))) := by
    rw [← finSum_mul_left, ← finSum_add]
    apply finSum_congr; intro i
    rw [KField.left_distrib]
    congr 1
    rw [← KField.mul_assoc, KField.mul_comm (ext.embed (c i)) z, KField.mul_assoc]
  rw [hsplit] at hzero
  exact hdisj _ _ (U0.finSum_smul_mem c hu0) (U1.finSum_smul_mem c hu1) hzero

/-- **COROLLARY (MULTI-ROW `F`-LINEAR PARITY-CHECK MATRIX `H_S`):**
    If `H_S : Fin r → Fin n → F` is ANY `F`-linear parity-check matrix on subset `S`
    (in particular, the dual check matrix of ANY Reed-Solomon code over an `F`-domain `D ⊆ F`),
    then `H_S(u_0 + z * u_1) = 0  ==>  H_S(u_0) = 0  ∧  H_S(u_1) = 0` simultaneously on `S`. -/
theorem base_field_descent_parity_matrix {r n : Nat}
    {U0 U1 : FSubspace ext} {z : K} (hdisj : SubspaceDisjoint U0 U1 z)
    (u0 u1 : Fin n → K) (hu0 : ∀ i, U0.mem (u0 i)) (hu1 : ∀ i, U1.mem (u1 i))
    (H : Fin r → Fin n → F)
    (hzero : ∀ row : Fin r,
      finSum (fun i => KField.mul (ext.embed (H row i)) (KField.add (u0 i) (KField.mul z (u1 i)))) = KField.zero) :
    (∀ row : Fin r, finSum (fun i => KField.mul (ext.embed (H row i)) (u0 i)) = KField.zero) ∧
    (∀ row : Fin r, finSum (fun i => KField.mul (ext.embed (H row i)) (u1 i)) = KField.zero) := by
  constructor
  · intro row; exact (base_field_descent_parity_check hdisj u0 u1 hu0 hu1 (H row) (hzero row)).1
  · intro row; exact (base_field_descent_parity_check hdisj u0 u1 hu0 hu1 (H row) (hzero row)).2

/-- Constructive Vandermonde left-inverse over `F` on the first `K_deg` distinct points of `S`.
    Uses ONLY `evalPolyLt_roots_lt` and `exists_left_inverse_of_full_col_rank` over `F`! -/
theorem vandermonde_left_inverse_over_F {ι : Type}
    (D : ι → F) (hD_inj : ∀ i j, D i = D j → i = j)
    (S : List ι) (hS_nd : S.Nodup) {K_deg : Nat} (hS_len : K_deg ≤ S.length) :
    ∃ (pts : Fin K_deg → ι) (L : Fin K_deg → Fin K_deg → F),
      (∀ a : Fin K_deg, pts a ∈ S) ∧
      (∀ (b j : Fin K_deg),
        finSum (fun a : Fin K_deg => KField.mul (L b a) (KField.kpow (D (pts a)) j.val)) =
          if b = j then KField.one else KField.zero) := by
  let pts : Fin K_deg → ι := fun a => S[a.val]'(Nat.lt_of_lt_of_le a.isLt hS_len)
  have hpts_mem : ∀ a : Fin K_deg, pts a ∈ S := fun a => List.getElem_mem _
  let V : Fin K_deg → Fin K_deg → F := fun a j => KField.kpow (D (pts a)) j.val
  have hV_rank : HasFullColRank V := by
    intro v hv j
    by_cases hK0 : K_deg = 0
    · exact Fin.elim0 (hK0 ▸ j)
    · apply Classical.byContradiction
      intro hjne
      have hne : ∃ idx : Fin K_deg, v idx ≠ KField.zero := ⟨j, hjne⟩
      let xList : List F := (S.take K_deg).map D
      have hx_nd : xList.Nodup := list_nodup_map_of_inj hD_inj (list_nodup_take K_deg hS_nd)
      have hx_len : xList.length = K_deg := by
        simp only [xList, List.length_map, List.length_take]
        omega
      have hx_zero : ∀ y ∈ xList, evalPolyLt v y = KField.zero := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨idx, hidx, rfl⟩
        rcases List.mem_iff_getElem.mp hidx with ⟨m, hm, hget⟩
        have hmK : m < K_deg := by
          rw [List.length_take] at hm; omega
        have hidx_eq : pts ⟨m, hmK⟩ = idx := by
          simp only [pts]
          rw [← hget, List.getElem_take]
        rw [← hidx_eq]
        have hvm := hv ⟨m, hmK⟩
        unfold evalPolyLt
        rw [← hvm]
        apply finSum_congr; intro c
        exact KField.mul_comm (v c) (V ⟨m, hmK⟩ c)
      have hroot := evalPolyLt_roots_lt (by omega : 1 ≤ K_deg) v hne xList hx_nd hx_zero
      rw [hx_len] at hroot
      omega
  obtain ⟨L, hL⟩ := exists_left_inverse_of_full_col_rank V hV_rank
  exact ⟨pts, L, hpts_mem, hL⟩

/-- Exact coefficient recovery formula: if `P : Fin K_deg → K` agrees with `w` on `pts`, then
    `P b = ∑_{a < K_deg} embed(L b a) * w(pts a)` identically! -/
theorem poly_coeff_recovery_from_vandermonde {ι : Type}
    {D : ι → F} {K_deg : Nat}
    {pts : Fin K_deg → ι} {L : Fin K_deg → Fin K_deg → F}
    (hL : ∀ (b j : Fin K_deg),
      finSum (fun a : Fin K_deg => KField.mul (L b a) (KField.kpow (D (pts a)) j.val)) =
        if b = j then KField.one else KField.zero)
    (P : Fin K_deg → K) (w : ι → K)
    (hagree : ∀ a : Fin K_deg, w (pts a) = evalPolyLt P (ext.embed (D (pts a)))) :
    ∀ b : Fin K_deg,
      P b = finSum (fun a : Fin K_deg => KField.mul (ext.embed (L b a)) (w (pts a))) := by
  intro b
  have h1 : finSum (fun a : Fin K_deg => KField.mul (ext.embed (L b a)) (w (pts a))) =
      finSum (fun a : Fin K_deg =>
        finSum (fun j : Fin K_deg =>
          KField.mul (P j) (KField.mul (ext.embed (L b a)) (KField.kpow (ext.embed (D (pts a))) j.val)))) := by
    apply finSum_congr; intro a
    rw [hagree a]
    unfold evalPolyLt
    rw [← finSum_mul_left]
    apply finSum_congr; intro j
    rw [← KField.mul_assoc, KField.mul_comm (ext.embed (L b a)) (P j), KField.mul_assoc]
  rw [h1, finSum_comm]
  have h2 : finSum (fun j : Fin K_deg =>
      finSum (fun a : Fin K_deg =>
        KField.mul (P j) (KField.mul (ext.embed (L b a)) (KField.kpow (ext.embed (D (pts a))) j.val)))) =
      finSum (fun j : Fin K_deg => if j = b then P b else KField.zero) := by
    apply finSum_congr; intro j
    rw [finSum_mul_left]
    have hinner : finSum (fun a : Fin K_deg =>
        KField.mul (ext.embed (L b a)) (KField.kpow (ext.embed (D (pts a))) j.val)) =
        ext.embed (finSum (fun a : Fin K_deg => KField.mul (L b a) (KField.kpow (D (pts a)) j.val))) := by
      rw [ext.map_finSum]
      apply finSum_congr; intro a
      rw [ext.map_mul, ext.map_kpow]
    rw [hinner, hL b j]
    by_cases hjb : j = b
    · subst hjb; simp only [ite_true, ext.map_one, KField.mul_one]
    · have hbj : b ≠ j := fun h => hjb h.symm
      simp only [hjb, hbj, ite_false, ext.map_zero, KField.mul_zero]
  rw [h2, finSum_single]

/-- **THEOREM 1B (UNCONDITIONAL RS CODE BASE-FIELD DESCENT TO LITERAL SINGLETON CAPACITY):**
    Let `D : ι → F` be ANY injective evaluation domain in the base field `F`, `U_0, U_1` ANY
    `F`-subspaces of `K`, and `z ∈ K` with `SubspaceDisjoint U_0 U_1 z` (`z ∉ RatioSet(U_0, U_1)`).
    Suppose `u_0 ∈ U_0^ι, u_1 ∈ U_1^ι` and `u_0 + z * u_1` agrees with SOME degree-`< K_deg`
    polynomial `P : Fin K_deg → K` on a `Nodup` subset `S` of size `K_deg ≤ S.length`
    (in particular, ALL `|S| ≥ K_deg + 1`, literal Singleton capacity with ZERO `N`-loss!).
    Then there exist degree-`< K_deg` polynomials `P_0, P_1 : Fin K_deg → K` with coefficients
    strictly in `U_0, U_1` respectively such that:
      1. `u_0` agrees with `P_0` on ALL of `S`,
      2. `u_1` agrees with `P_1` on ALL of `S`, AND
      3. `P = P_0 + z * P_1` identically! -/
theorem base_field_descent_rs {ι : Type}
    (D : ι → F) (hD_inj : ∀ i j, D i = D j → i = j)
    {U0 U1 : FSubspace ext} {z : K} (hdisj : SubspaceDisjoint U0 U1 z)
    (u0 u1 : ι → K) (hu0 : ∀ i, U0.mem (u0 i)) (hu1 : ∀ i, U1.mem (u1 i))
    (S : List ι) (hS_nd : S.Nodup) {K_deg : Nat} (hS_len : K_deg ≤ S.length)
    (P : Fin K_deg → K)
    (hagree : ∀ idx ∈ S, KField.add (u0 idx) (KField.mul z (u1 idx)) = evalPolyLt P (ext.embed (D idx))) :
    ∃ (P0 P1 : Fin K_deg → K),
      (∀ b, U0.mem (P0 b)) ∧
      (∀ b, U1.mem (P1 b)) ∧
      (∀ b, P b = KField.add (P0 b) (KField.mul z (P1 b))) ∧
      (∀ idx ∈ S, u0 idx = evalPolyLt P0 (ext.embed (D idx))) ∧
      (∀ idx ∈ S, u1 idx = evalPolyLt P1 (ext.embed (D idx))) := by
  obtain ⟨pts, L, hpts_mem, hL⟩ := vandermonde_left_inverse_over_F D hD_inj S hS_nd hS_len
  let P0 : Fin K_deg → K := fun b => finSum (fun a => KField.mul (ext.embed (L b a)) (u0 (pts a)))
  let P1 : Fin K_deg → K := fun b => finSum (fun a => KField.mul (ext.embed (L b a)) (u1 (pts a)))
  have hP0_mem : ∀ b, U0.mem (P0 b) := fun b => U0.finSum_smul_mem (L b) (fun a => hu0 (pts a))
  have hP1_mem : ∀ b, U1.mem (P1 b) := fun b => U1.finSum_smul_mem (L b) (fun a => hu1 (pts a))
  have hP_eq : ∀ b, P b = KField.add (P0 b) (KField.mul z (P1 b)) := by
    intro b
    have hrec := poly_coeff_recovery_from_vandermonde (ext := ext) hL P
      (fun idx => KField.add (u0 idx) (KField.mul z (u1 idx)))
      (fun a => hagree (pts a) (hpts_mem a)) b
    rw [hrec]
    simp only [P0, P1]
    rw [← finSum_mul_left, ← finSum_add]
    apply finSum_congr; intro a
    rw [KField.left_distrib]
    congr 1
    rw [← KField.mul_assoc, KField.mul_comm (ext.embed (L b a)) z, KField.mul_assoc]
  have hboth : ∀ idx ∈ S,
      u0 idx = evalPolyLt P0 (ext.embed (D idx)) ∧ u1 idx = evalPolyLt P1 (ext.embed (D idx)) := by
    intro idx hidx
    have hag := hagree idx hidx
    have hPeval : evalPolyLt P (ext.embed (D idx)) =
        KField.add (evalPolyLt P0 (ext.embed (D idx)))
          (KField.mul z (evalPolyLt P1 (ext.embed (D idx)))) := by
      have hcon : evalPolyLt P (ext.embed (D idx)) =
          evalPolyLt (fun b => KField.add (P0 b) (KField.mul z (P1 b))) (ext.embed (D idx)) := by
        unfold evalPolyLt; apply finSum_congr; intro b; rw [hP_eq b]
      rw [hcon, evalPolyLt_add, evalPolyLt_smul]
    rw [hPeval] at hag
    have hdiff : KField.add
        (KField.sub (u0 idx) (evalPolyLt P0 (ext.embed (D idx))))
        (KField.mul z (KField.sub (u1 idx) (evalPolyLt P1 (ext.embed (D idx))))) = KField.zero := by
      rw [KField.left_distrib_sub]
      have hrearr :
          KField.add (KField.sub (u0 idx) (evalPolyLt P0 (ext.embed (D idx))))
            (KField.sub (KField.mul z (u1 idx)) (KField.mul z (evalPolyLt P1 (ext.embed (D idx))))) =
          KField.sub (KField.add (u0 idx) (KField.mul z (u1 idx)))
            (KField.add (evalPolyLt P0 (ext.embed (D idx)))
              (KField.mul z (evalPolyLt P1 (ext.embed (D idx))))) := by
        unfold KField.sub
        rw [KField.neg_add_distrib, KField.add_assoc, KField.add_assoc]
        congr 1
        rw [← KField.add_assoc (KField.neg (evalPolyLt P0 (ext.embed (D idx)))),
            KField.add_comm (KField.neg (evalPolyLt P0 (ext.embed (D idx)))) (KField.mul z (u1 idx)),
            KField.add_assoc]
      rw [hrearr, hag, KField.sub_self]
    have h0 := hdisj _ _
      (U0.sub_mem (hu0 idx) (U0.evalPolyLt_mem hP0_mem (D idx)))
      (U1.sub_mem (hu1 idx) (U1.evalPolyLt_mem hP1_mem (D idx)))
      hdiff
    exact ⟨KField.sub_eq_zero.mp h0.1, KField.sub_eq_zero.mp h0.2⟩
  exact ⟨P0, P1, hP0_mem, hP1_mem, hP_eq, fun idx hidx => (hboth idx hidx).1, fun idx hidx => (hboth idx hidx).2⟩

/-- **THEOREM 1C (GENERAL `k`-FOLD BATCHING / `k`-FOLD FRI DESCENT):**
    For ANY `k : Nat`, ANY `k` `F`-subspaces `U : Fin k → FSubspace ext`, and ANY multipliers
    `g : Fin k → K` satisfying `DirectSumSubspaces U g`: if `w(i) = ∑_{j < k} g_j * u_j(i)`
    agrees on `S` (`K_deg ≤ S.length`, hence ALL `A ≥ K_deg + 1`) with a degree-`< K_deg`
    polynomial `P : Fin K_deg → K`, then ALL `k` words `u_0, ..., u_{k-1}` simultaneously agree
    on the EXACT SAME set `S` with degree-`< K_deg` polynomials `P_j` (with coefficients in `U_j`)! -/
theorem base_field_descent_kfold {ι : Type} {k : Nat}
    (D : ι → F) (hD_inj : ∀ i j, D i = D j → i = j)
    {U : Fin k → FSubspace ext} {g : Fin k → K} (hdir : DirectSumSubspaces U g)
    (u : Fin k → ι → K) (hu : ∀ j i, (U j).mem (u j i))
    (S : List ι) (hS_nd : S.Nodup) {K_deg : Nat} (hS_len : K_deg ≤ S.length)
    (P : Fin K_deg → K)
    (hagree : ∀ idx ∈ S,
      finSum (fun j : Fin k => KField.mul (g j) (u j idx)) = evalPolyLt P (ext.embed (D idx))) :
    ∃ (Ps : Fin k → Fin K_deg → K),
      (∀ j b, (U j).mem (Ps j b)) ∧
      (∀ j, ∀ idx ∈ S, u j idx = evalPolyLt (Ps j) (ext.embed (D idx))) := by
  obtain ⟨pts, L, hpts_mem, hL⟩ := vandermonde_left_inverse_over_F D hD_inj S hS_nd hS_len
  let Ps : Fin k → Fin K_deg → K :=
    fun j b => finSum (fun a => KField.mul (ext.embed (L b a)) (u j (pts a)))
  have hPs_mem : ∀ j b, (U j).mem (Ps j b) :=
    fun j b => (U j).finSum_smul_mem (L b) (fun a => hu j (pts a))
  have hP_eq : ∀ b, P b = finSum (fun j : Fin k => KField.mul (g j) (Ps j b)) := by
    intro b
    have hrec := poly_coeff_recovery_from_vandermonde (ext := ext) hL P
      (fun idx => finSum (fun j => KField.mul (g j) (u j idx)))
      (fun a => hagree (pts a) (hpts_mem a)) b
    rw [hrec]
    simp only [Ps]
    have hex : finSum (fun a : Fin K_deg =>
        KField.mul (ext.embed (L b a)) (finSum (fun j : Fin k => KField.mul (g j) (u j (pts a))))) =
        finSum (fun a : Fin K_deg =>
          finSum (fun j : Fin k => KField.mul (g j) (KField.mul (ext.embed (L b a)) (u j (pts a))))) := by
      apply finSum_congr; intro a
      rw [← finSum_mul_left]
      apply finSum_congr; intro j
      rw [← KField.mul_assoc, KField.mul_comm (ext.embed (L b a)) (g j), KField.mul_assoc]
    rw [hex, finSum_comm]
    apply finSum_congr; intro j
    rw [finSum_mul_left]
  refine ⟨Ps, hPs_mem, ?_⟩
  intro j0 idx hidx
  have hag := hagree idx hidx
  have hPeval : evalPolyLt P (ext.embed (D idx)) =
      finSum (fun j : Fin k => KField.mul (g j) (evalPolyLt (Ps j) (ext.embed (D idx)))) := by
    unfold evalPolyLt
    have h1 : finSum (fun b : Fin K_deg => KField.mul (P b) (KField.kpow (ext.embed (D idx)) b.val)) =
        finSum (fun b : Fin K_deg =>
          finSum (fun j : Fin k =>
            KField.mul (g j) (KField.mul (Ps j b) (KField.kpow (ext.embed (D idx)) b.val)))) := by
      apply finSum_congr; intro b
      rw [hP_eq b, ← finSum_mul_right]
      apply finSum_congr; intro j
      exact KField.mul_assoc _ _ _
    rw [h1, finSum_comm]
    apply finSum_congr; intro j
    rw [finSum_mul_left]
  rw [hPeval] at hag
  have hdiff : finSum (fun j : Fin k =>
      KField.mul (g j) (KField.sub (u j idx) (evalPolyLt (Ps j) (ext.embed (D idx))))) = KField.zero := by
    have h1 : finSum (fun j : Fin k =>
        KField.mul (g j) (KField.sub (u j idx) (evalPolyLt (Ps j) (ext.embed (D idx))))) =
        KField.sub
          (finSum (fun j : Fin k => KField.mul (g j) (u j idx)))
          (finSum (fun j : Fin k => KField.mul (g j) (evalPolyLt (Ps j) (ext.embed (D idx))))) := by
      rw [← finSum_sub]
      apply finSum_congr; intro j
      exact KField.left_distrib_sub _ _ _
    rw [h1, hag, KField.sub_self]
  have h0 := hdir
    (fun j => KField.sub (u j idx) (evalPolyLt (Ps j) (ext.embed (D idx))))
    (fun j => (U j).sub_mem (hu j idx) ((U j).evalPolyLt_mem (hPs_mem j) (D idx)))
    hdiff j0
  exact KField.sub_eq_zero.mp h0

/-- **COROLLARY (`k`-FOLD POWER BATCHING / `k`-FOLD ROUND-0 FRI WITH BASE-FIELD CODEWORDS):**
    For base-field words `u : Fin k → ι → F`, whenever `1, z, ..., z^{k-1}` are `F`-linearly
    independent in `K`, any agreement set `S` (`K_deg ≤ S.length`, hence ALL `A ≥ K_deg + 1`)
    of `∑_{j < k} z^j * embed(u_j)` with a degree-`< K_deg` polynomial over `K` forces
    SIMULTANEOUS base-field RS agreement `u_j(idx) = P_j(D idx)` on `S` with base-field
    polynomials `P_j : Fin K_deg → F`! -/
theorem base_field_descent_kfold_powers {ι : Type} {k : Nat}
    (D : ι → F) (hD_inj : ∀ i j, D i = D j → i = j)
    (u : Fin k → ι → F) {z : K}
    (hli : FLinearIndep ext (fun j : Fin k => KField.kpow z j.val))
    (S : List ι) (hS_nd : S.Nodup) {K_deg : Nat} (hS_len : K_deg ≤ S.length)
    (P : Fin K_deg → K)
    (hagree : ∀ idx ∈ S,
      finSum (fun j : Fin k => KField.mul (KField.kpow z j.val) (ext.embed (u j idx))) =
        evalPolyLt P (ext.embed (D idx))) :
    ∃ (Ps : Fin k → Fin K_deg → F),
      ∀ j, ∀ idx ∈ S, u j idx = evalPolyLt (Ps j) (D idx) := by
  obtain ⟨PsK, hPsK_mem, hPsK_ag⟩ :=
    base_field_descent_kfold (ext := ext) D hD_inj (directSum_of_fLinearIndep hli)
      (fun j idx => ext.embed (u j idx)) (fun j idx => ⟨u j idx, rfl⟩)
      S hS_nd hS_len P hagree
  let PsF : Fin k → Fin K_deg → F := fun j b => Classical.choose (hPsK_mem j b)
  have hPsF_eq : ∀ j b, PsK j b = ext.embed (PsF j b) :=
    fun j b => Classical.choose_spec (hPsK_mem j b)
  refine ⟨PsF, ?_⟩
  intro j idx hidx
  apply ext.injective
  rw [ext.map_evalPolyLt]
  have hag := hPsK_ag j idx hidx
  rw [hag]
  unfold evalPolyLt
  apply finSum_congr; intro b
  rw [hPsF_eq j b]

/-- Direct base-field pair (`k = 2`) specialization: when `z ∉ F` and `u_0, u_1 : ι → F`,
    agreement of `embed(u_0) + z * embed(u_1)` with a degree-`< K_deg` polynomial on `S`
    (`K_deg ≤ S.length`) forces simultaneous base-field polynomials `P_0, P_1 : Fin K_deg → F`! -/
theorem base_field_descent_rs_base {ι : Type}
    (D : ι → F) (hD_inj : ∀ i j, D i = D j → i = j)
    (u0 u1 : ι → F) {z : K} (hz : ∀ a : F, z ≠ ext.embed a)
    (S : List ι) (hS_nd : S.Nodup) {K_deg : Nat} (hS_len : K_deg ≤ S.length)
    (P : Fin K_deg → K)
    (hagree : ∀ idx ∈ S,
      KField.add (ext.embed (u0 idx)) (KField.mul z (ext.embed (u1 idx))) =
        evalPolyLt P (ext.embed (D idx))) :
    ∃ (P0 P1 : Fin K_deg → F),
      (∀ idx ∈ S, u0 idx = evalPolyLt P0 (D idx)) ∧
      (∀ idx ∈ S, u1 idx = evalPolyLt P1 (D idx)) := by
  have hdisj := (baseSubspace_disjoint_iff ext z).mpr hz
  obtain ⟨P0K, P1K, hP0m, hP1m, _, hP0a, hP1a⟩ :=
    base_field_descent_rs (ext := ext) D hD_inj hdisj
      (fun idx => ext.embed (u0 idx)) (fun idx => ext.embed (u1 idx))
      (fun idx => ⟨u0 idx, rfl⟩) (fun idx => ⟨u1 idx, rfl⟩)
      S hS_nd hS_len P hagree
  let P0 : Fin K_deg → F := fun b => Classical.choose (hP0m b)
  let P1 : Fin K_deg → F := fun b => Classical.choose (hP1m b)
  have hP0_eq : ∀ b, P0K b = ext.embed (P0 b) := fun b => Classical.choose_spec (hP0m b)
  have hP1_eq : ∀ b, P1K b = ext.embed (P1 b) := fun b => Classical.choose_spec (hP1m b)
  refine ⟨P0, P1, ?_, ?_⟩
  · intro idx hidx
    apply ext.injective
    rw [ext.map_evalPolyLt, hP0a idx hidx]
    unfold evalPolyLt; apply finSum_congr; intro b; rw [hP0_eq b]
  · intro idx hidx
    apply ext.injective
    rw [ext.map_evalPolyLt, hP1a idx hidx]
    unfold evalPolyLt; apply finSum_congr; intro b; rw [hP1_eq b]

/-- **ROUND-0 EXACT SOUNDNESS ERROR (`<= |F| / |K| = p^{-(m-1)}`, ZERO `N`-LOSS):**
    If `u_0, u_1 : ι → F` have NO simultaneous correlated RS agreement of size `A ≥ K_deg`
    (in particular `A ≥ K_deg + 1`), then every bad challenge `z ∈ K` lies in `embed(F)`,
    so ANY `Nodup` list `B` of bad challenges satisfies `B.length ≤ elemsF.length` (`= p`)! -/
theorem round0_bad_challenges_le_p {ι : Type}
    (D : ι → F) (hD_inj : ∀ i j, D i = D j → i = j)
    (elemsF : List F) (hF_all : ∀ a : F, a ∈ elemsF)
    (u0 u1 : ι → F) {K_deg A : Nat} (hKA : K_deg ≤ A)
    (hnoCA : ∀ (S : List ι), S.Nodup → A ≤ S.length →
      ∀ (P0 P1 : Fin K_deg → F),
        (∀ idx ∈ S, u0 idx = evalPolyLt P0 (D idx)) →
        (∀ idx ∈ S, u1 idx = evalPolyLt P1 (D idx)) → False)
    (B : List K) (hB_nd : B.Nodup)
    (hB_bad : ∀ z ∈ B, ∃ (S : List ι) (P : Fin K_deg → K),
      S.Nodup ∧ A ≤ S.length ∧
      ∀ idx ∈ S, KField.add (ext.embed (u0 idx)) (KField.mul z (ext.embed (u1 idx))) =
        evalPolyLt P (ext.embed (D idx))) :
    B.length ≤ elemsF.length := by
  have hsub : ∀ z ∈ B, z ∈ elemsF.map ext.embed := by
    intro z hz
    rcases hB_bad z hz with ⟨S, P, hS_nd, hS_len, hag⟩
    apply Classical.byContradiction
    intro hnotmem
    have hznot : ∀ a : F, z ≠ ext.embed a := by
      intro a hza
      apply hnotmem
      exact List.mem_map.mpr ⟨a, hF_all a, hza.symm⟩
    obtain ⟨P0, P1, h0, h1⟩ :=
      base_field_descent_rs_base (ext := ext) D hD_inj u0 u1 hznot S hS_nd (Nat.le_trans hKA hS_len) P hag
    exact hnoCA S hS_nd hS_len P0 P1 h0 h1
  have hle := nodup_sublist_length_le B (elemsF.map ext.embed) hB_nd hsub
  simpa [List.length_map] using hle

end Round0Descent

-- =============================================================================
-- 3. SECTION 2: EXACT RATIOSET CARDINALITY BOUNDS (`<= p^3`, `= p^3`, AND GENERAL `k`)
-- =============================================================================

section RatioSetBounds

variable {F K : Type} [KField F] [KField K]

/-- Linear independence of `1` and `z_0` over `F` whenever `z_0 ∉ F`. -/
theorem span2_linear_indep (ext : FieldExt F K) {z0 : K} (hz0 : ∀ a : F, z0 ≠ ext.embed a)
    {c d : F} (h : KField.add (ext.embed c) (KField.mul z0 (ext.embed d)) = KField.zero) :
    c = KField.zero ∧ d = KField.zero := by
  have hdisj := (baseSubspace_disjoint_iff ext z0).mpr hz0
  have h0 := hdisj (ext.embed c) (ext.embed d) ⟨c, rfl⟩ ⟨d, rfl⟩ h
  exact ⟨ext.map_eq_zero_iff.mp h0.1, ext.map_eq_zero_iff.mp h0.2⟩

/-- For `z_0 ∉ F`, `embed c' + z_0 ≠ 0` for every `c' ∈ F`. -/
theorem add_z0_ne_zero (ext : FieldExt F K) {z0 : K} (hz0 : ∀ a : F, z0 ≠ ext.embed a) (c' : F) :
    KField.add (ext.embed c') z0 ≠ KField.zero := by
  intro h
  have h' : KField.add (ext.embed c') (KField.mul z0 (ext.embed KField.one)) = KField.zero := by
    rw [ext.map_one, KField.mul_one]; exact h
  have h1 := (span2_linear_indep ext hz0 h').2
  exact KField.zero_ne_one h1.symm

/-- Explicit 5-line projective covering list for `RatioSet(U_1, U_1)` of exact length `p^3`:
    - `part1` (`p^2` elements): `embed a + z_0 * embed b` for `(a, b) ∈ F × F` (covers `d = 0` and `t = 0`),
    - `part2` (`p^2 * (p - 1)` elements): `embed b' + embed t * inv (embed c' + z_0)` for
      `b' ∈ F`, `c' ∈ F`, `t ∈ F \ {0}` (covers `d ≠ 0, a' ≠ b' * c'`). -/
def ratioCoverU1 (ext : FieldExt F K) (z0 : K) (elemsF : List F) : List K :=
  let part1 : List K :=
    elemsF.flatMap (fun a =>
      elemsF.map (fun b => KField.add (ext.embed a) (KField.mul z0 (ext.embed b))))
  let nzF : List F := elemsF.erase KField.zero
  let part2 : List K :=
    elemsF.flatMap (fun b' =>
      elemsF.flatMap (fun c' =>
        nzF.map (fun t =>
          KField.add (ext.embed b') (KField.mul (ext.embed t) (KField.inv (KField.add (ext.embed c') z0))))))
  part1 ++ part2

/-- Exact length of `ratioCoverU1`: literally `p ^ 3`! -/
theorem ratioCoverU1_length (ext : FieldExt F K) (z0 : K)
    (elemsF : List F) (hF_all : ∀ a : F, a ∈ elemsF) :
    (ratioCoverU1 ext z0 elemsF).length = elemsF.length ^ 3 := by
  unfold ratioCoverU1
  let p := elemsF.length
  have h0mem : (KField.zero : F) ∈ elemsF := hF_all KField.zero
  have hp_pos : 1 ≤ p := List.length_pos_of_mem h0mem
  have hnz_len : (elemsF.erase KField.zero).length = p - 1 := List.length_erase_of_mem h0mem
  have hlen1 : (elemsF.flatMap (fun a =>
      elemsF.map (fun b => KField.add (ext.embed a) (KField.mul z0 (ext.embed b))))).length = p * p := by
    rw [list_length_flatMap_const p]
    intro a _; simp [List.length_map, p]
  have hlen2 : (elemsF.flatMap (fun b' =>
      elemsF.flatMap (fun c' =>
        (elemsF.erase KField.zero).map (fun t =>
          KField.add (ext.embed b') (KField.mul (ext.embed t) (KField.inv (KField.add (ext.embed c') z0))))))).length =
      p * (p * (p - 1)) := by
    rw [list_length_flatMap_const (p * (p - 1))]
    intro b' _
    rw [list_length_flatMap_const (p - 1)]
    intro c' _
    simp [List.length_map, hnz_len]
  rw [List.length_append, hlen1, hlen2]
  change p * p + p * (p * (p - 1)) = p ^ 3
  have hp3 : p ^ 3 = p * (p * p) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  rw [hp3]
  have h1 : p * p + p * (p * (p - 1)) = p * (p + p * (p - 1)) := by
    rw [Nat.mul_add]
  rw [h1]
  congr 1
  have h2 : p + p * (p - 1) = p * (1 + (p - 1)) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [h2]
  congr 1
  omega

/-- Exact membership characterization: for EVERY `z_0 ∉ F`, `z ∈ ratioCoverU1 ↔ z ∈ RatioSet(U_1, U_1)`. -/
theorem mem_ratioCoverU1_iff (ext : FieldExt F K) {z0 : K} (hz0 : ∀ a : F, z0 ≠ ext.embed a)
    (elemsF : List F) (hF_all : ∀ a : F, a ∈ elemsF) (z : K) :
    z ∈ ratioCoverU1 ext z0 elemsF ↔
      InRatioSet (FSubspace.span2 ext z0) (FSubspace.span2 ext z0) z := by
  constructor
  · intro hz
    unfold ratioCoverU1 at hz
    rcases List.mem_append.mp hz with h1 | h2
    · rcases List.mem_flatMap.mp h1 with ⟨a, _, hb⟩
      rcases List.mem_map.mp hb with ⟨b, _, rfl⟩
      refine ⟨KField.add (ext.embed a) (KField.mul z0 (ext.embed b)), KField.one,
              ⟨a, b, rfl⟩,
              ⟨KField.one, KField.zero, by rw [ext.map_one, ext.map_zero, KField.mul_zero, KField.add_zero]⟩,
              fun h => KField.zero_ne_one h.symm,
              (KField.mul_one _).symm⟩
    · rcases List.mem_flatMap.mp h2 with ⟨b', _, hc⟩
      rcases List.mem_flatMap.mp hc with ⟨c', _, ht⟩
      rcases List.mem_map.mp ht with ⟨t, _, rfl⟩
      let y : K := KField.add (ext.embed c') z0
      have hy_mem : (FSubspace.span2 ext z0).mem y :=
        ⟨c', KField.one, by rw [ext.map_one, KField.mul_one]⟩
      have hy_ne : y ≠ KField.zero := add_z0_ne_zero ext hz0 c'
      let x : K := KField.add (ext.embed (KField.add (KField.mul b' c') t)) (KField.mul z0 (ext.embed b'))
      have hx_mem : (FSubspace.span2 ext z0).mem x := ⟨KField.add (KField.mul b' c') t, b', rfl⟩
      refine ⟨x, y, hx_mem, hy_mem, hy_ne, ?_⟩
      rw [KField.right_distrib, KField.mul_assoc, KField.inv_mul_cancel hy_ne, KField.mul_one]
      simp only [x, y]
      rw [KField.left_distrib, ext.map_add, ext.map_mul, KField.mul_comm (ext.embed b') z0]
      rw [KField.add_assoc, KField.add_comm (ext.embed t) (KField.mul z0 (ext.embed b')), ← KField.add_assoc]
  · rintro ⟨x, y, ⟨a, b, rfl⟩, ⟨c, d, rfl⟩, hy_ne, hxy⟩
    unfold ratioCoverU1
    by_cases hd : d = KField.zero
    · subst hd
      rw [ext.map_zero, KField.mul_zero, KField.add_zero] at hy_ne hxy
      have hz_eq : z = KField.add (ext.embed (KField.mul a (KField.inv c)))
          (KField.mul z0 (ext.embed (KField.mul b (KField.inv c)))) := by
        apply kfield_mul_right_cancel hy_ne
        rw [← hxy, KField.right_distrib, ext.map_mul, ext.map_mul, ext.map_inv]
        rw [KField.mul_assoc, KField.inv_mul_cancel hy_ne, KField.mul_one]
        congr 1
        rw [KField.mul_assoc, KField.mul_assoc, KField.inv_mul_cancel hy_ne, KField.mul_one]
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨KField.mul a (KField.inv c), hF_all _, ?_⟩
      exact List.mem_map.mpr ⟨KField.mul b (KField.inv c), hF_all _, hz_eq.symm⟩
    · let a' := KField.mul a (KField.inv d)
      let b' := KField.mul b (KField.inv d)
      let c' := KField.mul c (KField.inv d)
      let t  := KField.sub a' (KField.mul b' c')
      have hed_ne : ext.embed d ≠ KField.zero := ext.map_ne_zero hd
      have hden_ne : KField.add (ext.embed c') z0 ≠ KField.zero := add_z0_ne_zero ext hz0 c'
      have hy_fac : KField.add (ext.embed c) (KField.mul z0 (ext.embed d)) =
          KField.mul (ext.embed d) (KField.add (ext.embed c') z0) := by
        rw [KField.left_distrib, ← ext.map_mul]
        have hcd : KField.mul d c' = c := by
          simp only [c']; rw [KField.mul_comm d, KField.mul_assoc, KField.inv_mul_cancel hd, KField.mul_one]
        rw [hcd, KField.mul_comm (ext.embed d) z0]
      have hx_fac : KField.add (ext.embed a) (KField.mul z0 (ext.embed b)) =
          KField.mul (ext.embed d)
            (KField.add (KField.mul (ext.embed b') (KField.add (ext.embed c') z0)) (ext.embed t)) := by
        have had : KField.mul d a' = a := by
          simp only [a']; rw [KField.mul_comm d, KField.mul_assoc, KField.inv_mul_cancel hd, KField.mul_one]
        have hbd : KField.mul d b' = b := by
          simp only [b']; rw [KField.mul_comm d, KField.mul_assoc, KField.inv_mul_cancel hd, KField.mul_one]
        have hrem : KField.add (KField.mul (ext.embed b') (KField.add (ext.embed c') z0)) (ext.embed t) =
            KField.add (ext.embed a') (KField.mul z0 (ext.embed b')) := by
          rw [KField.left_distrib, ← ext.map_mul, KField.mul_comm (ext.embed b') z0]
          rw [KField.add_assoc, KField.add_comm (KField.mul z0 (ext.embed b')) (ext.embed t),
              ← KField.add_assoc, ← ext.map_add]
          have htadd : KField.add (KField.mul b' c') t = a' := by
            simp only [t]; rw [KField.add_comm, KField.sub_add_cancel]
          rw [htadd]
        rw [hrem, KField.left_distrib, ← ext.map_mul, had]
        congr 1
        rw [← KField.mul_assoc, KField.mul_comm (ext.embed d) z0, KField.mul_assoc, ← ext.map_mul, hbd]
      have hz_eq : z = KField.add (ext.embed b')
          (KField.mul (ext.embed t) (KField.inv (KField.add (ext.embed c') z0))) := by
        apply kfield_mul_right_cancel hden_ne
        apply kfield_mul_left_cancel hed_ne
        rw [← KField.mul_assoc, KField.mul_comm (ext.embed d) z, KField.mul_assoc, ← hy_fac, ← hxy, hx_fac]
        congr 1
        rw [KField.right_distrib, KField.mul_assoc, KField.inv_mul_cancel hden_ne, KField.mul_one]
      by_cases ht0 : t = KField.zero
      · rw [ht0, ext.map_zero, KField.zero_mul, KField.add_zero] at hz_eq
        apply List.mem_append_left
        apply List.mem_flatMap.mpr
        refine ⟨b', hF_all _, ?_⟩
        exact List.mem_map.mpr ⟨KField.zero, hF_all _, by
          rw [ext.map_zero, KField.mul_zero, KField.add_zero, hz_eq]⟩
      · apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨b', hF_all _, ?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨c', hF_all _, ?_⟩
        refine List.mem_map.mpr ⟨t, (List.mem_erase_of_ne ht0).mpr (hF_all t), hz_eq.symm⟩

/-- **THEOREM 2A (ROUND-1 RATIOSET CARDINALITY BOUND `|RatioSet(U_1, U_1)| ≤ p^3`):**
    For EVERY `z_0 ∉ F` (`U_1 = F + z_0 * F`) and ANY `Nodup` list `B` of bad Round-1 challenges
    in `RatioSet(U_1, U_1)`, `B.length ≤ p ^ 3`! -/
theorem ratioSet_U1_card_le_p_cube (ext : FieldExt F K) {z0 : K} (hz0 : ∀ a : F, z0 ≠ ext.embed a)
    (elemsF : List F) (hF_all : ∀ a : F, a ∈ elemsF)
    (B : List K) (hB_nd : B.Nodup)
    (hB_ratio : ∀ z ∈ B, InRatioSet (FSubspace.span2 ext z0) (FSubspace.span2 ext z0) z) :
    B.length ≤ elemsF.length ^ 3 := by
  have hsub : ∀ z ∈ B, z ∈ ratioCoverU1 ext z0 elemsF := fun z hz =>
    (mem_ratioCoverU1_iff ext hz0 elemsF hF_all z).mpr (hB_ratio z hz)
  have hle := nodup_sublist_length_le B (ratioCoverU1 ext z0 elemsF) hB_nd hsub
  rwa [ratioCoverU1_length ext z0 elemsF hF_all] at hle

/-- Pure-`KField` 4-term additive swap helper: `((a + b) + c) + d = (a + c) + (b + d)`. -/
private theorem kfield_add4_swap {A : Type} [KField A] (a b c d : A) :
    KField.add (KField.add (KField.add a b) c) d =
      KField.add (KField.add a c) (KField.add b d) := by
  rw [KField.add_assoc a b c, KField.add_comm b c, ← KField.add_assoc a c b,
      KField.add_assoc (KField.add a c) b d]

private theorem kfield_clear_denom2 {A : Type} [KField A]
    (u t1 t2 d1 d2 : A) (hd1 : d1 ≠ KField.zero) (hd2 : d2 ≠ KField.zero)
    (h : KField.add u (KField.sub (KField.mul t1 (KField.inv d1)) (KField.mul t2 (KField.inv d2))) = KField.zero) :
    KField.add (KField.mul u (KField.mul d1 d2)) (KField.sub (KField.mul t1 d2) (KField.mul t2 d1)) = KField.zero := by
  have hm : KField.mul (KField.add u (KField.sub (KField.mul t1 (KField.inv d1)) (KField.mul t2 (KField.inv d2))))
      (KField.mul d1 d2) = KField.zero := by rw [h, KField.zero_mul]
  rw [KField.right_distrib, KField.right_distrib_sub] at hm
  rw [KField.mul_assoc, ← KField.mul_assoc (KField.inv d1) d1 d2, KField.inv_mul_cancel hd1, KField.one_mul] at hm
  rw [KField.mul_comm d1 d2, KField.mul_assoc, ← KField.mul_assoc (KField.inv d2) d2 d1,
      KField.inv_mul_cancel hd2, KField.one_mul, KField.mul_comm d2 d1] at hm
  exact hm

private theorem kfield_add7_rearr {A : Type} [KField A] (a b c d e g h : A) :
    KField.add (KField.add a (KField.sub d g)) (KField.add (KField.add b (KField.sub e h)) c) =
      KField.add (KField.add a (KField.add b c)) (KField.sub (KField.add d e) (KField.add g h)) := by
  unfold KField.sub
  rw [KField.neg_add_distrib]
  -- Move `c` next to `b`, and pair `(d + -g) + (e + -h) = (d + e) + (-g + -h)`
  have h1 : KField.add (KField.add b (KField.add e (KField.neg h))) c =
      KField.add (KField.add b c) (KField.add e (KField.neg h)) := by
    rw [KField.add_assoc, KField.add_comm (KField.add e (KField.neg h)) c, ← KField.add_assoc]
  rw [h1]
  have h2 : KField.add (KField.add a (KField.add d (KField.neg g)))
      (KField.add (KField.add b c) (KField.add e (KField.neg h))) =
      KField.add (KField.add a (KField.add b c))
        (KField.add (KField.add d (KField.neg g)) (KField.add e (KField.neg h))) := by
    rw [← KField.add_assoc, kfield_add4_swap]
  rw [h2]
  congr 1
  rw [← KField.add_assoc, kfield_add4_swap]

private theorem kfield_add5_rearr {A : Type} [KField A] (p q r s t : A) :
    KField.add (KField.sub p t) (KField.add (KField.add q r) s) =
      KField.sub (KField.add (KField.add p r) (KField.add q s)) t := by
  unfold KField.sub
  have h1 : KField.add (KField.add q r) s = KField.add r (KField.add q s) := by
    rw [KField.add_comm q r, KField.add_assoc]
  rw [h1, KField.add_comm p (KField.neg t), KField.add_assoc,
      ← KField.add_assoc p r, KField.add_comm (KField.neg t)]

/-- Helper for exact `p^3` equality: injectivity of `part2` when `1, z_0, z_0^2` are `F`-lin. indep. -/
private theorem ratioCoverU1_part2_inj (ext : FieldExt F K) {z0 : K}
    (hdeg3 : ∀ a b c : F,
      KField.add (ext.embed a)
        (KField.add (KField.mul (ext.embed b) z0)
          (KField.mul (ext.embed c) (KField.mul z0 z0))) = KField.zero →
      a = KField.zero ∧ b = KField.zero ∧ c = KField.zero)
    (hz0 : ∀ a : F, z0 ≠ ext.embed a)
    {b1 c1 t1 b2 c2 t2 : F} (ht1 : t1 ≠ KField.zero)
    (heq :
      KField.add (ext.embed b1) (KField.mul (ext.embed t1) (KField.inv (KField.add (ext.embed c1) z0))) =
      KField.add (ext.embed b2) (KField.mul (ext.embed t2) (KField.inv (KField.add (ext.embed c2) z0)))) :
    b1 = b2 ∧ c1 = c2 ∧ t1 = t2 := by
  let d1 : K := KField.add (ext.embed c1) z0
  let d2 : K := KField.add (ext.embed c2) z0
  have hd1 : d1 ≠ KField.zero := add_z0_ne_zero ext hz0 c1
  have hd2 : d2 ≠ KField.zero := add_z0_ne_zero ext hz0 c2
  have hsub0 : KField.add (ext.embed (KField.sub b1 b2))
      (KField.sub (KField.mul (ext.embed t1) (KField.inv d1))
        (KField.mul (ext.embed t2) (KField.inv d2))) = KField.zero := by
    have h1 := KField.sub_eq_zero.mpr heq
    rw [ext.map_sub]
    unfold KField.sub at h1 ⊢
    rw [KField.neg_add_distrib] at h1
    rw [← h1, KField.add_assoc, KField.add_assoc]
    congr 1
    rw [← KField.add_assoc (KField.neg (ext.embed b2)),
        KField.add_comm (KField.neg (ext.embed b2)) (KField.mul (ext.embed t1) (KField.inv d1)),
        KField.add_assoc]
  have hclear := kfield_clear_denom2 (ext.embed (KField.sub b1 b2)) (ext.embed t1) (ext.embed t2)
    d1 d2 hd1 hd2 hsub0
  let db := KField.sub b1 b2
  have hd12 : KField.mul d1 d2 =
      KField.add (ext.embed (KField.mul c1 c2))
        (KField.add (KField.mul (ext.embed (KField.add c1 c2)) z0) (KField.mul z0 z0)) := by
    change KField.mul (KField.add (ext.embed c1) z0) (KField.add (ext.embed c2) z0) = _
    rw [KField.left_distrib, KField.right_distrib, KField.right_distrib]
    rw [ext.map_mul, ext.map_add, KField.right_distrib]
    rw [KField.mul_comm z0 (ext.embed c2), KField.add_assoc]
    congr 1
    rw [← KField.add_assoc, KField.add_comm (KField.mul (ext.embed c2) z0)]
  have hexp :
      KField.add (ext.embed (KField.add (KField.mul db (KField.mul c1 c2))
          (KField.sub (KField.mul t1 c2) (KField.mul t2 c1))))
        (KField.add
          (KField.mul (ext.embed (KField.add (KField.mul db (KField.add c1 c2)) (KField.sub t1 t2))) z0)
          (KField.mul (ext.embed db) (KField.mul z0 z0))) = KField.zero := by
    have hclear' : KField.add
        (KField.add (KField.mul (ext.embed db) (ext.embed (KField.mul c1 c2)))
          (KField.add (KField.mul (ext.embed db) (KField.mul (ext.embed (KField.add c1 c2)) z0))
            (KField.mul (ext.embed db) (KField.mul z0 z0))))
        (KField.sub
          (KField.add (KField.mul (ext.embed t1) (ext.embed c2)) (KField.mul (ext.embed t1) z0))
          (KField.add (KField.mul (ext.embed t2) (ext.embed c1)) (KField.mul (ext.embed t2) z0))) = KField.zero := by
      rw [← KField.left_distrib (ext.embed db), ← KField.left_distrib (ext.embed db),
          ← hd12, ← KField.left_distrib (ext.embed t1), ← KField.left_distrib (ext.embed t2)]
      exact hclear
    rw [← hclear']
    rw [ext.map_add, ext.map_add, ext.map_sub, ext.map_sub,
        ext.map_mul db, ext.map_mul db, ext.map_mul t1, ext.map_mul t2,
        KField.right_distrib, KField.right_distrib_sub, KField.mul_assoc (ext.embed db)]
    exact kfield_add7_rearr _ _ _ _ _ _ _
  have h0 := hdeg3 _ _ _ hexp
  have hdb0 : db = KField.zero := h0.2.2
  have hb : b1 = b2 := KField.sub_eq_zero.mp hdb0
  have hlin0 := h0.2.1
  rw [hdb0, KField.zero_mul, KField.zero_add] at hlin0
  have ht : t1 = t2 := KField.sub_eq_zero.mp hlin0
  have hcon0 := h0.1
  rw [hdb0, KField.zero_mul, KField.zero_add, ← ht, ← KField.left_distrib_sub] at hcon0
  rcases KField.mul_eq_zero hcon0 with ht0 | hc0
  · exact absurd ht0 ht1
  · exact ⟨hb, (KField.sub_eq_zero.mp hc0).symm, ht⟩

/-- Helper for exact `p^3` equality: `part1` and `part2` are disjoint when `1, z_0, z_0^2` are `F`-lin. indep. -/
private theorem ratioCoverU1_part1_part2_disj (ext : FieldExt F K) {z0 : K}
    (hdeg3 : ∀ a b c : F,
      KField.add (ext.embed a)
        (KField.add (KField.mul (ext.embed b) z0)
          (KField.mul (ext.embed c) (KField.mul z0 z0))) = KField.zero →
      a = KField.zero ∧ b = KField.zero ∧ c = KField.zero)
    (hz0 : ∀ a : F, z0 ≠ ext.embed a)
    {a b b' c' t : F} (ht : t ≠ KField.zero)
    (heq :
      KField.add (ext.embed a) (KField.mul z0 (ext.embed b)) =
      KField.add (ext.embed b') (KField.mul (ext.embed t) (KField.inv (KField.add (ext.embed c') z0)))) :
    False := by
  let d : K := KField.add (ext.embed c') z0
  have hd : d ≠ KField.zero := add_z0_ne_zero ext hz0 c'
  have hmul : KField.mul (KField.add (ext.embed (KField.sub a b')) (KField.mul (ext.embed b) z0)) d =
      ext.embed t := by
    have hsub : KField.add (ext.embed (KField.sub a b')) (KField.mul (ext.embed b) z0) =
        KField.mul (ext.embed t) (KField.inv d) := by
      rw [ext.map_sub, KField.mul_comm (ext.embed b) z0]
      have h1 := congrArg (fun u => KField.sub u (ext.embed b')) heq
      rw [KField.add_comm (ext.embed b') (KField.mul (ext.embed t) (KField.inv d)),
          KField.add_sub_cancel] at h1
      rw [← h1]
      unfold KField.sub
      rw [KField.add_assoc, KField.add_comm (KField.neg (ext.embed b')) (KField.mul z0 (ext.embed b)),
          ← KField.add_assoc]
    rw [hsub, KField.mul_assoc, KField.inv_mul_cancel hd, KField.mul_one]
  let da := KField.sub a b'
  have hexp :
      KField.add (ext.embed (KField.sub (KField.mul da c') t))
        (KField.add (KField.mul (ext.embed (KField.add da (KField.mul b c'))) z0)
          (KField.mul (ext.embed b) (KField.mul z0 z0))) = KField.zero := by
    have h0 : KField.sub (KField.mul (KField.add (ext.embed da) (KField.mul (ext.embed b) z0)) d)
        (ext.embed t) = KField.zero := by
      rw [hmul, KField.sub_self]
    rw [← h0]
    change _ = KField.sub (KField.mul (KField.add (ext.embed da) (KField.mul (ext.embed b) z0))
      (KField.add (ext.embed c') z0)) (ext.embed t)
    rw [KField.left_distrib, KField.right_distrib, KField.right_distrib]
    rw [ext.map_sub, ext.map_mul, ext.map_add, ext.map_mul, KField.right_distrib]
    rw [KField.mul_assoc (ext.embed b) z0 (ext.embed c'),
        KField.mul_comm z0 (ext.embed c'), ← KField.mul_assoc (ext.embed b) (ext.embed c') z0,
        KField.mul_assoc (ext.embed b) z0 z0]
    exact kfield_add5_rearr _ _ _ _ _
  have h0 := hdeg3 _ _ _ hexp
  have hb0 : b = KField.zero := h0.2.2
  have hlin0 := h0.2.1
  rw [hb0, KField.zero_mul, KField.add_zero] at hlin0
  have hcon0 := h0.1
  rw [hlin0, KField.zero_mul, KField.zero_sub] at hcon0
  have ht0 : t = KField.zero := by
    have := congrArg KField.neg hcon0
    rw [KField.neg_neg, KField.neg_zero] at this
    exact this
  exact ht ht0

/-- **THEOREM 2B (EXACT EQUALITY `|RatioSet(U_1, U_1)| = p^3` WHEN `z_0 ∉ F ∪ F_{p^2}`):**
    Whenever `1, z_0, z_0^2` are `F`-linearly independent, `ratioCoverU1` is strictly `Nodup`,
    giving an exact enumeration of `RatioSet(U_1, U_1)` of cardinality EXACTLY `p ^ 3`! -/
theorem ratioSet_U1_exact_card_eq_p_cube (ext : FieldExt F K) {z0 : K}
    (hdeg3 : ∀ a b c : F,
      KField.add (ext.embed a)
        (KField.add (KField.mul (ext.embed b) z0)
          (KField.mul (ext.embed c) (KField.mul z0 z0))) = KField.zero →
      a = KField.zero ∧ b = KField.zero ∧ c = KField.zero)
    (elemsF : List F) (hF_nd : elemsF.Nodup) (hF_all : ∀ a : F, a ∈ elemsF) :
    ∃ R : List K,
      R.Nodup ∧
      R.length = elemsF.length ^ 3 ∧
      ∀ z : K, z ∈ R ↔ InRatioSet (FSubspace.span2 ext z0) (FSubspace.span2 ext z0) z := by
  have hz0 : ∀ a : F, z0 ≠ ext.embed a := by
    intro a hza
    have h0 := hdeg3 (KField.neg a) KField.one KField.zero (by
      rw [ext.map_neg, ext.map_one, ext.map_zero, KField.zero_mul, KField.add_zero,
          KField.one_mul, hza, KField.neg_add])
    exact KField.zero_ne_one h0.2.1.symm
  have hz0_ne : z0 ≠ KField.zero := by
    intro h0; exact hz0 KField.zero (h0.trans ext.map_zero.symm)
  refine ⟨ratioCoverU1 ext z0 elemsF, ?_, ratioCoverU1_length ext z0 elemsF hF_all,
          mem_ratioCoverU1_iff ext hz0 elemsF hF_all⟩
  unfold ratioCoverU1
  let nzF := elemsF.erase KField.zero
  have hnz_nd : nzF.Nodup := list_nodup_erase KField.zero hF_nd
  have hnz_ne : ∀ t ∈ nzF, t ≠ KField.zero := by
    intro t ht heq
    subst heq
    exact not_mem_erase_of_nodup KField.zero hF_nd ht
  apply list_nodup_append_of_disjoint
  · -- `part1.Nodup`
    apply list_nodup_flatMap hF_nd
    · intro a _
      apply list_nodup_map_of_inj _ hF_nd
      intro b1 b2 heq
      have hmul := KField.add_left_cancel heq
      exact ext.injective (kfield_mul_left_cancel hz0_ne hmul)
    · intro a1 _ a2 _ hne y hy1 hy2
      rcases List.mem_map.mp hy1 with ⟨b1, _, rfl⟩
      rcases List.mem_map.mp hy2 with ⟨b2, _, heq⟩
      have h0 : KField.add (ext.embed (KField.sub a1 a2))
          (KField.mul z0 (ext.embed (KField.sub b1 b2))) = KField.zero := by
        rw [ext.map_sub, ext.map_sub, KField.left_distrib_sub]
        unfold KField.sub
        rw [KField.add_assoc, ← KField.add_assoc (KField.neg (ext.embed a2)),
            KField.add_comm (KField.neg (ext.embed a2)) (KField.mul z0 (ext.embed b1)),
            KField.add_assoc, ← KField.neg_add_distrib, ← KField.add_assoc, ← heq, KField.add_neg]
      exact hne (KField.sub_eq_zero.mp (span2_linear_indep ext hz0 h0).1)
  · -- `part2.Nodup`
    apply list_nodup_flatMap hF_nd
    · intro b' _
      apply list_nodup_flatMap hF_nd
      · intro c' _
        apply list_nodup_map_of_inj _ hnz_nd
        intro t1 t2 heq
        have hmul := KField.add_left_cancel heq
        have hinv_ne := KField.inv_ne_zero (add_z0_ne_zero ext hz0 c')
        exact ext.injective (kfield_mul_right_cancel hinv_ne hmul)
      · intro c1 _ c2 _ hcne y hy1 hy2
        rcases List.mem_map.mp hy1 with ⟨t1, ht1m, rfl⟩
        rcases List.mem_map.mp hy2 with ⟨t2, _, heq⟩
        have h := ratioCoverU1_part2_inj ext hdeg3 hz0 (hnz_ne t1 ht1m) heq.symm
        exact hcne h.2.1
    · intro b1 _ b2 _ hbne y hy1 hy2
      rcases List.mem_flatMap.mp hy1 with ⟨c1, _, ht1⟩
      rcases List.mem_map.mp ht1 with ⟨t1, ht1m, rfl⟩
      rcases List.mem_flatMap.mp hy2 with ⟨c2, _, ht2⟩
      rcases List.mem_map.mp ht2 with ⟨t2, _, heq⟩
      have h := ratioCoverU1_part2_inj ext hdeg3 hz0 (hnz_ne t1 ht1m) heq.symm
      exact hbne h.1
  · -- `part1` disjoint from `part2`
    intro y hy1 hy2
    rcases List.mem_flatMap.mp hy1 with ⟨a, _, hb⟩
    rcases List.mem_map.mp hb with ⟨b, _, rfl⟩
    rcases List.mem_flatMap.mp hy2 with ⟨b', _, hc⟩
    rcases List.mem_flatMap.mp hc with ⟨c', _, ht⟩
    rcases List.mem_map.mp ht with ⟨t, htm, heq⟩
    exact ratioCoverU1_part1_part2_disj ext hdeg3 hz0 (hnz_ne t htm) heq.symm

-- -----------------------------------------------------------------------------
-- 3B. General `(k + 1)`-Generator Self-RatioSet Cardinality Bound (Covers `Ext8` Round 2!)
-- -----------------------------------------------------------------------------

/-- Geometric sum `geomSum p n = 1 + p + ... + p^{n - 1}` (`0` at `n = 0`). -/
def geomSum (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => geomSum p n + p ^ n

/-- Append a last coordinate `a` to `f : Fin m → F`. -/
def snocTuple {α : Type} {m : Nat} (f : Fin m → α) (a : α) : Fin (m + 1) → α :=
  fun i => if h : i.val < m then f ⟨i.val, h⟩ else a

/-- All `m`-tuples over `elems` (exact length `p ^ m`). -/
def allTuples {α : Type} (elems : List α) : (m : Nat) → List (Fin m → α)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
    (allTuples elems m).flatMap (fun f => elems.map (fun a => snocTuple f a))

theorem allTuples_length {α : Type} (elems : List α) :
    ∀ (m : Nat), (allTuples elems m).length = elems.length ^ m
  | 0 => rfl
  | m + 1 => by
    simp only [allTuples]
    rw [list_length_flatMap_const elems.length]
    · rw [allTuples_length elems m, Nat.pow_succ]
    · intro f _; simp only [List.length_map]

theorem allTuples_complete {α : Type} (elems : List α) (hall : ∀ a : α, a ∈ elems) :
    ∀ {m : Nat} (f : Fin m → α), f ∈ allTuples elems m
  | 0, f => by
    simp only [allTuples, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | m + 1, f => by
    simp only [allTuples]
    apply List.mem_flatMap.mpr
    refine ⟨fun i : Fin m => f i.castSucc, allTuples_complete elems hall _, ?_⟩
    apply List.mem_map.mpr
    refine ⟨f (Fin.last m), hall _, ?_⟩
    funext i
    simp only [snocTuple]
    by_cases hi : i.val < m
    · simp only [hi, dite_true]; rfl
    · simp only [hi, dite_false]
      have hlast : Fin.last m = i := Fin.ext (by have := i.isLt; simp; omega)
      rw [hlast]

/-- All nonzero `m`-tuples over `elemsF` (exact length `p ^ m - 1`). -/
def allNonzeroTuples (elemsF : List F) : (m : Nat) → List (Fin m → F)
  | 0 => []
  | m + 1 =>
    (allNonzeroTuples elemsF m).map (fun f => snocTuple f KField.zero) ++
    (elemsF.erase KField.zero).flatMap (fun a => (allTuples elemsF m).map (fun f => snocTuple f a))

theorem allNonzeroTuples_length (elemsF : List F) (hF_all : ∀ a : F, a ∈ elemsF) :
    ∀ (m : Nat), (allNonzeroTuples elemsF m).length = elemsF.length ^ m - 1
  | 0 => rfl
  | m + 1 => by
    let p := elemsF.length
    have hp_pos : 1 ≤ p := List.length_pos_of_mem (hF_all KField.zero)
    have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
    have hnz : (elemsF.erase KField.zero).length = p - 1 := List.length_erase_of_mem (hF_all KField.zero)
    simp only [allNonzeroTuples, List.length_append, List.length_map,
               allNonzeroTuples_length elemsF hF_all m]
    rw [list_length_flatMap_const (p ^ m)]
    · rw [hnz]
      change p ^ m - 1 + (p - 1) * p ^ m = p ^ (m + 1) - 1
      rw [Nat.pow_succ]
      have hmul : (p - 1) * p ^ m = p ^ m * p - p ^ m := by
        rw [Nat.mul_comm, Nat.mul_sub_left_distrib, Nat.mul_one]
      rw [hmul]
      have hle : p ^ m ≤ p ^ m * p := Nat.le_mul_of_pos_right _ hp_pos
      omega
    · intro a _; rw [List.length_map, allTuples_length]

theorem allNonzeroTuples_complete (elemsF : List F) (hF_all : ∀ a : F, a ∈ elemsF) :
    ∀ {m : Nat} (f : Fin m → F), (∃ i : Fin m, f i ≠ KField.zero) →
      f ∈ allNonzeroTuples elemsF m
  | 0, _, ⟨i, _⟩ => Fin.elim0 i
  | m + 1, f, ⟨i0, hi0⟩ => by
    have hf_eq : snocTuple (fun i : Fin m => f i.castSucc) (f (Fin.last m)) = f := by
      funext i
      simp only [snocTuple]
      by_cases hi : i.val < m
      · simp only [hi, dite_true]; rfl
      · simp only [hi, dite_false]
        have hlast : Fin.last m = i := Fin.ext (by have := i.isLt; simp; omega)
        rw [hlast]
    simp only [allNonzeroTuples]
    by_cases hlast0 : f (Fin.last m) = KField.zero
    · apply List.mem_append_left
      apply List.mem_map.mpr
      have hne_pre : ∃ j : Fin m, f j.castSucc ≠ KField.zero := by
        have hlt : i0.val < m := by
          by_cases h : i0 = Fin.last m
          · subst h; exact absurd hlast0 hi0
          · have := i0.isLt; have hne : i0.val ≠ m := fun he => h (Fin.ext he); omega
        exact ⟨⟨i0.val, hlt⟩, hi0⟩
      refine ⟨fun i : Fin m => f i.castSucc, allNonzeroTuples_complete elemsF hF_all _ hne_pre, ?_⟩
      rw [← hlast0]; exact hf_eq
    · apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨f (Fin.last m), (List.mem_erase_of_ne hlast0).mpr (hF_all _), ?_⟩
      apply List.mem_map.mpr
      exact ⟨fun i : Fin m => f i.castSucc, allTuples_complete elemsF hF_all _, hf_eq⟩

/-- Skip index `j : Fin (k + 1)` when indexing the remaining `k` coordinates. -/
def skipIdx {k : Nat} (j : Fin (k + 1)) (i : Fin k) : Fin (k + 1) :=
  if h : i.val < j.val then
    ⟨i.val, Nat.lt_trans h j.isLt⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Removing a zero term at index `j` collapses a `Fin (k + 1)` sum to `Fin k` via `skipIdx j`. -/
theorem finSum_skipIdx {k : Nat} (j : Fin (k + 1)) (f : Fin (k + 1) → K)
    (hj0 : f j = KField.zero) :
    finSum f = finSum (fun i : Fin k => f (skipIdx j i)) := by
  induction k with
  | zero =>
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    simp only [finSum, KField.zero_add]
    exact hj0
  | succ k ih =>
    by_cases hlast : j = Fin.last (k + 1)
    · subst hlast
      rw [finSum_split_last, hj0, KField.add_zero]
      apply finSum_congr; intro i
      simp only [skipIdx, Fin.val_last, i.isLt, dite_true]; rfl
    · have hlt : j.val < k + 1 :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hlast (Fin.ext h))
      let j' : Fin (k + 1) := ⟨j.val, hlt⟩
      have hj'0 : f j'.castSucc = KField.zero := hj0
      rw [finSum_split_last, ih j' (fun i => f i.castSucc) hj'0]
      symm
      rw [finSum_split_last]
      congr 1
      · apply finSum_congr; intro i
        simp only [skipIdx, Fin.val_castSucc, j']
        by_cases h : i.val < j.val
        · simp only [h, dite_true]; rfl
        · simp only [h, dite_false]; rfl
      · have hnot : ¬ (k < j.val) := by omega
        simp only [skipIdx, Fin.val_last, hnot, dite_false]
        rfl

/-- Find the largest index `j : Fin (k + 1)` with `b j ≠ 0`. -/
private theorem exists_last_nonzero {n : Nat} (b : Fin n → F) (hne : ∃ i, b i ≠ KField.zero) :
    ∃ j : Fin n, b j ≠ KField.zero ∧ ∀ i : Fin n, j.val < i.val → b i = KField.zero := by
  induction n with
  | zero => rcases hne with ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    by_cases hlast : b (Fin.last n) ≠ KField.zero
    · refine ⟨Fin.last n, hlast, ?_⟩
      intro i hi; have := i.isLt; simp only [Fin.val_last] at hi; omega
    · have hlast0 : b (Fin.last n) = KField.zero := Classical.byContradiction hlast
      have hpre : ∃ i : Fin n, b i.castSucc ≠ KField.zero := by
        rcases hne with ⟨i, hi⟩
        have hlt : i.val < n := by
          by_cases he : i = Fin.last n
          · subst he; exact absurd hlast0 hi
          · have := i.isLt; have hne' : i.val ≠ n := fun h => he (Fin.ext h); omega
        exact ⟨⟨i.val, hlt⟩, hi⟩
      obtain ⟨j', hj'ne, hj'max⟩ := ih (fun i => b i.castSucc) hpre
      refine ⟨j'.castSucc, hj'ne, ?_⟩
      intro i hi
      by_cases he : i = Fin.last n
      · subst he; exact hlast0
      · have hlt : i.val < n := by
          have := i.isLt; have hne' : i.val ≠ n := fun h => he (Fin.ext h); omega
        exact hj'max ⟨i.val, hlt⟩ hi

/-- Splitting a `Fin (k + 1)` sum when `b j = 1` and `b i = 0` for all `i > j`. -/
private theorem finSum_prefix_last {k : Nat} (j : Fin (k + 1)) (f : Fin (k + 1) → K)
    (hgt : ∀ i : Fin (k + 1), j.val < i.val → f i = KField.zero) :
    finSum f = KField.add (f j)
      (finSum (fun i : Fin j.val => f ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩)) := by
  induction k with
  | zero =>
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    simp only [finSum, KField.zero_add, KField.add_zero]
    rfl
  | succ k ih =>
    by_cases hlast : j = Fin.last (k + 1)
    · subst hlast
      rw [finSum_split_last, KField.add_comm]
      rfl
    · have hlt : j.val < k + 1 :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hlast (Fin.ext h))
      let j' : Fin (k + 1) := ⟨j.val, hlt⟩
      rw [finSum_split_last, hgt (Fin.last (k + 1)) hlt, KField.add_zero]
      exact ih j' (fun i => f i.castSucc) (fun i hi => hgt i.castSucc hi)

/-- Explicit covering list for `RatioSet(U, U)` of ANY `(k + 1)`-generator `F`-subspace
    `U = spanTuple ext g` of exact length `p + (p^{k+1} - p) * geomSum p (k + 1)`! -/
def selfRatioCover (ext : FieldExt F K) {k : Nat} (g : Fin (k + 1) → K) (elemsF : List F) : List K :=
  let partF : List K := elemsF.map ext.embed
  let partNonScalar : List K :=
    (List.finRange (k + 1)).flatMap (fun j =>
      let denoms : List K :=
        (allTuples elemsF j.val).map (fun b =>
          KField.add (g j)
            (finSum (fun i : Fin j.val =>
              KField.mul (ext.embed (b i)) (g ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩))))
      denoms.flatMap (fun y' =>
        elemsF.flatMap (fun lam =>
          (allNonzeroTuples elemsF k).map (fun c =>
            KField.add (ext.embed lam)
              (KField.mul
                (finSum (fun i : Fin k => KField.mul (ext.embed (c i)) (g (skipIdx j i))))
                (KField.inv y'))))))
  partF ++ partNonScalar

omit [KField K] in
private theorem list_length_flatMap_finRange_pow (p : Nat) (c : Nat) :
    ∀ (n : Nat) (f : Fin n → List K),
      (∀ j : Fin n, (f j).length = p ^ j.val * c) →
      ((List.finRange n).flatMap f).length = geomSum p n * c := by
  intro n
  induction n with
  | zero => intro _ _; simp [geomSum]
  | succ n ih =>
    intro f hlen
    have hfr : List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        by_cases hi : i < n
        · rw [List.getElem_append_left (by simp [hi])]
          simp [List.getElem_finRange]
        · have hieq : i = n := by simp at h1; omega
          subst hieq
          rw [List.getElem_append_right (by simp)]
          simp [List.getElem_finRange, Fin.last]
    rw [hfr, List.flatMap_append, List.length_append, List.flatMap_map,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [ih (fun j => f j.castSucc) (fun j => hlen j.castSucc), hlen (Fin.last n)]
    simp only [Fin.val_last, geomSum, Nat.add_mul]

theorem selfRatioCover_length (ext : FieldExt F K) {k : Nat} (g : Fin (k + 1) → K)
    (elemsF : List F) (hF_all : ∀ a : F, a ∈ elemsF) :
    (selfRatioCover ext g elemsF).length =
      elemsF.length + (elemsF.length ^ (k + 1) - elemsF.length) * geomSum elemsF.length (k + 1) := by
  unfold selfRatioCover
  let p := elemsF.length
  rw [List.length_append, List.length_map]
  congr 1
  have hmul_sub : p * (p ^ k - 1) = p ^ (k + 1) - p := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.pow_succ, Nat.mul_comm]
  rw [list_length_flatMap_finRange_pow p (p ^ (k + 1) - p)]
  · rw [Nat.mul_comm]
  · intro j
    rw [list_length_flatMap_const (p ^ (k + 1) - p)]
    · rw [List.length_map, allTuples_length]
    · intro y' _
      rw [list_length_flatMap_const (p ^ k - 1)]
      · exact hmul_sub
      · intro lam _; rw [List.length_map, allNonzeroTuples_length elemsF hF_all k]

/-- **THEOREM 2C (GENERAL `(k + 1)`-GENERATOR SUBSPACE RATIOSET CARDINALITY BOUND):**
    For EVERY `(k + 1)`-generator `F`-subspace `U = spanTuple ext g` and ANY `Nodup` list `B`
    of bad challenges in `RatioSet(U, U)`:
      `B.length ≤ p + (p^{k + 1} - p) * (1 + p + ... + p^k)`.
    This recovers `p` at `k = 0` (`dim = 1`, Round 0), `p^3` at `k = 1` (`dim = 2`, Round 1),
    and `p + (p^4 - p)(1 + p + p^2 + p^3)` at `k = 3` (`dim = 4`, Round 2 on `Ext8`!). -/
theorem ratioSet_self_card_le (ext : FieldExt F K) {k : Nat} (g : Fin (k + 1) → K)
    (elemsF : List F) (hF_all : ∀ a : F, a ∈ elemsF)
    (B : List K) (hB_nd : B.Nodup)
    (hB_ratio : ∀ z ∈ B, InRatioSet (FSubspace.spanTuple ext g) (FSubspace.spanTuple ext g) z) :
    B.length ≤
      elemsF.length + (elemsF.length ^ (k + 1) - elemsF.length) * geomSum elemsF.length (k + 1) := by
  have hsub : ∀ z ∈ B, z ∈ selfRatioCover ext g elemsF := by
    intro z hz
    rcases hB_ratio z hz with ⟨x, y, ⟨a, rfl⟩, ⟨b, rfl⟩, hy_ne, hxy⟩
    have hb_ne : ∃ i : Fin (k + 1), b i ≠ KField.zero := by
      apply Classical.byContradiction
      intro hno
      apply hy_ne
      rw [finSum_congr (g := fun _ => KField.zero)]
      · exact finSum_zero (k + 1)
      · intro i
        have hi0 : b i = KField.zero := Classical.byContradiction (fun h => hno ⟨i, h⟩)
        rw [hi0, ext.map_zero, KField.zero_mul]
    obtain ⟨j, hbj_ne, hbj_max⟩ := exists_last_nonzero b hb_ne
    let invbj : F := KField.inv (b j)
    let a' : Fin (k + 1) → F := fun i => KField.mul invbj (a i)
    let b' : Fin (k + 1) → F := fun i => KField.mul invbj (b i)
    have hb'j : b' j = KField.one := KField.inv_mul_cancel hbj_ne
    have hb'gt : ∀ i : Fin (k + 1), j.val < i.val → b' i = KField.zero := fun i hi => by
      simp only [b', hbj_max i hi, KField.mul_zero]
    let x' : K := finSum (fun i => KField.mul (ext.embed (a' i)) (g i))
    let y' : K := finSum (fun i => KField.mul (ext.embed (b' i)) (g i))
    have hx'_eq : x' = KField.mul (ext.embed invbj) (finSum (fun i => KField.mul (ext.embed (a i)) (g i))) := by
      simp only [x', a']; rw [← finSum_mul_left]
      apply finSum_congr; intro i; rw [ext.map_mul, KField.mul_assoc]
    have hy'_eq : y' = KField.mul (ext.embed invbj) (finSum (fun i => KField.mul (ext.embed (b i)) (g i))) := by
      simp only [y', b']; rw [← finSum_mul_left]
      apply finSum_congr; intro i; rw [ext.map_mul, KField.mul_assoc]
    have hy'_ne : y' ≠ KField.zero := by
      rw [hy'_eq]
      exact KField.mul_ne_zero (ext.map_ne_zero (KField.inv_ne_zero hbj_ne)) hy_ne
    have hxy' : x' = KField.mul z y' := by
      rw [hx'_eq, hy'_eq, hxy, ← KField.mul_assoc, KField.mul_comm (ext.embed invbj) z, KField.mul_assoc]
    have hy'_form : y' = KField.add (g j)
        (finSum (fun i : Fin j.val =>
          KField.mul (ext.embed (b' ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩))
            (g ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩))) := by
      simp only [y']
      rw [finSum_prefix_last j _ (fun i hi => by rw [hb'gt i hi, ext.map_zero, KField.zero_mul])]
      rw [hb'j, ext.map_one, KField.one_mul]
    let lam : F := a' j
    let c : Fin k → F := fun i => KField.sub (a' (skipIdx j i)) (KField.mul lam (b' (skipIdx j i)))
    let numVec : K := finSum (fun i : Fin k => KField.mul (ext.embed (c i)) (g (skipIdx j i)))
    have hx'_decomp : x' = KField.add (KField.mul (ext.embed lam) y') numVec := by
      have hdiff : KField.sub x' (KField.mul (ext.embed lam) y') = numVec := by
        simp only [x', y', numVec, c]
        rw [← finSum_mul_left, ← finSum_sub]
        have hcon : finSum (fun i : Fin (k + 1) =>
            KField.sub (KField.mul (ext.embed (a' i)) (g i))
              (KField.mul (ext.embed lam) (KField.mul (ext.embed (b' i)) (g i)))) =
            finSum (fun i : Fin (k + 1) =>
              KField.mul (ext.embed (KField.sub (a' i) (KField.mul lam (b' i)))) (g i)) := by
          apply finSum_congr; intro i
          rw [ext.map_sub, KField.right_distrib_sub]
          congr 1
          rw [← KField.mul_assoc, ← ext.map_mul]
        rw [hcon]
        apply finSum_skipIdx j
        simp only [lam, hb'j, KField.mul_one, KField.sub_self, ext.map_zero, KField.zero_mul]
      rw [← hdiff, KField.add_comm, KField.sub_add_cancel]
    have hz_eq : z = KField.add (ext.embed lam) (KField.mul numVec (KField.inv y')) := by
      apply kfield_mul_right_cancel hy'_ne
      rw [← hxy', hx'_decomp, KField.right_distrib, KField.mul_assoc,
          KField.inv_mul_cancel hy'_ne, KField.mul_one]
    unfold selfRatioCover
    by_cases hc : ∃ i : Fin k, c i ≠ KField.zero
    · apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨j, List.mem_finRange j, ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨y', ?_, ?_⟩
      · apply List.mem_map.mpr
        exact ⟨fun i : Fin j.val => b' ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩,
               allTuples_complete elemsF hF_all _, hy'_form.symm⟩
      · apply List.mem_flatMap.mpr
        refine ⟨lam, hF_all lam, ?_⟩
        apply List.mem_map.mpr
        exact ⟨c, allNonzeroTuples_complete elemsF hF_all c hc, hz_eq.symm⟩
    · have hc0 : ∀ i : Fin k, c i = KField.zero :=
        fun i => Classical.byContradiction (fun h => hc ⟨i, h⟩)
      have hnum0 : numVec = KField.zero := by
        simp only [numVec]
        rw [finSum_congr (g := fun _ => KField.zero)]
        · exact finSum_zero k
        · intro i; rw [hc0 i, ext.map_zero, KField.zero_mul]
      rw [hnum0, KField.zero_mul, KField.add_zero] at hz_eq
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨lam, hF_all lam, hz_eq.symm⟩
  have hle := nodup_sublist_length_le B (selfRatioCover ext g elemsF) hB_nd hsub
  rwa [selfRatioCover_length ext g elemsF hF_all] at hle

end RatioSetBounds

-- =============================================================================
-- 4. SECTION 3: THEOREM F1b-C: FREE SIBLING-`U_t`-CHECK MALICIOUS-PROVER FRI SOUNDNESS
-- =============================================================================

section MaliciousProverFRI

variable {F K : Type} [KField F] [KField K]

/-- A symmetric 2-to-1 FRI folding domain of size `2 * |ι|` over base field `F`:
    paired points `(j, false) ↦ pts j` and `(j, true) ↦ -pts j`, with `2 ≠ 0` in `F`,
    `pts j ≠ 0`, and pairwise distinct squares `sq j = pts j * pts j`. -/
structure SymFoldDomain (F ι : Type) [KField F] where
  two_ne_zero : KField.add (KField.one : F) KField.one ≠ KField.zero
  pts : ι → F
  pts_ne_zero : ∀ j : ι, pts j ≠ KField.zero
  sq_inj : ∀ j1 j2 : ι, KField.mul (pts j1) (pts j1) = KField.mul (pts j2) (pts j2) → j1 = j2

namespace SymFoldDomain

variable {ι : Type} (dom : SymFoldDomain F ι)

def twoF : F := KField.add KField.one KField.one

def sq (j : ι) : F := KField.mul (dom.pts j) (dom.pts j)

def point : ι × Bool → F
  | (j, false) => dom.pts j
  | (j, true)  => KField.neg (dom.pts j)

theorem point_sq (p : ι × Bool) : KField.mul (dom.point p) (dom.point p) = dom.sq p.1 := by
  rcases p with ⟨j, b⟩
  cases b
  · rfl
  · exact kfield_neg_mul_neg (dom.pts j) (dom.pts j)

theorem point_inj : ∀ p1 p2 : ι × Bool, dom.point p1 = dom.point p2 → p1 = p2 := by
  rintro ⟨j1, b1⟩ ⟨j2, b2⟩ heq
  have hsq : dom.sq j1 = dom.sq j2 := by
    rw [← dom.point_sq (j1, b1), ← dom.point_sq (j2, b2), heq]
  have hj : j1 = j2 := dom.sq_inj j1 j2 hsq
  subst hj
  cases b1 <;> cases b2
  · rfl
  · exfalso
    simp only [point] at heq
    have hsum : KField.mul (KField.add (KField.one : F) KField.one) (dom.pts j1) = KField.zero := by
      rw [KField.right_distrib, KField.one_mul]
      have h1 := congrArg (fun u => KField.add (dom.pts j1) u) heq
      rw [KField.add_neg] at h1
      exact h1
    rcases KField.mul_eq_zero hsum with h2 | hp
    · exact dom.two_ne_zero h2
    · exact dom.pts_ne_zero j1 hp
  · exfalso
    simp only [point] at heq
    have hsum : KField.mul (KField.add (KField.one : F) KField.one) (dom.pts j1) = KField.zero := by
      rw [KField.right_distrib, KField.one_mul]
      have h1 := congrArg (fun u => KField.add u (dom.pts j1)) heq
      rw [KField.neg_add] at h1
      exact h1.symm
    rcases KField.mul_eq_zero hsum with h2 | hp
    · exact dom.two_ne_zero h2
    · exact dom.pts_ne_zero j1 hp
  · rfl

/-- Even component of a `K`-valued word `w` on pair `(y_j, -y_j)`: `(w(y_j) + w(-y_j)) / 2`. -/
def wEven (_dom : SymFoldDomain F ι) (ext : FieldExt F K) (w : ι × Bool → K) (j : ι) : K :=
  KField.mul (ext.embed (KField.inv (twoF (F := F)))) (KField.add (w (j, false)) (w (j, true)))

/-- Odd component of a `K`-valued word `w` on pair `(y_j, -y_j)`: `(w(y_j) - w(-y_j)) / (2 * y_j)`. -/
def wOdd (dom : SymFoldDomain F ι) (ext : FieldExt F K) (w : ι × Bool → K) (j : ι) : K :=
  KField.mul (ext.embed (KField.inv (KField.mul (twoF (F := F)) (dom.pts j))))
    (KField.sub (w (j, false)) (w (j, true)))

/-- Standard 2-fold FRI folding with challenge `z ∈ K`: `wEven(j) + z * wOdd(j)`. -/
def fold2 (dom : SymFoldDomain F ι) (ext : FieldExt F K) (z : K) (w : ι × Bool → K) (j : ι) : K :=
  KField.add (dom.wEven ext w j) (KField.mul z (dom.wOdd ext w j))

/-- Base-field even/odd split for an `F`-valued word `w0 : ι × Bool → F`. -/
def wEvenF (_dom : SymFoldDomain F ι) (w0 : ι × Bool → F) (j : ι) : F :=
  KField.mul (KField.inv (twoF (F := F))) (KField.add (w0 (j, false)) (w0 (j, true)))

def wOddF (dom : SymFoldDomain F ι) (w0 : ι × Bool → F) (j : ι) : F :=
  KField.mul (KField.inv (KField.mul (twoF (F := F)) (dom.pts j)))
    (KField.sub (w0 (j, false)) (w0 (j, true)))

theorem embed_wEvenF (dom : SymFoldDomain F ι) (ext : FieldExt F K) (w0 : ι × Bool → F) (j : ι) :
    ext.embed (dom.wEvenF w0 j) = dom.wEven ext (fun p => ext.embed (w0 p)) j := by
  simp only [wEvenF, wEven, ext.map_mul, ext.map_add]

theorem embed_wOddF (dom : SymFoldDomain F ι) (ext : FieldExt F K) (w0 : ι × Bool → F) (j : ι) :
    ext.embed (dom.wOddF w0 j) = dom.wOdd ext (fun p => ext.embed (w0 p)) j := by
  simp only [wOddF, wOdd, ext.map_mul, ext.map_sub]

theorem fold2_embed (dom : SymFoldDomain F ι) (ext : FieldExt F K) (z : K) (w0 : ι × Bool → F) (j : ι) :
    dom.fold2 ext z (fun p => ext.embed (w0 p)) j =
      KField.add (ext.embed (dom.wEvenF w0 j)) (KField.mul z (ext.embed (dom.wOddF w0 j))) := by
  simp only [fold2, dom.embed_wEvenF, dom.embed_wOddF]

theorem wEven_mem (dom : SymFoldDomain F ι) (ext : FieldExt F K) {U : FSubspace ext} (w : ι × Bool → K) (j : ι)
    (hp : U.mem (w (j, false))) (hn : U.mem (w (j, true))) :
    U.mem (dom.wEven ext w j) :=
  U.smul_mem _ (U.add_mem hp hn)

theorem wOdd_mem (dom : SymFoldDomain F ι) (ext : FieldExt F K) {U : FSubspace ext} (w : ι × Bool → K) (j : ι)
    (hp : U.mem (w (j, false))) (hn : U.mem (w (j, true))) :
    U.mem (dom.wOdd ext w j) :=
  U.smul_mem _ (U.sub_mem hp hn)

/-- Exact reconstruction on `(j, false)` (`+y_j`): `wEven(j) + y_j * wOdd(j) = w(y_j)`. -/
theorem reconstruct_pos (ext : FieldExt F K) (w : ι × Bool → K) (j : ι) :
    KField.add (dom.wEven ext w j) (KField.mul (ext.embed (dom.pts j)) (dom.wOdd ext w j)) =
      w (j, false) := by
  have h2ne : (twoF (F := F)) ≠ KField.zero := dom.two_ne_zero
  have hyne : dom.pts j ≠ KField.zero := dom.pts_ne_zero j
  have h2yne : KField.mul (twoF (F := F)) (dom.pts j) ≠ KField.zero := KField.mul_ne_zero h2ne hyne
  have hinv_simp : KField.mul (dom.pts j) (KField.inv (KField.mul (twoF (F := F)) (dom.pts j))) =
      KField.inv (twoF (F := F)) := by
    apply kfield_mul_left_cancel h2ne
    rw [← KField.mul_assoc, KField.mul_inv_cancel _ h2yne, KField.mul_inv_cancel _ h2ne]
  simp only [wEven, wOdd]
  rw [← KField.mul_assoc, ← ext.map_mul, hinv_simp, ← KField.left_distrib]
  have hsum : KField.add (KField.add (w (j, false)) (w (j, true)))
      (KField.sub (w (j, false)) (w (j, true))) =
      KField.mul (ext.embed (twoF (F := F))) (w (j, false)) := by
    unfold KField.sub twoF
    rw [ext.map_add, ext.map_one, KField.right_distrib, KField.one_mul]
    rw [KField.add_assoc, ← KField.add_assoc (w (j, true)),
        KField.add_comm (w (j, true)) (w (j, false)), KField.add_assoc,
        KField.add_neg, KField.add_zero]
  rw [hsum, ← KField.mul_assoc, ← ext.map_mul, KField.inv_mul_cancel h2ne, ext.map_one, KField.one_mul]

/-- Exact reconstruction on `(j, true)` (`-y_j`): `wEven(j) - y_j * wOdd(j) = w(-y_j)`. -/
theorem reconstruct_neg (ext : FieldExt F K) (w : ι × Bool → K) (j : ι) :
    KField.sub (dom.wEven ext w j) (KField.mul (ext.embed (dom.pts j)) (dom.wOdd ext w j)) =
      w (j, true) := by
  have h2ne : (twoF (F := F)) ≠ KField.zero := dom.two_ne_zero
  have hyne : dom.pts j ≠ KField.zero := dom.pts_ne_zero j
  have h2yne : KField.mul (twoF (F := F)) (dom.pts j) ≠ KField.zero := KField.mul_ne_zero h2ne hyne
  have hinv_simp : KField.mul (dom.pts j) (KField.inv (KField.mul (twoF (F := F)) (dom.pts j))) =
      KField.inv (twoF (F := F)) := by
    apply kfield_mul_left_cancel h2ne
    rw [← KField.mul_assoc, KField.mul_inv_cancel _ h2yne, KField.mul_inv_cancel _ h2ne]
  simp only [wEven, wOdd]
  rw [← KField.mul_assoc, ← ext.map_mul, hinv_simp, ← KField.left_distrib_sub]
  have hdiff : KField.sub (KField.add (w (j, false)) (w (j, true)))
      (KField.sub (w (j, false)) (w (j, true))) =
      KField.mul (ext.embed (twoF (F := F))) (w (j, true)) := by
    unfold KField.sub twoF
    rw [ext.map_add, ext.map_one, KField.right_distrib, KField.one_mul]
    rw [KField.neg_add_distrib, KField.neg_neg, KField.add_assoc,
        ← KField.add_assoc (w (j, true)), KField.add_comm (w (j, true)) (KField.neg (w (j, false))),
        ← KField.add_assoc, ← KField.add_assoc (w (j, false)), KField.add_neg, KField.zero_add]
  rw [hdiff, ← KField.mul_assoc, ← ext.map_mul, KField.inv_mul_cancel h2ne, ext.map_one, KField.one_mul]

/-- Base-field reconstruction on `(j, false)` and `(j, true)`. -/
theorem reconstructF_pos (w0 : ι × Bool → F) (j : ι) :
    KField.add (dom.wEvenF w0 j) (KField.mul (dom.pts j) (dom.wOddF w0 j)) = w0 (j, false) := by
  let idExt : FieldExt F F := ⟨id, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  exact dom.reconstruct_pos idExt w0 j

theorem reconstructF_neg (w0 : ι × Bool → F) (j : ι) :
    KField.sub (dom.wEvenF w0 j) (KField.mul (dom.pts j) (dom.wOddF w0 j)) = w0 (j, true) := by
  let idExt : FieldExt F F := ⟨id, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  exact dom.reconstruct_neg idExt w0 j

end SymFoldDomain

/-- Lift a list of pair indices `S : List ι` to the `2 * S.length` domain points `(j, false), (j, true)`. -/
def liftPairs {ι : Type} (S : List ι) : List (ι × Bool) :=
  S.flatMap (fun j => [(j, false), (j, true)])

theorem liftPairs_length {ι : Type} (S : List ι) :
    (liftPairs S).length = 2 * S.length := by
  unfold liftPairs
  rw [list_length_flatMap_const 2 _ S (fun _ _ => rfl), Nat.mul_comm]

theorem mem_liftPairs {ι : Type} (S : List ι) (p : ι × Bool) :
    p ∈ liftPairs S ↔ p.1 ∈ S := by
  unfold liftPairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, hp⟩
    rcases p with ⟨j', b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hj
  · intro hp
    rcases p with ⟨j, b⟩
    refine ⟨j, hp, ?_⟩
    cases b <;> simp

theorem liftPairs_nodup {ι : Type} {S : List ι} (hS_nd : S.Nodup) :
    (liftPairs S).Nodup := by
  unfold liftPairs
  apply list_nodup_flatMap hS_nd
  · intro j _; simp
  · intro a _ b _ hne p hpa hpb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpa hpb
    rcases hpa with rfl | rfl <;> rcases hpb with h | h <;> exact hne (congrArg Prod.fst h)

/-- Interleave even and odd degree-`< K_half` polynomials into `Q(X) = P_even(X^2) + X * P_odd(X^2)`
    of degree `< 2 * K_half`. -/
def interleavePoly {A : Type} [KField A] {K_half : Nat}
    (pEven pOdd : Fin K_half → A) : Fin (2 * K_half) → A :=
  fun i =>
    if i.val % 2 = 0 then
      pEven ⟨i.val / 2, by omega⟩
    else
      pOdd ⟨i.val / 2, by omega⟩

theorem evalPolyLt_interleave {A : Type} [KField A] :
    ∀ {K_half : Nat} (pEven pOdd : Fin K_half → A) (x : A),
      evalPolyLt (interleavePoly pEven pOdd) x =
        KField.add (evalPolyLt pEven (KField.mul x x))
          (KField.mul x (evalPolyLt pOdd (KField.mul x x)))
  | 0, _, _, _ => by
    simp only [evalPolyLt, finSum, KField.mul_zero, KField.add_zero]
  | n + 1, pEven, pOdd, x => by
    unfold evalPolyLt
    have hih := evalPolyLt_interleave (fun i : Fin n => pEven i.castSucc)
      (fun i : Fin n => pOdd i.castSucc) x
    unfold evalPolyLt at hih
    -- `2 * (n + 1) = (2 * n + 1) + 1` definitionally!
    rw [finSum_split_last, finSum_split_last]
    have hpre : finSum (fun i : Fin (Nat.mul 2 n) =>
        KField.mul (interleavePoly pEven pOdd i.castSucc.castSucc)
          (KField.kpow x i.castSucc.castSucc.val)) =
        finSum (fun i : Fin (2 * n) =>
          KField.mul (interleavePoly (fun j : Fin n => pEven j.castSucc)
            (fun j : Fin n => pOdd j.castSucc) i) (KField.kpow x i.val)) := by
      apply finSum_congr; intro i
      simp only [interleavePoly, Fin.val_castSucc]
      split <;> rfl
    rw [hpre, hih]
    have heven_last : interleavePoly pEven pOdd (Fin.last (Nat.mul 2 n)).castSucc = pEven (Fin.last n) := by
      simp only [interleavePoly, Fin.val_castSucc, Fin.val_last]
      have hmod : (Nat.mul 2 n) % 2 = 0 := by change (2 * n) % 2 = 0; omega
      simp only [hmod, ite_true]
      congr 1; apply Fin.ext; change (2 * n) / 2 = n; omega
    have hodd_last : interleavePoly pEven pOdd (Fin.last (Nat.mul 2 n + 1)) = pOdd (Fin.last n) := by
      simp only [interleavePoly, Fin.val_last]
      have hmod : (Nat.mul 2 n + 1) % 2 ≠ 0 := by change (2 * n + 1) % 2 ≠ 0; omega
      simp only [hmod, ite_false]
      congr 1; apply Fin.ext; change (2 * n + 1) / 2 = n; omega
    rw [heven_last, hodd_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpowE : KField.kpow x (Nat.mul 2 n) = KField.kpow (KField.mul x x) n := kfield_kpow_two_mul x n
    have hpowO : KField.kpow x (Nat.mul 2 n + 1) = KField.mul x (KField.kpow (KField.mul x x) n) := by
      rw [KField.kpow, hpowE]
    rw [hpowE, hpowO]
    rw [finSum_split_last (fun i : Fin (n + 1) => KField.mul (pEven i) (KField.kpow (KField.mul x x) i.val)),
        finSum_split_last (fun i : Fin (n + 1) => KField.mul (pOdd i) (KField.kpow (KField.mul x x) i.val)),
        KField.left_distrib]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← KField.mul_assoc x (pOdd (Fin.last n)), KField.mul_comm x (pOdd (Fin.last n)), KField.mul_assoc]
    exact kfield_add4_swap _ _ _ _

theorem evalPolyLt_interleave_neg {A : Type} [KField A] {K_half : Nat}
    (pEven pOdd : Fin K_half → A) (x : A) :
    evalPolyLt (interleavePoly pEven pOdd) (KField.neg x) =
      KField.sub (evalPolyLt pEven (KField.mul x x))
        (KField.mul x (evalPolyLt pOdd (KField.mul x x))) := by
  rw [evalPolyLt_interleave, kfield_neg_mul_neg, KField.neg_mul]
  rfl

theorem interleavePoly_mem {ext : FieldExt F K} {U : FSubspace ext} {K_half : Nat}
    {pEven pOdd : Fin K_half → K} (hE : ∀ i, U.mem (pEven i)) (hO : ∀ i, U.mem (pOdd i)) :
    ∀ i : Fin (2 * K_half), U.mem (interleavePoly pEven pOdd i) := by
  intro i
  unfold interleavePoly
  split
  · exact hE _
  · exact hO _

/-- Truncated `U`-clean word: agrees with arbitrary malicious prover word `w` on every `U`-clean
    pair `(j, false), (j, true)` (`U.mem (w (j, false)) ∧ U.mem (w (j, true))`), and `0` elsewhere! -/
noncomputable def cleanWord {ι : Type} {ext : FieldExt F K} (U : FSubspace ext)
    (w : ι × Bool → K) : ι × Bool → K :=
  fun p => @ite K (U.mem (w (p.1, false)) ∧ U.mem (w (p.1, true))) (Classical.propDecidable _) (w p) KField.zero

theorem cleanWord_mem {ι : Type} {ext : FieldExt F K} (U : FSubspace ext)
    (w : ι × Bool → K) (p : ι × Bool) : U.mem (cleanWord U w p) := by
  unfold cleanWord
  split
  · rename_i h
    rcases p with ⟨j, b⟩
    cases b
    · exact h.1
    · exact h.2
  · exact U.zero_mem

theorem cleanWord_eq_of_clean {ι : Type} {ext : FieldExt F K} (U : FSubspace ext)
    (w : ι × Bool → K) {j : ι} (hclean : U.mem (w (j, false)) ∧ U.mem (w (j, true))) (b : Bool) :
    cleanWord U w (j, b) = w (j, b) := by
  unfold cleanWord
  split
  · rfl
  · rename_i hne; exact absurd hclean hne

theorem fold2_cleanWord_eq_of_clean {ι : Type} {ext : FieldExt F K} (dom : SymFoldDomain F ι)
    (U : FSubspace ext) (z : K) (w : ι × Bool → K) {j : ι}
    (hclean : U.mem (w (j, false)) ∧ U.mem (w (j, true))) :
    dom.fold2 ext z (cleanWord U w) j = dom.fold2 ext z w j := by
  simp only [SymFoldDomain.fold2, SymFoldDomain.wEven, SymFoldDomain.wOdd,
             cleanWord_eq_of_clean U w hclean]

/-- **POLYMORPHIC FREE SIBLING-`U`-CHECK UNFOLDING THEOREM (COVERS ROUND 1 `U_1`, ROUND 2 `U_2`, ...):**
    Let `U` be ANY `F`-subspace of `K`, `z ∉ RatioSet(U, U)`, and `w : ι × Bool → K` be ANY
    malicious prover oracle (possibly 100% corrupted!).
    If `fold_z(cleanWord U w)` agrees with a degree-`< K_half` polynomial `P` on a `Nodup` list
    `S` of `U`-clean pairs (`K_half ≤ S.length`, hence ALL `|S| ≥ K_half + 1`), then:
      1. `wEven(cleanWord U w)` and `wOdd(cleanWord U w)` BOTH agree on `S` with degree-`< K_half`
         polynomials `P_even, P_odd` (with coefficients in `U`), AND
      2. Their interleaved degree-`< 2 * K_half` polynomial `Q = interleavePoly P_even P_odd`
         (with coefficients in `U`) agrees with the ORIGINAL malicious word `w` on ALL
         `2 * S.length` distinct points of `liftPairs S`! -/
theorem free_sibling_check_unfolding {ι : Type} {ext : FieldExt F K}
    (dom : SymFoldDomain F ι) (U : FSubspace ext)
    {z : K} (hz : ¬ InRatioSet U U z)
    (w : ι × Bool → K)
    (S : List ι) (hS_nd : S.Nodup) {K_half : Nat} (hS_len : K_half ≤ S.length)
    (hS_clean : ∀ j ∈ S, U.mem (w (j, false)) ∧ U.mem (w (j, true)))
    (P : Fin K_half → K)
    (hagree : ∀ j ∈ S, dom.fold2 ext z (cleanWord U w) j = evalPolyLt P (ext.embed (dom.sq j))) :
    ∃ (pEven pOdd : Fin K_half → K),
      (∀ b, U.mem (pEven b)) ∧
      (∀ b, U.mem (pOdd b)) ∧
      (∀ j ∈ S, dom.wEven ext (cleanWord U w) j = evalPolyLt pEven (ext.embed (dom.sq j))) ∧
      (∀ j ∈ S, dom.wOdd ext (cleanWord U w) j = evalPolyLt pOdd (ext.embed (dom.sq j))) ∧
      (∀ p ∈ liftPairs S, w p = evalPolyLt (interleavePoly pEven pOdd) (ext.embed (dom.point p))) := by
  have hdisj : SubspaceDisjoint U U z := (subspaceDisjoint_iff_not_inRatioSet U U z).mpr hz
  have hEvenMem : ∀ j, U.mem (dom.wEven ext (cleanWord U w) j) :=
    fun j => dom.wEven_mem ext (cleanWord U w) j (cleanWord_mem U w (j, false)) (cleanWord_mem U w (j, true))
  have hOddMem : ∀ j, U.mem (dom.wOdd ext (cleanWord U w) j) :=
    fun j => dom.wOdd_mem ext (cleanWord U w) j (cleanWord_mem U w (j, false)) (cleanWord_mem U w (j, true))
  obtain ⟨pEven, pOdd, hEm, hOm, _, hEag, hOag⟩ :=
    base_field_descent_rs (ext := ext) dom.sq dom.sq_inj hdisj
      (dom.wEven ext (cleanWord U w)) (dom.wOdd ext (cleanWord U w))
      hEvenMem hOddMem S hS_nd hS_len P hagree
  refine ⟨pEven, pOdd, hEm, hOm, hEag, hOag, ?_⟩
  rintro ⟨j, b⟩ hp
  have hjS : j ∈ S := (mem_liftPairs S (j, b)).mp hp
  have hcl := hS_clean j hjS
  cases b
  · simp only [SymFoldDomain.point]
    rw [evalPolyLt_interleave, ← ext.map_mul]
    change w (j, false) = KField.add (evalPolyLt pEven (ext.embed (dom.sq j)))
      (KField.mul (ext.embed (dom.pts j)) (evalPolyLt pOdd (ext.embed (dom.sq j))))
    rw [← hEag j hjS, ← hOag j hjS, dom.reconstruct_pos ext (cleanWord U w) j,
        cleanWord_eq_of_clean U w hcl false]
  · simp only [SymFoldDomain.point, ext.map_neg]
    rw [evalPolyLt_interleave_neg, ← ext.map_mul]
    change w (j, true) = KField.sub (evalPolyLt pEven (ext.embed (dom.sq j)))
      (KField.mul (ext.embed (dom.pts j)) (evalPolyLt pOdd (ext.embed (dom.sq j))))
    rw [← hEag j hjS, ← hOag j hjS, dom.reconstruct_neg ext (cleanWord U w) j,
        cleanWord_eq_of_clean U w hcl true]

/-- **FREE SIBLING-`U`-CHECK VERIFIER ACCEPTANCE PREDICATE (ZERO EXTRA QUERIES!):**
    On query pair `j`, the verifier checks BOTH siblings `w(y_j), w(-y_j) ∈ U` (already opened!)
    AND standard folding consistency `fold_z(w)(j) = P(y_j^2)`. -/
def siblingCheckAccepts {ι : Type} {ext : FieldExt F K} (dom : SymFoldDomain F ι)
    (U : FSubspace ext) (z : K) (w : ι × Bool → K) {K_half : Nat} (P : Fin K_half → K)
    (j : ι) : Prop :=
  U.mem (w (j, false)) ∧ U.mem (w (j, true)) ∧
    dom.fold2 ext z w j = evalPolyLt P (ext.embed (dom.sq j))

/-- On every unclean pair `j ∉ G`, the free sibling-`U` check rejects with probability 1! -/
theorem siblingCheck_rejects_unclean {ι : Type} {ext : FieldExt F K} (dom : SymFoldDomain F ι)
    (U : FSubspace ext) (z : K) (w : ι × Bool → K) {K_half : Nat} (P : Fin K_half → K)
    {j : ι} (hunclean : ¬ (U.mem (w (j, false)) ∧ U.mem (w (j, true)))) :
    ¬ siblingCheckAccepts dom U z w P j :=
  fun h => hunclean ⟨h.1, h.2.1⟩

/-- **POLYMORPHIC MALICIOUS-PROVER SINGLETON-CAPACITY SOUNDNESS THEOREM:**
    Suppose an arbitrary malicious prover word `w : ι × Bool → K` has maximum RS agreement
    `≤ maxAgree` with EVERY degree-`< 2 * K_half` codeword over `dom`. Then for EVERY
    `z ∉ RatioSet(U, U)` and EVERY claimed degree-`< K_half` polynomial `P`, ANY `Nodup` list
    `Acc` of accepted queries satisfies:
      `2 * Acc.length ≤ max (2 * K_half) maxAgree`
    (equivalently `|Acc| / |ι| ≤ max(R, 1 - delta)`: EXACT LITERAL SINGLETON CAPACITY!). -/
theorem free_sibling_check_malicious_soundness {ι : Type} {ext : FieldExt F K}
    (dom : SymFoldDomain F ι) (U : FSubspace ext)
    {z : K} (hz : ¬ InRatioSet U U z)
    (w : ι × Bool → K) {K_half maxAgree : Nat}
    (hdist : ∀ (Q : Fin (2 * K_half) → K) (T : List (ι × Bool)),
      T.Nodup → (∀ p ∈ T, w p = evalPolyLt Q (ext.embed (dom.point p))) → T.length ≤ maxAgree)
    (P : Fin K_half → K)
    (Acc : List ι) (hAcc_nd : Acc.Nodup)
    (hAcc : ∀ j ∈ Acc, siblingCheckAccepts dom U z w P j) :
    2 * Acc.length ≤ max (2 * K_half) maxAgree := by
  by_cases hlen : K_half < Acc.length
  · have hK_le : K_half ≤ Acc.length := Nat.le_of_lt hlen
    have hclean : ∀ j ∈ Acc, U.mem (w (j, false)) ∧ U.mem (w (j, true)) :=
      fun j hj => ⟨(hAcc j hj).1, (hAcc j hj).2.1⟩
    have hag_clean : ∀ j ∈ Acc, dom.fold2 ext z (cleanWord U w) j = evalPolyLt P (ext.embed (dom.sq j)) := by
      intro j hj
      rw [fold2_cleanWord_eq_of_clean dom U z w (hclean j hj)]
      exact (hAcc j hj).2.2
    obtain ⟨pEven, pOdd, _, _, _, _, hQ⟩ :=
      free_sibling_check_unfolding dom U hz w Acc hAcc_nd hK_le hclean P hag_clean
    have hle := hdist (interleavePoly pEven pOdd) (liftPairs Acc) (liftPairs_nodup hAcc_nd) hQ
    rw [liftPairs_length] at hle
    exact Nat.le_trans hle (Nat.le_max_right _ _)
  · have hle : 2 * Acc.length ≤ 2 * K_half := by omega
    exact Nat.le_trans hle (Nat.le_max_left _ _)

/-- **THEOREM F1b-C (PART 1: ROUND `1 -> 2` TRUNCATED `U_1`-CLEAN UNFOLDING):**
    Exact instantiation for `U_1 = F + z_0 * F` (`span2 ext z0`) and arbitrary malicious Round-1
    word `w1`: on any `Nodup` subset `S` of `U_1`-clean pairs of size `|S| ≥ K_half + 1`, for
    every `z_1 ∉ RatioSet(U_1, U_1)`, any degree-`< K_half` codeword `P` agreeing with
    `fold_{z_1}(w1_clean)` on `S` forces simultaneous RS agreement of `w1_clean_even` and
    `w1_clean_odd` on `S`, hence `w1` itself agrees with a degree-`< 2 * K_half` codeword
    (with coefficients in `U_1`) on all `2 * S.length` points of `liftPairs S`! -/
theorem theorem_f1b_c_clean_unfolding {ι : Type} {ext : FieldExt F K}
    (dom1 : SymFoldDomain F ι) (z0 : K)
    {z1 : K} (hz1 : ¬ InRatioSet (FSubspace.span2 ext z0) (FSubspace.span2 ext z0) z1)
    (w1 : ι × Bool → K)
    (S : List ι) (hS_nd : S.Nodup) {K_half : Nat} (hS_cap : K_half + 1 ≤ S.length)
    (hS_clean : ∀ j ∈ S, (FSubspace.span2 ext z0).mem (w1 (j, false)) ∧
                         (FSubspace.span2 ext z0).mem (w1 (j, true)))
    (P : Fin K_half → K)
    (hagree : ∀ j ∈ S,
      dom1.fold2 ext z1 (cleanWord (FSubspace.span2 ext z0) w1) j = evalPolyLt P (ext.embed (dom1.sq j))) :
    ∃ (pEven pOdd : Fin K_half → K),
      (∀ b, (FSubspace.span2 ext z0).mem (pEven b)) ∧
      (∀ b, (FSubspace.span2 ext z0).mem (pOdd b)) ∧
      (∀ j ∈ S, dom1.wEven ext (cleanWord (FSubspace.span2 ext z0) w1) j =
                  evalPolyLt pEven (ext.embed (dom1.sq j))) ∧
      (∀ j ∈ S, dom1.wOdd ext (cleanWord (FSubspace.span2 ext z0) w1) j =
                  evalPolyLt pOdd (ext.embed (dom1.sq j))) ∧
      (∀ p ∈ liftPairs S, w1 p = evalPolyLt (interleavePoly pEven pOdd) (ext.embed (dom1.point p))) :=
  free_sibling_check_unfolding dom1 (FSubspace.span2 ext z0) hz1 w1 S hS_nd
    (Nat.le_of_succ_le hS_cap) hS_clean P hagree

/-- **THEOREM F1b-C (PART 2: ROUND `1 -> 2` MALICIOUS-PROVER SOUNDNESS WITH `≤ p^3` BAD `z_1`):**
    Combines `free_sibling_check_malicious_soundness` AND `ratioSet_U1_card_le_p_cube`:
    1. Every `Nodup` list `B` of bad Round-1 challenges in `RatioSet(U_1, U_1)` satisfies `B.length ≤ p^3`
       (Round-1 soundness error `≤ p^3 / p^m = p^{-(m-3)}`, ZERO `N`-loss!).
    2. For EVERY `z_1 ∉ RatioSet(U_1, U_1)`, EVERY malicious prover word `w1` with RS agreement
       `≤ maxAgree1`, and EVERY claimed degree-`< K_half` polynomial `P`, the accepted queries
       passing the free sibling-`U_1` check satisfy `2 * Acc.length ≤ max (2 * K_half) maxAgree1`
       (exact Singleton capacity `max(R, 1 - delta)`!). -/
theorem theorem_f1b_c_round1_malicious_soundness {ι : Type} {ext : FieldExt F K}
    (dom1 : SymFoldDomain F ι) (elemsF : List F) (hF_all : ∀ a : F, a ∈ elemsF)
    {z0 : K} (hz0 : ∀ a : F, z0 ≠ ext.embed a) :
    (∀ B : List K, B.Nodup →
      (∀ z ∈ B, InRatioSet (FSubspace.span2 ext z0) (FSubspace.span2 ext z0) z) →
      B.length ≤ elemsF.length ^ 3) ∧
    (∀ (z1 : K), ¬ InRatioSet (FSubspace.span2 ext z0) (FSubspace.span2 ext z0) z1 →
      ∀ (w1 : ι × Bool → K) {K_half maxAgree1 : Nat},
        (∀ (Q : Fin (2 * K_half) → K) (T : List (ι × Bool)),
          T.Nodup → (∀ p ∈ T, w1 p = evalPolyLt Q (ext.embed (dom1.point p))) → T.length ≤ maxAgree1) →
        ∀ (P : Fin K_half → K) (Acc : List ι), Acc.Nodup →
          (∀ j ∈ Acc, siblingCheckAccepts dom1 (FSubspace.span2 ext z0) z1 w1 P j) →
          2 * Acc.length ≤ max (2 * K_half) maxAgree1) := by
  refine ⟨fun B hB_nd hB_r => ratioSet_U1_card_le_p_cube ext hz0 elemsF hF_all B hB_nd hB_r, ?_⟩
  intro z1 hz1 w1 K_half maxAgree1 hdist P Acc hAcc_nd hAcc
  exact free_sibling_check_malicious_soundness dom1 (FSubspace.span2 ext z0) hz1 w1 hdist P Acc hAcc_nd hAcc

/-- **THEOREM F1b-A (UNMODIFIED FRI SPARSE-PERTURBATION DESCENT):**
    In completely unmodified 2-fold FRI (no sibling check!), suppose `w1` agrees with
    `fold_{z_0}(w0)` (where `w0` is base-field `F`-valued) outside a corrupted Round-2 pair set
    `P1 : List ι` of size `P1.length < S2.length - K_quarter` (i.e., `p_1 < r_2`).
    Then for EVERY `z_0 ∉ F` and EVERY `z_1 ∉ RatioSet(U_1, U_1)`, any degree-`< K_quarter`
    polynomial `P` agreeing with `fold_{z_1}(w1)` on `S2` unfolds on the clean subset
    `S2_clean = S2 \ P1` (size `≥ S2.length - P1.length ≥ K_quarter + 1`) all the way back to a
    **BASE-FIELD** codeword `f : Fin (4 * K_quarter) → F` agreeing with `w0` on all
    `4 * S2_clean.length` distinct points of `D_0`! -/
theorem theorem_f1b_a_unmodified_sparse_descent {ι : Type} [DecidableEq ι] {ext : FieldExt F K}
    (dom1 : SymFoldDomain F ι) (dom0 : SymFoldDomain F (ι × Bool))
    (hcompat : ∀ y : ι × Bool, dom0.sq y = dom1.point y)
    (w0 : (ι × Bool) × Bool → F) (w1 : ι × Bool → K)
    {z0 z1 : K} (hz0 : ∀ a : F, z0 ≠ ext.embed a)
    (hz1 : ¬ InRatioSet (FSubspace.span2 ext z0) (FSubspace.span2 ext z0) z1)
    (P1 S2 : List ι) (hS2_nd : S2.Nodup) {K_quarter : Nat}
    (hsparse : K_quarter + P1.length < S2.length)
    (hhonest : ∀ j ∈ S2, j ∉ P1 →
      ∀ b : Bool, w1 (j, b) = dom0.fold2 ext z0 (fun p => ext.embed (w0 p)) (j, b))
    (P : Fin K_quarter → K)
    (hagree : ∀ j ∈ S2, dom1.fold2 ext z1 w1 j = evalPolyLt P (ext.embed (dom1.sq j))) :
    ∃ (S2_clean : List ι) (f : Fin (4 * K_quarter) → F),
      S2_clean.Nodup ∧
      S2.length - P1.length ≤ S2_clean.length ∧
      (∀ j ∈ S2_clean, j ∈ S2 ∧ j ∉ P1) ∧
      (∀ p ∈ liftPairs (liftPairs S2_clean), w0 p = evalPolyLt f (dom0.point p)) := by
  let S2_clean : List ι := S2.filter (fun j => decide (j ∉ P1))
  have hclean_nd : S2_clean.Nodup := list_filter_nodup' _ hS2_nd
  have hclean_mem : ∀ j ∈ S2_clean, j ∈ S2 ∧ j ∉ P1 := by
    intro j hj
    have hf := List.mem_filter.mp hj
    exact ⟨hf.1, of_decide_eq_true hf.2⟩
  -- Lower bound `S2.length - P1.length ≤ S2_clean.length`:
  have hbad_le : (S2.filter (fun j => decide (j ∈ P1))).length ≤ P1.length := by
    apply nodup_sublist_length_le _ P1 (list_filter_nodup' _ hS2_nd)
    intro j hj; exact of_decide_eq_true (List.mem_filter.mp hj).2
  have hsplit_len : S2_clean.length + (S2.filter (fun j => decide (j ∈ P1))).length = S2.length := by
    have hcon : S2_clean = S2.filter (fun j => !decide (j ∈ P1)) := by
      simp only [S2_clean, decide_not]
    rw [hcon]
    exact list_filter_complement_length (fun j => decide (j ∈ P1)) S2
  have hclean_len : S2.length - P1.length ≤ S2_clean.length := by omega
  have hK_le : K_quarter ≤ S2_clean.length := by omega
  -- On `S2_clean`, `w1` equals `fold_{z_0}(w0)` which lies in `U_1 = span2 ext z0`!
  have hU1_clean : ∀ j ∈ S2_clean,
      (FSubspace.span2 ext z0).mem (w1 (j, false)) ∧ (FSubspace.span2 ext z0).mem (w1 (j, true)) := by
    intro j hj
    have hm := hclean_mem j hj
    constructor
    · rw [hhonest j hm.1 hm.2 false, dom0.fold2_embed]
      exact ⟨dom0.wEvenF w0 (j, false), dom0.wOddF w0 (j, false), rfl⟩
    · rw [hhonest j hm.1 hm.2 true, dom0.fold2_embed]
      exact ⟨dom0.wEvenF w0 (j, true), dom0.wOddF w0 (j, true), rfl⟩
  have hag_clean : ∀ j ∈ S2_clean,
      dom1.fold2 ext z1 (cleanWord (FSubspace.span2 ext z0) w1) j = evalPolyLt P (ext.embed (dom1.sq j)) := by
    intro j hj
    rw [fold2_cleanWord_eq_of_clean dom1 (FSubspace.span2 ext z0) z1 w1 (hU1_clean j hj)]
    exact hagree j (hclean_mem j hj).1
  -- Step 1: Unfold Round 1 -> 2 on `S2_clean` to get `h : Fin (2 * K_quarter) → K`
  obtain ⟨pE1, pO1, _, _, _, _, hQ1⟩ :=
    free_sibling_check_unfolding dom1 (FSubspace.span2 ext z0) hz1 w1 S2_clean hclean_nd hK_le
      hU1_clean P hag_clean
  let h1 : Fin (2 * K_quarter) → K := interleavePoly pE1 pO1
  let T1 : List (ι × Bool) := liftPairs S2_clean
  have hT1_nd : T1.Nodup := liftPairs_nodup hclean_nd
  have hT1_len : 2 * K_quarter ≤ T1.length := by rw [liftPairs_length]; omega
  -- Step 2: On `T1`, `fold_{z_0}(w0) = w1 = h1`, unfold Round 0 -> 1 to base-field `f`!
  have hag0 : ∀ y ∈ T1,
      KField.add (ext.embed (dom0.wEvenF w0 y)) (KField.mul z0 (ext.embed (dom0.wOddF w0 y))) =
        evalPolyLt h1 (ext.embed (dom0.sq y)) := by
    rintro ⟨j, b⟩ hy
    have hjc : j ∈ S2_clean := (mem_liftPairs S2_clean (j, b)).mp hy
    have hm := hclean_mem j hjc
    rw [← dom0.fold2_embed, ← hhonest j hm.1 hm.2 b, hcompat (j, b)]
    exact hQ1 (j, b) hy
  obtain ⟨fE0, fO0, hfE, hfO⟩ :=
    base_field_descent_rs_base (ext := ext) dom0.sq dom0.sq_inj (dom0.wEvenF w0) (dom0.wOddF w0)
      hz0 T1 hT1_nd hT1_len h1 hag0
  -- Interleave `fE0, fO0` (note `2 * (2 * K_quarter) = 4 * K_quarter`)
  have h4eq : 2 * (2 * K_quarter) = 4 * K_quarter := by omega
  let f : Fin (4 * K_quarter) → F := fun i => interleavePoly fE0 fO0 ⟨i.val, by omega⟩
  refine ⟨S2_clean, f, hclean_nd, hclean_len, hclean_mem, ?_⟩
  rintro ⟨y, b⟩ hp
  have hyT1 : y ∈ T1 := (mem_liftPairs T1 (y, b)).mp hp
  have hfeval : ∀ x : F, evalPolyLt f x = evalPolyLt (interleavePoly fE0 fO0) x := by
    intro x
    unfold evalPolyLt
    have hgen : ∀ (n m : Nat) (hnm : n = m) (g1 : Fin n → F) (g2 : Fin m → F),
        (∀ i : Fin n, g1 i = g2 ⟨i.val, hnm ▸ i.isLt⟩) →
        finSum (fun i : Fin n => KField.mul (g1 i) (KField.kpow x i.val)) =
        finSum (fun i : Fin m => KField.mul (g2 i) (KField.kpow x i.val)) := by
      intro n m hnm; subst hnm; intro g1 g2 hg; apply finSum_congr; intro i; rw [hg i]
    exact hgen (4 * K_quarter) (2 * (2 * K_quarter)) h4eq.symm f (interleavePoly fE0 fO0) (fun _ => rfl)
  rw [hfeval]
  cases b
  · simp only [SymFoldDomain.point]
    rw [evalPolyLt_interleave]
    change w0 (y, false) = KField.add (evalPolyLt fE0 (dom0.sq y))
      (KField.mul (dom0.pts y) (evalPolyLt fO0 (dom0.sq y)))
    rw [← hfE y hyT1, ← hfO y hyT1, dom0.reconstructF_pos w0 y]
  · simp only [SymFoldDomain.point]
    rw [evalPolyLt_interleave_neg]
    change w0 (y, true) = KField.sub (evalPolyLt fE0 (dom0.sq y))
      (KField.mul (dom0.pts y) (evalPolyLt fO0 (dom0.sq y)))
    rw [← hfE y hyT1, ← hfO y hyT1, dom0.reconstructF_neg w0 y]

/-- Full 2-round interactive verifier check on a Round-1 query point `y = (j, b) ∈ D_1`:
    1. Round `0 -> 1` consistency: `w1(y) = fold_{z_0}(w0)(y)`,
    2. Free sibling `U_1`-check: `w1(j, false) ∈ U_1 ∧ w1(j, true) ∈ U_1`,
    3. Round `1 -> 2` consistency: `fold_{z_1}(w1)(j) = P(y_j^2)`. -/
def twoRoundQueryAccepts {ι : Type} (ext : FieldExt F K)
    (dom1 : SymFoldDomain F ι) (dom0 : SymFoldDomain F (ι × Bool))
    (z0 z1 : K) (w0 : (ι × Bool) × Bool → F) (w1 : ι × Bool → K)
    {K_quarter : Nat} (P : Fin K_quarter → K) (y : ι × Bool) : Prop :=
  w1 y = dom0.fold2 ext z0 (fun p => ext.embed (w0 p)) y ∧
    siblingCheckAccepts dom1 (FSubspace.span2 ext z0) z1 w1 P y.1

/-- **THEOREM F1b-C (PART 3: COMPLETE TWO-ROUND `0 -> 1 -> 2` MALICIOUS-PROVER END-TO-END FRI SOUNDNESS):**
    Start from ANY committed base-field word `w0 : D_0 → F` (size `4 * M`) with maximum base-field
    RS agreement `≤ maxAgree0` against EVERY `f ∈ RS_F[D_0, 4 * K_quarter]`.
    Let `z_0 ∉ F` (bad set size `≤ p`) and `z_1 ∉ RatioSet(U_1, U_1)` (bad set size `≤ p^3`).
    For ANY malicious prover committing to an ARBITRARY extension-field Round-1 oracle `w1 : D_1 → K`
    (even 100% corrupted!) and ANY claimed degree-`< K_quarter` polynomial `P`:
    EVERY `Nodup` list `T1 : List (ι × Bool)` of surviving Round-1 queries satisfies:
      `2 * T1.length ≤ max (4 * K_quarter) maxAgree0`
    (equivalently `|T1| / (2 * M) ≤ max(R, 1 - delta)`: EXACT LITERAL SINGLETON CAPACITY
    through TWO FULL FRI ROUNDS with ZERO extra queries and ZERO `N`-loss!). -/
theorem theorem_f1b_c_two_round_end_to_end {ι : Type} [DecidableEq ι] {ext : FieldExt F K}
    (dom1 : SymFoldDomain F ι) (dom0 : SymFoldDomain F (ι × Bool))
    (hcompat : ∀ y : ι × Bool, dom0.sq y = dom1.point y)
    {z0 z1 : K} (hz0 : ∀ a : F, z0 ≠ ext.embed a)
    (hz1 : ¬ InRatioSet (FSubspace.span2 ext z0) (FSubspace.span2 ext z0) z1)
    (w0 : (ι × Bool) × Bool → F) {K_quarter maxAgree0 : Nat}
    (hdist0 : ∀ (f : Fin (4 * K_quarter) → F) (T0 : List ((ι × Bool) × Bool)),
      T0.Nodup → (∀ p ∈ T0, w0 p = evalPolyLt f (dom0.point p)) → T0.length ≤ maxAgree0)
    (w1 : ι × Bool → K) (P : Fin K_quarter → K)
    (T1 : List (ι × Bool)) (hT1_nd : T1.Nodup)
    (hT1_acc : ∀ y ∈ T1, twoRoundQueryAccepts ext dom1 dom0 z0 z1 w0 w1 P y) :
    2 * T1.length ≤ max (4 * K_quarter) maxAgree0 := by
  -- Project `T1` to deduplicated Round-2 pairs `S2`:
  let S2 : List ι := dedupList (T1.map Prod.fst)
  have hS2_nd : S2.Nodup := dedupList_nodup _
  have hT1_sub : ∀ y ∈ T1, y ∈ liftPairs S2 := by
    intro y hy
    rw [mem_liftPairs]
    exact (mem_dedupList y.1 _).mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
  have hT1_le_2S2 : T1.length ≤ 2 * S2.length := by
    have hle := nodup_sublist_length_le T1 (liftPairs S2) hT1_nd hT1_sub
    rwa [liftPairs_length] at hle
  by_cases hS2_len : K_quarter < S2.length
  · -- Unfold Round `1 -> 2` on `S2` (since every `j ∈ S2` comes from some `y ∈ T1`!):
    have hS2_acc : ∀ j ∈ S2, siblingCheckAccepts dom1 (FSubspace.span2 ext z0) z1 w1 P j := by
      intro j hj
      have hmap := (mem_dedupList j _).mp hj
      rcases List.mem_map.mp hmap with ⟨y, hyT1, rfl⟩
      exact (hT1_acc y hyT1).2
    have hS2_clean : ∀ j ∈ S2,
        (FSubspace.span2 ext z0).mem (w1 (j, false)) ∧ (FSubspace.span2 ext z0).mem (w1 (j, true)) :=
      fun j hj => ⟨(hS2_acc j hj).1, (hS2_acc j hj).2.1⟩
    have hS2_ag : ∀ j ∈ S2,
        dom1.fold2 ext z1 (cleanWord (FSubspace.span2 ext z0) w1) j = evalPolyLt P (ext.embed (dom1.sq j)) := by
      intro j hj
      rw [fold2_cleanWord_eq_of_clean dom1 (FSubspace.span2 ext z0) z1 w1 (hS2_clean j hj)]
      exact (hS2_acc j hj).2.2
    obtain ⟨pE1, pO1, _, _, _, _, hQ1⟩ :=
      free_sibling_check_unfolding dom1 (FSubspace.span2 ext z0) hz1 w1 S2 hS2_nd
        (Nat.le_of_lt hS2_len) hS2_clean P hS2_ag
    let h1 : Fin (2 * K_quarter) → K := interleavePoly pE1 pO1
    by_cases hT1_len : 2 * K_quarter < T1.length
    · -- Unfold Round `0 -> 1` on `T1` to a BASE-FIELD polynomial `f : Fin (4 * K_quarter) → F`!
      have hag0 : ∀ y ∈ T1,
          KField.add (ext.embed (dom0.wEvenF w0 y)) (KField.mul z0 (ext.embed (dom0.wOddF w0 y))) =
            evalPolyLt h1 (ext.embed (dom0.sq y)) := by
        intro y hy
        rw [← dom0.fold2_embed, ← (hT1_acc y hy).1, hcompat y]
        exact hQ1 y (hT1_sub y hy)
      obtain ⟨fE0, fO0, hfE, hfO⟩ :=
        base_field_descent_rs_base (ext := ext) dom0.sq dom0.sq_inj (dom0.wEvenF w0) (dom0.wOddF w0)
          hz0 T1 hT1_nd (Nat.le_of_lt hT1_len) h1 hag0
      have h4eq : 2 * (2 * K_quarter) = 4 * K_quarter := by omega
      let f : Fin (4 * K_quarter) → F := fun i => interleavePoly fE0 fO0 ⟨i.val, by omega⟩
      have hf_ag : ∀ p ∈ liftPairs T1, w0 p = evalPolyLt f (dom0.point p) := by
        rintro ⟨y, b⟩ hp
        have hyT1 : y ∈ T1 := (mem_liftPairs T1 (y, b)).mp hp
        have hfeval : ∀ x : F, evalPolyLt f x = evalPolyLt (interleavePoly fE0 fO0) x := by
          intro x; unfold evalPolyLt
          have hgen : ∀ (n m : Nat) (hnm : n = m) (g1 : Fin n → F) (g2 : Fin m → F),
              (∀ i : Fin n, g1 i = g2 ⟨i.val, hnm ▸ i.isLt⟩) →
              finSum (fun i : Fin n => KField.mul (g1 i) (KField.kpow x i.val)) =
              finSum (fun i : Fin m => KField.mul (g2 i) (KField.kpow x i.val)) := by
            intro n m hnm; subst hnm; intro g1 g2 hg; apply finSum_congr; intro i; rw [hg i]
          exact hgen (4 * K_quarter) (2 * (2 * K_quarter)) h4eq.symm f (interleavePoly fE0 fO0) (fun _ => rfl)
        rw [hfeval]
        cases b
        · simp only [SymFoldDomain.point]
          rw [evalPolyLt_interleave]
          change w0 (y, false) = KField.add (evalPolyLt fE0 (dom0.sq y))
            (KField.mul (dom0.pts y) (evalPolyLt fO0 (dom0.sq y)))
          rw [← hfE y hyT1, ← hfO y hyT1, dom0.reconstructF_pos w0 y]
        · simp only [SymFoldDomain.point]
          rw [evalPolyLt_interleave_neg]
          change w0 (y, true) = KField.sub (evalPolyLt fE0 (dom0.sq y))
            (KField.mul (dom0.pts y) (evalPolyLt fO0 (dom0.sq y)))
          rw [← hfE y hyT1, ← hfO y hyT1, dom0.reconstructF_neg w0 y]
      have hle := hdist0 f (liftPairs T1) (liftPairs_nodup hT1_nd) hf_ag
      rw [liftPairs_length] at hle
      exact Nat.le_trans hle (Nat.le_max_right _ _)
    · have hle : 2 * T1.length ≤ 4 * K_quarter := by omega
      exact Nat.le_trans hle (Nat.le_max_left _ _)
  · have hle : 2 * T1.length ≤ 4 * K_quarter := by omega
    exact Nat.le_trans hle (Nat.le_max_left _ _)

/-- Full 3-round interactive verifier check on a Round-1 query point `y ∈ D_1` (for `Ext8`):
    1. Round `0 -> 1` consistency `w1(y) = fold_{z_0}(w0)(y)`,
    2. Free sibling `U_1`-check & Round `1 -> 2` consistency `w2(y.1) = fold_{z_1}(w1)(y.1)`,
    3. Free sibling `U_2`-check & Round `2 -> 3` consistency `fold_{z_2}(w2)(y.1.1) = P(y_3)`. -/
def threeRoundQueryAccepts {ι : Type} (ext : FieldExt F K)
    (dom2 : SymFoldDomain F ι)
    (dom1 : SymFoldDomain F (ι × Bool))
    (dom0 : SymFoldDomain F ((ι × Bool) × Bool))
    (z0 z1 z2 : K)
    (w0 : ((ι × Bool) × Bool) × Bool → F)
    (w1 : (ι × Bool) × Bool → K)
    (w2 : ι × Bool → K)
    {K_eighth : Nat} (P : Fin K_eighth → K)
    (y : (ι × Bool) × Bool) : Prop :=
  w1 y = dom0.fold2 ext z0 (fun p => ext.embed (w0 p)) y ∧
  (FSubspace.span2 ext z0).mem (w1 (y.1, false)) ∧
  (FSubspace.span2 ext z0).mem (w1 (y.1, true)) ∧
  w2 y.1 = dom1.fold2 ext z1 w1 y.1 ∧
  siblingCheckAccepts dom2 (FSubspace.span4 ext z0 z1) z2 w2 P y.1.1

/-- **THEOREM F1b-C (PART 4: THREE-ROUND `0 -> 1 -> 2 -> 3` MALICIOUS-PROVER FRI FOR `Ext8`):**
    Extends Theorem F1b-C across THREE full malicious-prover FRI rounds (`U_0 = F`, `U_1 = F + z_0 F`,
    `U_2 = span_F(1, z_0, z_1, z_0 z_1)`): for any `z_0 ∉ F`, `z_1 ∉ RatioSet(U_1, U_1)`,
    `z_2 ∉ RatioSet(U_2, U_2)`, and ANY malicious oracles `w1, w2` and degree-`< K_eighth` `P`,
    every `Nodup` list `T1` of surviving Round-1 queries satisfies:
      `2 * T1.length ≤ max (8 * K_eighth) maxAgree0`
    (exact Singleton capacity `max(R, 1 - delta)` across 3 rounds, ZERO extra queries, ZERO `N`-loss!). -/
theorem theorem_f1b_c_three_round_end_to_end {ι : Type} [DecidableEq ι] {ext : FieldExt F K}
    (dom2 : SymFoldDomain F ι)
    (dom1 : SymFoldDomain F (ι × Bool))
    (dom0 : SymFoldDomain F ((ι × Bool) × Bool))
    (hcompat1 : ∀ v : ι × Bool, dom1.sq v = dom2.point v)
    (hcompat0 : ∀ y : (ι × Bool) × Bool, dom0.sq y = dom1.point y)
    {z0 z1 z2 : K} (hz0 : ∀ a : F, z0 ≠ ext.embed a)
    (hz1 : ¬ InRatioSet (FSubspace.span2 ext z0) (FSubspace.span2 ext z0) z1)
    (hz2 : ¬ InRatioSet (FSubspace.span4 ext z0 z1) (FSubspace.span4 ext z0 z1) z2)
    (w0 : ((ι × Bool) × Bool) × Bool → F) {K_eighth maxAgree0 : Nat}
    (hdist0 : ∀ (f : Fin (8 * K_eighth) → F) (T0 : List (((ι × Bool) × Bool) × Bool)),
      T0.Nodup → (∀ p ∈ T0, w0 p = evalPolyLt f (dom0.point p)) → T0.length ≤ maxAgree0)
    (w1 : (ι × Bool) × Bool → K) (w2 : ι × Bool → K) (P : Fin K_eighth → K)
    (T1 : List ((ι × Bool) × Bool)) (hT1_nd : T1.Nodup)
    (hT1_acc : ∀ y ∈ T1, threeRoundQueryAccepts ext dom2 dom1 dom0 z0 z1 z2 w0 w1 w2 P y) :
    2 * T1.length ≤ max (8 * K_eighth) maxAgree0 := by
  let S2 : List (ι × Bool) := dedupList (T1.map Prod.fst)
  have hS2_nd : S2.Nodup := dedupList_nodup _
  have hT1_sub : ∀ y ∈ T1, y ∈ liftPairs S2 := fun y hy =>
    (mem_liftPairs S2 y).mpr ((mem_dedupList y.1 _).mpr (List.mem_map.mpr ⟨y, hy, rfl⟩))
  have hT1_le_2S2 : T1.length ≤ 2 * S2.length := by
    have hle := nodup_sublist_length_le T1 (liftPairs S2) hT1_nd hT1_sub
    rwa [liftPairs_length] at hle
  let S3 : List ι := dedupList (S2.map Prod.fst)
  have hS3_nd : S3.Nodup := dedupList_nodup _
  have hS2_sub : ∀ v ∈ S2, v ∈ liftPairs S3 := fun v hv =>
    (mem_liftPairs S3 v).mpr ((mem_dedupList v.1 _).mpr (List.mem_map.mpr ⟨v, hv, rfl⟩))
  have hS2_le_2S3 : S2.length ≤ 2 * S3.length := by
    have hle := nodup_sublist_length_le S2 (liftPairs S3) hS2_nd hS2_sub
    rwa [liftPairs_length] at hle
  by_cases hS3_len : K_eighth < S3.length
  · -- Unfold Round `2 -> 3` on `S3` using `U_2 = span4 ext z0 z1`!
    have hS3_acc : ∀ u ∈ S3, siblingCheckAccepts dom2 (FSubspace.span4 ext z0 z1) z2 w2 P u := by
      intro u hu
      rcases List.mem_map.mp ((mem_dedupList u _).mp hu) with ⟨v, hvS2, rfl⟩
      rcases List.mem_map.mp ((mem_dedupList v _).mp hvS2) with ⟨y, hyT1, rfl⟩
      exact (hT1_acc y hyT1).2.2.2.2
    have hS3_clean : ∀ u ∈ S3,
        (FSubspace.span4 ext z0 z1).mem (w2 (u, false)) ∧
        (FSubspace.span4 ext z0 z1).mem (w2 (u, true)) :=
      fun u hu => ⟨(hS3_acc u hu).1, (hS3_acc u hu).2.1⟩
    have hS3_ag : ∀ u ∈ S3,
        dom2.fold2 ext z2 (cleanWord (FSubspace.span4 ext z0 z1) w2) u =
          evalPolyLt P (ext.embed (dom2.sq u)) := by
      intro u hu
      rw [fold2_cleanWord_eq_of_clean dom2 (FSubspace.span4 ext z0 z1) z2 w2 (hS3_clean u hu)]
      exact (hS3_acc u hu).2.2
    obtain ⟨pE2, pO2, _, _, _, _, hQ2⟩ :=
      free_sibling_check_unfolding dom2 (FSubspace.span4 ext z0 z1) hz2 w2 S3 hS3_nd
        (Nat.le_of_lt hS3_len) hS3_clean P hS3_ag
    let h2 : Fin (2 * K_eighth) → K := interleavePoly pE2 pO2
    -- Now every `y ∈ T1` satisfies `twoRoundQueryAccepts` against `h2`!
    have htwo : ∀ y ∈ T1, twoRoundQueryAccepts ext dom1 dom0 z0 z1 w0 w1 h2 y := by
      intro y hy
      have ha := hT1_acc y hy
      refine ⟨ha.1, ha.2.1, ha.2.2.1, ?_⟩
      rw [← ha.2.2.2.1, hcompat1 y.1]
      have hyS2 : y.1 ∈ S2 := (mem_dedupList y.1 _).mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
      exact hQ2 y.1 (hS2_sub y.1 hyS2)
    have h8eq : 4 * (2 * K_eighth) = 8 * K_eighth := by omega
    have hdist0' : ∀ (f : Fin (4 * (2 * K_eighth)) → F) (T0 : List (((ι × Bool) × Bool) × Bool)),
        T0.Nodup → (∀ p ∈ T0, w0 p = evalPolyLt f (dom0.point p)) → T0.length ≤ maxAgree0 := by
      intro f T0 hT0 hag
      let f' : Fin (8 * K_eighth) → F := fun i => f ⟨i.val, by omega⟩
      apply hdist0 f' T0 hT0
      intro p hp
      rw [hag p hp]
      unfold evalPolyLt
      have hgen : ∀ (n m : Nat) (hnm : n = m) (g1 : Fin n → F) (g2 : Fin m → F),
          (∀ i : Fin n, g1 i = g2 ⟨i.val, hnm ▸ i.isLt⟩) →
          finSum (fun i : Fin n => KField.mul (g1 i) (KField.kpow (dom0.point p) i.val)) =
          finSum (fun i : Fin m => KField.mul (g2 i) (KField.kpow (dom0.point p) i.val)) := by
        intro n m hnm; subst hnm; intro g1 g2 hg; apply finSum_congr; intro i; rw [hg i]
      exact hgen (4 * (2 * K_eighth)) (8 * K_eighth) h8eq f f' (fun _ => rfl)
    have hres := theorem_f1b_c_two_round_end_to_end dom1 dom0 hcompat0 hz0 hz1 w0 hdist0' w1 h2 T1 hT1_nd htwo
    rw [h8eq] at hres
    exact hres
  · have hle : 2 * T1.length ≤ 8 * K_eighth := by omega
    exact Nat.le_trans hle (Nat.le_max_left _ _)

end MaliciousProverFRI

-- =============================================================================
-- 5. SECTION 4: ZERO-AXIOM PURE-KERNEL CONCRETE zkVM CERTIFICATES
-- =============================================================================

namespace ConcreteCertificates

open FRSKernel.ConcreteBounds

/-- Exact KoalaBear `Ext8` field size `p^8` (pure `Nat`). -/
def qKoalaExt8 : Nat := koalaPrime ^ 8

/-- Exact general `k = 4` `RatioSet(U_2, U_2)` cardinality upper bound from `ratioSet_self_card_le`:
    `p + (p^4 - p) * (1 + p + p^2 + p^3)` (pure `Nat`, zero sloppy `≤ p^7` underestimate!). -/
def ratioBoundU2 (p : Nat) : Nat :=
  p + (p ^ 4 - p) * geomSum p 4

-- Pure axiom-free (`[]`) `Nat` arithmetic lemmas so every concrete zkVM certificate
-- reports `does not depend on any axioms` (not even `propext`!).
private theorem z_add_assoc (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (z_add_assoc a b c)

private theorem z_mul_add (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [z_mul_add a b c, z_add_assoc]

private theorem z_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, z_mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem z_mul_assoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [z_mul_assoc a b c, z_mul_add a (b * c) b]

private theorem z_pow_one (a : Nat) : a ^ 1 = a :=
  Nat.one_mul a

private theorem z_pow_add (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => (Nat.mul_one (a ^ m)).symm
  | n + 1 => by
    change a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [z_pow_add a m n, z_mul_assoc]

private theorem z_pow_mul (a m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => rfl
  | n + 1 => by
    change a ^ (m * n + m) = (a ^ m) ^ n * a ^ m
    rw [z_pow_add, z_pow_mul a m n]

private theorem z_mul_pow (a b : Nat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    change (a * b) ^ n * (a * b) = (a ^ n * a) * (b ^ n * b)
    rw [z_mul_pow a b n, z_mul_assoc (a ^ n) (b ^ n) (a * b),
        ← z_mul_assoc (b ^ n) a b, Nat.mul_comm (b ^ n) a,
        z_mul_assoc a (b ^ n) b, ← z_mul_assoc (a ^ n) a (b ^ n * b)]

/-- Pure-`Nat` soundness scaling helper: if `bad ≤ num` and `num^k * 2^bits_k ≤ q^k`,
    then `bad^k * 2^bits_k ≤ q^k` (ZERO axioms!). -/
theorem pow_soundness_of_le {bad num q k bits_k : Nat}
    (hle : bad ≤ num) (hcert : num ^ k * 2 ^ bits_k ≤ q ^ k) :
    bad ^ k * 2 ^ bits_k ≤ q ^ k :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle k)) hcert

/-- Pure-`Nat` algebraic scaling helper avoiding giant powers:
    if `bad * D ≤ base * N` and `N^k * 2^bits_k ≤ D^k * ratio^k` with `base * ratio = q`,
    then `bad^k * 2^bits_k ≤ q^k` (ZERO axioms!). -/
theorem scaled_pow_soundness {bad base ratio q D N k bits_k : Nat}
    (hD_pos : 0 < D) (hq : base * ratio = q)
    (hstep1 : bad * D ≤ base * N)
    (hstep2 : N ^ k * 2 ^ bits_k ≤ D ^ k * ratio ^ k) :
    bad ^ k * 2 ^ bits_k ≤ q ^ k := by
  have hDk_pos : 0 < D ^ k := Nat.pow_pos hD_pos
  have h1 : (bad * D) ^ k ≤ (base * N) ^ k := Nat.pow_le_pow_left hstep1 k
  rw [z_mul_pow, z_mul_pow] at h1
  have h2 : bad ^ k * D ^ k * 2 ^ bits_k ≤ base ^ k * N ^ k * 2 ^ bits_k :=
    Nat.mul_le_mul_right _ h1
  have h3 : base ^ k * N ^ k * 2 ^ bits_k ≤ base ^ k * (D ^ k * ratio ^ k) := by
    rw [z_mul_assoc]
    exact Nat.mul_le_mul_left _ hstep2
  have h4 : bad ^ k * 2 ^ bits_k * D ^ k ≤ q ^ k * D ^ k := by
    have hL : bad ^ k * 2 ^ bits_k * D ^ k = bad ^ k * D ^ k * 2 ^ bits_k := by
      rw [z_mul_assoc, Nat.mul_comm (2 ^ bits_k) (D ^ k), ← z_mul_assoc]
    have hR : q ^ k * D ^ k = base ^ k * (D ^ k * ratio ^ k) := by
      rw [← hq, z_mul_pow, z_mul_assoc, Nat.mul_comm (ratio ^ k) (D ^ k)]
    rw [hL, hR]
    exact Nat.le_trans h2 h3
  exact Nat.le_of_mul_le_mul_right h4 hDk_pos

/-- Certified 2-round Base-Field Descent parameter bundle (for `Ext4`, `Ext5`, `Ext6`):
    certifies BOTH exact integer bits AND exact fractional bits (`bits_k / k`) for:
    - Round 0 (`p / p^m`),
    - Round 1 (`p^3 / p^m`), and
    - Combined Round 0 + Round 1 (`(p + p^3) / p^m`)! -/
structure CertTwoRoundDescent
    (p m lamR0 lamR1 kR0 bitsR0 kR1 bitsR1 : Nat) : Prop where
  hm_ge4 : 4 ≤ m
  hr0_int : p * 2 ^ lamR0 ≤ p ^ m
  hr1_int : p ^ 3 * 2 ^ lamR1 ≤ p ^ m
  htot_int : (p + p ^ 3) * 2 ^ lamR1 ≤ p ^ m
  hr0_frac : p ^ kR0 * 2 ^ bitsR0 ≤ (p ^ m) ^ kR0
  hr1_frac : (p ^ 3) ^ kR1 * 2 ^ bitsR1 ≤ (p ^ m) ^ kR1
  htot_frac : (p + p ^ 3) ^ kR1 * 2 ^ bitsR1 ≤ (p ^ m) ^ kR1

/-- Certified 3-round Base-Field Descent parameter bundle (for `Ext8`):
    certifies Round 0 (`p / p^m`), Round 1 (`p^3 / p^m`), Round 2 (`ratioBoundU2 p / p^m`),
    and Combined Round 0 + Round 1 + Round 2 (`(p + p^3 + ratioBoundU2 p) / p^m`)! -/
structure CertThreeRoundDescent
    (p m lamR0 lamR1 lamR2 kR0 bitsR0 kR1 bitsR1 kR2 bitsR2 : Nat) : Prop where
  hm_ge8 : 8 ≤ m
  hr0_int : p * 2 ^ lamR0 ≤ p ^ m
  hr1_int : p ^ 3 * 2 ^ lamR1 ≤ p ^ m
  hr2_int : ratioBoundU2 p * 2 ^ lamR2 ≤ p ^ m
  htot_int : (p + p ^ 3 + ratioBoundU2 p) * 2 ^ lamR2 ≤ p ^ m
  hr0_frac : p ^ kR0 * 2 ^ bitsR0 ≤ (p ^ m) ^ kR0
  hr1_frac : (p ^ 3) ^ kR1 * 2 ^ bitsR1 ≤ (p ^ m) ^ kR1
  hr2_frac : (ratioBoundU2 p) ^ kR2 * 2 ^ bitsR2 ≤ (p ^ m) ^ kR2
  htot_frac : (p + p ^ 3 + ratioBoundU2 p) ^ kR2 * 2 ^ bitsR2 ≤ (p ^ m) ^ kR2

/-- Pure-`Nat` reduction of `p^r / p^m` fractional bound to `2^bits_k ≤ p^e` with `r + d = m`
    and `d * k = e` (ZERO axioms, syntactic `e` keeps kernel `Nat.pow` from reducing giant powers!). -/
private theorem pow_ratio_cert {p r d m k e bits_k : Nat} (hm : r + d = m) (he : d * k = e)
    (h : 2 ^ bits_k ≤ p ^ e) :
    (p ^ r) ^ k * 2 ^ bits_k ≤ (p ^ m) ^ k := by
  subst he
  subst hm
  rw [← z_pow_mul, ← z_pow_mul]
  have hsplit : p ^ ((r + d) * k) = p ^ (r * k) * p ^ (d * k) := by
    rw [z_add_mul, z_pow_add]
  rw [hsplit]
  exact Nat.mul_le_mul_left _ h

-- Pure-Nat chunked-exponent helpers (keeps EVERY `decide` exponent <= 216 < 256,
-- ZERO `set_option exponentiation.threshold`, ZERO warnings, ZERO axioms!):
private theorem pow_chunk_eq (b q c r e : Nat) (he : q * c + r = e) :
    (b ^ q) ^ c * b ^ r = b ^ e := by
  rw [← he, ← z_pow_mul, ← z_pow_add]

private theorem pow_mul_eq (b q c e : Nat) (he : q * c = e) :
    (b ^ q) ^ c = b ^ e := by
  rw [← he, ← z_pow_mul]

private theorem kb_1_80 : 2 ^ 2479 ≤ koalaPrime ^ 80 := by
  have h1 : (2 ^ 31) ^ 79 * 2 ^ 30 ≤ koalaPrime ^ 80 := by decide
  rw [pow_chunk_eq 2 31 79 30 2479 (by decide)] at h1
  exact h1

private theorem kb_3_200 : 2 ^ 18593 ≤ koalaPrime ^ 600 := by
  have h1 : (2 ^ 185) ^ 100 * 2 ^ 93 ≤ (koalaPrime ^ 3) ^ 200 := by decide
  rw [pow_chunk_eq 2 185 100 93 18593 (by decide), pow_mul_eq koalaPrime 3 200 600 (by decide)] at h1
  exact h1

private theorem kb_5_100 : 2 ^ 15494 ≤ koalaPrime ^ 500 := by
  have h1 : (2 ^ 154) ^ 100 * 2 ^ 94 ≤ (koalaPrime ^ 5) ^ 100 := by decide
  rw [pow_chunk_eq 2 154 100 94 15494 (by decide), pow_mul_eq koalaPrime 5 100 500 (by decide)] at h1
  exact h1

private theorem kb_7_100 : 2 ^ 21692 ≤ koalaPrime ^ 700 := by
  have h1 : (2 ^ 216) ^ 100 * 2 ^ 92 ≤ (koalaPrime ^ 7) ^ 100 := by decide
  rw [pow_chunk_eq 2 216 100 92 21692 (by decide), pow_mul_eq koalaPrime 7 100 700 (by decide)] at h1
  exact h1

private theorem kb_scaled_1_80 :
    65537 ^ 80 * 2 ^ 2479 ≤ 65536 ^ 80 * koalaPrime ^ 80 := by
  have h1 : 65537 ^ 80 * ((2 ^ 31) ^ 79 * 2 ^ 30) ≤ 65536 ^ 80 * koalaPrime ^ 80 := by decide
  rw [pow_chunk_eq 2 31 79 30 2479 (by decide)] at h1
  exact h1

private theorem kb_scaled_2_40 :
    65537 ^ 40 * 2 ^ 2479 ≤ 65536 ^ 40 * (koalaPrime ^ 2) ^ 40 := by
  have h1 : 65537 ^ 40 * ((2 ^ 31) ^ 79 * 2 ^ 30) ≤ 65536 ^ 40 * (koalaPrime ^ 2) ^ 40 := by decide
  rw [pow_chunk_eq 2 31 79 30 2479 (by decide)] at h1
  exact h1

private theorem kb_scaled_3_200 :
    65537 ^ 200 * 2 ^ 18593 ≤ 65536 ^ 200 * (koalaPrime ^ 3) ^ 200 := by
  have h1 : 65537 ^ 200 * ((2 ^ 185) ^ 100 * 2 ^ 93) ≤ 65536 ^ 200 * (koalaPrime ^ 3) ^ 200 := by decide
  rw [pow_chunk_eq 2 185 100 93 18593 (by decide)] at h1
  exact h1

private theorem kb_r01_factor :
    (koalaPrime + koalaPrime ^ 3) * 65536 ≤ koalaPrime ^ 3 * 65537 := by decide

private theorem kb_r2_factor :
    ratioBoundU2 koalaPrime * 65536 ≤ koalaPrime ^ 7 * 65537 := by decide

private theorem kb_r012_factor :
    (koalaPrime + koalaPrime ^ 3 + ratioBoundU2 koalaPrime) * 65536 ≤ koalaPrime ^ 7 * 65537 := by decide

/-- **CERTIFICATE 1: `KoalaBear.Ext4` (`123.95b`):**
    - Round 0 (`p / p^4`): `≥ 92.9650b` (`92.97b` rounded, `92b` exact integer), ZERO `N`-loss!
    - Round 1 (`p^3 / p^4`): `≥ 30.9875b` (`30.99b` rounded, `30b` exact integer), ZERO `N`-loss!
    - Combined R0 + R1 (`(p + p^3) / p^4`): `≥ 30.9875b` (`30.99b` rounded, `30b` exact integer)! -/
theorem cert_koalaExt4_baseFieldDescent :
    CertTwoRoundDescent koalaPrime 4 92 30 200 18593 80 2479 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · have h := pow_ratio_cert (p := koalaPrime) (r := 1) (d := 3) (m := 4) (k := 200) (e := 600) (bits_k := 18593)
      rfl rfl kb_3_200
    rw [z_pow_one] at h; exact h
  · exact pow_ratio_cert (p := koalaPrime) (r := 3) (d := 1) (m := 4) (k := 80) (e := 80) (bits_k := 2479)
      rfl rfl kb_1_80
  · exact scaled_pow_soundness (bad := koalaPrime + koalaPrime ^ 3)
      (base := koalaPrime ^ 3) (ratio := koalaPrime) (q := koalaPrime ^ 4)
      (D := 65536) (N := 65537) (k := 80) (bits_k := 2479)
      (by decide) (by decide) kb_r01_factor kb_scaled_1_80

/-- **CERTIFICATE 2: `KoalaBear.Ext5` (`154.94b`):**
    - Round 0 (`p / p^5`): `≥ 123.9500b` (`123.95b` exact, `123b` integer), ZERO `N`-loss!
    - Round 1 (`p^3 / p^5`): `≥ 61.9750b` (`61.98b` rounded, `61b` integer), ZERO `N`-loss!
    - Combined R0 + R1 (`(p + p^3) / p^5`): `≥ 61.9750b` (`61.98b` rounded, `61b` integer)! -/
theorem cert_koalaExt5_baseFieldDescent :
    CertTwoRoundDescent koalaPrime 5 123 61 20 2479 40 2479 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · have h := pow_ratio_cert (p := koalaPrime) (r := 1) (d := 4) (m := 5) (k := 20) (e := 80) (bits_k := 2479)
      rfl rfl kb_1_80
    rw [z_pow_one] at h; exact h
  · exact pow_ratio_cert (p := koalaPrime) (r := 3) (d := 2) (m := 5) (k := 40) (e := 80) (bits_k := 2479)
      rfl rfl kb_1_80
  · exact scaled_pow_soundness (bad := koalaPrime + koalaPrime ^ 3)
      (base := koalaPrime ^ 3) (ratio := koalaPrime ^ 2) (q := koalaPrime ^ 5)
      (D := 65536) (N := 65537) (k := 40) (bits_k := 2479)
      (by decide) (by decide) kb_r01_factor kb_scaled_2_40

/-- **CERTIFICATE 3: `KoalaBear.Ext6` (`185.93b`):**
    - Round 0 (`p / p^6`): `≥ 154.9400b` (`154.94b` exact, `154b` integer), ZERO `N`-loss!
    - Round 1 (`p^3 / p^6`): `≥ 92.9650b` (`92.97b` rounded, `92b` integer), ZERO `N`-loss!
    - Combined R0 + R1 (`(p + p^3) / p^6`): `≥ 92.9650b` (`92.97b` rounded, `92b` integer)! -/
theorem cert_koalaExt6_baseFieldDescent :
    CertTwoRoundDescent koalaPrime 6 154 92 100 15494 200 18593 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · have h := pow_ratio_cert (p := koalaPrime) (r := 1) (d := 5) (m := 6) (k := 100) (e := 500) (bits_k := 15494)
      rfl rfl kb_5_100
    rw [z_pow_one] at h; exact h
  · exact pow_ratio_cert (p := koalaPrime) (r := 3) (d := 3) (m := 6) (k := 200) (e := 600) (bits_k := 18593)
      rfl rfl kb_3_200
  · exact scaled_pow_soundness (bad := koalaPrime + koalaPrime ^ 3)
      (base := koalaPrime ^ 3) (ratio := koalaPrime ^ 3) (q := koalaPrime ^ 6)
      (D := 65536) (N := 65537) (k := 200) (bits_k := 18593)
      (by decide) (by decide) kb_r01_factor kb_scaled_3_200

/-- **CERTIFICATE 4: `KoalaBear.Ext8` 3-Round (`247.91b`):**
    - Round 0 (`p / p^8`): `≥ 216.9200b` (`216.92b` exact, `216b` integer), ZERO `N`-loss!
    - Round 1 (`p^3 / p^8`): `≥ 154.9400b` (`154.94b` exact, `154b` integer), ZERO `N`-loss!
    - Round 2 (`ratioBoundU2 p / p^8`): `≥ 30.9875b` (`30.99b` rounded, `30b` integer), ZERO `N`-loss!
    - Combined R0 + R1 + R2 (`(p + p^3 + ratioBoundU2 p) / p^8`): `≥ 30.9875b` (`30.99b` rounded)! -/
theorem cert_koalaExt8_threeRound_baseFieldDescent :
    CertThreeRoundDescent koalaPrime 8 216 154 30 100 21692 100 15494 80 2479 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · have h := pow_ratio_cert (p := koalaPrime) (r := 1) (d := 7) (m := 8) (k := 100) (e := 700) (bits_k := 21692)
      rfl rfl kb_7_100
    rw [z_pow_one] at h; exact h
  · exact pow_ratio_cert (p := koalaPrime) (r := 3) (d := 5) (m := 8) (k := 100) (e := 500) (bits_k := 15494)
      rfl rfl kb_5_100
  · exact scaled_pow_soundness (bad := ratioBoundU2 koalaPrime)
      (base := koalaPrime ^ 7) (ratio := koalaPrime) (q := koalaPrime ^ 8)
      (D := 65536) (N := 65537) (k := 80) (bits_k := 2479)
      (by decide) (by decide) kb_r2_factor kb_scaled_1_80
  · exact scaled_pow_soundness (bad := koalaPrime + koalaPrime ^ 3 + ratioBoundU2 koalaPrime)
      (base := koalaPrime ^ 7) (ratio := koalaPrime) (q := koalaPrime ^ 8)
      (D := 65536) (N := 65537) (k := 80) (bits_k := 2479)
      (by decide) (by decide) kb_r012_factor kb_scaled_1_80

/-- **END-TO-END BRIDGE (2-ROUND `Ext4` / `Ext5` / `Ext6`):**
    Links any `CertTwoRoundDescent p m ...` certificate directly to the algebraic bad-challenge
    counting theorems (`round0_bad_challenges_le_p` & `ratioSet_U1_card_le_p_cube`) over ANY
    field extension `K / F` with `|F| = p` and `|K| = p^m`! -/
theorem certTwoRound_implies_bad_challenge_bounds
    {F K : Type} [KField F] [KField K] (ext : FieldExt F K)
    {p m lamR0 lamR1 kR0 bitsR0 kR1 bitsR1 : Nat}
    (cert : CertTwoRoundDescent p m lamR0 lamR1 kR0 bitsR0 kR1 bitsR1)
    (elemsF : List F) (hF_all : ∀ a : F, a ∈ elemsF) (hF_len : elemsF.length = p)
    {z0 : K} (hz0 : ∀ a : F, z0 ≠ ext.embed a)
    (B0 B1 : List K) (hB0_nd : B0.Nodup) (hB1_nd : B1.Nodup)
    (hB0_inF : ∀ z ∈ B0, ∃ a : F, z = ext.embed a)
    (hB1_ratio : ∀ z ∈ B1, InRatioSet (FSubspace.span2 ext z0) (FSubspace.span2 ext z0) z) :
    B0.length * 2 ^ lamR0 ≤ p ^ m ∧
    B1.length * 2 ^ lamR1 ≤ p ^ m ∧
    (B0.length + B1.length) * 2 ^ lamR1 ≤ p ^ m ∧
    B0.length ^ kR0 * 2 ^ bitsR0 ≤ (p ^ m) ^ kR0 ∧
    B1.length ^ kR1 * 2 ^ bitsR1 ≤ (p ^ m) ^ kR1 ∧
    (B0.length + B1.length) ^ kR1 * 2 ^ bitsR1 ≤ (p ^ m) ^ kR1 := by
  have hB0_le : B0.length ≤ p := by
    have hsub : ∀ z ∈ B0, z ∈ elemsF.map ext.embed := fun z hz => by
      rcases hB0_inF z hz with ⟨a, rfl⟩
      exact List.mem_map.mpr ⟨a, hF_all a, rfl⟩
    have hle := nodup_sublist_length_le B0 (elemsF.map ext.embed) hB0_nd hsub
    simpa [List.length_map, hF_len] using hle
  have hB1_le : B1.length ≤ p ^ 3 := by
    have hle := ratioSet_U1_card_le_p_cube ext hz0 elemsF hF_all B1 hB1_nd hB1_ratio
    rwa [hF_len] at hle
  have hsum_le : B0.length + B1.length ≤ p + p ^ 3 := Nat.add_le_add hB0_le hB1_le
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ hB0_le) cert.hr0_int,
         Nat.le_trans (Nat.mul_le_mul_right _ hB1_le) cert.hr1_int,
         Nat.le_trans (Nat.mul_le_mul_right _ hsum_le) cert.htot_int,
         pow_soundness_of_le hB0_le cert.hr0_frac,
         pow_soundness_of_le hB1_le cert.hr1_frac,
         pow_soundness_of_le hsum_le cert.htot_frac⟩

/-- **END-TO-END BRIDGE (3-ROUND `Ext8`):**
    Links `CertThreeRoundDescent` directly to `round0_bad_challenges_le_p`,
    `ratioSet_U1_card_le_p_cube`, AND `ratioSet_self_card_le` (`U_2 = span4 ext z0 z1`)! -/
theorem certThreeRound_implies_bad_challenge_bounds
    {F K : Type} [KField F] [KField K] (ext : FieldExt F K)
    {p m lamR0 lamR1 lamR2 kR0 bitsR0 kR1 bitsR1 kR2 bitsR2 : Nat}
    (cert : CertThreeRoundDescent p m lamR0 lamR1 lamR2 kR0 bitsR0 kR1 bitsR1 kR2 bitsR2)
    (elemsF : List F) (hF_all : ∀ a : F, a ∈ elemsF) (hF_len : elemsF.length = p)
    {z0 : K} (hz0 : ∀ a : F, z0 ≠ ext.embed a) (z1 : K)
    (B0 B1 B2 : List K) (hB0_nd : B0.Nodup) (hB1_nd : B1.Nodup) (hB2_nd : B2.Nodup)
    (hB0_inF : ∀ z ∈ B0, ∃ a : F, z = ext.embed a)
    (hB1_ratio : ∀ z ∈ B1, InRatioSet (FSubspace.span2 ext z0) (FSubspace.span2 ext z0) z)
    (hB2_ratio : ∀ z ∈ B2, InRatioSet (FSubspace.span4 ext z0 z1) (FSubspace.span4 ext z0 z1) z) :
    B2.length * 2 ^ lamR2 ≤ p ^ m ∧
    (B0.length + B1.length + B2.length) * 2 ^ lamR2 ≤ p ^ m ∧
    B2.length ^ kR2 * 2 ^ bitsR2 ≤ (p ^ m) ^ kR2 ∧
    (B0.length + B1.length + B2.length) ^ kR2 * 2 ^ bitsR2 ≤ (p ^ m) ^ kR2 := by
  have hB0_le : B0.length ≤ p := by
    have hsub : ∀ z ∈ B0, z ∈ elemsF.map ext.embed := fun z hz => by
      rcases hB0_inF z hz with ⟨a, rfl⟩
      exact List.mem_map.mpr ⟨a, hF_all a, rfl⟩
    have hle := nodup_sublist_length_le B0 (elemsF.map ext.embed) hB0_nd hsub
    simpa [List.length_map, hF_len] using hle
  have hB1_le : B1.length ≤ p ^ 3 := by
    have hle := ratioSet_U1_card_le_p_cube ext hz0 elemsF hF_all B1 hB1_nd hB1_ratio
    rwa [hF_len] at hle
  have hB2_le : B2.length ≤ ratioBoundU2 p := by
    have hle := ratioSet_self_card_le ext (FSubspace.span4Basis z0 z1) elemsF hF_all B2 hB2_nd hB2_ratio
    rw [hF_len] at hle
    exact hle
  have hsum_le : B0.length + B1.length + B2.length ≤ p + p ^ 3 + ratioBoundU2 p :=
    Nat.add_le_add (Nat.add_le_add hB0_le hB1_le) hB2_le
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ hB2_le) cert.hr2_int,
         Nat.le_trans (Nat.mul_le_mul_right _ hsum_le) cert.htot_int,
         pow_soundness_of_le hB2_le cert.hr2_frac,
         pow_soundness_of_le hsum_le cert.htot_frac⟩

end ConcreteCertificates

end FRSKernel.BaseFieldDescent
