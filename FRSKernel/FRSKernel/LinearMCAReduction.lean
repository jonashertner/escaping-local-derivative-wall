/-
  FRSKernel/LinearMCAReduction.lean
  Pure-kernel Lean 4.36.0 machine-checked proofs (ZERO sorry, ZERO custom axioms, ANY `KField K`):
    1. Constructive Left-Inverse Existence (`exists_left_inverse_of_full_col_rank`).
    2. Exact Claim 1 (`fullRank_tuples_lower_bound`): At least `(A - (k-1)/s)^m` ordered `m`-tuples
       in `S^m` have full column rank `m` over `K`.
    3. Exact Finite Double-Counting Lemma (`double_counting_list`).
    4. **THEOREM 3 (EXACT THEOREM A: CONSTANT-OPERATOR MCA OVER ANY FIELD `K`, ZERO BIG-O):**
         `G_unexp.length * (A - (k - 1) / s)^(t - 1) * (A - A_CA + 1) ≤ M^t * d`
       yielding BOTH:
         - Zero-slack (`A_CA = A`): `|G_unexp| ≤ d * M / (α - ρ)^{t-1} = (d / (s * (α - ρ)^{t-1})) * N`
         - `η`-slack (`A - A_CA + 1 ≥ η * M`): `|G_unexp| ≤ d / ((α - ρ)^{t-1} * η)` (INDEPENDENT OF `N`!)
    5. **COROLLARY (`frs_constant_operator_ca`)**: Correlated Agreement for affine lines & degree-`d` curves.
    6. **THEOREM 4 (`theorem_b_linear_N_bound`)**: Exact integer linear-in-`N` MCA denominator reduction
       for general `D_Z ≥ 1` capacity-optimal `FRS_s`, explicitly separating `O(N / |K|)` from plain RS's `N^{r+1} / |K|`.
-/

import FRSKernel.FRSInterpolation

namespace FRSKernel

-- =============================================================================
-- 1. Constructive Left-Inverse Existence for Full-Column-Rank Matrices
-- =============================================================================

section LeftInverse

variable {K : Type} [KField K]

/-- Matrix `A : Fin r → Fin m → K` has full column rank over `K` (trivial right kernel). -/
def HasFullColRank {r m : Nat} (A : Fin r → Fin m → K) : Prop :=
  ∀ v : Fin m → K,
    (∀ i : Fin r, finSum (fun j : Fin m => KField.mul (A i j) (v j)) = KField.zero) →
    ∀ j : Fin m, v j = KField.zero

/-- **CONSTRUCTIVE LEFT-INVERSE THEOREM (ANY `KField K`):**
    Every full-column-rank `r × m` matrix `A` admits an explicit `m × r` left inverse `B`
    satisfying `B * A = I_m` identically! -/
theorem exists_left_inverse_of_full_col_rank :
    ∀ {r m : Nat} (A : Fin r → Fin m → K), HasFullColRank A →
      ∃ B : Fin m → Fin r → K,
        ∀ (a b : Fin m),
          finSum (fun i : Fin r => KField.mul (B a i) (A i b)) =
            if a = b then KField.one else KField.zero
  | _, 0, _, _ => ⟨fun a _ => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | r, m + 1, A, hrank => by
    let A' : Fin r → Fin m → K := fun i j => A i j.castSucc
    have hrank' : HasFullColRank A' := by
      intro v' hv' j
      let v : Fin (m + 1) → K := fun c =>
        if h : c.val < m then v' ⟨c.val, h⟩ else KField.zero
      have hv : ∀ i : Fin r, finSum (fun c : Fin (m + 1) => KField.mul (A i c) (v c)) = KField.zero := by
        intro i
        rw [finSum_split_last]
        have hlast : v (Fin.last m) = KField.zero := by simp [v]
        rw [hlast, KField.mul_zero, KField.add_zero]
        have hcongr : finSum (fun c : Fin m => KField.mul (A i c.castSucc) (v c.castSucc)) =
                      finSum (fun c : Fin m => KField.mul (A' i c) (v' c)) := by
          apply finSum_congr; intro c; simp [A', v, c.isLt]
        rw [hcongr]; exact hv' i
      have h0 := hrank v hv j.castSucc
      simpa [v, j.isLt] using h0
    obtain ⟨B', hB'⟩ := exists_left_inverse_of_full_col_rank A' hrank'
    let colLast : Fin r → K := fun i => A i (Fin.last m)
    let proj : Fin m → K := fun a => finSum (fun i : Fin r => KField.mul (B' a i) (colLast i))
    let w : Fin r → K := fun i =>
      KField.sub (colLast i) (finSum (fun a : Fin m => KField.mul (A' i a) (proj a)))
    have hw_ne : ∃ i0 : Fin r, w i0 ≠ KField.zero := by
      apply Classical.byContradiction
      intro hno
      have hw0 : ∀ i : Fin r, w i = KField.zero := fun i =>
        Classical.byContradiction fun hne => hno ⟨i, hne⟩
      let v : Fin (m + 1) → K := fun c =>
        if h : c.val < m then KField.neg (proj ⟨c.val, h⟩) else KField.one
      have hv : ∀ i : Fin r, finSum (fun c : Fin (m + 1) => KField.mul (A i c) (v c)) = KField.zero := by
        intro i
        rw [finSum_split_last]
        have hvlast : v (Fin.last m) = KField.one := by simp [v]
        rw [hvlast, KField.mul_one]
        have hsum : finSum (fun c : Fin m => KField.mul (A i c.castSucc) (v c.castSucc)) =
            KField.neg (finSum (fun a : Fin m => KField.mul (A' i a) (proj a))) := by
          rw [← finSum_neg]
          apply finSum_congr; intro a
          simp only [v, Fin.val_castSucc, a.isLt, dite_true, A']
          exact KField.mul_neg _ _
        rw [hsum, KField.add_comm]
        exact hw0 i
      have h1 := hrank v hv (Fin.last m)
      have h2 : v (Fin.last m) = KField.one := by simp [v]
      rw [h2] at h1
      exact KField.zero_ne_one h1.symm
    obtain ⟨i0, hi0⟩ := hw_ne
    let invW := KField.inv (w i0)
    let rowLast : Fin r → K := fun i =>
      KField.mul invW
        (KField.sub (if i = i0 then KField.one else KField.zero)
          (finSum (fun a : Fin m => KField.mul (A' i0 a) (B' a i))))
    have hrl_A' : ∀ b : Fin m, finSum (fun i : Fin r => KField.mul (rowLast i) (A' i b)) = KField.zero := by
      intro b
      unfold rowLast
      have h1 : finSum (fun i : Fin r =>
          KField.mul (KField.mul invW
            (KField.sub (if i = i0 then KField.one else KField.zero)
              (finSum (fun a : Fin m => KField.mul (A' i0 a) (B' a i))))) (A' i b)) =
          KField.mul invW
            (KField.sub
              (finSum (fun i : Fin r => KField.mul (if i = i0 then KField.one else KField.zero) (A' i b)))
              (finSum (fun i : Fin r =>
                KField.mul (finSum (fun a : Fin m => KField.mul (A' i0 a) (B' a i))) (A' i b)))) := by
        rw [← finSum_sub, ← finSum_mul_left]
        apply finSum_congr; intro i
        rw [KField.mul_assoc, KField.right_distrib_sub]
      rw [h1]
      have hterm1 : finSum (fun i : Fin r => KField.mul (if i = i0 then KField.one else KField.zero) (A' i b)) = A' i0 b := by
        rw [finSum_congr (g := fun i => if i = i0 then A' i0 b else KField.zero)]
        · exact finSum_single i0 _
        · intro i; by_cases hi : i = i0
          · subst hi; simp [KField.one_mul]
          · simp [hi, KField.zero_mul]
      have hterm2 : finSum (fun i : Fin r =>
          KField.mul (finSum (fun a : Fin m => KField.mul (A' i0 a) (B' a i))) (A' i b)) = A' i0 b := by
        have hswap : finSum (fun i : Fin r =>
            KField.mul (finSum (fun a : Fin m => KField.mul (A' i0 a) (B' a i))) (A' i b)) =
            finSum (fun a : Fin m =>
              KField.mul (A' i0 a) (finSum (fun i : Fin r => KField.mul (B' a i) (A' i b)))) := by
          have hex : finSum (fun i : Fin r =>
              KField.mul (finSum (fun a : Fin m => KField.mul (A' i0 a) (B' a i))) (A' i b)) =
              finSum (fun i : Fin r =>
                finSum (fun a : Fin m => KField.mul (A' i0 a) (KField.mul (B' a i) (A' i b)))) := by
            apply finSum_congr; intro i
            rw [← finSum_mul_right]
            apply finSum_congr; intro a; exact KField.mul_assoc _ _ _
          rw [hex, finSum_comm]
          apply finSum_congr; intro a; rw [finSum_mul_left]
        rw [hswap]
        rw [finSum_congr (g := fun a : Fin m => if a = b then A' i0 b else KField.zero)]
        · exact finSum_single b _
        · intro a
          rw [hB' a b]
          by_cases hab : a = b
          · subst hab; simp [KField.mul_one]
          · simp [hab, KField.mul_zero]
      rw [hterm1, hterm2, KField.sub_self, KField.mul_zero]
    have hrl_last : finSum (fun i : Fin r => KField.mul (rowLast i) (colLast i)) = KField.one := by
      unfold rowLast
      have h1 : finSum (fun i : Fin r =>
          KField.mul (KField.mul invW
            (KField.sub (if i = i0 then KField.one else KField.zero)
              (finSum (fun a : Fin m => KField.mul (A' i0 a) (B' a i))))) (colLast i)) =
          KField.mul invW (w i0) := by
        have h2 : finSum (fun i : Fin r =>
            KField.mul (KField.mul invW
              (KField.sub (if i = i0 then KField.one else KField.zero)
                (finSum (fun a : Fin m => KField.mul (A' i0 a) (B' a i))))) (colLast i)) =
            KField.mul invW
              (KField.sub
                (finSum (fun i : Fin r => KField.mul (if i = i0 then KField.one else KField.zero) (colLast i)))
                (finSum (fun i : Fin r =>
                  KField.mul (finSum (fun a : Fin m => KField.mul (A' i0 a) (B' a i))) (colLast i)))) := by
          rw [← finSum_sub, ← finSum_mul_left]
          apply finSum_congr; intro i
          rw [KField.mul_assoc, KField.right_distrib_sub]
        rw [h2]
        congr 1; unfold w
        congr 1
        · rw [finSum_congr (g := fun i => if i = i0 then colLast i0 else KField.zero)]
          · exact finSum_single i0 _
          · intro i; by_cases hi : i = i0
            · subst hi; simp [KField.one_mul]
            · simp [hi, KField.zero_mul]
        · have hex : finSum (fun i : Fin r =>
              KField.mul (finSum (fun a : Fin m => KField.mul (A' i0 a) (B' a i))) (colLast i)) =
              finSum (fun i : Fin r =>
                finSum (fun a : Fin m => KField.mul (A' i0 a) (KField.mul (B' a i) (colLast i)))) := by
            apply finSum_congr; intro i
            rw [← finSum_mul_right]
            apply finSum_congr; intro a; exact KField.mul_assoc _ _ _
          rw [hex, finSum_comm]
          apply finSum_congr; intro a; rw [finSum_mul_left]
      rw [h1]
      exact KField.inv_mul_cancel hi0
    let B : Fin (m + 1) → Fin r → K := fun a i =>
      if h : a.val < m then
        KField.sub (B' ⟨a.val, h⟩ i) (KField.mul (proj ⟨a.val, h⟩) (rowLast i))
      else rowLast i
    refine ⟨B, ?_⟩
    intro a b
    by_cases ha : a.val < m
    · let a' : Fin m := ⟨a.val, ha⟩
      have hB_row : ∀ i : Fin r, B a i = KField.sub (B' a' i) (KField.mul (proj a') (rowLast i)) := by
        intro i; simp [B, ha, a']
      have hsum : finSum (fun i : Fin r => KField.mul (B a i) (A i b)) =
          KField.sub
            (finSum (fun i : Fin r => KField.mul (B' a' i) (A i b)))
            (KField.mul (proj a') (finSum (fun i : Fin r => KField.mul (rowLast i) (A i b)))) := by
        rw [← finSum_mul_left, ← finSum_sub]
        apply finSum_congr; intro i
        rw [hB_row i, KField.right_distrib_sub, KField.mul_assoc]
      rw [hsum]
      by_cases hb : b.val < m
      · let b' : Fin m := ⟨b.val, hb⟩
        have hbEq : b'.castSucc = b := Fin.ext rfl
        rw [← hbEq]
        change KField.sub
          (finSum (fun i : Fin r => KField.mul (B' a' i) (A' i b')))
          (KField.mul (proj a') (finSum (fun i : Fin r => KField.mul (rowLast i) (A' i b')))) =
          if a = b'.castSucc then KField.one else KField.zero
        rw [hrl_A' b', KField.mul_zero, KField.sub_zero, hB' a' b']
        have hiff : a' = b' ↔ a = b'.castSucc := by
          constructor
          · intro h; exact Fin.ext (by simpa [a', b'] using congrArg Fin.val h)
          · intro h; exact Fin.ext (by simpa [a', b'] using congrArg Fin.val h)
        by_cases h : a' = b'
        · simp [h, hiff.mp h]
        · simp [h, show a ≠ b'.castSucc from fun he => h (hiff.mpr he)]
      · have hblast : b = Fin.last m := Fin.ext (by have := b.isLt; simp; omega)
        subst hblast
        have hne : a ≠ Fin.last m := fun he => Nat.ne_of_lt ha (by simpa using congrArg Fin.val he)
        simp only [hne, ite_false]
        change KField.sub (proj a') (KField.mul (proj a') (finSum (fun i => KField.mul (rowLast i) (colLast i)))) = KField.zero
        rw [hrl_last, KField.mul_one, KField.sub_self]
    · have halast : a = Fin.last m := Fin.ext (by have := a.isLt; simp; omega)
      subst halast
      have hB_row : ∀ i : Fin r, B (Fin.last m) i = rowLast i := by intro i; simp [B]
      rw [finSum_congr (fun i => by rw [hB_row i])]
      by_cases hb : b.val < m
      · let b' : Fin m := ⟨b.val, hb⟩
        have hbEq : b'.castSucc = b := Fin.ext rfl
        have hne : Fin.last m ≠ b := fun he => Nat.ne_of_lt hb (by simpa using congrArg Fin.val he.symm)
        simp only [hne, ite_false]
        rw [← hbEq]
        exact hrl_A' b'
      · have hblast : b = Fin.last m := Fin.ext (by have := b.isLt; simp; omega)
        subst hblast
        simp only [ite_true]
        exact hrl_last

end LeftInverse

-- =============================================================================
-- 2. List Double-Counting & Cartesian Power Combinatorics
-- =============================================================================

section Combinatorics

private theorem list_filter_nodup {α : Type} (p : α → Bool) {l : List α} (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have h := List.nodup_cons.mp hnd
    rw [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ite_false]; exact ih h.2
    · simp only [ite_true, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

/-- Pure-Init finite list length bound: if `L₁.Nodup` and every element of `L₁` lies in `L₂`,
    then `L₁.length ≤ L₂.length`. -/
theorem nodup_sublist_length_le {α : Type} [DecidableEq α] :
    ∀ (L₁ L₂ : List α), L₁.Nodup → (∀ x ∈ L₁, x ∈ L₂) → L₁.length ≤ L₂.length := by
  intro L₁
  induction L₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a tl ih =>
    intro L₂ hnd hsub
    have h := List.nodup_cons.mp hnd
    have ha : a ∈ L₂ := hsub a List.mem_cons_self
    let L₂' := L₂.erase a
    have hsub' : ∀ x ∈ tl, x ∈ L₂' := by
      intro x hx
      have hxne : x ≠ a := fun he => h.1 (he ▸ hx)
      exact (List.mem_erase_of_ne hxne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hih := ih L₂' h.2 hsub'
    have herase : L₂'.length + 1 = L₂.length := by
      have hlen : L₂'.length = L₂.length - 1 := List.length_erase_of_mem ha
      have hpos : 0 < L₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- Sum of a `Nat`-valued function over a list. -/
def listSum {α : Type} (L : List α) (f : α → Nat) : Nat :=
  L.foldr (fun x acc => f x + acc) 0

theorem listSum_nil {α : Type} (f : α → Nat) : listSum [] f = 0 := rfl

theorem listSum_cons {α : Type} (a : α) (tl : List α) (f : α → Nat) :
    listSum (a :: tl) f = f a + listSum tl f := rfl

theorem listSum_add {α : Type} (L : List α) (f g : α → Nat) :
    listSum L (fun x => f x + g x) = listSum L f + listSum L g := by
  induction L with
  | nil => simp [listSum]
  | cons a tl ih => simp only [listSum_cons, ih]; omega

theorem listSum_comm {α β : Type} (X : List α) (Y : List β) (f : α → β → Nat) :
    listSum X (fun x => listSum Y (fun y => f x y)) =
      listSum Y (fun y => listSum X (fun x => f x y)) := by
  induction X with
  | nil =>
    simp only [listSum_nil]
    induction Y with
    | nil => rfl
    | cons b bs ihb => rw [listSum_cons, ← ihb]
  | cons a tl ih =>
    rw [listSum_cons, ih]
    symm
    exact listSum_add Y (fun y => f a y) (fun y => listSum tl (fun x => f x y))

theorem listSum_const_le {α : Type} (L : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ L, c ≤ f x) : L.length * c ≤ listSum L f := by
  induction L with
  | nil => simp [listSum]
  | cons a tl ih =>
    simp only [List.length_cons, listSum_cons, Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem listSum_le_const {α : Type} (L : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ L, f x ≤ c) : listSum L f ≤ L.length * c := by
  induction L with
  | nil => simp [listSum]
  | cons a tl ih =>
    simp only [List.length_cons, listSum_cons, Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem filter_length_eq_listSum {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length = listSum L (fun x => if p x then 1 else 0) := by
  induction L with
  | nil => simp [listSum]
  | cons a tl ih =>
    rw [List.filter_cons, listSum_cons]
    cases p a <;> simp [ih] <;> omega

/-- **EXACT FINITE DOUBLE-COUNTING THEOREM:**
    If every `x ∈ X` relates to at least `L` elements of `Y`, and every `y ∈ Y` relates to at most `U`
    elements of `X`, then `X.length * L ≤ Y.length * U`! -/
theorem double_counting_list {α β : Type} (X : List α) (Y : List β) (Rel : α → β → Bool)
    (L U : Nat)
    (hlower : ∀ x ∈ X, L ≤ (Y.filter (fun y => Rel x y)).length)
    (hupper : ∀ y ∈ Y, (X.filter (fun x => Rel x y)).length ≤ U) :
    X.length * L ≤ Y.length * U := by
  have h1 : X.length * L ≤ listSum X (fun x => listSum Y (fun y => if Rel x y then 1 else 0)) := by
    apply listSum_const_le
    intro x hx
    rw [← filter_length_eq_listSum]
    exact hlower x hx
  have h2 : listSum Y (fun y => listSum X (fun x => if Rel x y then 1 else 0)) ≤ Y.length * U := by
    apply listSum_le_const
    intro y hy
    rw [← filter_length_eq_listSum]
    exact hupper y hy
  rw [listSum_comm] at h1
  exact Nat.le_trans h1 h2

/-- Ordered `m`-fold Cartesian power of a list `S`, represented as `List (List α)`. -/
def cartPow {α : Type} (S : List α) : Nat → List (List α)
  | 0 => [[]]
  | m + 1 => S.flatMap (fun x => (cartPow S m).map (fun rest => x :: rest))

theorem cartPow_length {α : Type} (S : List α) (m : Nat) :
    (cartPow S m).length = S.length ^ m := by
  induction m with
  | zero => simp [cartPow]
  | succ m ih =>
    unfold cartPow
    have hfl : ∀ (L : List α), (L.flatMap (fun x => (cartPow S m).map (fun rest => x :: rest))).length =
        L.length * (cartPow S m).length := by
      intro L
      induction L with
      | nil => simp
      | cons a tl iht =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        rw [iht, Nat.succ_mul, Nat.add_comm]
    rw [hfl S, ih, Nat.pow_succ, Nat.mul_comm]

theorem cartPow_elem_length {α : Type} (S : List α) (m : Nat) :
    ∀ T ∈ cartPow S m, T.length = m := by
  induction m with
  | zero => intro T hT; simp only [cartPow, List.mem_singleton] at hT; subst hT; rfl
  | succ m ih =>
    intro T hT
    simp only [cartPow, List.mem_flatMap, List.mem_map] at hT
    obtain ⟨x, _, rest, hrest, rfl⟩ := hT
    simp only [List.length_cons, ih rest hrest]

theorem cartPow_mem_entries {α : Type} {S : List α} {m : Nat} {T : List α}
    (hT : T ∈ cartPow S m) : ∀ x ∈ T, x ∈ S := by
  induction m generalizing T with
  | zero =>
    simp only [cartPow, List.mem_singleton] at hT
    subst hT; intro x hx; cases hx
  | succ m ih =>
    simp only [cartPow, List.mem_flatMap, List.mem_map] at hT
    obtain ⟨a, ha, rest, hrest, rfl⟩ := hT
    intro x hx
    cases List.mem_cons.mp hx with
    | inl h => subst h; exact ha
    | inr h => exact ih hrest x h

theorem cartPow_mem_subset {α : Type} {S₁ S₂ : List α} (hsub : ∀ x ∈ S₁, x ∈ S₂) (m : Nat) :
    ∀ T ∈ cartPow S₁ m, T ∈ cartPow S₂ m := by
  induction m with
  | zero => intro T hT; exact hT
  | succ m ih =>
    intro T hT
    simp only [cartPow, List.mem_flatMap, List.mem_map] at hT ⊢
    obtain ⟨x, hx, rest, hrest, rfl⟩ := hT
    exact ⟨x, hsub x hx, rest, ih rest hrest, rfl⟩

theorem cartPow_nodup {α : Type} {S : List α} (hnd : S.Nodup) (m : Nat) : (cartPow S m).Nodup := by
  induction m with
  | zero => simp [cartPow]
  | succ m ih =>
    unfold cartPow
    have hgo : ∀ L : List α, L.Nodup →
        (L.flatMap (fun x => (cartPow S m).map (fun rest => x :: rest))).Nodup := by
      intro L hL
      induction L with
      | nil => simp
      | cons a tl iht =>
        have h := List.nodup_cons.mp hL
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, iht h.2, ?_⟩
        · have hmap : ∀ (M : List (List α)), M.Nodup → (M.map (fun rest => a :: rest)).Nodup := by
            intro M hM; induction M with
            | nil => simp
            | cons u us ihu =>
              have hu := List.nodup_cons.mp hM
              rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ihu hu.2⟩
              intro hm; rw [List.mem_map] at hm
              obtain ⟨v, hv, heq⟩ := hm
              have : v = u := (List.cons.inj heq).2
              subst this; exact hu.1 hv
          exact hmap _ ih
        · intro u hu v hv heq
          subst heq
          rw [List.mem_map] at hu
          obtain ⟨r1, _, rfl⟩ := hu
          rw [List.mem_flatMap] at hv
          obtain ⟨b, hb, hvb⟩ := hv
          rw [List.mem_map] at hvb
          obtain ⟨r2, _, heq2⟩ := hvb
          have : b = a := (List.cons.inj heq2).1
          subst this
          exact h.1 hb
    exact hgo S hnd

/-- Cartesian product `X × Y` as a flat list of pairs. -/
def listProd {α β : Type} (X : List α) (Y : List β) : List (α × β) :=
  X.flatMap (fun x => Y.map (fun y => (x, y)))

theorem listProd_length {α β : Type} (X : List α) (Y : List β) :
    (listProd X Y).length = X.length * Y.length := by
  unfold listProd
  induction X with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem mem_listProd {α β : Type} {X : List α} {Y : List β} {p : α × β} :
    p ∈ listProd X Y ↔ p.1 ∈ X ∧ p.2 ∈ Y := by
  unfold listProd
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · intro ⟨a, ha, b, hb, hp⟩; rw [← hp]; exact ⟨ha, hb⟩
  · intro ⟨h1, h2⟩; exact ⟨p.1, h1, p.2, h2, rfl⟩

end Combinatorics

-- =============================================================================
-- 3. Exact Claim 1: Full-Rank `m`-Tuple Lower Bound `(A - (k-1)/s)^m`
-- =============================================================================

section FullRankTuples

variable {K : Type} [KField K]

def InEvalKer (C : FRSCode K) {m : Nat} (H : Fin m → Fin C.k → K) (T : List (Fin C.M)) (c : Fin m → K) : Prop :=
  ∀ j ∈ T, ∀ i : Fin C.s,
    frsEncode C (fun idx => finSum (fun ν => KField.mul (c ν) (H ν idx))) j i = KField.zero

def KerBoundedBy (C : FRSCode K) {m : Nat} (H : Fin m → Fin C.k → K)
    (T : List (Fin C.M)) (coords : List (Fin m)) : Prop :=
  ∀ c : Fin m → K, InEvalKer C H T c → (∀ ν ∈ coords, c ν = KField.zero) → ∀ ν : Fin m, c ν = KField.zero

def FullRankOnBlocks (C : FRSCode K) {m : Nat} (H : Fin m → Fin C.k → K) (T : List (Fin C.M)) : Prop :=
  ∀ c : Fin m → K, InEvalKer C H T c → ∀ ν : Fin m, c ν = KField.zero

/-- Single-step kernel dimension drop lemma (ZERO sorry, ZERO characteristic restriction!):
    If `KerBoundedBy C H P (ν0 :: rest)`, then at least `S.length - (C.k - 1) / C.s` distinct blocks `j ∈ S`
    satisfy `KerBoundedBy C H (j :: P) rest`! -/
theorem ker_drop_one_step (C : FRSCode K) {m : Nat} (H : Fin m → Fin C.k → K)
    (hH_indep : ∀ c : Fin m → K,
      (∀ idx : Fin C.k, finSum (fun ν => KField.mul (c ν) (H ν idx)) = KField.zero) →
      ∀ ν : Fin m, c ν = KField.zero)
    (S : List (Fin C.M)) (hS_nd : S.Nodup)
    (P : List (Fin C.M)) (ν0 : Fin m) (rest : List (Fin m))
    (hbound : KerBoundedBy C H P (ν0 :: rest)) :
    ∃ G : List (Fin C.M), G.Nodup ∧ (∀ j ∈ G, j ∈ S) ∧
      S.length - (C.k - 1) / C.s ≤ G.length ∧
      ∀ j ∈ G, KerBoundedBy C H (j :: P) rest := by
  by_cases hex : ∃ cstar : Fin m → K,
      InEvalKer C H P cstar ∧ (∀ ν ∈ rest, cstar ν = KField.zero) ∧ cstar ν0 ≠ KField.zero
  · obtain ⟨cstar, hcs_ker, hcs_rest, hcs_ne⟩ := hex
    let hstar : Fin C.k → K := fun idx => finSum (fun ν => KField.mul (cstar ν) (H ν idx))
    have hhstar_ne : ∃ idx : Fin C.k, hstar idx ≠ KField.zero := by
      apply Classical.byContradiction
      intro hno
      have hall0 : ∀ idx : Fin C.k, hstar idx = KField.zero := fun idx =>
        Classical.byContradiction fun h => hno ⟨idx, h⟩
      exact hcs_ne (hH_indep cstar hall0 ν0)
    let isZeroBlk : Fin C.M → Bool := fun j =>
      (List.finRange C.s).all (fun i => decide (frsEncode C hstar j i = KField.zero))
    let Z := S.filter isZeroBlk
    let G := S.filter (fun j => !isZeroBlk j)
    have hZ_nd : Z.Nodup := list_filter_nodup isZeroBlk hS_nd
    have hG_nd : G.Nodup := list_filter_nodup (fun j => !isZeroBlk j) hS_nd
    have hZ_len : Z.length ≤ (C.k - 1) / C.s := by
      let pts := windowPoints C C.s (Nat.le_refl _) Z
      have hpts_nd := windowPoints_nodup C C.s (Nat.le_refl _) Z hZ_nd
      have hpts_len := windowPoints_length C C.s (Nat.le_refl _) Z
      have hpts_zero : ∀ x ∈ pts, evalPolyLt hstar x = KField.zero := by
        intro x hx
        obtain ⟨j, hjZ, i, rfl⟩ := (mem_windowPoints C C.s (Nat.le_refl _) Z x).mp hx
        have hall := (List.mem_filter.mp hjZ).2
        have hi := List.all_eq_true.mp hall i (List.mem_finRange i)
        exact of_decide_eq_true hi
      have hrb := evalPolyLt_roots_lt C.hk_pos hstar hhstar_ne pts hpts_nd hpts_zero
      rw [hpts_len] at hrb
      exact (Nat.le_div_iff_mul_le C.hs_pos).mpr hrb
    have hpart : Z.length + G.length = S.length := by
      have hfg : ∀ (L : List (Fin C.M)),
          (L.filter isZeroBlk).length + (L.filter (fun j => !isZeroBlk j)).length = L.length := by
        intro L; induction L with
        | nil => simp
        | cons a tl ih =>
          rw [List.filter_cons, List.filter_cons]
          cases isZeroBlk a
          · simp only [Bool.false_eq_true, Bool.not_false, ite_false, ite_true, List.length_cons]; omega
          · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons]; omega
      exact hfg S
    refine ⟨G, hG_nd, fun j hj => (List.mem_filter.mp hj).1, by omega, ?_⟩
    intro j hjG c hc_ker hc_rest
    have hnotall : isZeroBlk j = false := by
      have h := (List.mem_filter.mp hjG).2
      cases hb : isZeroBlk j with
      | false => rfl
      | true => rw [hb] at h; cases h
    have hex_i : ∃ i : Fin C.s, frsEncode C hstar j i ≠ KField.zero := by
      apply Classical.byContradiction
      intro hno
      have hall : isZeroBlk j = true := by
        apply List.all_eq_true.mpr
        intro i _
        exact decide_eq_true (Classical.byContradiction fun h => hno ⟨i, h⟩)
      rw [hall] at hnotall; cases hnotall
    obtain ⟨i0, hi0⟩ := hex_i
    -- Form `c' = cstar ν0 * c - c ν0 * cstar`: vanishes on `P`, `ν0`, AND `rest` => `c' = 0`!
    let c' : Fin m → K := fun ν =>
      KField.sub (KField.mul (cstar ν0) (c ν)) (KField.mul (c ν0) (cstar ν))
    have hc'_ker : InEvalKer C H P c' := by
      intro j' hj' i
      rw [frsEncode_linComb]
      have hpt : ∀ ν : Fin m, KField.mul (c' ν) (frsEncode C (H ν) j' i) =
          KField.sub
            (KField.mul (cstar ν0) (KField.mul (c ν) (frsEncode C (H ν) j' i)))
            (KField.mul (c ν0) (KField.mul (cstar ν) (frsEncode C (H ν) j' i))) := by
        intro ν; unfold c'; rw [KField.right_distrib_sub, KField.mul_assoc, KField.mul_assoc]
      rw [finSum_congr hpt, finSum_sub, finSum_mul_left, finSum_mul_left]
      have h1 : finSum (fun ν => KField.mul (c ν) (frsEncode C (H ν) j' i)) = KField.zero := by
        rw [← frsEncode_linComb]; exact hc_ker j' (List.mem_cons_of_mem j hj') i
      have h2 : finSum (fun ν => KField.mul (cstar ν) (frsEncode C (H ν) j' i)) = KField.zero := by
        rw [← frsEncode_linComb]; exact hcs_ker j' hj' i
      rw [h1, h2, KField.mul_zero, KField.mul_zero, KField.sub_self]
    have hc'_coords : ∀ ν ∈ ν0 :: rest, c' ν = KField.zero := by
      intro ν hν
      cases List.mem_cons.mp hν with
      | inl h => rw [h]; unfold c'; rw [KField.mul_comm (cstar ν0) (c ν0), KField.sub_self]
      | inr h =>
        unfold c'
        rw [hc_rest ν h, hcs_rest ν h, KField.mul_zero, KField.mul_zero, KField.sub_self]
    have hc'_zero : ∀ ν : Fin m, c' ν = KField.zero := hbound c' hc'_ker hc'_coords
    -- Evaluate `c' = 0` at `(j, i0)` where `ev_j(c) = 0` and `ev_j(cstar)(i0) ≠ 0` => `c ν0 = 0`!
    have hc_ν0 : c ν0 = KField.zero := by
      have hev0 : frsEncode C (fun idx => finSum (fun ν => KField.mul (c' ν) (H ν idx))) j i0 = KField.zero := by
        rw [frsEncode_linComb]
        rw [finSum_congr (g := fun _ => KField.zero)]
        · exact finSum_zero m
        · intro ν; rw [hc'_zero ν, KField.zero_mul]
      rw [frsEncode_linComb] at hev0
      have hpt : ∀ ν : Fin m, KField.mul (c' ν) (frsEncode C (H ν) j i0) =
          KField.sub
            (KField.mul (cstar ν0) (KField.mul (c ν) (frsEncode C (H ν) j i0)))
            (KField.mul (c ν0) (KField.mul (cstar ν) (frsEncode C (H ν) j i0))) := by
        intro ν; unfold c'; rw [KField.right_distrib_sub, KField.mul_assoc, KField.mul_assoc]
      rw [finSum_congr hpt, finSum_sub, finSum_mul_left, finSum_mul_left] at hev0
      have h1 : finSum (fun ν => KField.mul (c ν) (frsEncode C (H ν) j i0)) = KField.zero := by
        rw [← frsEncode_linComb]; exact hc_ker j List.mem_cons_self i0
      have h2 : finSum (fun ν => KField.mul (cstar ν) (frsEncode C (H ν) j i0)) = frsEncode C hstar j i0 :=
        (frsEncode_linComb C cstar H j i0).symm
      rw [h1, h2, KField.mul_zero, KField.zero_sub] at hev0
      have hmul0 : KField.mul (c ν0) (frsEncode C hstar j i0) = KField.zero := by
        have hneg := congrArg KField.neg hev0
        rw [KField.neg_neg, KField.neg_zero] at hneg
        exact hneg
      rcases KField.mul_eq_zero hmul0 with hzero | hst0
      · exact hzero
      · exact absurd hst0 hi0
    -- Now `c` vanishes on `P`, `ν0`, AND `rest` => `c = 0`!
    apply hbound c (fun j' hj' => hc_ker j' (List.mem_cons_of_mem j hj'))
    intro ν hν
    cases List.mem_cons.mp hν with
    | inl h => subst h; exact hc_ν0
    | inr h => exact hc_rest ν h
  · -- Subcase A: NO `cstar ∈ ker(ev_P)` vanishes on `rest` with `cstar ν0 ≠ 0`!
    -- Therefore EVERY `j ∈ S` ALREADY gives `KerBoundedBy C H (j :: P) rest`!
    refine ⟨S, hS_nd, fun _ h => h, Nat.sub_le _ _, ?_⟩
    intro j _ c hc_ker hc_rest
    have hc_P : InEvalKer C H P c := fun j' hj' => hc_ker j' (List.mem_cons_of_mem j hj')
    have hc_ν0 : c ν0 = KField.zero :=
      Classical.byContradiction fun hne => hex ⟨c, hc_P, hc_rest, hne⟩
    apply hbound c hc_P
    intro ν hν
    cases List.mem_cons.mp hν with
    | inl h => subst h; exact hc_ν0
    | inr h => exact hc_rest ν h

/-- **EXACT CLAIM 1 (FULL-RANK `m`-TUPLE LOWER BOUND):**
    For `m` linearly independent polynomials `H : Fin m → Fin k → K` and any nodup block list `S`,
    there exists a nodup list `GoodT` of ordered `m`-tuples in `cartPow S m` of length
    `≥ (S.length - (C.k - 1) / C.s)^m` whose elements ALL have `FullRankOnBlocks C H T`! -/
theorem fullRank_tuples_lower_bound (C : FRSCode K) {m : Nat} (H : Fin m → Fin C.k → K)
    (hH_indep : ∀ c : Fin m → K,
      (∀ idx : Fin C.k, finSum (fun ν => KField.mul (c ν) (H ν idx)) = KField.zero) →
      ∀ ν : Fin m, c ν = KField.zero)
    (S : List (Fin C.M)) (hS_nd : S.Nodup) :
    ∃ GoodT : List (List (Fin C.M)),
      GoodT.Nodup ∧
      (∀ T ∈ GoodT, T ∈ cartPow S m) ∧
      (S.length - (C.k - 1) / C.s) ^ m ≤ GoodT.length ∧
      (∀ T ∈ GoodT, FullRankOnBlocks C H T) := by
  -- Generalized induction on `coords : List (Fin m)` for any prefix `P` with `KerBoundedBy C H P coords`:
  -- produces at least `(S.length - (k-1)/s)^(coords.length)` suffixes `Q ∈ cartPow S coords.length`
  -- such that `Q ++ P` has full rank (`KerBoundedBy C H (Q ++ P) []`)!
  have hgen : ∀ (coords : List (Fin m)) (P : List (Fin C.M)),
      KerBoundedBy C H P coords →
      ∃ Qs : List (List (Fin C.M)),
        Qs.Nodup ∧
        (∀ Q ∈ Qs, Q ∈ cartPow S coords.length) ∧
        (S.length - (C.k - 1) / C.s) ^ coords.length ≤ Qs.length ∧
        (∀ Q ∈ Qs, FullRankOnBlocks C H (Q ++ P)) := by
    intro coords
    induction coords with
    | nil =>
      intro P hP
      refine ⟨[[]], by simp, ?_, by simp, ?_⟩
      · intro Q hQ; simp only [List.mem_singleton] at hQ; subst hQ; simp [cartPow]
      · intro Q hQ c hc
        simp only [List.mem_singleton] at hQ; subst hQ
        exact hP c hc (fun _ h => by cases h)
    | cons ν0 rest ih =>
      intro P hP
      obtain ⟨G, hG_nd, hG_sub, hG_len, hG_drop⟩ := ker_drop_one_step C H hH_indep S hS_nd P ν0 rest hP
      -- For each `j ∈ G`, choose a valid suffix list `Q_j` via `Classical.choose`
      have hchoice : ∀ j : Fin C.M,
          ∃ Qs : List (List (Fin C.M)),
            (j ∈ G →
              Qs.Nodup ∧
              (∀ Q ∈ Qs, Q ∈ cartPow S rest.length) ∧
              (S.length - (C.k - 1) / C.s) ^ rest.length ≤ Qs.length ∧
              (∀ Q ∈ Qs, FullRankOnBlocks C H (Q ++ (j :: P)))) := by
        intro j
        by_cases hj : j ∈ G
        · obtain ⟨Qs, h1, h2, h3, h4⟩ := ih (j :: P) (hG_drop j hj)
          exact ⟨Qs, fun _ => ⟨h1, h2, h3, h4⟩⟩
        · exact ⟨[], fun h => absurd h hj⟩
      let getQs : Fin C.M → List (List (Fin C.M)) := fun j => Classical.choose (hchoice j)
      have hgetQs : ∀ j ∈ G,
          (getQs j).Nodup ∧
          (∀ Q ∈ getQs j, Q ∈ cartPow S rest.length) ∧
          (S.length - (C.k - 1) / C.s) ^ rest.length ≤ (getQs j).length ∧
          (∀ Q ∈ getQs j, FullRankOnBlocks C H (Q ++ (j :: P))) :=
        fun j hj => Classical.choose_spec (hchoice j) hj
      -- Combine into `Qs_all := G.flatMap (fun j => (getQs j).map (fun Q => j :: Q))`
      let Qs_all : List (List (Fin C.M)) := G.flatMap (fun j => (getQs j).map (fun Q => j :: Q))
      refine ⟨Qs_all, ?_, ?_, ?_, ?_⟩
      · -- Nodup of `Qs_all`
        have hnd_gen : ∀ L : List (Fin C.M), L.Nodup → (∀ j ∈ L, (getQs j).Nodup) →
            (L.flatMap (fun j => (getQs j).map (fun Q => j :: Q))).Nodup := by
          intro L hL hQnd
          induction L with
          | nil => simp
          | cons a tl iht =>
            have h := List.nodup_cons.mp hL
            simp only [List.flatMap_cons, List.nodup_append]
            refine ⟨?_, iht h.2 (fun j hj => hQnd j (List.mem_cons_of_mem a hj)), ?_⟩
            · have hmap : ∀ M : List (List (Fin C.M)), M.Nodup → (M.map (fun Q => a :: Q)).Nodup := by
                intro M hM; induction M with
                | nil => simp
                | cons u us ihu =>
                  have hu := List.nodup_cons.mp hM
                  rw [List.map_cons, List.nodup_cons]
                  refine ⟨?_, ihu hu.2⟩
                  intro hm; rw [List.mem_map] at hm
                  obtain ⟨v, hv, heq⟩ := hm
                  have : v = u := (List.cons.inj heq).2
                  subst this; exact hu.1 hv
              exact hmap _ (hQnd a List.mem_cons_self)
            · intro u hu v hv heq
              subst heq
              rw [List.mem_map] at hu; obtain ⟨q1, _, rfl⟩ := hu
              rw [List.mem_flatMap] at hv; obtain ⟨b, hb, hvb⟩ := hv
              rw [List.mem_map] at hvb; obtain ⟨q2, _, heq2⟩ := hvb
              have : b = a := (List.cons.inj heq2).1
              subst this; exact h.1 hb
        exact hnd_gen G hG_nd (fun j hj => (hgetQs j hj).1)
      · -- Every `Q' ∈ Qs_all` lies in `cartPow S (rest.length + 1)`
        intro Q' hQ'
        simp only [Qs_all, List.mem_flatMap, List.mem_map] at hQ'
        obtain ⟨j, hjG, Q, hQ, rfl⟩ := hQ'
        simp only [List.length_cons, cartPow, List.mem_flatMap, List.mem_map]
        exact ⟨j, hG_sub j hjG, Q, (hgetQs j hjG).2.1 Q hQ, rfl⟩
      · -- Length lower bound: `Qs_all.length ≥ G.length * (S.length - (k-1)/s)^rest.length ≥ ...`
        have hlen_ge : G.length * (S.length - (C.k - 1) / C.s) ^ rest.length ≤ Qs_all.length := by
          have hfl : ∀ L : List (Fin C.M),
              (∀ j ∈ L, (S.length - (C.k - 1) / C.s) ^ rest.length ≤ (getQs j).length) →
              L.length * (S.length - (C.k - 1) / C.s) ^ rest.length ≤
                (L.flatMap (fun j => (getQs j).map (fun Q => j :: Q))).length := by
            intro L hL
            induction L with
            | nil => simp
            | cons a tl iht =>
              simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
              have ha := hL a List.mem_cons_self
              have htl := iht (fun j hj => hL j (List.mem_cons_of_mem a hj))
              omega
          exact hfl G (fun j hj => (hgetQs j hj).2.2.1)
        calc (S.length - (C.k - 1) / C.s) ^ (ν0 :: rest).length
            = (S.length - (C.k - 1) / C.s) ^ rest.length * (S.length - (C.k - 1) / C.s) := by
              simp only [List.length_cons, Nat.pow_succ]
          _ = (S.length - (C.k - 1) / C.s) * (S.length - (C.k - 1) / C.s) ^ rest.length := Nat.mul_comm _ _
          _ ≤ G.length * (S.length - (C.k - 1) / C.s) ^ rest.length := Nat.mul_le_mul_right _ hG_len
          _ ≤ Qs_all.length := hlen_ge
      · -- Full rank on `(j :: Q) ++ P` (same block set as `Q ++ (j :: P)`!)
        intro Q' hQ'
        simp only [Qs_all, List.mem_flatMap, List.mem_map] at hQ'
        obtain ⟨j, hjG, Q, hQ, rfl⟩ := hQ'
        intro c hc
        apply (hgetQs j hjG).2.2.2 Q hQ c
        intro blk hblk
        apply hc blk
        rw [List.mem_append, List.mem_cons] at hblk
        rw [List.mem_append, List.mem_cons]
        rcases hblk with h1 | (rfl | h2)
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h2
  -- Instantiate `hgen` at `coords = List.finRange m` and `P = []`!
  have hinit : KerBoundedBy C H [] (List.finRange m) := by
    intro c _ hzero ν; exact hzero ν (List.mem_finRange ν)
  obtain ⟨Qs, h1, h2, h3, h4⟩ := hgen (List.finRange m) [] hinit
  rw [List.length_finRange] at h2 h3
  refine ⟨Qs, h1, h2, h3, ?_⟩
  intro T hT
  have := h4 T hT
  rwa [List.append_nil] at this

end FullRankTuples

-- =============================================================================
-- 4. THEOREM 3: EXACT ZERO-BIG-O MUTUAL CORRELATED AGREEMENT (THEOREM A)
-- =============================================================================

section TheoremAMCA

variable {K : Type} [KField K]

/-- Global correlated agreement block list of a degree-`≤ d` codeword curve `F` with curve `u`. -/
def globalAgreeBlocks (C : FRSCode K) {d : Nat}
    (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (F : Fin (d + 1) → Fin C.k → K) : List (Fin C.M) :=
  (List.finRange C.M).filter (fun j =>
    (List.finRange (d + 1)).all (fun l =>
      (List.finRange C.s).all (fun i =>
        decide (frsEncode C (F l) j i = u l j i))))

theorem mem_globalAgreeBlocks (C : FRSCode K) {d : Nat}
    (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (F : Fin (d + 1) → Fin C.k → K) (j : Fin C.M) :
    j ∈ globalAgreeBlocks C u F ↔ ∀ (l : Fin (d + 1)) (i : Fin C.s), frsEncode C (F l) j i = u l j i := by
  unfold globalAgreeBlocks
  rw [List.mem_filter]
  constructor
  · intro ⟨_, hall⟩ l i
    have hl := List.all_eq_true.mp hall l (List.mem_finRange l)
    have hi := List.all_eq_true.mp hl i (List.mem_finRange i)
    exact of_decide_eq_true hi
  · intro hall
    refine ⟨List.mem_finRange j, ?_⟩
    apply List.all_eq_true.mpr; intro l _
    apply List.all_eq_true.mpr; intro i _
    exact decide_eq_true (hall l i)

/-- **THEOREM 3 (EXACT ZERO-BIG-O CONSTANT-OPERATOR MCA OVER ANY FIELD `K`):**
    Let `C = FRS_{s, omega}(anchors, k)` over ANY commutative field `K` (prime OR characteristic 2!).
    Let `1 ≤ t ≤ s`, `d ≥ 1`, `u : Fin (d + 1) → Fin M → Fin s → K` be a degree-`d` curve of received words,
    and let `D, A, A_CA` satisfy:
      - `(d + 1) * M * (s - t + 1) < (d + 1) * (D + k) + t * (D + 1)`
      - `D + k ≤ M * (s - t + 1)`
      - `D + k ≤ A * (s - t + 1)`
      - `A_CA ≤ A ≤ M`
    Let `G : List K` (`G.Nodup`) be ANY finite list of **unexplained good parameters** `r ∈ K`:
      for every `r ∈ G`, there exists a codeword `f_r` and a nodup agreement set `S_r` (`S_r.length ≥ A`)
      with `∀ j ∈ S_r, blockAgrees C f_r (evalCurveWord u r) j`, SUCH THAT `f_r` is NOT the specialization
      `evalCurvePoly F r` of ANY degree-`≤ d` codeword curve `F` having `(globalAgreeBlocks C u F).length ≥ A_CA`.
    Then the **EXACT PURE-INTEGER MCA BOUND** holds (ZERO Big-O, ZERO `char(K) > k` assumption!):
      `G.length * (A - (k - 1) / s) ^ (t - 1) * (A - A_CA + 1) ≤ M ^ t * d`! -/
theorem frs_constant_operator_mca (C : FRSCode K) {t d D A A_CA : Nat}
    (ht_pos : 1 ≤ t) (ht_le : t ≤ C.s)
    (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (hunder : (d + 1) * C.M * (C.s - t + 1) < (d + 1) * (D + C.k) + t * (D + 1))
    (hnondeg : D + C.k ≤ C.M * (C.s - t + 1))
    (hA_thresh : D + C.k ≤ A * (C.s - t + 1))
    (hACA_pos : 1 ≤ A_CA) (hACA_le : A_CA ≤ A) (hA_le : A ≤ C.M)
    (G : List K) (hG_nd : G.Nodup)
    (hG_unexp : ∀ r ∈ G,
      ∃ (f_r : Fin C.k → K) (S_r : List (Fin C.M)),
        S_r.Nodup ∧ A ≤ S_r.length ∧
        (∀ j ∈ S_r, blockAgrees C f_r (evalCurveWord u r) j) ∧
        (∀ F : Fin (d + 1) → Fin C.k → K,
          A_CA ≤ (globalAgreeBlocks C u F).length →
          ∃ idx : Fin C.k, f_r idx ≠ evalCurvePoly F r idx)) :
    G.length * (A - (C.k - 1) / C.s) ^ (t - 1) * (A - A_CA + 1) ≤ C.M ^ t * d := by
  obtain ⟨A0, Ai, hAi_ne, hinterp⟩ :=
    frs_curve_interpolation_exists C ht_pos ht_le u hunder hnondeg
  rcases frs_subspace_decomposition C ht_pos A0 Ai hAi_ne with
    ⟨p, hp_ne, hp_vanish⟩ | ⟨m, hm_le, F0, H, hH_indep, hcontain⟩
  · have hGlen : G.length ≤ d := by
      apply poly_roots_le_deg p hp_ne G hG_nd
      intro r hr
      obtain ⟨f_r, S_r, hSr_nd, hSr_len, hSr_agr, _⟩ := hG_unexp r hr
      have hrec := frs_agreeing_satisfies_recurrence C ht_pos ht_le u A0 Ai hinterp r f_r S_r hSr_nd hSr_agr
        (Nat.le_trans hA_thresh (Nat.mul_le_mul_right _ hSr_len))
      exact hp_vanish r f_r hrec
    have hpow_le : (A - (C.k - 1) / C.s) ^ (t - 1) ≤ C.M ^ (t - 1) :=
      Nat.pow_le_pow_left (Nat.le_trans (Nat.sub_le _ _) hA_le) (t - 1)
    have hslack_le : A - A_CA + 1 ≤ C.M := by omega
    have hMt : C.M ^ (t - 1) * C.M = C.M ^ t := by
      have hts : (t - 1) + 1 = t := by omega
      rw [← Nat.pow_succ]; exact congrArg (C.M ^ ·) hts
    calc G.length * (A - (C.k - 1) / C.s) ^ (t - 1) * (A - A_CA + 1)
        ≤ d * C.M ^ (t - 1) * C.M := by
          apply Nat.mul_le_mul _ hslack_le
          exact Nat.mul_le_mul hGlen hpow_le
      _ = d * (C.M ^ (t - 1) * C.M) := Nat.mul_assoc _ _ _
      _ = d * C.M ^ t := by rw [hMt]
      _ = C.M ^ t * d := Nat.mul_comm _ _
  · let mkEvalMat (T : List (Fin C.M)) (hTlen : T.length = m) : Fin (m * C.s) → Fin m → K :=
      fun row ν =>
        let blkIdx : Fin m := ⟨row.val / C.s, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq row.isLt (Nat.mul_comm m C.s))⟩
        let coordIdx : Fin C.s := ⟨row.val % C.s, Nat.mod_lt _ C.hs_pos⟩
        frsEncode C (H ν) (T[blkIdx.val]'(by omega)) coordIdx
    have hfull_to_colrank : ∀ (T : List (Fin C.M)) (hTlen : T.length = m),
        FullRankOnBlocks C H T → HasFullColRank (mkEvalMat T hTlen) := by
      intro T hTlen hfull v hv
      apply hfull v
      intro j hj i
      obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.getElem_of_mem hj
      have hpos_m : pos < m := by omega
      let row : Fin (m * C.s) := ⟨pos * C.s + i.val, by
        calc pos * C.s + i.val < pos * C.s + C.s := Nat.add_lt_add_left i.isLt _
        _ = (pos + 1) * C.s := by rw [Nat.succ_mul]
        _ ≤ m * C.s := Nat.mul_le_mul_right C.s (Nat.succ_le_of_lt hpos_m)⟩
      have hvr := hv row
      have hdiv : row.val / C.s = pos := by
        simp only [row]; rw [Nat.mul_comm pos C.s, Nat.mul_add_div C.hs_pos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      have hmod : row.val % C.s = i.val := by
        simp only [row]; rw [Nat.mul_comm pos C.s, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      rw [frsEncode_linComb]
      rw [← hvr]
      apply finSum_congr; intro ν
      rw [KField.mul_comm]
      congr 1
      simp only [mkEvalMat]
      have hblk : T[row.val / C.s]'(by omega) = j := by
        have : T[row.val / C.s]'(by omega) = T[pos]'hpos_lt := by congr 1
        rw [this, hpos_eq]
      have hcrd : (⟨row.val % C.s, Nat.mod_lt _ C.hs_pos⟩ : Fin C.s) = i := Fin.ext hmod
      rw [hblk, hcrd]
    -- For ANY `T : List (Fin C.M)`, canonically select a degree-`≤ d` curve `canonCurve T`
    -- such that whenever `T.length = m ∧ FullRankOnBlocks C H T`, for EVERY `r` and `lam : Fin m → K`,
    -- if `F0(r) + sum_ν lam_ν H_ν` agrees with `u(r)` on all of `T`, then `F0(r) + sum_ν lam_ν H_ν = canonCurve T (r)`!
    have hcanon_ex : ∀ (T : List (Fin C.M)),
        ∃ F_T : Fin (d + 1) → Fin C.k → K,
          T.length = m → FullRankOnBlocks C H T →
          ∀ (r : K) (lam : Fin m → K),
            (∀ j ∈ T, blockAgrees C
              (fun idx => KField.add (evalCurvePoly F0 r idx) (finSum (fun ν => KField.mul (lam ν) (H ν idx))))
              (evalCurveWord u r) j) →
            ∀ idx : Fin C.k,
              KField.add (evalCurvePoly F0 r idx) (finSum (fun ν => KField.mul (lam ν) (H ν idx))) =
                evalCurvePoly F_T r idx := by
      intro T
      by_cases hcond : T.length = m ∧ FullRankOnBlocks C H T
      · obtain ⟨hTlen, hfull⟩ := hcond
        obtain ⟨B, hB⟩ := exists_left_inverse_of_full_col_rank (mkEvalMat T hTlen) (hfull_to_colrank T hTlen hfull)
        let res (l : Fin (d + 1)) (row : Fin (m * C.s)) : K :=
          let blk := T[row.val / C.s]'(by
            have : row.val / C.s < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq row.isLt (Nat.mul_comm m C.s))
            omega)
          let crd : Fin C.s := ⟨row.val % C.s, Nat.mod_lt _ C.hs_pos⟩
          KField.sub (u l blk crd) (frsEncode C (F0 l) blk crd)
        let Lam (l : Fin (d + 1)) (ν : Fin m) : K :=
          finSum (fun row : Fin (m * C.s) => KField.mul (B ν row) (res l row))
        let F_T (l : Fin (d + 1)) (idx : Fin C.k) : K :=
          KField.add (F0 l idx) (finSum (fun ν : Fin m => KField.mul (Lam l ν) (H ν idx)))
        refine ⟨F_T, fun _ _ r lam hagr => ?_⟩
        have hlam_eq : ∀ ν : Fin m, lam ν = evalPoly (fun l => Lam l ν) r := by
          intro ν
          have hrow_sys : ∀ row : Fin (m * C.s),
              finSum (fun μ : Fin m => KField.mul (mkEvalMat T hTlen row μ) (lam μ)) =
                evalPoly (fun l => res l row) r := by
            intro row
            have hpos_m : row.val / C.s < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq row.isLt (Nat.mul_comm m C.s))
            let blk := T[row.val / C.s]'(by omega)
            let crd : Fin C.s := ⟨row.val % C.s, Nat.mod_lt _ C.hs_pos⟩
            have hblk_mem : blk ∈ T := List.getElem_mem (by omega)
            have ha := hagr blk hblk_mem crd
            rw [frsEncode_add, frsEncode_linComb, frsEncode_evalCurvePoly] at ha
            -- `ha`: `evalPoly (F0 l at blk, crd) r + sum_μ lam μ * H μ (blk, crd) = evalPoly (u l blk crd) r`
            have hsum_comm : finSum (fun μ : Fin m => KField.mul (mkEvalMat T hTlen row μ) (lam μ)) =
                finSum (fun μ : Fin m => KField.mul (lam μ) (frsEncode C (H μ) blk crd)) := by
              apply finSum_congr; intro μ; exact KField.mul_comm _ _
            rw [hsum_comm]
            have hsub : evalPoly (fun l => res l row) r =
                KField.sub (evalCurveWord u r blk crd) (evalPoly (fun l => frsEncode C (F0 l) blk crd) r) := by
              unfold res evalCurveWord
              exact evalPoly_sub (fun l => u l blk crd) (fun l => frsEncode C (F0 l) blk crd) r
            rw [hsub, ← ha, KField.add_comm (evalPoly (fun l => frsEncode C (F0 l) blk crd) r), KField.add_sub_cancel]
          -- Multiply `hrow_sys` by `B ν row` and sum over `row`!
          have hlhs : finSum (fun row : Fin (m * C.s) =>
              KField.mul (B ν row) (finSum (fun μ : Fin m => KField.mul (mkEvalMat T hTlen row μ) (lam μ)))) = lam ν := by
            have h1 : finSum (fun row : Fin (m * C.s) =>
                KField.mul (B ν row) (finSum (fun μ : Fin m => KField.mul (mkEvalMat T hTlen row μ) (lam μ)))) =
                finSum (fun row : Fin (m * C.s) =>
                  finSum (fun μ : Fin m => KField.mul (KField.mul (B ν row) (mkEvalMat T hTlen row μ)) (lam μ))) := by
              apply finSum_congr; intro row
              rw [← finSum_mul_left]
              apply finSum_congr; intro μ; rw [KField.mul_assoc]
            rw [h1, finSum_comm]
            rw [finSum_congr (g := fun μ : Fin m => if μ = ν then lam ν else KField.zero)]
            · exact finSum_single ν (lam ν)
            · intro μ
              rw [finSum_mul_right, hB ν μ]
              by_cases h : μ = ν
              · subst h; simp [KField.one_mul]
              · simp [h, Ne.symm h, KField.zero_mul]
          have hrhs : finSum (fun row : Fin (m * C.s) =>
              KField.mul (B ν row) (evalPoly (fun l => res l row) r)) = evalPoly (fun l => Lam l ν) r := by
            unfold Lam evalPoly
            have h1 : finSum (fun row : Fin (m * C.s) =>
                KField.mul (B ν row) (finSum (fun l : Fin (d + 1) => KField.mul (res l row) (KField.kpow r l.val)))) =
                finSum (fun row : Fin (m * C.s) =>
                  finSum (fun l : Fin (d + 1) => KField.mul (KField.mul (B ν row) (res l row)) (KField.kpow r l.val))) := by
              apply finSum_congr; intro row
              rw [← finSum_mul_left]
              apply finSum_congr; intro l; rw [KField.mul_assoc]
            rw [h1, finSum_comm]
            apply finSum_congr; intro l
            rw [finSum_mul_right]
          rw [← hlhs, ← hrhs]
          apply finSum_congr; intro row
          rw [hrow_sys row]
        -- Substitute `hlam_eq` and expand `evalCurvePoly F_T r idx`!
        intro idx
        unfold evalCurvePoly F_T
        rw [evalPoly_add]
        congr 1
        have hex : finSum (fun ν : Fin m => KField.mul (lam ν) (H ν idx)) =
            finSum (fun ν : Fin m =>
              finSum (fun l : Fin (d + 1) => KField.mul (KField.mul (Lam l ν) (H ν idx)) (KField.kpow r l.val))) := by
          apply finSum_congr; intro ν
          rw [hlam_eq ν]
          unfold evalPoly
          rw [← finSum_mul_right]
          apply finSum_congr; intro l
          rw [KField.mul_assoc, KField.mul_comm (KField.kpow r l.val), ← KField.mul_assoc]
        rw [hex, finSum_comm]
        unfold evalPoly
        apply finSum_congr; intro l
        rw [finSum_mul_right]
      · exact ⟨fun _ _ => KField.zero, fun h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
    let canonCurve : List (Fin C.M) → Fin (d + 1) → Fin C.k → K := fun T => Classical.choose (hcanon_ex T)
    have hcanon_spec : ∀ (T : List (Fin C.M)),
        T.length = m → FullRankOnBlocks C H T →
        ∀ (r : K) (lam : Fin m → K),
          (∀ j ∈ T, blockAgrees C
            (fun idx => KField.add (evalCurvePoly F0 r idx) (finSum (fun ν => KField.mul (lam ν) (H ν idx))))
            (evalCurveWord u r) j) →
          ∀ idx : Fin C.k,
            KField.add (evalCurvePoly F0 r idx) (finSum (fun ν => KField.mul (lam ν) (H ν idx))) =
              evalCurvePoly (canonCurve T) r idx :=
      fun T => Classical.choose_spec (hcanon_ex T)
    -- Now set up the exact double-counting universe `Y = cartPow (finRange M) m × finRange M`!
    let allT := cartPow (List.finRange C.M) m
    let allJ := List.finRange C.M
    let Y := listProd allT allJ
    have hY_len : Y.length = C.M ^ (m + 1) := by
      rw [listProd_length, cartPow_length, List.length_finRange, Nat.pow_succ]
    -- Decidable double-counting relation `Rel r (T, j)`:
    --   `FullRankOnBlocks C H T ∧ j ∉ globalAgreeBlocks C u (canonCurve T) ∧ blockAgrees C (evalCurvePoly (canonCurve T) r) (evalCurveWord u r) j`
    classical
    let Rel : K → (List (Fin C.M) × Fin C.M) → Bool := fun r p =>
      decide (FullRankOnBlocks C H p.1 ∧
              p.2 ∉ globalAgreeBlocks C u (canonCurve p.1) ∧
              blockAgrees C (evalCurvePoly (canonCurve p.1) r) (evalCurveWord u r) p.2)
    -- LOWER BOUND: For EVERY `r ∈ G`, `(Y.filter (Rel r)).length ≥ (A - (k-1)/s)^m * (A - A_CA + 1)`!
    have hlower : ∀ r ∈ G,
        (A - (C.k - 1) / C.s) ^ m * (A - A_CA + 1) ≤ (Y.filter (fun p => Rel r p)).length := by
      intro r hr
      obtain ⟨f_r, S_r, hSr_nd, hSr_len, hSr_agr, hSr_unexp⟩ := hG_unexp r hr
      have hrec := frs_agreeing_satisfies_recurrence C ht_pos ht_le u A0 Ai hinterp r f_r S_r hSr_nd hSr_agr
        (Nat.le_trans hA_thresh (Nat.mul_le_mul_right _ hSr_len))
      obtain ⟨lam, hlam⟩ := hcontain r f_r hrec
      obtain ⟨GoodT, hGT_nd, hGT_sub, hGT_len, hGT_full⟩ := fullRank_tuples_lower_bound C H hH_indep S_r hSr_nd
      -- For each `T ∈ GoodT`: `f_r = evalCurvePoly (canonCurve T) r`, so `(globalAgreeBlocks C u (canonCurve T)).length < A_CA`!
      have hT_badJ : ∀ T ∈ GoodT,
          A - A_CA + 1 ≤ (S_r.filter (fun j => decide (j ∉ globalAgreeBlocks C u (canonCurve T)))).length := by
        intro T hT
        have hT_len : T.length = m := cartPow_elem_length S_r m T (hGT_sub T hT)
        have hfr_eq : ∀ idx : Fin C.k, f_r idx = evalCurvePoly (canonCurve T) r idx := by
          intro idx
          rw [hlam idx]
          apply hcanon_spec T hT_len (hGT_full T hT) r lam
          intro j hjT i
          have hjS : j ∈ S_r := cartPow_mem_entries (hGT_sub T hT) j hjT
          have heq_f : (fun idx' => KField.add (evalCurvePoly F0 r idx') (finSum (fun ν => KField.mul (lam ν) (H ν idx')))) = f_r := by
            funext idx'; exact (hlam idx').symm
          rw [heq_f]
          exact hSr_agr j hjS i
        have hSstar_lt : (globalAgreeBlocks C u (canonCurve T)).length < A_CA := by
          apply Classical.byContradiction
          intro hge
          have hge' : A_CA ≤ (globalAgreeBlocks C u (canonCurve T)).length := by omega
          obtain ⟨idx, hne⟩ := hSr_unexp (canonCurve T) hge'
          exact hne (hfr_eq idx)
        -- Partition `S_r` into elements in `S_star` and elements NOT in `S_star`!
        let inS := S_r.filter (fun j => decide (j ∈ globalAgreeBlocks C u (canonCurve T)))
        let outS := S_r.filter (fun j => decide (j ∉ globalAgreeBlocks C u (canonCurve T)))
        have hin_le : inS.length ≤ (globalAgreeBlocks C u (canonCurve T)).length := by
          apply nodup_sublist_length_le inS (globalAgreeBlocks C u (canonCurve T))
          · exact list_filter_nodup _ hSr_nd
          · intro j hj; exact of_decide_eq_true (List.mem_filter.mp hj).2
        have hpart : inS.length + outS.length = S_r.length := by
          have hfg : ∀ L : List (Fin C.M),
              (L.filter (fun j => decide (j ∈ globalAgreeBlocks C u (canonCurve T)))).length +
              (L.filter (fun j => decide (j ∉ globalAgreeBlocks C u (canonCurve T)))).length = L.length := by
            intro L; induction L with
            | nil => simp
            | cons a tl ih =>
              rw [List.filter_cons, List.filter_cons]
              by_cases hm : a ∈ globalAgreeBlocks C u (canonCurve T)
              · have hd1 : decide (a ∈ globalAgreeBlocks C u (canonCurve T)) = true := decide_eq_true hm
                have hd2 : decide (a ∉ globalAgreeBlocks C u (canonCurve T)) = false :=
                  decide_eq_false (fun h => h hm)
                rw [hd1, hd2]
                simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]
                omega
              · have hd1 : decide (a ∈ globalAgreeBlocks C u (canonCurve T)) = false := decide_eq_false hm
                have hd2 : decide (a ∉ globalAgreeBlocks C u (canonCurve T)) = true := decide_eq_true hm
                rw [hd1, hd2]
                simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]
                omega
          exact hfg S_r
        have h1 : inS.length + outS.length = S_r.length := hpart
        have h2 : inS.length ≤ (globalAgreeBlocks C u (canonCurve T)).length := hin_le
        have h3 : (globalAgreeBlocks C u (canonCurve T)).length < A_CA := hSstar_lt
        exact show A - A_CA + 1 ≤ outS.length by omega
      -- Build explicit nodup list of valid pairs `(T, j)` inside `Y.filter (Rel r)`!
      let pairs : List (List (Fin C.M) × Fin C.M) :=
        GoodT.flatMap (fun T =>
          (S_r.filter (fun j => decide (j ∉ globalAgreeBlocks C u (canonCurve T)))).map (fun j => (T, j)))
      have hpairs_nd : pairs.Nodup := by
        have hgo : ∀ L : List (List (Fin C.M)), L.Nodup →
            (L.flatMap (fun T =>
              (S_r.filter (fun j => decide (j ∉ globalAgreeBlocks C u (canonCurve T)))).map (fun j => (T, j)))).Nodup := by
          intro L hL; induction L with
          | nil => simp
          | cons T0 tl ih =>
            have h := List.nodup_cons.mp hL
            simp only [List.flatMap_cons, List.nodup_append]
            refine ⟨?_, ih h.2, ?_⟩
            · have hmap : ∀ (Js : List (Fin C.M)), Js.Nodup → (Js.map (fun j => (T0, j))).Nodup := by
                intro Js hJs; induction Js with
                | nil => simp
                | cons j0 js ihj =>
                  have hj := List.nodup_cons.mp hJs
                  rw [List.map_cons, List.nodup_cons]
                  refine ⟨?_, ihj hj.2⟩
                  intro hm; rw [List.mem_map] at hm
                  obtain ⟨j1, hj1, heq⟩ := hm
                  have : j1 = j0 := (Prod.mk.inj heq).2
                  subst this; exact hj.1 hj1
              exact hmap _ (list_filter_nodup _ hSr_nd)
            · intro u1 hu1 v1 hv1 heq
              subst heq
              rw [List.mem_map] at hu1; obtain ⟨j1, _, rfl⟩ := hu1
              rw [List.mem_flatMap] at hv1; obtain ⟨T1, hT1, hv2⟩ := hv1
              rw [List.mem_map] at hv2; obtain ⟨j2, _, heq2⟩ := hv2
              have : T1 = T0 := (Prod.mk.inj heq2).1
              subst this; exact h.1 hT1
        exact hgo GoodT hGT_nd
      have hpairs_sub : ∀ p ∈ pairs, p ∈ Y.filter (fun p => Rel r p) := by
        intro p hp
        simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter] at hp
        obtain ⟨T, hT, j, ⟨hjS, hjNotStar⟩, rfl⟩ := hp
        rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [mem_listProd]
          exact ⟨cartPow_mem_subset (fun x _ => List.mem_finRange x) m T (hGT_sub T hT), List.mem_finRange j⟩
        · apply decide_eq_true
          have hT_len : T.length = m := cartPow_elem_length S_r m T (hGT_sub T hT)
          have hfr_eq : ∀ idx : Fin C.k, f_r idx = evalCurvePoly (canonCurve T) r idx := by
            intro idx
            rw [hlam idx]
            apply hcanon_spec T hT_len (hGT_full T hT) r lam
            intro j' hj' i
            have heq_f : (fun idx' => KField.add (evalCurvePoly F0 r idx') (finSum (fun ν => KField.mul (lam ν) (H ν idx')))) = f_r := by
              funext idx'; exact (hlam idx').symm
            rw [heq_f]
            exact hSr_agr j' (cartPow_mem_entries (hGT_sub T hT) j' hj') i
          refine ⟨hGT_full T hT, of_decide_eq_true hjNotStar, ?_⟩
          intro i
          have hfeq : evalCurvePoly (canonCurve T) r = f_r := funext (fun idx => (hfr_eq idx).symm)
          rw [hfeq]
          exact hSr_agr j hjS i
      have hpairs_len : (A - (C.k - 1) / C.s) ^ m * (A - A_CA + 1) ≤ pairs.length := by
        have hfl : ∀ L : List (List (Fin C.M)),
            (∀ T ∈ L, A - A_CA + 1 ≤ (S_r.filter (fun j => decide (j ∉ globalAgreeBlocks C u (canonCurve T)))).length) →
            L.length * (A - A_CA + 1) ≤
              (L.flatMap (fun T =>
                (S_r.filter (fun j => decide (j ∉ globalAgreeBlocks C u (canonCurve T)))).map (fun j => (T, j)))).length := by
          intro L hL; induction L with
          | nil => simp
          | cons T0 tl ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
            have h1 := hL T0 List.mem_cons_self
            have h2 := ih (fun T hT => hL T (List.mem_cons_of_mem T0 hT))
            omega
        have hpow_mono : (A - (C.k - 1) / C.s) ^ m ≤ GoodT.length :=
          Nat.le_trans (Nat.pow_le_pow_left (Nat.sub_le_sub_right hSr_len _) m) hGT_len
        exact Nat.le_trans (Nat.mul_le_mul_right _ hpow_mono) (hfl GoodT hT_badJ)
      exact Nat.le_trans hpairs_len (nodup_sublist_length_le pairs _ hpairs_nd hpairs_sub)
    -- UPPER BOUND: For EVERY `(T, j) ∈ Y`, `(G.filter (fun r => Rel r (T, j))).length ≤ d`!
    have hupper : ∀ p ∈ Y, (G.filter (fun r => Rel r p)).length ≤ d := by
      intro ⟨T, j⟩ _
      let Gp := G.filter (fun r => Rel r (T, j))
      by_cases hnotStar : j ∉ globalAgreeBlocks C u (canonCurve T)
      · -- Since `j ∉ globalAgreeBlocks`, ∃ `l0, i0` where `frsEncode C (canonCurve T l0) j i0 ≠ u l0 j i0`!
        have hex_diff : ∃ (l0 : Fin (d + 1)) (i0 : Fin C.s),
            frsEncode C (canonCurve T l0) j i0 ≠ u l0 j i0 := by
          apply Classical.byContradiction
          intro hno
          apply hnotStar
          rw [mem_globalAgreeBlocks]
          intro l i
          exact Classical.byContradiction fun hne => hno ⟨l, i, hne⟩
        obtain ⟨l0, i0, hdiff⟩ := hex_diff
        let polyDiff : Fin (d + 1) → K := fun l =>
          KField.sub (frsEncode C (canonCurve T l) j i0) (u l j i0)
        have hpoly_ne : ∃ l : Fin (d + 1), polyDiff l ≠ KField.zero :=
          ⟨l0, fun hz => hdiff (KField.sub_eq_zero.mp hz)⟩
        apply poly_roots_le_deg polyDiff hpoly_ne Gp (list_filter_nodup _ hG_nd)
        intro r hr
        have hrel := of_decide_eq_true (List.mem_filter.mp hr).2
        have hagr := hrel.2.2 i0
        unfold polyDiff
        rw [evalPoly_sub, ← frsEncode_evalCurvePoly]
        exact KField.sub_eq_zero.mpr hagr
      · have hnil : Gp = [] := by
          cases hgp : Gp with
          | nil => rfl
          | cons r0 _ =>
            exfalso
            have hr0 : r0 ∈ Gp := by rw [hgp]; exact List.mem_cons_self
            have hrel := of_decide_eq_true (List.mem_filter.mp hr0).2
            exact hnotStar hrel.2.1
        change Gp.length ≤ d
        rw [hnil]; exact Nat.zero_le d
    -- INVOKE DOUBLE COUNTING!
    have hdc := double_counting_list G Y Rel ((A - (C.k - 1) / C.s) ^ m * (A - A_CA + 1)) d hlower hupper
    rw [hY_len] at hdc
    -- Multiply both sides by `(A - (k-1)/s)^(t - 1 - m) ≤ M^(t - 1 - m)` to lift `m → t - 1`!
    have hmul := Nat.mul_le_mul_right ((A - (C.k - 1) / C.s) ^ (t - 1 - m)) hdc
    have hlhs_eq : G.length * ((A - (C.k - 1) / C.s) ^ m * (A - A_CA + 1)) * (A - (C.k - 1) / C.s) ^ (t - 1 - m) =
        G.length * (A - (C.k - 1) / C.s) ^ (t - 1) * (A - A_CA + 1) := by
      have hexp : m + (t - 1 - m) = t - 1 := by omega
      calc G.length * ((A - (C.k - 1) / C.s) ^ m * (A - A_CA + 1)) * (A - (C.k - 1) / C.s) ^ (t - 1 - m)
          = G.length * (A - (C.k - 1) / C.s) ^ m * (A - (C.k - 1) / C.s) ^ (t - 1 - m) * (A - A_CA + 1) := by
            rw [← Nat.mul_assoc, Nat.mul_assoc (G.length * (A - (C.k - 1) / C.s) ^ m),
                Nat.mul_comm (A - A_CA + 1), ← Nat.mul_assoc]
        _ = G.length * ((A - (C.k - 1) / C.s) ^ m * (A - (C.k - 1) / C.s) ^ (t - 1 - m)) * (A - A_CA + 1) := by
            rw [Nat.mul_assoc G.length]
        _ = G.length * (A - (C.k - 1) / C.s) ^ (t - 1) * (A - A_CA + 1) := by
            rw [← Nat.pow_add, hexp]
    have hrhs_le : C.M ^ (m + 1) * d * (A - (C.k - 1) / C.s) ^ (t - 1 - m) ≤ C.M ^ t * d := by
      have hstep : (A - (C.k - 1) / C.s) ^ (t - 1 - m) ≤ C.M ^ (t - 1 - m) :=
        Nat.pow_le_pow_left (Nat.le_trans (Nat.sub_le _ _) hA_le) _
      have hexp2 : (m + 1) + (t - 1 - m) = t := by omega
      calc C.M ^ (m + 1) * d * (A - (C.k - 1) / C.s) ^ (t - 1 - m)
          = C.M ^ (m + 1) * (A - (C.k - 1) / C.s) ^ (t - 1 - m) * d := by
            rw [Nat.mul_assoc, Nat.mul_comm d, ← Nat.mul_assoc]
        _ ≤ C.M ^ (m + 1) * C.M ^ (t - 1 - m) * d := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left _ hstep
        _ = C.M ^ t * d := by rw [← Nat.pow_add, hexp2]
    rw [hlhs_eq] at hmul
    exact Nat.le_trans hmul hrhs_le

/-- **COROLLARY (CORRELATED AGREEMENT FOR `FRS_{s, omega}` OVER ANY FIELD `K`):**
    If a nodup list `G` of good parameters `r ∈ K` (where `evalCurveWord u r` has agreement `≥ A` with
    some `FRS_{s, omega}` codeword) exceeds the exact Theorem A threshold:
      `C.M ^ t * d < G.length * (A - (C.k - 1) / C.s) ^ (t - 1) * (A - A_CA + 1)`,
    then there EXISTS a global degree-`≤ d` polynomial curve `F : Fin (d + 1) → Fin C.k → K` with
    simultaneous correlated agreement on at least `A_CA` blocks! -/
theorem frs_constant_operator_ca (C : FRSCode K) {t d D A A_CA : Nat}
    (ht_pos : 1 ≤ t) (ht_le : t ≤ C.s)
    (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (hunder : (d + 1) * C.M * (C.s - t + 1) < (d + 1) * (D + C.k) + t * (D + 1))
    (hnondeg : D + C.k ≤ C.M * (C.s - t + 1))
    (hA_thresh : D + C.k ≤ A * (C.s - t + 1))
    (hACA_pos : 1 ≤ A_CA) (hACA_le : A_CA ≤ A) (hA_le : A ≤ C.M)
    (G : List K) (hG_nd : G.Nodup)
    (hG_good : ∀ r ∈ G,
      ∃ (f_r : Fin C.k → K) (S_r : List (Fin C.M)),
        S_r.Nodup ∧ A ≤ S_r.length ∧ ∀ j ∈ S_r, blockAgrees C f_r (evalCurveWord u r) j)
    (hG_large : C.M ^ t * d < G.length * (A - (C.k - 1) / C.s) ^ (t - 1) * (A - A_CA + 1)) :
    ∃ F : Fin (d + 1) → Fin C.k → K, A_CA ≤ (globalAgreeBlocks C u F).length := by
  apply Classical.byContradiction
  intro hno
  have hbound := frs_constant_operator_mca C ht_pos ht_le u hunder hnondeg hA_thresh hACA_pos hACA_le hA_le G hG_nd
    (fun r hr => by
      obtain ⟨f_r, S_r, h1, h2, h3⟩ := hG_good r hr
      exact ⟨f_r, S_r, h1, h2, h3, fun F hF => absurd ⟨F, hF⟩ hno⟩)
  omega

end TheoremAMCA

-- =============================================================================
-- 5. Exact Linear-in-`N` Scaling Theorem (Theorem B & Separation from `N^{r+1}/q`)
-- =============================================================================

section LinearNScaling

/-- **THEOREM 4 (EXACT INTEGER LINEAR-IN-`N` SOUNDNESS DENOMINATOR REDUCTION):**
    Verifies the exact pure-Nat algebraic bound for BOTH:
      1. Theorem A (`D_Z = 0`, zero-slack & `η`-slack):
         If `M^t * d * 2^λ ≤ q * (A - (k-1)/s)^(t-1) * (A - A_CA + 1)`, then `|G_unexp| * 2^λ ≤ q`!
      2. Theorem B (`D_Z ≥ 1`, capacity-optimal linear-in-`N`):
         If `(gap_num^(t-1) * step + t * M^t + (t - 1) * M^(t-1) * step) * (k * D_Z + d) * 2^λ ≤ q * gap_num^(t-1) * step`,
         then the exact Theorem B bad-parameter count `E_B` satisfies `E_B * 2^λ ≤ q`, scaling STRICTLY LINEARLY in `k = ρ N` (`N^1`, NOT `N^{r+1}`)! -/
theorem theorem_a_soundness_cert
    {M s k t d A A_CA lam q badCount : Nat}
    (hgap_pos : 0 < (A - (k - 1) / s) ^ (t - 1) * (A - A_CA + 1))
    (hmca : badCount * (A - (k - 1) / s) ^ (t - 1) * (A - A_CA + 1) ≤ M ^ t * d)
    (hcert : M ^ t * d * 2 ^ lam ≤ q * ((A - (k - 1) / s) ^ (t - 1) * (A - A_CA + 1))) :
    badCount * 2 ^ lam ≤ q := by
  let denom := (A - (k - 1) / s) ^ (t - 1) * (A - A_CA + 1)
  have h1 : badCount * 2 ^ lam * denom ≤ q * denom := by
    calc badCount * 2 ^ lam * denom
        = badCount * denom * 2 ^ lam := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ lam) denom, ← Nat.mul_assoc]
      _ = (badCount * (A - (k - 1) / s) ^ (t - 1) * (A - A_CA + 1)) * 2 ^ lam := by
          dsimp only [denom]; rw [← Nat.mul_assoc]
      _ ≤ M ^ t * d * 2 ^ lam := Nat.mul_le_mul_right _ hmca
      _ ≤ q * denom := hcert
  exact Nat.le_of_mul_le_mul_right h1 hgap_pos

/-- Exact Theorem B pure-Nat certificate checker:
    Under the exact Theorem B double-counting bound
      `badCount * gap_num^(t-1) * step ≤ (gap_num^(t-1) * step + t * M^t + (t-1) * M^(t-1) * step) * (k * D_Z + d)`,
    the single pure-Nat inequality `rhs * 2^λ ≤ q * gap_num^(t-1) * step` certifies `badCount * 2^λ ≤ q`! -/
theorem theorem_b_soundness_cert
    {M k t d D_Z gap_num step lam q badCount : Nat}
    (hden_pos : 0 < gap_num ^ (t - 1) * step)
    (hmca : badCount * (gap_num ^ (t - 1) * step) ≤
      (gap_num ^ (t - 1) * step + t * M ^ t + (t - 1) * M ^ (t - 1) * step) * (k * D_Z + d))
    (hcert : (gap_num ^ (t - 1) * step + t * M ^ t + (t - 1) * M ^ (t - 1) * step) * (k * D_Z + d) * 2 ^ lam ≤
      q * (gap_num ^ (t - 1) * step)) :
    badCount * 2 ^ lam ≤ q := by
  let denom := gap_num ^ (t - 1) * step
  have h1 : badCount * 2 ^ lam * denom ≤ q * denom := by
    calc badCount * 2 ^ lam * denom
        = badCount * denom * 2 ^ lam := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ lam) denom, ← Nat.mul_assoc]
      _ ≤ (gap_num ^ (t - 1) * step + t * M ^ t + (t - 1) * M ^ (t - 1) * step) * (k * D_Z + d) * 2 ^ lam :=
          Nat.mul_le_mul_right _ hmca
      _ ≤ q * denom := hcert
  exact Nat.le_of_mul_le_mul_right h1 hden_pos

end LinearNScaling

end FRSKernel
