/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ProximityPrize.Benchmark.TargetLower
import ArkLib.Data.CodingTheory.ListDecodability.AgreementRadius
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Free `L_{16} ≤ M_1` Below `halfBudget` (One-Pole Scalar-List Transfer)

Formalizes the one-pole scalar-list-to-MCA injection using a separating pole
directly on KoalaBear's `ProximityPrize.Benchmark.IRSProfile` and
`ProtocolClaim`:

1. Whenever `131072 < A` and `B ≤ countBudget = 274,980,728,111,395,087`, any single-word
   scalar list `s` of size `B + 1` has a separating point `z ∉ range IRSProfile.domain`
   (`separating_point`, since `(B + 1)^2 * 131071 + 262144 < p^6`).
2. Mapping `w ↦ (u_0(i) = w(i)/(x_i - z), u_1(i) = -1/(x_i - z))` and
   `f ↦ q_f = (f - f(z))/(X - z)` injects `s` into `BadMarkAt A u (f.eval z)` with
   guaranteed non-jointness (`(X - z) * P + 1` cannot vanish on `A > 131072` sites).
3. Consequently `MarkBoundAt A B → ScalarListAt A B` (`scalarList_of_markBound`), and by
   finite-row projection `Code.Lambda (IRSProfile.code ^⋈ Fin 2) radius ≤ B` (`L_{16} ≤ B`)!
4. Whenever `B ≤ halfBudget = 137,490,364,055,697,543`, `M_8 + L_{16} ≤ 2 B ≤ countBudget`
   gives `ProtocolClaim` directly from `MarkBoundAt A B` alone with ZERO separate `L_{16}`
   list-size proof! Instantiated cleanly for `71.50b`, `71.75b`, `71.90b`, and `72.00b`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false

namespace K72Core.FreeL16

open Polynomial Code LinearCode CoreDefinitions ToyProblem ProximityPrize.Benchmark
open scoped BigOperators NNReal

noncomputable section

/-! ### 1. KoalaBear Constants and Exact Integer Threshold Checks -/

abbrev K := IRSProfile.Field
abbrev I := IRSProfile.Index
abbrev Words := Fin 2 → I → K
abbrev node := IRSProfile.domain
abbrev A16 := Fin 2 → Fin IRSProfile.interleaving → K
abbrev R16 := Fin 2 × Fin 8
abbrev scalarCode : ModuleCode I K K := ReedSolomon.code node 131072
def squaredCode : ModuleCode I K A16 := IRSProfile.code ^⋈ (Fin 2)

abbrev p : ℕ := 2130706433
abbrev k : ℕ := 131072
abbrev kBase : ℕ := 131071
abbrev N : ℕ := 262144
abbrev countBudget : ℕ := 274980728111395087
abbrev halfBudget : ℕ := 137490364055697543

theorem field_card : Fintype.card K = p ^ 6 := by
  rw [KoalaBear.card_ext6]
  rfl

theorem native_code_eq :
    IRSProfile.code = ((ReedSolomon.code node k) ^⋈ (Fin IRSProfile.interleaving)) := by
  unfold IRSProfile.code ReedSolomon.Interleaved.irsCode
  rfl

theorem two_mul_halfBudget_le : halfBudget + halfBudget ≤ countBudget := by
  decide +kernel

theorem countBudget_mul_pow128_le : countBudget * 2 ^ 128 ≤ p ^ 6 := by
  decide +kernel

/-- Exact half-budget integer check at `halfBudget = 137,490,364,055,697,543`:
`binom(B + 1, 2) * (k + 1) < p^6 - p`. -/
theorem reduction_md_halfBudget_check :
    (halfBudget + 1) * halfBudget / 2 * (kBase + 1) < p ^ 6 - p := by
  decide +kernel

/-- Stronger integer check holding all the way up to `countBudget`. -/
theorem reduction_md_fullBudget_check :
    (countBudget + 1) * countBudget / 2 * (kBase + 1) < p ^ 6 - p := by
  decide +kernel

theorem separating_room_of_le {B : ℕ} (hB : B ≤ countBudget) :
    (B + 1) * (B + 1) * kBase + N < Fintype.card K := by
  rw [field_card]
  have h1 : (B + 1) * (B + 1) * kBase + N ≤ (countBudget + 1) * (countBudget + 1) * kBase + N :=
    Nat.add_le_add_right (Nat.mul_le_mul_right kBase (Nat.mul_le_mul (by omega) (by omega))) N
  exact lt_of_le_of_lt h1 (by decide +kernel)

/-! ### 2. `ExtendsOn`, `BadMarkAt`, `MarkBoundAt`, `ScalarListAt`, and `separating_point` -/

def ExtendsOn {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (x : ι → F) (w : ι → F) (degLim : ℕ) (S : Finset ι) : Prop :=
  ∃ P : Polynomial F, P.degree < degLim ∧ ∀ i ∈ S, P.eval (x i) = w i

/-- Scalar affine-line MCA witness matching `P1.BadMarkAt` verbatim. -/
structure BadMarkAt (A : ℕ) (u : Words) (γ : K) where
  support : Finset I
  decoder : Polynomial K
  agreement : A ≤ support.card
  degree : decoder.degree < k
  hits : ∀ i ∈ support, decoder.eval (node i) = u 0 i + γ * u 1 i
  nonjoint : ¬ (ExtendsOn node (u 0) k support ∧ ExtendsOn node (u 1) k support)

/-- Scalar MCA bad-slope bound `M_1 ≤ cap` matching `Koala71.Protocol.MarkBound`. -/
def MarkBoundAt (A cap : ℕ) : Prop :=
  ∀ (u : Words) (Γ : Finset K), (∀ γ ∈ Γ, Nonempty (BadMarkAt A u γ)) → Γ.card ≤ cap

/-- Self-contained set of degree-`< k` polynomials agreeing with `w` on at least `A` nodes. -/
def closePolySet (w : I → K) (A : ℕ) : Set (Polynomial K) :=
  {f : Polynomial K | f.degree < (k : WithBot ℕ) ∧
    A ≤ (Finset.univ.filter fun i : I => f.eval (node i) = w i).card}

/-- Single-word scalar RS list bound `L_1 ≤ cap` matching `CJ0.ScalarList`. -/
def ScalarListAt (A cap : ℕ) : Prop :=
  ∀ w : I → K, (closePolySet w A).Finite ∧ (closePolySet w A).ncard ≤ cap

private lemma small_deg {f : Polynomial K} (hf : f.degree < (k : WithBot ℕ)) :
    f.natDegree ≤ kBase := by
  by_cases hz : f = 0
  · simp [hz]
  have hlt : f.natDegree < k := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hf
  dsimp only [k, kBase] at *
  omega

theorem card_le_natDegree_of_eval_eq_zero {ι : Type*} [DecidableEq ι]
    {P : Polynomial K} (hP : P ≠ 0) {S : Finset ι} {f : ι → K}
    (hf : Set.InjOn f (S : Set ι)) (hzero : ∀ i ∈ S, P.eval (f i) = 0) :
    S.card ≤ P.natDegree := by
  classical
  rw [← Finset.card_image_of_injOn hf]
  refine (Finset.card_le_card (t := P.roots.toFinset) ?_).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hzero i hi))

private theorem closePolySet_finite (w : I → K) (A : ℕ) : (closePolySet w A).Finite := by
  have hinj : Set.InjOn (fun (f : Polynomial K) (i : I) => f.eval (node i)) (closePolySet w A) := by
    intro f hf g hg heq
    by_contra hne
    have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (f - g).natDegree ≤ kBase :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (small_deg hf.1) (small_deg hg.1))
    have hzero : ∀ i ∈ (Finset.univ : Finset I), (f - g).eval (node i) = 0 := fun i _ => by
      have hi : f.eval (node i) = g.eval (node i) := congrFun heq i
      rw [Polynomial.eval_sub, hi, sub_self]
    have hle := card_le_natDegree_of_eval_eq_zero hsub_ne node.injective.injOn hzero
    rw [Finset.card_univ, IRSProfile.card_index] at hle
    dsimp only [kBase] at hsub_deg
    omega
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

/-- Existence of a separating point outside `range IRSProfile.domain` for any set of
at most `countBudget + 1` polynomials of degree `< 131072` (matching `Estuary001.separating_point`). -/
theorem separating_point (s : Finset (Polynomial K))
    (hs : s.card ≤ countBudget + 1)
    (hd : ∀ f ∈ s, f.degree < (k : WithBot ℕ)) :
    ∃ z : K, (∀ i : I, node i ≠ z) ∧
      Set.InjOn (fun f => Polynomial.eval z f) (s : Set (Polynomial K)) := by
  classical
  let bad (pair : Polynomial K × Polynomial K) := (pair.1 - pair.2).roots.toFinset
  let collision := (s ×ˢ s).biUnion bad
  let nodes : Finset K := Finset.univ.image node
  have hcol : collision.card ≤ s.card * s.card * kBase := by
    rw [← Finset.card_product]
    refine Finset.card_biUnion_le_card_mul _ _ _ ?_
    intro pair hpair
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hpair
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (small_deg (hd _ hu)) (small_deg (hd _ hv)))))
  have hnodes : nodes.card ≤ N :=
    Finset.card_image_le.trans (le_of_eq (Finset.card_univ.trans IRSProfile.card_index))
  have hsmall : (collision ∪ nodes).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    have hroom := separating_room_of_le (B := countBudget) le_rfl
    exact lt_of_le_of_lt ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (hcol.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hs))) hnodes))
      hroom
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨z, fun i hi => hz (Finset.mem_union.mpr (Or.inr
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))), ?_⟩
  intro f hf g hg hfg
  by_contra hne
  apply hz
  refine Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
    ⟨(f, g), Finset.mem_product.mpr ⟨hf, hg⟩, ?_⟩))
  change z ∈ (f - g).roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot.def,
    Polynomial.eval_sub]
  exact sub_eq_zero.mpr hfg

/-! ### 3. Core One-Pole Injection Theorem: `MarkBoundAt A B → ScalarListAt A B` -/

/-- **ONE-POLE SCALAR-LIST-TO-MCA INJECTION (one-pole transfer):**
For any `A > 131072` and `B ≤ countBudget`, bounding scalar affine-line MCA by `B`
(`MarkBoundAt A B`) AUTOMATICALLY bounds single-word RS list size by `B` (`ScalarListAt A B`)! -/
theorem scalarList_of_markBound {A B : ℕ} (hA : k < A) (hB : B ≤ countBudget)
    (hM : MarkBoundAt A B) : ScalarListAt A B := by
  classical
  intro w
  have hfin : (closePolySet w A).Finite := closePolySet_finite w A
  refine ⟨hfin, ?_⟩
  by_contra! hbig
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq
    (show B + 1 ≤ hfin.toFinset.card by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hbig)
  have hs_mem : ∀ f ∈ s, f ∈ closePolySet w A :=
    fun f hf => hfin.mem_toFinset.mp (hs_sub hf)
  obtain ⟨z, hz_ne, hz_inj⟩ := separating_point s (by omega) (fun f hf => (hs_mem f hf).1)
  -- Construct the one-pole pair `u 0 i = w i / (node i - z)`, `u 1 i = -1 / (node i - z)`.
  let u : Words := fun j i =>
    if j = 0 then w i * (node i - z)⁻¹ else -(node i - z)⁻¹
  let Γ : Finset K := s.image (Polynomial.eval z)
  have hΓ_card : Γ.card = B + 1 := (Finset.card_image_of_injOn hz_inj).trans hs_card
  have hbad : ∀ γ ∈ Γ, Nonempty (BadMarkAt A u γ) := by
    intro γ hγ
    obtain ⟨f, hf_s, hf_eval⟩ := Finset.mem_image.mp hγ
    have hf_close := hs_mem f hf_s
    -- Divide `f - C γ` by `X - C z` to obtain `q` of degree `< k`.
    have hdvd : (Polynomial.X - Polynomial.C z) ∣ (f - Polynomial.C γ) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, hf_eval, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have hq_deg : q.degree < (k : WithBot ℕ) := by
      by_cases hq0 : q = 0
      · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      have hne_sub : f - Polynomial.C γ ≠ 0 := by
        rw [hq]
        exact mul_ne_zero (Polynomial.X_sub_C_ne_zero z) hq0
      have hdeg_sub : (f - Polynomial.C γ).degree < (k : WithBot ℕ) := by
        refine (Polynomial.degree_sub_le f (Polynomial.C γ)).trans_lt ?_
        refine max_lt hf_close.1 ?_
        exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide : 0 < k))
      have hdeg_mul : (f - Polynomial.C γ).degree = 1 + q.degree := by
        rw [hq, Polynomial.degree_mul, Polynomial.degree_X_sub_C]
      have hq_nat : q.natDegree < k := by
        have h1 : (q.natDegree : WithBot ℕ) < (k : WithBot ℕ) := by
          rw [← Polynomial.degree_eq_natDegree hq0]
          have h01 : (0 : WithBot ℕ) ≤ 1 := by decide
          calc
            q.degree = 0 + q.degree := (zero_add _).symm
            _ ≤ 1 + q.degree := add_le_add_left h01 _
            _ = (f - Polynomial.C γ).degree := hdeg_mul.symm
            _ < (k : WithBot ℕ) := hdeg_sub
        exact WithBot.coe_lt_coe.mp h1
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hq_nat)
    let S : Finset I := Finset.univ.filter fun i : I => f.eval (node i) = w i
    have hS_card : A ≤ S.card := hf_close.2
    have hS_hits : ∀ i ∈ S, q.eval (node i) = u 0 i + γ * u 1 i := by
      intro i hi
      have hfw : f.eval (node i) = w i := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hi
      have hne_i : node i - z ≠ 0 := sub_ne_zero.mpr (hz_ne i)
      have hev := congrArg (Polynomial.eval (node i)) hq
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, hfw] at hev
      have hmul : q.eval (node i) = (w i - γ) * (node i - z)⁻¹ := by
        apply mul_left_cancel₀ hne_i
        rw [← hev, mul_comm (w i - γ), ← mul_assoc, mul_inv_cancel₀ hne_i, one_mul]
      rw [hmul]
      simp only [u, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      ring
    have hS_nonjoint : ¬ (ExtendsOn node (u 0) k S ∧ ExtendsOn node (u 1) k S) := by
      rintro ⟨_, ⟨P, hPdeg, hPeval⟩⟩
      let Q : Polynomial K := (Polynomial.X - Polynomial.C z) * P + 1
      have hQz : Q.eval z = 1 := by simp [Q]
      have hQne : Q ≠ 0 := by
        intro h0
        rw [h0, Polynomial.eval_zero] at hQz
        exact zero_ne_one hQz
      have hQdeg : Q.natDegree ≤ k := by
        have hPnat : P.natDegree ≤ kBase := small_deg hPdeg
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_X_sub_C]
        dsimp only [k, kBase] at *
        omega
      have hQzero : ∀ i ∈ S, Q.eval (node i) = 0 := by
        intro i hi
        have hne_i : node i - z ≠ 0 := sub_ne_zero.mpr (hz_ne i)
        have hPi : P.eval (node i) = -(node i - z)⁻¹ := by
          simpa [u] using hPeval i hi
        simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, hPi, mul_neg,
          mul_inv_cancel₀ hne_i, neg_add_cancel]
      have hle := card_le_natDegree_of_eval_eq_zero hQne node.injective.injOn hQzero
      omega
    exact ⟨⟨S, q, hS_card, hq_deg, hS_hits, hS_nonjoint⟩⟩
  have hbound := hM u Γ hbad
  omega

/-! ### 4. Self-Contained Finite-Row Projection (`L_{16} ≤ B` and `M_8 ≤ B`) -/

private theorem exists_avoiding_subspaces_card_le
    {F V ι : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Fintype V] [FiniteDimensional F V]
    (s : Finset ι) (sub : ι → Submodule F V)
    (hp : ∀ i ∈ s, sub i ≠ ⊤) (hs : s.card ≤ Fintype.card F) :
    ∃ v : V, ∀ i ∈ s, v ∉ sub i := by
  classical
  by_cases he : s = ∅
  · subst s; exact ⟨0, by simp⟩
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
  let q := Fintype.card F
  let d := Module.finrank F V
  let M := q ^ (d - 1)
  have hq : 1 < q := Fintype.one_lt_card
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (Submodule.finrank_lt (hp i₀ hi₀))
  have hfull : q * M = Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := F)]
    exact (mul_comm _ _).trans (Nat.pow_pred_mul hd)
  let Aset : ι → Finset V := fun i => Finset.univ.filter fun x => x ∈ sub i
  have hz : ∀ i, (0 : V) ∈ Aset i := fun i => by simp [Aset]
  have hA : ∀ i ∈ s, (Aset i).card ≤ M := by
    intro i hi
    change (Finset.univ.filter fun x : V => x ∈ sub i).card ≤ M
    rw [← Fintype.card_subtype (fun x : V => x ∈ sub i), Module.card_eq_pow_finrank (K := F)]
    change q ^ Module.finrank F (sub i) ≤ q ^ (d - 1)
    have hr := Submodule.finrank_lt (hp i hi)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  let U := s.biUnion fun i => (Aset i).erase 0
  have hU : U.card ≤ q * (M - 1) := by
    refine (Finset.card_biUnion_le_card_mul s (fun i => (Aset i).erase 0) (M - 1) ?_).trans
      (Nat.mul_le_mul_right _ hs)
    intro i hi
    have hzero := Finset.card_erase_add_one (hz i)
    have hbound := hA i hi
    omega
  have hcomp : (Finset.univ.erase (0 : V)).card + 1 = Fintype.card V := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ (0 : V))
  have hstrict : U.card < (Finset.univ.erase (0 : V)).card := by
    have hprod : q * (M - 1) = q * M - q := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hprod, hfull] at hU
    have hV : q ≤ Fintype.card V := by
      rw [← hfull]
      exact Nat.le_mul_of_pos_right q (Nat.pow_pos (by omega))
    omega
  obtain ⟨v, hv, hvU⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
  refine ⟨v, fun i hi hvp => hvU ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hv).1, by simpa [Aset] using hvp⟩⟩

private theorem exists_row_projection
    {F ι R : Type*} [Field F] [Fintype F] [Fintype R]
    (s : Finset ι) (v : ι → R → F)
    (hv : ∀ i ∈ s, v i ≠ 0) (hs : s.card ≤ Fintype.card F) :
    ∃ lam : R → F, ∀ i ∈ s, (∑ j, lam j * v i j) ≠ 0 := by
  classical
  let f : ι → ((R → F) →ₗ[F] F) := fun i =>
    { toFun := fun lam => ∑ j, lam j * v i j
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a b => by simp [Finset.mul_sum, mul_assoc] }
  have hp : ∀ i ∈ s, LinearMap.ker (f i) ≠ ⊤ := by
    intro i hi htop
    obtain ⟨j, hj⟩ : ∃ j, v i j ≠ 0 := by
      by_contra hn; push Not at hn; exact hv i hi (funext hn)
    have heval : f i (Pi.single j 1) = v i j := by simp [f, Pi.single_apply]
    have hz : f i (Pi.single j 1) = 0 := by
      have : (Pi.single j 1 : R → F) ∈ LinearMap.ker (f i) := by rw [htop]; trivial
      exact this
    exact hj (heval.symm.trans hz)
  obtain ⟨lam, hlam⟩ := exists_avoiding_subspaces_card_le s (fun i => LinearMap.ker (f i)) hp hs
  exact ⟨lam, by simpa [f] using hlam⟩

open Classical in
def agreementCard {α : Type*} (f w : I → α) : ℕ :=
  (Finset.univ.filter fun i => f i = w i).card

private def flatten (f : I → A16) : I → R16 → K := fun i r => f i r.1 r.2

private theorem flatten_injective : Function.Injective flatten := by
  intro f g h; funext i j r; exact congrFun (congrFun h i) (j, r)

private theorem flatten_rows_mem (f : I → A16) (hf : f ∈ squaredCode) :
    ∀ r : R16, (fun i => flatten f i r) ∈ scalarCode :=
  fun r => hf r.1 r.2

private theorem flatten_agreement_le (f w : I → A16) :
    agreementCard f w ≤ agreementCard (flatten f) (flatten w) := by
  classical
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  funext r
  exact congrFun (congrFun hi r.1) r.2

/-- Scalar list bound `ScalarListAt A cap` implies `L_{16} ≤ cap` on `squaredCode = IRSProfile.code^⋈2`. -/
theorem squared_lambda_le {A cap : ℕ} (hlist : ScalarListAt A cap)
    (hroom : (cap + 1) ^ 2 ≤ Fintype.card K) (radius : ℝ)
    (hcut : ∀ f w : I → A16, (δᵣ(w, f) : ℝ) ≤ radius → A ≤ agreementCard f w) :
    Code.Lambda (squaredCode : Set (I → A16)) radius ≤ (cap : ℕ∞) := by
  classical
  have : NeZero k := ⟨by decide⟩
  apply Code.Lambda_le_iff_forall_encard_le.mpr
  intro w
  have hfin : (Code.closeCodewordsRel (squaredCode : Set (I → A16)) w radius).Finite :=
    Set.toFinite _
  have hcard : hfin.toFinset.card ≤ cap := by
    let P := hfin.toFinset.image flatten
    have hPcard : P.card = hfin.toFinset.card := Finset.card_image_of_injective _ flatten_injective
    rw [← hPcard]
    by_contra hlarge
    have hsize : cap + 1 ≤ P.card := by omega
    obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hsize
    let pairs := (Q ×ˢ Q).filter fun fg => fg.1 ≠ fg.2
    have hex_coord : ∀ fg : pairs, ∃ i : I, fg.val.1 i ≠ fg.val.2 i := fun fg => by
      by_contra h; push Not at h; exact (Finset.mem_filter.mp fg.property).2 (funext h)
    let coord : pairs → I := fun fg => Classical.choose (hex_coord fg)
    let resid : pairs → R16 → K := fun fg => fg.val.1 (coord fg) - fg.val.2 (coord fg)
    have hres_ne : ∀ fg : pairs, resid fg ≠ 0 :=
      fun fg => sub_ne_zero.mpr (Classical.choose_spec (hex_coord fg))
    have hpairs : (Finset.univ : Finset pairs).card ≤ Fintype.card K := by
      rw [Finset.card_univ, Fintype.card_coe]
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, ← pow_two, hQcard]; exact hroom)
    obtain ⟨lam, hlam⟩ := exists_row_projection Finset.univ resid (fun fg _ => hres_ne fg) hpairs
    let proj : (I → R16 → K) → (I → K) := fun f i => ∑ r, lam r * f i r
    have hinj : Set.InjOn proj (Q : Set (I → R16 → K)) := by
      intro f hf g hg heq
      by_contra hne
      let fg : pairs := ⟨(f, g), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf, hg⟩, hne⟩⟩
      apply hlam fg (Finset.mem_univ _)
      have h1 := congrFun heq (coord fg)
      change (∑ r, lam r * f (coord fg) r) = ∑ r, lam r * g (coord fg) r at h1
      change (∑ r, lam r * (f (coord fg) r - g (coord fg) r)) = 0
      simpa only [mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr h1
    let Qp := Q.image proj
    have hQp_card : Qp.card = cap + 1 := (Finset.card_image_of_injOn hinj).trans hQcard
    have hQp_mem : ∀ f ∈ Qp, f ∈ scalarCode ∧ A ≤ agreementCard f (proj (flatten w)) := by
      intro f hf
      obtain ⟨g, hgQ, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨h, hhfin, rfl⟩ := Finset.mem_image.mp (hQP hgQ)
      obtain ⟨hcode, hclose⟩ := Code.mem_closeCodewordsRel_iff.mp (hfin.mem_toFinset.mp hhfin)
      constructor
      · have hsum : proj (flatten h) = ∑ r : R16, lam r • (fun i => flatten h i r) := by
          ext i; simp [proj]
        rw [hsum]
        exact scalarCode.sum_mem fun r _ => scalarCode.smul_mem (lam r) (flatten_rows_mem h hcode r)
      · refine (hcut h w hclose).trans ((flatten_agreement_le h w).trans ?_)
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simp only [proj, hi]
    -- Convert `Qp ⊆ scalarCode` into polynomials in `closePolynomialSet`!
    choose poly hdeg heval using fun f : Qp =>
      ReedSolomon.mem_code_iff_eval_of_ne_zero.mp (hQp_mem f.val f.property).1
    have hpinj : Function.Injective poly := by
      intro f g hfg
      apply Subtype.ext; funext i
      rw [← heval f i, hfg, heval g i]
    let polys : Finset (Polynomial K) := Finset.univ.image poly
    have hpolys_card : polys.card = cap + 1 := by
      rw [Finset.card_image_of_injective _ hpinj, Finset.card_univ, Fintype.card_coe, hQp_card]
    have hpolys_sub : (polys : Set (Polynomial K)) ⊆
        closePolySet (proj (flatten w)) A := by
      intro q hq
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hdeg f)), ?_⟩
      refine (hQp_mem f.val f.property).2.trans (Finset.card_le_card ?_)
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (heval f i).trans hi
    obtain ⟨hfin_s, hbound_s⟩ := hlist (proj (flatten w))
    have hc := (Set.ncard_le_ncard hpolys_sub hfin_s).trans hbound_s
    rw [Set.ncard_coe_finset, hpolys_card] at hc
    omega
  calc
    (Code.closeCodewordsRel (squaredCode : Set (I → A16)) w radius).encard
        = (hfin.toFinset.card : ℕ∞) := hfin.encard_eq_coe_toFinset_card
    _ ≤ (cap : ℕ∞) := by exact_mod_cast hcard

/-- **FREE `L_{16} ≤ B` FROM `MarkBoundAt A B`:**
Direct composition of `scalarList_of_markBound` + `squared_lambda_le`! -/
theorem squared_lambda_le_of_markBound {A B : ℕ} (hA : k < A) (hB : B ≤ countBudget)
    (hM : MarkBoundAt A B) (radius : ℝ)
    (hcut : ∀ f w : I → A16, (δᵣ(w, f) : ℝ) ≤ radius → A ≤ agreementCard f w) :
    Code.Lambda (squaredCode : Set (I → A16)) radius ≤ (B : ℕ∞) := by
  have hroom : (B + 1) ^ 2 ≤ Fintype.card K := by
    rw [field_card]
    have h1 : (B + 1) ^ 2 ≤ (countBudget + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact h1.trans (by decide +kernel)
  exact squared_lambda_le (scalarList_of_markBound hA hB hM) hroom radius hcut

private theorem projected_mem_iff_extendsOn (w : I → K) (T : Finset I) :
    projectedWord w T ∈ projectedCodeSubmod (ReedSolomon.code node k) T ↔
      ExtendsOn node w k T := by
  classical
  have : NeZero k := ⟨by decide⟩
  rw [LinearCode.mem_projectedCodeSubmod_iff]
  constructor
  · rintro ⟨c, hc, hproj⟩
    obtain ⟨P, hP, heval⟩ := ReedSolomon.mem_code_iff_eval_of_ne_zero.mp hc
    refine ⟨P, Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hP), ?_⟩
    intro i hi
    have h := congrFun hproj ⟨i, hi⟩
    change w i = c i at h
    exact (heval i).trans h.symm
  · rintro ⟨P, hP, hPv⟩
    have hPn : P.natDegree < k := by
      by_cases h0 : P = 0
      · simp [h0]
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hP
    refine ⟨fun i => P.eval (node i),
      ReedSolomon.mem_code_iff_eval_of_ne_zero.mpr ⟨P, hPn, fun _ => rfl⟩,
      funext fun i => (hPv i.val i.property).symm⟩

private theorem bad_mark_of_isMCA {A : ℕ} {δ : ℝ}
    (hthresh : ∀ s : ℕ, (Fintype.card I : ℝ) * (1 - δ) ≤ s → A ≤ s)
    {u : Words} {γ : K}
    (hγ : IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u δ) :
    Nonempty (BadMarkAt A u γ) := by
  classical
  have : NeZero k := ⟨by decide⟩
  obtain ⟨T, hT, hcomb, j, hj⟩ := hγ
  have hcomb' : projectedWord (fun i => u 0 i + γ * u 1 i) T ∈
      projectedCodeSubmod (ReedSolomon.code node k) T := by
    simpa [IRSProfile.baseCode, IRSProfile.baseDimension, AffineLineGenerator, Fin.sum_univ_two,
      smul_eq_mul, mul_comm] using hcomb
  obtain ⟨P, hPdeg, hPeval⟩ := (projected_mem_iff_extendsOn _ T).mp hcomb'
  refine ⟨⟨T, P, hthresh T.card hT, hPdeg, hPeval, ?_⟩⟩
  intro ⟨h0, h1⟩
  fin_cases j
  · exact hj ((projected_mem_iff_extendsOn (u 0) T).mpr h0)
  · exact hj ((projected_mem_iff_extendsOn (u 1) T).mpr h1)

private theorem interleaved_mca_card_le
    {F J R : Type} [Field F] [Fintype F] [Fintype J] [Fintype R]
    (C : ModuleCode J F F) (δ : ℝ) (cap : ℕ)
    (hroom : cap + 1 ≤ Fintype.card F)
    (hscalar : ∀ V : Fin 2 → J → F, ∀ Q : Finset F,
      (∀ γ ∈ Q, IsMCA (AffineLineGenerator F) C γ V δ) → Q.card ≤ cap)
    (U : Fin 2 → J → R → F) (S : Finset F)
    (hbad : ∀ γ ∈ S, IsMCA (AffineLineGenerator F) (C ^⋈ R) γ U δ) :
    S.card ≤ cap := by
  classical
  by_contra hlarge
  have hsize : cap + 1 ≤ S.card := by omega
  obtain ⟨Q, hQS, hQcard⟩ := Finset.exists_subset_card_eq hsize
  have hQroom : (Q.card : ℕ∞) ≤ ENat.card F := by
    rw [hQcard, ENat.card_eq_coe_fintype_card]; exact_mod_cast hroom
  have hQbad : ∀ γ ∈ Q, IsMCA (AffineLineGenerator F) (C ^⋈ R) γ U δ :=
    fun γ hγ => hbad γ (hQS hγ)
  choose! T hT using hQbad
  obtain ⟨lam, hlam⟩ := Code.exists_rowFunctional_forall_notMem C U Q T hQroom
    (fun γ hγ => (hT γ hγ).2.2)
  let V : Fin 2 → J → F := fun j i => ∑ r, lam r • U j i r
  have hVbad : ∀ γ ∈ Q, IsMCA (AffineLineGenerator F) C γ V δ := fun γ hγ => by
    refine ⟨T γ, (hT γ hγ).1, ?_, hlam γ hγ⟩
    have hcomb := Code.projectedWord_rowCombination_mem C _ (T γ) lam (hT γ hγ).2.1
    have hfun : (fun i => ∑ r, lam r • (∑ j, (AffineLineGenerator F γ j) • U j i) r) =
        fun i => ∑ j, (AffineLineGenerator F γ j) • V j i := by
      funext i
      simp only [V, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => smul_comm _ _ _
    rwa [hfun] at hcomb
  have hle := hscalar V Q hVbad
  omega

open Classical in
private def nativeBadSlopes (δ : ℝ) (U : Fin 2 → I → Fin IRSProfile.interleaving → K) : Finset K :=
  Finset.univ.filter fun γ => IsMCA (AffineLineGenerator K) IRSProfile.code γ U δ

set_option linter.constructorNameAsVariable false in
private theorem nativeBadSlopes_card_le {A cap : ℕ} {δ : ℝ}
    (hthresh : ∀ s : ℕ, (Fintype.card I : ℝ) * (1 - δ) ≤ s → A ≤ s)
    (hroom : cap + 1 ≤ Fintype.card K) (hM : MarkBoundAt A cap)
    (U : Fin 2 → I → Fin IRSProfile.interleaving → K) :
    (nativeBadSlopes δ U).card ≤ cap := by
  classical
  refine interleaved_mca_card_le (ReedSolomon.code node k) δ cap hroom
    (fun V Q hQ => hM V Q fun γ hγ => bad_mark_of_isMCA hthresh (hQ γ hγ))
    U (nativeBadSlopes δ U) ?_
  intro γ hγ
  change γ ∈ Finset.univ.filter (fun z => IsMCA (AffineLineGenerator K) IRSProfile.code z U δ) at hγ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
  rwa [native_code_eq] at hγ

private theorem mca_bound_of_markBound {A cap : ℕ} {δ : ℝ}
    (hthresh : ∀ s : ℕ, (Fintype.card I : ℝ) * (1 - δ) ≤ s → A ≤ s)
    (hroom : cap + 1 ≤ Fintype.card K) (hM : MarkBoundAt A cap) :
    mcaError (AffineLineGenerator K) IRSProfile.code δ ≤
      (cap : ENNReal) / (Fintype.card K : ENNReal) := by
  classical
  refine iSup_le fun U => ?_
  rw [SampleableType.prEvent_uniformSample_eq_ofReal]
  change ENNReal.ofReal (((nativeBadSlopes δ U).card : ℝ) / Fintype.card K) ≤ _
  calc
    ENNReal.ofReal (((nativeBadSlopes δ U).card : ℝ) / Fintype.card K)
        ≤ ENNReal.ofReal ((cap : ℝ) / Fintype.card K) := by
          apply ENNReal.ofReal_le_ofReal
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast nativeBadSlopes_card_le hthresh hroom hM U) (by positivity)
    _ = (cap : ENNReal) / (Fintype.card K : ENNReal) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
            ENNReal.ofReal_natCast]

private theorem close_agreement_ge {A : ℕ} {δ : ℝ}
    (hthresh : ∀ s : ℕ, (Fintype.card I : ℝ) * (1 - δ) ≤ s → A ≤ s)
    (f w : I → A16) (hd : (δᵣ(w, f) : ℝ) ≤ δ) : A ≤ agreementCard f w := by
  classical
  have hpos : 0 < Fintype.card I := by rw [IRSProfile.card_index]; decide
  have hposR : (0 : ℝ) < Fintype.card I := by exact_mod_cast hpos
  have hrad : δ = 1 - ((Fintype.card I : ℝ) * (1 - δ)) / Fintype.card I := by
    rw [mul_comm, mul_div_cancel_right₀ _ hposR.ne']; ring
  have hagree := (Code.relHammingDist_le_one_sub_div_iff hpos).mp
    (show (δᵣ(w, f) : ℝ) ≤ 1 - ((Fintype.card I : ℝ) * (1 - δ)) / Fintype.card I by rwa [← hrad])
  have hcard : Code.agree f w ≤ agreementCard f w := by
    unfold Code.agree agreementCard
    apply Finset.card_le_card
    intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
  exact (hthresh _ hagree).trans hcard

/-! ### 5. Parametric `ProtocolClaim` Builders (Standard and Free-`L_{16}` Half-Budget) -/

/-- General parametric `ProtocolClaim` builder from `ScalarListAt A lCap` and `MarkBoundAt A mCap`. -/
theorem protocolClaim_of_list_and_marks
    {centiBits num den A lCap mCap : ℕ}
    (hadm : claimedRadius num den ∈ Set.Ioo (0 : ℝ≥0) IRSProfile.minRelativeDistance)
    (hscore : (1 - claimedRadius num den) ^ IRSProfile.repetitions ≤ claimedError centiBits)
    (hthresh : ∀ s : ℕ, (Fintype.card I : ℝ) * (1 - (claimedRadius num den : ℝ)) ≤ s → A ≤ s)
    (hbudget : mCap + lCap ≤ countBudget)
    (hList : ScalarListAt A lCap) (hMarks : MarkBoundAt A mCap) :
    ProtocolClaim centiBits num den := by
  have scalarRoom : mCap + 1 ≤ Fintype.card K := by
    rw [field_card]
    have h : mCap ≤ countBudget := by omega
    exact (Nat.add_le_add_right h 1).trans (by decide +kernel)
  have listRoom : (lCap + 1) ^ 2 ≤ Fintype.card K := by
    rw [field_card]
    have h : lCap + 1 ≤ countBudget + 1 := by omega
    exact (Nat.pow_le_pow_left h 2).trans (by decide +kernel)
  have fieldBudget : (mCap + lCap) * 2 ^ 128 ≤ Fintype.card K := by
    rw [field_card]
    exact (Nat.mul_le_mul_right _ hbudget).trans countBudget_mul_pow128_le
  have hNat := ENat.toNat_le_of_le_natCast
    (squared_lambda_le hList listRoom (claimedRadius num den : ℝ) (close_agreement_ge hthresh))
  have hL : ((Code.Lambda (squaredCode : Set (I → A16)) (claimedRadius num den : ℝ)).toNat : ENNReal) /
      (Fintype.card K : ENNReal) ≤ (lCap : ENNReal) / Fintype.card K :=
    ENNReal.div_le_div_right (by exact_mod_cast hNat) _
  have hreal : ((mCap + lCap : ℕ) : ℝ) / Fintype.card K ≤ (1 : ℝ) / 2 ^ 128 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    norm_num only [one_mul]
    exact_mod_cast fieldBudget
  have hENN : ((mCap + lCap : ℕ) : ENNReal) / Fintype.card K ≤ (1 : ENNReal) / 2 ^ 128 := by
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by positivity)] at h
    simpa using h
  refine ⟨hadm, ?_, hscore⟩
  change ToyProblem.certifiedGammaError IRSProfile.code (claimedRadius num den) ≤ reductionTarget
  rw [← ENNReal.coe_le_coe, ToyProblem.coe_certifiedGammaError]
  calc
    _ ≤ (mCap : ENNReal) / Fintype.card K + (lCap : ENNReal) / Fintype.card K :=
      add_le_add (mca_bound_of_markBound hthresh scalarRoom hMarks) hL
    _ = ((mCap + lCap : ℕ) : ENNReal) / Fintype.card K := by
      rw [← ENNReal.add_div, Nat.cast_add]
    _ ≤ (1 : ENNReal) / 2 ^ 128 := hENN
    _ = (reductionTarget : ENNReal) := by norm_num [reductionTarget, ProximityGap.prizeThreshold]

/-- **FREE `L_{16}` HALF-BUDGET `ProtocolClaim` THEOREM:**
Whenever `B ≤ halfBudget = 137,490,364,055,697,543` and `k < A`, proving `MarkBoundAt A B`
ALONE yields `ProtocolClaim centiBits num den` with ZERO separate `L_{16}` proof! -/
theorem protocolClaim_of_halfBudget_markBound
    {centiBits num den A B : ℕ}
    (hA : k < A) (hB : B ≤ halfBudget)
    (hadm : claimedRadius num den ∈ Set.Ioo (0 : ℝ≥0) IRSProfile.minRelativeDistance)
    (hscore : (1 - claimedRadius num den) ^ IRSProfile.repetitions ≤ claimedError centiBits)
    (hthresh : ∀ s : ℕ, (Fintype.card I : ℝ) * (1 - (claimedRadius num den : ℝ)) ≤ s → A ≤ s)
    (hMarks : MarkBoundAt A B) :
    ProtocolClaim centiBits num den :=
  protocolClaim_of_list_and_marks hadm hscore hthresh
    (by have := two_mul_halfBudget_le; omega)
    (scalarList_of_markBound hA (by have := two_mul_halfBudget_le; omega) hMarks)
    hMarks

/-! ### 6. Verified Target Radii and Free-`L_{16}` Entry Points (`71.50b`, `71.75b`, `71.90b`, `72.00b`) -/

/-- Helper proving `(1 - num/den)^128 ≤ 2^(-cb/100)` from an exact integer power check
`(den - num)^eP * 2^e2 ≤ den^eP` where `128 * e2 = cb * eP / 100`, i.e., `100 * e2 = cb * eP / 128`
(specifically `128 * 100 * e2 = cb * 100 * ...`, written cleanly as `128 * g = eP` and `cb * g = 100 * e2`). -/
theorem score_of_nat_pow {cb num den eP e2 g : ℕ}
    (hden : 0 < den) (hnum : num ≤ den) (hg : 0 < g)
    (heP : 128 * g = eP) (he2 : cb * g = 100 * e2)
    (hpow : (den - num) ^ eP * 2 ^ e2 ≤ den ^ eP) :
    (1 - claimedRadius num den) ^ IRSProfile.repetitions ≤ claimedError cb := by
  have hdenR : (0 : ℝ≥0) < (den : ℝ≥0) := by exact_mod_cast hden
  have hle1 : claimedRadius num den ≤ 1 := by
    unfold claimedRadius
    exact (div_le_one hdenR).mpr (by exact_mod_cast hnum)
  have hdiff : 1 - claimedRadius num den = ((den - num : ℕ) : ℝ≥0) / (den : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub hle1]
    simp only [claimedRadius, NNReal.coe_one, NNReal.coe_div, NNReal.coe_natCast]
    rw [Nat.cast_sub hnum, sub_div, div_self (by positivity : (den : ℝ) ≠ 0)]
  rw [hdiff, IRSProfile.repetitions, claimedError]
  -- Raise both sides to the positive real power `g` (using `NNReal.rpow_le_rpow_iff`).
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  rw [← NNReal.rpow_le_rpow_iff hgR]
  rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_mul]
  have hexp1 : ((128 : ℕ) : ℝ) * (g : ℝ) = (eP : ℝ) := by exact_mod_cast heP
  have hexp2 : -((cb : ℝ) / 100) * (g : ℝ) = -((e2 : ℝ)) := by
    have h1 : (cb : ℝ) * (g : ℝ) = 100 * (e2 : ℝ) := by exact_mod_cast he2
    linarith [show (cb : ℝ) / 100 * (g : ℝ) = (e2 : ℝ) by linarith]
  rw [hexp1, hexp2, NNReal.rpow_natCast, NNReal.rpow_neg, NNReal.rpow_natCast,
    ← one_div, div_pow, div_le_div_iff₀ (pow_pos hdenR eP) (by positivity), one_mul]
  exact_mod_cast hpow

theorem admissible_of_nat {num den : ℕ} (hnum : 0 < num) (hden : 0 < den)
    (hlt : num * 262144 < 131073 * den) :
    claimedRadius num den ∈ Set.Ioo (0 : ℝ≥0) IRSProfile.minRelativeDistance := by
  have hdenR : (0 : ℝ≥0) < (den : ℝ≥0) := by exact_mod_cast hden
  constructor
  · exact div_pos (by exact_mod_cast hnum) hdenR
  · unfold claimedRadius IRSProfile.minRelativeDistance
    rw [div_lt_div_iff₀ hdenR (by norm_num)]
    exact_mod_cast hlt

theorem threshold_of_nat {num den A : ℕ} (hden : 0 < den) (hnum : num ≤ den)
    (hstrict : (A - 1) * den < 262144 * (den - num)) :
    ∀ s : ℕ, (Fintype.card I : ℝ) * (1 - (claimedRadius num den : ℝ)) ≤ s → A ≤ s := by
  intro s hs
  rw [IRSProfile.card_index] at hs
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hsub : (1 : ℝ) - (claimedRadius num den : ℝ) = ((den - num : ℕ) : ℝ) / (den : ℝ) := by
    simp only [claimedRadius, NNReal.coe_div, NNReal.coe_natCast]
    rw [Nat.cast_sub hnum, sub_div, div_self hdenR.ne']
  rw [hsub] at hs
  have hlt : ((A - 1 : ℕ) : ℝ) < (262144 : ℝ) * (((den - num : ℕ) : ℝ) / (den : ℝ)) := by
    rw [mul_div_assoc', lt_div_iff₀ hdenR]
    exact_mod_cast hstrict
  have hlt_s : A - 1 < s := by exact_mod_cast hlt.trans_le hs
  omega

/-- **Track A Milestone (`71.50b`, `A = 177987`, `r = 322 / 1003`):**
`MarkBoundAt 177987 halfBudget` ALONE proves `ProtocolClaim 7150 322 1003`! -/
theorem protocolClaim_7150_of_halfBudget (hM : MarkBoundAt 177987 halfBudget) :
    ProtocolClaim 7150 322 1003 :=
  protocolClaim_of_halfBudget_markBound (by decide) le_rfl
    (admissible_of_nat (by decide) (by decide) (by decide +kernel))
    (score_of_nat_pow (eP := 256) (e2 := 143) (g := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel))
    (threshold_of_nat (by decide) (by decide) (by decide +kernel))
    hM

/-- **Track A Primary Target (`71.75b`, `A = 177746`, `r = 349 / 1084`):**
`MarkBoundAt 177746 halfBudget` ALONE proves `ProtocolClaim 7175 349 1084`! -/
theorem protocolClaim_7175_of_halfBudget (hM : MarkBoundAt 177746 halfBudget) :
    ProtocolClaim 7175 349 1084 :=
  protocolClaim_of_halfBudget_markBound (by decide) le_rfl
    (admissible_of_nat (by decide) (by decide) (by decide +kernel))
    (score_of_nat_pow (eP := 512) (e2 := 287) (g := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel))
    (threshold_of_nat (by decide) (by decide) (by decide +kernel))
    hM

/-- **Track A Ceiling (`71.90b`, `A = 177602`, `r = 139 / 431`):**
Full budget split `mCap + lCap ≤ countBudget` proves `ProtocolClaim 7190 139 431`. -/
theorem protocolClaim_7190_of_list_and_marks {lCap mCap : ℕ}
    (hbudget : mCap + lCap ≤ countBudget)
    (hList : ScalarListAt 177602 lCap) (hMarks : MarkBoundAt 177602 mCap) :
    ProtocolClaim 7190 139 431 :=
  protocolClaim_of_list_and_marks
    (admissible_of_nat (by decide) (by decide) (by decide +kernel))
    (score_of_nat_pow (eP := 1280) (e2 := 719) (g := 10) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel))
    (threshold_of_nat (by decide) (by decide) (by decide +kernel))
    hbudget hList hMarks

/-- **Track B Flagship (`72.00b`, `A = 177505`, `r = 247 / 765`):**
Full budget split `mCap + lCap ≤ countBudget` proves `ProtocolClaim 7200 247 765`. -/
theorem protocolClaim_7200_of_list_and_marks {lCap mCap : ℕ}
    (hbudget : mCap + lCap ≤ countBudget)
    (hList : ScalarListAt 177505 lCap) (hMarks : MarkBoundAt 177505 mCap) :
    ProtocolClaim 7200 247 765 :=
  protocolClaim_of_list_and_marks
    (admissible_of_nat (by decide) (by decide) (by decide +kernel))
    (score_of_nat_pow (eP := 128) (e2 := 72) (g := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel))
    (threshold_of_nat (by decide) (by decide) (by decide +kernel))
    hbudget hList hMarks

/-- **Track B Half-Budget Shortcut (`72.00b`, `A = 177505`, `r = 247 / 765`):**
When Hybrid Order-4 + Order-3 achieves `M_1 ≤ 136.4e15 < halfBudget`, `L_{16}` is ALSO free! -/
theorem protocolClaim_7200_of_halfBudget (hM : MarkBoundAt 177505 halfBudget) :
    ProtocolClaim 7200 247 765 :=
  protocolClaim_of_halfBudget_markBound (by decide) le_rfl
    (admissible_of_nat (by decide) (by decide) (by decide +kernel))
    (score_of_nat_pow (eP := 128) (e2 := 72) (g := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel))
    (threshold_of_nat (by decide) (by decide) (by decide +kernel))
    hM

end

end K72Core.FreeL16
