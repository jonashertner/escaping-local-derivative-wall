/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Universal Reverse-Taylor `T`-Basis and Sound 3-Line `SimpleUB` Local Contact Rank Bound

Formalizes Strike Team X's universal reverse-Taylor `T`-basis theorem and the 100%-sound
`SimpleUB` local evaluation rank upper bound for arbitrary differential jet order `r : ℕ`,
instantiated at `r = 2`, `r = 3` (Track A `71.50b..71.90b`), and `r = 4` (Track B `72.00b`):

1. Universal `Box_r(D, w)` jet support and `(q, nu)` layer combinatorics, with exact
   partition-count DP equivalence (`partCnt`).
2. Reverse-Taylor polynomials `T_k = sum_{j=0}^k (-1)^(k-j) Z_j` over ANY field `F` of
   ANY characteristic, proving:
   - Pascal's identity `Z_0 = T_0` and `Z_{j+1} = T_j + T_{j+1}`
   - Exact binomial formula `(T_k).coeff m = C(m - 1, k) * c_m` (`1 ≤ m < M`)
   - Exact `w`-divisibility `X^(k + 1) ∣ T_k` and leading form `c_{k+1} w^(k+1)`
3. Monomial `T`-expansion theorem `Z^e ∈ span_F { T^a : deg a = deg e, nu(a) ≤ nu(e) ≤ nu(a) + deg e }`
   and exact `X^(deg a + nu a) ∣ T^a` divisibility.
4. Full `(q, u)` block decomposition of local site evaluation `localEval F r D w S` and the
   100%-sound rank upper bound `finrank F (range (localEval F r D w S)) ≤ simpleUB r D w S`.
5. Fast computable `Nat` DP evaluators `simpleUBFast`, `simpleUB3`, `simpleUB4`, proven equal
   to `simpleUB` (via `partCnt`) and verified by `decide +kernel` against `exp2_order4_boxes.c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace K72Core.SimpleUB

open Finset Polynomial

/-! ### 1. Universal Order-`r` Box Support and Layer Combinatorics -/

/-- Total jet degree `q = ∑_{j=0}^r e_j` of an Order-`r` exponent vector. -/
def degE {r : ℕ} (e : Fin (r + 1) → ℕ) : ℕ :=
  ∑ j : Fin (r + 1), e j

/-- Jet index weight `ν(e) = ∑_{j=0}^r j * e_j` of an Order-`r` exponent vector. -/
def idxE {r : ℕ} (e : Fin (r + 1) → ℕ) : ℕ :=
  ∑ j : Fin (r + 1), j.val * e j

/-- Order-`r` 2-cap monomial box `Box_r(D, w) = { e : degE e ≤ D ∧ idxE e ≤ w }`. -/
def boxR (r D w : ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (r + 1) => range (D + 1)).filter
    fun e => degE e ≤ D ∧ idxE e ≤ w

/-- Fixed-degree layer `Layer_r(q, w) = { e : degE e = q ∧ idxE e ≤ w }`. -/
def layerR (r q w : ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (r + 1) => range (q + 1)).filter
    fun e => degE e = q ∧ idxE e ≤ w

/-- Fixed `(q, ν)` shell `Shell_r(q, ν) = { e : degE e = q ∧ idxE e = ν }`. -/
def layerRNu (r q ν : ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (r + 1) => range (q + 1)).filter
    fun e => degE e = q ∧ idxE e = ν

theorem mem_boxR {r D w : ℕ} {e : Fin (r + 1) → ℕ} :
    e ∈ boxR r D w ↔ degE e ≤ D ∧ idxE e ≤ w := by
  simp only [boxR, mem_filter, Fintype.mem_piFinset, mem_range]
  constructor
  · exact fun h => h.2
  · intro ⟨hd, hw⟩
    refine ⟨fun j => ?_, hd, hw⟩
    have hj : e j ≤ degE e :=
      Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

theorem mem_layerR {r q w : ℕ} {e : Fin (r + 1) → ℕ} :
    e ∈ layerR r q w ↔ degE e = q ∧ idxE e ≤ w := by
  simp only [layerR, mem_filter, Fintype.mem_piFinset, mem_range]
  constructor
  · exact fun h => h.2
  · intro ⟨hd, hw⟩
    refine ⟨fun j => ?_, hd, hw⟩
    have hj : e j ≤ degE e :=
      Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

theorem mem_layerRNu {r q ν : ℕ} {e : Fin (r + 1) → ℕ} :
    e ∈ layerRNu r q ν ↔ degE e = q ∧ idxE e = ν := by
  simp only [layerRNu, mem_filter, Fintype.mem_piFinset, mem_range]
  constructor
  · exact fun h => h.2
  · intro ⟨hd, hw⟩
    refine ⟨fun j => ?_, hd, hw⟩
    have hj : e j ≤ degE e :=
      Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

theorem boxR_eq_biUnion_layerR (r D w : ℕ) :
    boxR r D w = (range (D + 1)).biUnion (fun q => layerR r q w) := by
  ext e
  simp only [mem_boxR, mem_biUnion, mem_range, mem_layerR]
  constructor
  · intro ⟨hd, hw⟩
    exact ⟨degE e, by omega, rfl, hw⟩
  · rintro ⟨q, hq, rfl, hw⟩
    exact ⟨by omega, hw⟩

theorem layerR_eq_biUnion_layerRNu (r q w : ℕ) :
    layerR r q w = (range (w + 1)).biUnion (fun ν => layerRNu r q ν) := by
  ext e
  simp only [mem_layerR, mem_biUnion, mem_range, mem_layerRNu]
  constructor
  · intro ⟨hd, hw⟩
    exact ⟨idxE e, by omega, hd, rfl⟩
  · rintro ⟨ν, hν, hd, rfl⟩
    exact ⟨hd, by omega⟩

theorem card_layerR_eq_sum (r q w : ℕ) :
    (layerR r q w).card = ∑ ν ∈ range (w + 1), (layerRNu r q ν).card := by
  rw [layerR_eq_biUnion_layerRNu, card_biUnion]
  intro ν₁ _ ν₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [mem_layerRNu] at h1 h2
  exact hne (h1.2.symm.trans h2.2)

/-- Single-step structural update for `partCnt`: adding parts of weight `j` (`j ≥ 1`). -/
def partCntStep (prev : ℕ → ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ
  | 0, ν => prev 0 ν
  | qt + 1, ν =>
    if j ≤ ν then
      prev (qt + 1) ν + partCntStep prev j qt (ν - j)
    else
      prev (qt + 1) ν

/-- Exact partition count `partCnt r qt ν = #{(e_1, ..., e_r) : ∑ e_j = qt, ∑ j * e_j = ν}`.
Uses pure nested structural recursion so `decide +kernel` reduces it without `WellFounded.fix`. -/
def partCnt : ℕ → ℕ → ℕ → ℕ
  | 0, qt, ν => if qt = 0 ∧ ν = 0 then 1 else 0
  | r + 1, qt, ν => partCntStep (partCnt r) (r + 1) qt ν

lemma partCnt_zero (qt ν : ℕ) :
    partCnt 0 qt ν = if qt = 0 ∧ ν = 0 then 1 else 0 := rfl

lemma partCnt_succ (r qt ν : ℕ) :
    partCnt (r + 1) qt ν =
      if 1 ≤ qt ∧ r + 1 ≤ ν then
        partCnt r qt ν + partCnt (r + 1) (qt - 1) (ν - (r + 1))
      else
        partCnt r qt ν := by
  cases qt with
  | zero => simp [partCnt, partCntStep]
  | succ qt =>
    simp only [partCnt, partCntStep, Nat.add_sub_cancel]
    split_ifs <;> omega

/-- Tail tuple shell `{(e_1, ..., e_r) : ∑ e_j = qt ∧ ∑ (j+1) * e_j = ν}`. -/
def tailLayer (r qt ν : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => range (qt + 1)).filter
    fun f => (∑ j : Fin r, f j) = qt ∧ (∑ j : Fin r, (j.val + 1) * f j) = ν

theorem mem_tailLayer {r qt ν : ℕ} {f : Fin r → ℕ} :
    f ∈ tailLayer r qt ν ↔
      (∑ j : Fin r, f j) = qt ∧ (∑ j : Fin r, (j.val + 1) * f j) = ν := by
  simp only [tailLayer, mem_filter, Fintype.mem_piFinset, mem_range]
  constructor
  · exact fun h => h.2
  · intro ⟨hd, hw⟩
    refine ⟨fun j => ?_, hd, hw⟩
    have hj : f j ≤ ∑ i : Fin r, f i :=
      Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

/-- Exact bijection theorem: `(tailLayer r qt ν).card = partCnt r qt ν`. -/
theorem card_tailLayer (r qt ν : ℕ) : (tailLayer r qt ν).card = partCnt r qt ν := by
  induction r generalizing qt ν with
  | zero =>
    rw [partCnt_zero]
    by_cases h : qt = 0 ∧ ν = 0
    · rw [show (if qt = 0 ∧ ν = 0 then 1 else 0) = 1 by simp [h]]
      have hsub : tailLayer 0 qt ν = {Fin.elim0} := by
        ext f
        simp only [mem_tailLayer, mem_singleton, Fin.sum_univ_zero, h.1, h.2, and_self, true_iff]
        ext i
        exact i.elim0
      rw [hsub, card_singleton]
    · rw [show (if qt = 0 ∧ ν = 0 then 1 else 0) = 0 by simp [h]]
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro f hf
      rw [mem_tailLayer] at hf
      simp only [Fin.sum_univ_zero] at hf
      exact h ⟨hf.1.symm, hf.2.symm⟩
  | succ r ihr =>
    induction qt using Nat.strong_induction_on generalizing ν with
    | ind qt ihqt =>
      rw [partCnt_succ]
      let S0 := (tailLayer (r + 1) qt ν).filter (fun f => f (Fin.last r) = 0)
      let S1 := (tailLayer (r + 1) qt ν).filter (fun f => f (Fin.last r) ≠ 0)
      have hcard_split : (tailLayer (r + 1) qt ν).card = S0.card + S1.card := by
        rw [← card_filter_add_card_filter_not (s := tailLayer (r + 1) qt ν)
          (p := fun f => f (Fin.last r) = 0)]
      have hS0 : S0.card = (tailLayer r qt ν).card := by
        apply Finset.card_bij (fun f _ => Fin.init f)
        · intro f hf
          simp only [S0, mem_filter, mem_tailLayer] at hf
          rw [mem_tailLayer]
          have hs1 := Fin.sum_univ_castSucc f
          have hs2 := Fin.sum_univ_castSucc (fun j : Fin (r + 1) => (j.val + 1) * f j)
          rw [hf.2, add_zero] at hs1
          rw [hf.2, mul_zero, add_zero] at hs2
          exact ⟨hs1.symm.trans hf.1.1, by simpa [Fin.init] using hs2.symm.trans hf.1.2⟩
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [S0, mem_filter] at hf₁ hf₂
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [hf₁.2, hf₂.2]
          · exact congrFun heq j
        · intro g hg
          rw [mem_tailLayer] at hg
          refine ⟨Fin.snoc g 0, ?_, by ext j; simp [Fin.init, Fin.snoc_castSucc]⟩
          simp only [S0, mem_filter, mem_tailLayer, Fin.snoc_last, and_true]
          constructor
          · rw [Fin.sum_univ_castSucc, Fin.snoc_last, add_zero]
            simpa [Fin.snoc_castSucc] using hg.1
          · rw [Fin.sum_univ_castSucc, Fin.snoc_last, mul_zero, add_zero]
            simpa [Fin.snoc_castSucc] using hg.2
      rw [hcard_split, hS0, ihr]
      by_cases hcond : 1 ≤ qt ∧ r + 1 ≤ ν
      · rw [show (if 1 ≤ qt ∧ r + 1 ≤ ν then partCnt r qt ν + partCnt (r + 1) (qt - 1) (ν - (r + 1)) else partCnt r qt ν) =
            partCnt r qt ν + partCnt (r + 1) (qt - 1) (ν - (r + 1)) by simp [hcond]]
        congr 1
        have hS1 : S1.card = (tailLayer (r + 1) (qt - 1) (ν - (r + 1))).card := by
          apply Finset.card_bij (fun f _ => Function.update f (Fin.last r) (f (Fin.last r) - 1))
          · intro f hf
            simp only [S1, mem_filter, mem_tailLayer] at hf
            rw [mem_tailLayer]
            have hfl : 1 ≤ f (Fin.last r) := Nat.pos_of_ne_zero hf.2
            have hs1 : ∑ j : Fin (r + 1), Function.update f (Fin.last r) (f (Fin.last r) - 1) j =
                (∑ j : Fin (r + 1), f j) - 1 := by
              rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              simp only [Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last _)]
              omega
            have hs2 : ∑ j : Fin (r + 1),
                  (j.val + 1) * Function.update f (Fin.last r) (f (Fin.last r) - 1) j =
                (∑ j : Fin (r + 1), (j.val + 1) * f j) - (r + 1) := by
              rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              simp only [Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last _),
                Fin.val_last]
              have hmul : (r + 1) * (f (Fin.last r) - 1) + (r + 1) = (r + 1) * f (Fin.last r) := by
                have := Nat.mul_sub_left_distrib (r + 1) (f (Fin.last r)) 1
                have hle : r + 1 ≤ (r + 1) * f (Fin.last r) := Nat.le_mul_of_pos_right _ hfl
                omega
              omega
            exact ⟨hs1.trans (by rw [hf.1.1]), hs2.trans (by rw [hf.1.2])⟩
          · intro f₁ hf₁ f₂ hf₂ heq
            simp only [S1, mem_filter] at hf₁ hf₂
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · have h := congrFun heq (Fin.last r)
              simp only [Function.update_self] at h
              have h1 : 1 ≤ f₁ (Fin.last r) := Nat.pos_of_ne_zero hf₁.2
              have h2 : 1 ≤ f₂ (Fin.last r) := Nat.pos_of_ne_zero hf₂.2
              omega
            · have h := congrFun heq j.castSucc
              simpa [Function.update_of_ne (Fin.castSucc_ne_last j)] using h
          · intro g hg
            rw [mem_tailLayer] at hg
            let f := Function.update g (Fin.last r) (g (Fin.last r) + 1)
            refine ⟨f, ?_, ?_⟩
            · simp only [S1, mem_filter, mem_tailLayer, f, Function.update_self, ne_eq,
                Nat.succ_ne_zero, not_false_eq_true, and_true]
              constructor
              · rw [Fin.sum_univ_castSucc]
                simp only [Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last _)]
                have hg1 := hg.1
                rw [Fin.sum_univ_castSucc] at hg1
                omega
              · rw [Fin.sum_univ_castSucc]
                simp only [Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last _),
                  Fin.val_last]
                have hg2 := hg.2
                rw [Fin.sum_univ_castSucc] at hg2
                simp only [Fin.val_last] at hg2
                have hmul : (r + 1) * (g (Fin.last r) + 1) = (r + 1) * g (Fin.last r) + (r + 1) := by
                  ring
                omega
            · ext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp [f]
              · simp [f]
        rw [hS1]
        exact ihqt (qt - 1) (by omega) (ν - (r + 1))
      · rw [show (if 1 ≤ qt ∧ r + 1 ≤ ν then partCnt r qt ν + partCnt (r + 1) (qt - 1) (ν - (r + 1)) else partCnt r qt ν) =
            partCnt r qt ν by split_ifs; rfl]
        have hS1_empty : S1 = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro f hf
          simp only [S1, mem_filter, mem_tailLayer] at hf
          have hfl : 1 ≤ f (Fin.last r) := Nat.pos_of_ne_zero hf.2
          have hqt : 1 ≤ qt := by
            have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last r))
            omega
          have hnu : r + 1 ≤ ν := by
            have := Finset.single_le_sum (f := fun j : Fin (r + 1) => (j.val + 1) * f j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last r))
            simp only [Fin.val_last] at this
            have hmul : r + 1 ≤ (r + 1) * f (Fin.last r) := Nat.le_mul_of_pos_right _ hfl
            omega
          exact hcond ⟨hqt, hnu⟩
        rw [hS1_empty, card_empty, add_zero]

/-- Exact shell count formula: `(layerRNu r q ν).card = ∑ qt ∈ range (min q ν + 1), partCnt r qt ν`. -/
theorem card_layerRNu (r q ν : ℕ) :
    (layerRNu r q ν).card = ∑ qt ∈ range (min q ν + 1), partCnt r qt ν := by
  have hbij : (layerRNu r q ν).card =
      ((range (min q ν + 1)).sigma (fun qt => tailLayer r qt ν)).card := by
    apply Finset.card_bij (fun e _ => ⟨∑ j : Fin r, e j.succ, fun j => e j.succ⟩)
    · intro e he
      rw [mem_layerRNu] at he
      simp only [Finset.mem_sigma, mem_range, mem_tailLayer]
      have hdeg := he.1
      have hidx := he.2
      rw [degE, Fin.sum_univ_succ] at hdeg
      rw [idxE, Fin.sum_univ_succ] at hidx
      simp only [Fin.val_zero, zero_mul, zero_add, Fin.val_succ] at hidx
      have hqt_le_q : (∑ j : Fin r, e j.succ) ≤ q := by omega
      have hqt_le_nu : (∑ j : Fin r, e j.succ) ≤ ν := by
        rw [← hidx]
        exact Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      exact ⟨by omega, trivial, hidx⟩
    · intro e₁ he₁ e₂ he₂ heq
      rw [mem_layerRNu] at he₁ he₂
      have htail : (fun j : Fin r => e₁ j.succ) = (fun j : Fin r => e₂ j.succ) := by
        simpa using Sigma.mk.inj_iff.mp heq |>.2
      ext i
      refine Fin.cases ?_ (fun j => congrFun htail j) i
      have h1 := he₁.1
      have h2 := he₂.1
      rw [degE, Fin.sum_univ_succ] at h1 h2
      have hsum : (∑ j : Fin r, e₁ j.succ) = ∑ j : Fin r, e₂ j.succ := by
        apply Finset.sum_congr rfl; intro j _; exact congrFun htail j
      omega
    · intro p hp
      simp only [Finset.mem_sigma, mem_range, mem_tailLayer] at hp
      refine ⟨Fin.cons (q - p.1) p.2, ?_, ?_⟩
      · rw [mem_layerRNu]
        constructor
        · rw [degE, Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, hp.2.1]
          omega
        · rw [idxE, Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.val_zero, zero_mul, zero_add, Fin.val_succ, Fin.cons_succ]
          exact hp.2.2
      · ext
        · simp [hp.2.1]
        · apply heq_of_eq
          ext j
          simp
  rw [hbij, Finset.card_sigma]
  exact Finset.sum_congr rfl fun qt _ => card_tailLayer r qt ν

/-- Key invariance for `q ≥ w`: `(layerRNu r q ν).card = (layerRNu r (min q w) ν).card` for `ν ≤ w`. -/
theorem card_layerRNu_min (r q w ν : ℕ) (hν : ν ≤ w) :
    (layerRNu r q ν).card = (layerRNu r (min q w) ν).card := by
  rw [card_layerRNu, card_layerRNu]
  have : min (min q w) ν = min q ν := by omega
  rw [this]

/-! ### 2. Universal Reverse-Taylor `T`-Basis Algebra Over Any Field `F` -/

/-- Exact alternating binomial identity over `ℤ`:
`∑_{j=0}^k (-1)^(k - j) * C(m, j) = C(m - 1, k)` for every `m ≥ 1` and `k : ℕ`. -/
theorem alt_choose_sum (m k : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ range (k + 1), ((-1 : ℤ) ^ (k - j)) * (Nat.choose m j : ℤ) =
      (Nat.choose (m - 1) k : ℤ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hshift : ∑ j ∈ range (k + 1), (-1 : ℤ) ^ (k + 1 - j) * ((n + 1).choose j : ℤ) =
        -(∑ j ∈ range (k + 1), (-1 : ℤ) ^ (k - j) * ((n + 1).choose j : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ k := by rw [Finset.mem_range] at hj; omega
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
      ring
    rw [hshift, ih, Nat.choose_succ_succ n k]
    push_cast
    ring

section TBasis

open scoped Classical

variable (F : Type*) [Field F]

/-- Local generic jet series `Z_j(w) = ∑_{m=max(1,j)}^{M-1} C(m, j) c_m w^m`
in `Polynomial (MvPolynomial ℕ F)`. -/
noncomputable def Z_poly (M j : ℕ) : Polynomial (MvPolynomial ℕ F) :=
  match j with
  | 0 => ∑ m ∈ Ico 1 M, Polynomial.monomial m (MvPolynomial.X m)
  | j + 1 =>
    ∑ m ∈ Ico (j + 1) M, Polynomial.monomial m ((Nat.choose m (j + 1) : F) • MvPolynomial.X m)

/-- Unshifted generic Hasse jet `Y_j(w) = w^{-j} Z_j(w)` (`Y_0 = Z_0`,
`Y_j = ∑_{m=j}^{M-1} C(m, j) c_m w^{m-j}` for `j ≥ 1`). -/
noncomputable def Y_poly (M j : ℕ) : Polynomial (MvPolynomial ℕ F) :=
  match j with
  | 0 => ∑ m ∈ Ico 1 M, Polynomial.monomial m (MvPolynomial.X m)
  | j + 1 =>
    ∑ m ∈ Ico (j + 1) M,
      Polynomial.monomial (m - (j + 1)) ((Nat.choose m (j + 1) : F) • MvPolynomial.X m)

/-- Universal reverse-Taylor basis polynomial `T_k(w) = ∑_{j=0}^k (-1)^(k-j) Z_j(w)`. -/
noncomputable def T_poly (M k : ℕ) : Polynomial (MvPolynomial ℕ F) :=
  ∑ j ∈ range (k + 1), (((-1 : ℤ) ^ (k - j) : ℤ) : F) • Z_poly F M j

theorem X_pow_mul_Y_poly (M j : ℕ) :
    (Polynomial.X : Polynomial (MvPolynomial ℕ F)) ^ j * Y_poly F M j = Z_poly F M j := by
  cases j with
  | zero => simp [Y_poly, Z_poly]
  | succ j =>
    simp only [Y_poly, Z_poly, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hjm : j + 1 ≤ m := (Finset.mem_Ico.mp hm).1
    rw [Polynomial.X_pow_mul_monomial, Nat.sub_add_cancel hjm]

theorem Z_poly_coeff (M j m : ℕ) :
    (Z_poly F M j).coeff m =
      if 1 ≤ m ∧ m < M then (Nat.choose m j : F) • MvPolynomial.X m else 0 := by
  cases j with
  | zero =>
    simp only [Z_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Nat.choose_zero_right, Nat.cast_one, one_smul]
    rw [Finset.sum_ite_eq']
    by_cases h : m ∈ Ico 1 M
    · have h' := Finset.mem_Ico.mp h
      simp only [h, h', ↓reduceIte, and_self]
    · have h' : ¬(1 ≤ m ∧ m < M) := by simpa [Finset.mem_Ico] using h
      simp only [h, h', ↓reduceIte]
  | succ j =>
    simp only [Z_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    by_cases h : m ∈ Ico (j + 1) M
    · have h' := Finset.mem_Ico.mp h
      have hm : 1 ≤ m ∧ m < M := ⟨by omega, h'.2⟩
      simp only [h, hm, ↓reduceIte, and_self]
    · simp only [h, ↓reduceIte]
      split_ifs with hm
      · have hlt : m < j + 1 := by
          simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at h
          omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
      · rfl

theorem Z_zero_eq_T_zero (M : ℕ) : Z_poly F M 0 = T_poly F M 0 := by
  simp [T_poly]

/-- Universal Pascal identity `Z_{j+1} = T_j + T_{j+1}` in every characteristic. -/
theorem Z_succ_eq_T_add (M j : ℕ) :
    Z_poly F M (j + 1) = T_poly F M j + T_poly F M (j + 1) := by
  unfold T_poly
  conv_rhs => rhs; rw [Finset.sum_range_succ]
  rw [Nat.sub_self, pow_zero, Int.cast_one, one_smul, ← add_assoc]
  have hcancel :
      (∑ i ∈ range (j + 1), (((-1 : ℤ) ^ (j - i) : ℤ) : F) • Z_poly F M i) +
      (∑ i ∈ range (j + 1), (((-1 : ℤ) ^ (j + 1 - i) : ℤ) : F) • Z_poly F M i) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i ≤ j := by rw [Finset.mem_range] at hi; omega
    rw [← add_smul, show j + 1 - i = (j - i) + 1 by omega, pow_succ, mul_neg_one, Int.cast_neg,
      add_neg_cancel, zero_smul]
  rw [hcancel, zero_add]

/-- Exact coefficient formula `(T_k).coeff m = C(m - 1, k) * c_m` (`1 ≤ m < M`). -/
theorem T_poly_coeff (M k m : ℕ) :
    (T_poly F M k).coeff m =
      if 1 ≤ m ∧ m < M then (Nat.choose (m - 1) k : F) • MvPolynomial.X m else 0 := by
  unfold T_poly
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : 1 ≤ m ∧ m < M
  · simp only [hm, ↓reduceIte, and_self]
    have hterm : ∀ j ∈ range (k + 1),
        (((((-1 : ℤ) ^ (k - j) : ℤ) : F) • Z_poly F M j).coeff m) =
          (((((-1 : ℤ) ^ (k - j)) * (Nat.choose m j : ℤ)) : ℤ) : F) • MvPolynomial.X m := by
      intro j _
      rw [AddMonoidAlgebra.coeff_smul_apply, Z_poly_coeff]
      simp only [hm, ↓reduceIte, and_self, smul_smul, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    congr 1
    have hsum := congrArg (Int.cast (R := F)) (alt_choose_sum m k hm.1)
    simpa only [Int.cast_sum, Int.cast_natCast] using hsum
  · simp only [hm, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    rw [AddMonoidAlgebra.coeff_smul_apply, Z_poly_coeff]
    simp only [hm, ↓reduceIte, smul_zero]

/-- Exact `w`-divisibility: `X^(k + 1) ∣ T_k(w)` in `Polynomial (MvPolynomial ℕ F)`. -/
theorem X_pow_dvd_T_poly (M k : ℕ) :
    (Polynomial.X : Polynomial (MvPolynomial ℕ F)) ^ (k + 1) ∣ T_poly F M k := by
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [T_poly_coeff]
  split_ifs with h1
  · have hlt : m - 1 < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
  · rfl

/-- Leading form of `T_k(w)` is exactly `c_{k+1} w^{k+1}` whenever `k + 1 < M`. -/
theorem T_poly_lead_coeff (M k : ℕ) (hM : k + 1 < M) :
    (T_poly F M k).coeff (k + 1) = MvPolynomial.X (k + 1) := by
  have hm : 1 ≤ k + 1 ∧ k + 1 < M := ⟨by omega, hM⟩
  rw [T_poly_coeff]
  simp [hm]

/-! ### 3. Monomial `T`-Expansion and 3-Line `SimpleUB` Sound Rank Upper Bound -/

/-- `Z`-monomial `∏_{j=0}^r Z_j^{e_j}`. -/
noncomputable def Z_mon (M r : ℕ) (e : Fin (r + 1) → ℕ) : Polynomial (MvPolynomial ℕ F) :=
  ∏ j : Fin (r + 1), (Z_poly F M j.val) ^ (e j)

/-- `T`-monomial `∏_{k=0}^r T_k^{a_k}`. -/
noncomputable def T_mon (M r : ℕ) (a : Fin (r + 1) → ℕ) : Polynomial (MvPolynomial ℕ F) :=
  ∏ k : Fin (r + 1), (T_poly F M k.val) ^ (a k)

/-- `Y`-monomial `∏_{j=0}^r Y_j^{e_j}`. -/
noncomputable def Y_mon (M r : ℕ) (e : Fin (r + 1) → ℕ) : Polynomial (MvPolynomial ℕ F) :=
  ∏ j : Fin (r + 1), (Y_poly F M j.val) ^ (e j)

theorem X_pow_idxE_mul_Y_mon (M r : ℕ) (e : Fin (r + 1) → ℕ) :
    (Polynomial.X : Polynomial (MvPolynomial ℕ F)) ^ (idxE e) * Y_mon F M r e =
      Z_mon F M r e := by
  unfold idxE Y_mon Z_mon
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [pow_mul, ← mul_pow, X_pow_mul_Y_poly]

/-- Exact `w`-divisibility of every `T`-monomial: `X^(degE a + idxE a) ∣ T^a`. -/
theorem X_pow_dvd_T_mon (M r : ℕ) (a : Fin (r + 1) → ℕ) :
    (Polynomial.X : Polynomial (MvPolynomial ℕ F)) ^ (degE a + idxE a) ∣ T_mon F M r a := by
  unfold degE idxE T_mon
  have hexp : (∑ j : Fin (r + 1), a j) + (∑ j : Fin (r + 1), j.val * a j) =
      ∑ j : Fin (r + 1), (j.val + 1) * a j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexp, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro j _
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (X_pow_dvd_T_poly F M j.val) (a j)

/-- Target `T`-exponent support of `Z^e`: all `a` with `degE a = degE e`, `idxE a ≤ idxE e`,
and `idxE e ≤ idxE a + degE e`. -/
def TSupport (r : ℕ) (e : Fin (r + 1) → ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (layerR r (degE e) (idxE e)).filter fun a => idxE e ≤ idxE a + degE e

/-- Helper: adding 1 to coordinate `j` of an exponent vector. -/
def incCoord {r : ℕ} (e : Fin (r + 1) → ℕ) (j : Fin (r + 1)) : Fin (r + 1) → ℕ :=
  Function.update e j (e j + 1)

lemma degE_incCoord {r : ℕ} (e : Fin (r + 1) → ℕ) (j : Fin (r + 1)) :
    degE (incCoord e j) = degE e + 1 := by
  unfold degE incCoord
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  have hcongr : ∑ x ∈ Finset.univ.erase j, Function.update e j (e j + 1) x =
      ∑ x ∈ Finset.univ.erase j, e x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [hcongr]
  omega

lemma idxE_incCoord {r : ℕ} (e : Fin (r + 1) → ℕ) (j : Fin (r + 1)) :
    idxE (incCoord e j) = idxE e + j.val := by
  unfold idxE incCoord
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  have hcongr : ∑ x ∈ Finset.univ.erase j, x.val * Function.update e j (e j + 1) x =
      ∑ x ∈ Finset.univ.erase j, x.val * e x :=
    Finset.sum_congr rfl fun x hx => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hcongr]
  ring

lemma Z_mon_incCoord (M r : ℕ) (e : Fin (r + 1) → ℕ) (j : Fin (r + 1)) :
    Z_mon F M r (incCoord e j) = Z_poly F M j.val * Z_mon F M r e := by
  unfold Z_mon incCoord
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self, pow_succ']
  have hcongr : ∏ x ∈ Finset.univ.erase j, (Z_poly F M x.val) ^ Function.update e j (e j + 1) x =
      ∏ x ∈ Finset.univ.erase j, (Z_poly F M x.val) ^ e x :=
    Finset.prod_congr rfl fun x hx => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hcongr, mul_assoc]

lemma T_mon_incCoord (M r : ℕ) (a : Fin (r + 1) → ℕ) (k : Fin (r + 1)) :
    T_mon F M r (incCoord a k) = T_poly F M k.val * T_mon F M r a := by
  unfold T_mon incCoord
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [Function.update_self, pow_succ']
  have hcongr : ∏ x ∈ Finset.univ.erase k, (T_poly F M x.val) ^ Function.update a k (a k + 1) x =
      ∏ x ∈ Finset.univ.erase k, (T_poly F M x.val) ^ a x :=
    Finset.prod_congr rfl fun x hx => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hcongr, mul_assoc]

/-- Universal `T`-basis monomial expansion theorem: every `Z^e` lies in the `F`-linear span
of `{ T^a : degE a = degE e, idxE a ≤ idxE e ≤ idxE a + degE e }`. -/
theorem Z_mon_mem_span_T_mon (M r : ℕ) (e : Fin (r + 1) → ℕ) :
    Z_mon F M r e ∈
      Submodule.span F (((TSupport r e).image (T_mon F M r) : Finset _) : Set _) := by
  have hgen : ∀ (q : ℕ) (e : Fin (r + 1) → ℕ), degE e = q →
      Z_mon F M r e ∈
        Submodule.span F (((TSupport r e).image (T_mon F M r) : Finset _) : Set _) := by
    intro q
    induction q with
    | zero =>
      intro e he
      have he0 : e = 0 := by
        ext j
        have hj : e j ≤ degE e :=
          Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change e j = 0
        omega
      subst he0
      apply Submodule.subset_span
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      refine ⟨0, ?_, by simp [Z_mon, T_mon]⟩
      simp [TSupport, mem_layerR, degE, idxE]
    | succ q ih =>
      intro e he
      have hex : ∃ j : Fin (r + 1), 1 ≤ e j := by
        by_contra hall
        push Not at hall
        have h0 : degE e = 0 := Finset.sum_eq_zero fun j _ => by have := hall j; omega
        omega
      obtain ⟨j, hj⟩ := hex
      let e' : Fin (r + 1) → ℕ := Function.update e j (e j - 1)
      have he_eq : e = incCoord e' j := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [incCoord, e']; omega
        · simp [incCoord, e', Function.update_of_ne hij]
      have hdeg' : degE e' = q := by
        have := degE_incCoord e' j
        rw [← he_eq, he] at this
        omega
      have hih := ih e' hdeg'
      rw [he_eq, Z_mon_incCoord]
      -- Define `mulT k`: multiplication by `T_poly F M k.val` maps `T_mon a` to `T_mon (incCoord a k)`.
      have hmul_mem : ∀ (k : Fin (r + 1)),
          k.val ≤ j.val → j.val ≤ k.val + 1 →
          ∀ p ∈ Submodule.span F (((TSupport r e').image (T_mon F M r) : Finset _) : Set _),
            T_poly F M k.val * p ∈
              Submodule.span F
                (((TSupport r (incCoord e' j)).image (T_mon F M r) : Finset _) : Set _) := by
        intro k hkj hjk p hp
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
        · intro x hx
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
          obtain ⟨a, ha, rfl⟩ := hx
          rw [← T_mon_incCoord]
          apply Submodule.subset_span
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
          refine ⟨incCoord a k, ?_, rfl⟩
          simp only [TSupport, mem_filter, mem_layerR] at ha ⊢
          rw [degE_incCoord, degE_incCoord, idxE_incCoord, idxE_incCoord]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
      cases hjv : j.val with
      | zero =>
        rw [Z_zero_eq_T_zero]
        exact hmul_mem ⟨0, Nat.succ_pos r⟩ (by simp [hjv]) (by simp [hjv]) _ hih
      | succ j' =>
        rw [Z_succ_eq_T_add, add_mul]
        have hj'lt : j' < r + 1 := by have := j.isLt; omega
        exact Submodule.add_mem _
          (hmul_mem ⟨j', hj'lt⟩ (by simp [hjv]) (by simp [hjv]) _ hih)
          (by simpa [hjv] using hmul_mem j le_rfl (by omega) _ hih)
  exact hgen (degE e) e rfl

/-! ### 4. Exact `(q, u)` Block Decomposition and Sound `SimpleUB` Theorem -/

/-- Index type for monomials `(e, a)` of `Box_r(D, w)[w] / (w^S)`. -/
def boxPairs (r D w S : ℕ) : Finset ((Fin (r + 1) → ℕ) × ℕ) :=
  boxR r D w ×ˢ range S

/-- Local site evaluation linear map on `Box_r(D, w)[w] / (w^S)`:
maps each basis monomial `w^a * Y^e` to its truncated power-series coefficients mod `w^S`. -/
noncomputable def localEval (r D w S : ℕ) :
    (boxPairs r D w S → F) →ₗ[F] (Fin S → MvPolynomial ℕ F) where
  toFun c i := ∑ p : boxPairs r D w S,
    c p • ((Polynomial.X ^ p.val.2 * Y_mon F (S + w) r p.val.1).coeff i.val)
  map_add' c₁ c₂ := by
    ext i
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Evaluation image of a single monomial `(e, a)` mod `w^S`. -/
noncomputable def evalVec (r w S : ℕ) (e : Fin (r + 1) → ℕ) (a : ℕ) :
    Fin S → MvPolynomial ℕ F :=
  fun i => (Polynomial.X ^ a * Y_mon F (S + w) r e).coeff i.val

/-- Shifted truncation operator `P ↦ (i ↦ P.coeff (i + u))` for `u : ℤ` (`0` if `i + u < 0`). -/
noncomputable def shiftTrunc (S : ℕ) (u : ℤ) :
    Polynomial (MvPolynomial ℕ F) →ₗ[F] (Fin S → MvPolynomial ℕ F) where
  toFun P i := if 0 ≤ (i.val : ℤ) + u then P.coeff ((i.val : ℤ) + u).toNat else 0
  map_add' P Q := by
    ext i
    simp only [Pi.add_apply, Polynomial.coeff_add]
    split_ifs <;> simp
  map_smul' c P := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, AddMonoidAlgebra.coeff_smul_apply]
    split_ifs <;> simp

/-- Exact shift identity: `evalVec F r w S e a = shiftTrunc F S ((idxE e : ℤ) - a) (Z_mon F (S+w) r e)`. -/
theorem evalVec_eq_shiftTrunc (r w S : ℕ) (e : Fin (r + 1) → ℕ) (a : ℕ) :
    evalVec F r w S e a =
      shiftTrunc F S ((idxE e : ℤ) - (a : ℤ)) (Z_mon F (S + w) r e) := by
  funext i
  simp only [evalVec, shiftTrunc, LinearMap.coe_mk, AddHom.coe_mk]
  have hmul : Polynomial.X ^ (idxE e) * (Polynomial.X ^ a * Y_mon F (S + w) r e) =
      Polynomial.X ^ a * Z_mon F (S + w) r e := by
    rw [← X_pow_idxE_mul_Y_mon F (S + w) r e]
    ring
  split_ifs with hnonneg
  · have hidx : ((i.val : ℤ) + ((idxE e : ℤ) - (a : ℤ))).toNat + a = i.val + idxE e := by omega
    have h1 := congrArg (fun P => P.coeff (i.val + idxE e)) hmul
    rw [Polynomial.coeff_X_pow_mul, ← hidx, Polynomial.coeff_X_pow_mul] at h1
    exact h1
  · have hlt : ¬a ≤ i.val := by omega
    rw [Polynomial.coeff_X_pow_mul']
    simp only [hlt, ↓reduceIte]

/-- Vanishing of `shiftTrunc S u (T_mon a)` whenever `degE a + idxE a ≥ S + u`. -/
theorem shiftTrunc_T_mon_eq_zero (M r S : ℕ) (u : ℤ) (a : Fin (r + 1) → ℕ)
    (hcut : (S : ℤ) + u ≤ (degE a + idxE a : ℤ)) :
    shiftTrunc F S u (T_mon F M r a) = 0 := by
  funext i
  simp only [shiftTrunc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  split_ifs with hnonneg
  · have hlt : ((i.val : ℤ) + u).toNat < degE a + idxE a := by have := i.isLt; omega
    have hdvd := (Polynomial.X_pow_dvd_iff.mp (X_pow_dvd_T_mon F M r a))
      ((i.val : ℤ) + u).toNat hlt
    exact hdvd
  · rfl

/-- Active source generators in block `(q, u)` for `u ≥ 1`. -/
def activeCount (r q w u : ℕ) : ℕ :=
  ((layerR r q w).filter fun e => u ≤ idxE e).card

/-- Surviving `T`-basis targets in block `(q, u)` for `u ≥ 1`. -/
def availCount (r q w S u : ℕ) : ℕ :=
  ((layerR r q w).filter fun a => u - q ≤ idxE a ∧ q + idxE a < S + u).card

/-- Exact closed-form `SimpleUB` rank upper bound for arbitrary order `r` and box `(D, w, S)`. -/
def simpleUB (r D w S : ℕ) : ℕ :=
  ∑ q ∈ range (D + 1),
    ((∑ a ∈ layerR r q w, (S - (q + idxE a))) +
      ∑ u ∈ Icc 1 w, min (activeCount r q w u) (availCount r q w S u))

/-- Block image subspace for fixed `(q, u)` (`u : ℤ`). -/
noncomputable def blockSub (r D w S q : ℕ) (u : ℤ) : Submodule F (Fin S → MvPolynomial ℕ F) :=
  Submodule.span F
    ((fun p : (Fin (r + 1) → ℕ) × ℕ => evalVec F r w S p.1 p.2) ''
      (((boxPairs r D w S).filter
          fun p => degE p.1 = q ∧ (idxE p.1 : ℤ) - (p.2 : ℤ) = u : Finset _) : Set _))

private lemma finrank_span_image_le {V : Type*} [AddCommGroup V] [Module F V]
    {α : Type*} (s : Finset α) (f : α → V) :
    Module.finrank F (Submodule.span F (f '' (s : Set α))) ≤ s.card := by
  classical
  rw [← Finset.coe_image]
  have hle : Module.finrank F (Submodule.span F ((s.image f : Finset V) : Set V)) ≤ (s.image f).card :=
    finrank_span_finset_le_card (s.image f)
  exact hle.trans Finset.card_image_le

private lemma finite_biSup_finset {V : Type*} [AddCommGroup V] [Module F V]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (W : ι → Submodule F V)
    (hfin : ∀ i ∈ s, Module.Finite F (W i)) :
    Module.Finite F (⨆ i ∈ s, W i : Submodule F V) := by
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), W i : Submodule F V) = ⊥ := by simp
    rw [hbot]
    infer_instance
  | insert a s ha ih =>
    rw [Finset.iSup_insert]
    have := hfin a (Finset.mem_insert_self _ _)
    have := ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
    infer_instance

private lemma finrank_iSup_finset_le {V : Type*} [AddCommGroup V] [Module F V]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (W : ι → Submodule F V)
    (hfin : ∀ i ∈ s, Module.Finite F (W i)) :
    Module.finrank F (⨆ i ∈ s, W i : Submodule F V) ≤ ∑ i ∈ s, Module.finrank F (W i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), W i : Submodule F V) = ⊥ := by simp
    rw [hbot]
    simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have := hfin a (Finset.mem_insert_self _ _)
    have := finite_biSup_finset F s W (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ s, W i : Submodule F V)
    have hih := ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
    omega

/-- Bound on `blockSub` for `u = -(m : ℤ)` (`0 ≤ m < S`): at most `#{ a ∈ layerR r q w : q + idxE a + m < S }`. -/
theorem blockSub_finrank_le_neg (r D w S q m : ℕ) :
    Module.finrank F (blockSub F r D w S q (-(m : ℤ))) ≤
      ((layerR r q w).filter fun a => q + idxE a + m < S).card := by
  let Tset := (layerR r q w).filter fun a => q + idxE a + m < S
  let fT : (Fin (r + 1) → ℕ) → (Fin S → MvPolynomial ℕ F) :=
    fun a => shiftTrunc F S (-(m : ℤ)) (T_mon F (S + w) r a)
  let targetSpan : Submodule F (Fin S → MvPolynomial ℕ F) :=
    Submodule.span F (fT '' (Tset : Set _))
  have hsub : blockSub F r D w S q (-(m : ℤ)) ≤ targetSpan := by
    unfold blockSub
    rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_image, Finset.mem_coe, mem_filter, boxPairs,
      mem_product, mem_boxR, mem_range] at hv
    obtain ⟨⟨e, a⟩, ⟨⟨⟨_, hw⟩, _⟩, hdeg, hu⟩, rfl⟩ := hv
    dsimp only at hdeg hu
    rw [evalVec_eq_shiftTrunc, hu]
    have hZ := Z_mon_mem_span_T_mon F (S + w) r e
    have hmap : shiftTrunc F S (-(m : ℤ)) (Z_mon F (S + w) r e) ∈
        Submodule.map (shiftTrunc F S (-(m : ℤ)))
          (Submodule.span F (((TSupport r e).image (T_mon F (S + w) r) : Finset _) : Set _)) :=
      Submodule.mem_map_of_mem hZ
    rw [Submodule.map_span] at hmap
    refine (Submodule.span_le.mpr ?_) hmap
    intro y hy
    simp only [Set.mem_image, Finset.coe_image, Finset.mem_coe] at hy
    obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hy
    simp only [TSupport, mem_filter, mem_layerR] at hb
    by_cases hcut : q + idxE b + m < S
    · apply Submodule.subset_span
      refine ⟨b, ?_, rfl⟩
      simp only [Finset.mem_coe, Tset, mem_filter, mem_layerR]
      exact ⟨⟨hb.1.1.trans hdeg, hb.1.2.trans hw⟩, hcut⟩
    · rw [shiftTrunc_T_mon_eq_zero F (S + w) r S (-(m : ℤ)) b (by omega)]
      exact Submodule.zero_mem _
  have : Module.Finite F targetSpan :=
    Module.Finite.span_of_finite F ((Finset.finite_toSet Tset).image fT)
  exact (Submodule.finrank_mono hsub).trans (finrank_span_image_le F Tset fT)

/-- Bound on `blockSub` for `u ≥ 1`: at most `min (activeCount r q w u) (availCount r q w S u)`. -/
theorem blockSub_finrank_le_pos (r D w S q u : ℕ) (_hu : 1 ≤ u) :
    Module.finrank F (blockSub F r D w S q (u : ℤ)) ≤
      min (activeCount r q w u) (availCount r q w S u) := by
  apply le_min
  · -- Bound 1: source generators `(e, a)` have `a = idxE e - u` uniquely determined by `e`
    unfold blockSub
    let Bset := (boxPairs r D w S).filter
      fun p => degE p.1 = q ∧ (idxE p.1 : ℤ) - (p.2 : ℤ) = (u : ℤ)
    have h1 := finrank_span_image_le F Bset (fun p => evalVec F r w S p.1 p.2)
    refine h1.trans ?_
    have hcard : Bset.card ≤ activeCount r q w u := by
      unfold activeCount
      have hsub : Bset.image Prod.fst ⊆ (layerR r q w).filter fun e => u ≤ idxE e := by
        intro e he
        simp only [Bset, mem_image, mem_filter, boxPairs, mem_product, mem_boxR, mem_range] at he
        obtain ⟨⟨e', a'⟩, ⟨⟨⟨_, hw⟩, _⟩, hdeg, hu'⟩, rfl⟩ := he
        dsimp only at hdeg hu'
        simp only [mem_filter, mem_layerR]
        exact ⟨⟨hdeg, hw⟩, by omega⟩
      have hinj : Set.InjOn Prod.fst (Bset : Set ((Fin (r + 1) → ℕ) × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        simp only [Bset, mem_coe, mem_filter] at hp₁ hp₂
        ext
        · exact congrFun heq _
        · have heq' : p₁.1 = p₂.1 := heq
          rw [heq'] at hp₁
          omega
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    exact hcard
  · -- Bound 2: `T`-basis target span `{ shiftTrunc u (T^b) : b ∈ layerR r q w, u - q ≤ idx b, q + idx b < S + u }`
    let Tset := (layerR r q w).filter fun b => u - q ≤ idxE b ∧ q + idxE b < S + u
    let fT : (Fin (r + 1) → ℕ) → (Fin S → MvPolynomial ℕ F) :=
      fun b => shiftTrunc F S (u : ℤ) (T_mon F (S + w) r b)
    let targetSpan : Submodule F (Fin S → MvPolynomial ℕ F) :=
      Submodule.span F (fT '' (Tset : Set _))
    have hsub : blockSub F r D w S q (u : ℤ) ≤ targetSpan := by
      unfold blockSub
      rw [Submodule.span_le]
      intro v hv
      simp only [Set.mem_image, Finset.mem_coe, mem_filter, boxPairs,
        mem_product, mem_boxR, mem_range] at hv
      obtain ⟨⟨e, a⟩, ⟨⟨⟨_, hw⟩, _⟩, hdeg, hu'⟩, rfl⟩ := hv
      dsimp only at hdeg hu'
      rw [evalVec_eq_shiftTrunc, hu']
      have hZ := Z_mon_mem_span_T_mon F (S + w) r e
      have hmap : shiftTrunc F S (u : ℤ) (Z_mon F (S + w) r e) ∈
          Submodule.map (shiftTrunc F S (u : ℤ))
            (Submodule.span F (((TSupport r e).image (T_mon F (S + w) r) : Finset _) : Set _)) :=
        Submodule.mem_map_of_mem hZ
      rw [Submodule.map_span] at hmap
      refine (Submodule.span_le.mpr ?_) hmap
      intro y hy
      simp only [Set.mem_image, Finset.coe_image, Finset.mem_coe] at hy
      obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hy
      simp only [TSupport, mem_filter, mem_layerR] at hb
      by_cases hcut : q + idxE b < S + u
      · apply Submodule.subset_span
        refine ⟨b, ?_, rfl⟩
        simp only [Finset.mem_coe, Tset, mem_filter, mem_layerR]
        refine ⟨⟨hb.1.1.trans hdeg, hb.1.2.trans hw⟩, ?_, hcut⟩
        omega
      · rw [shiftTrunc_T_mon_eq_zero F (S + w) r S (u : ℤ) b (by omega)]
        exact Submodule.zero_mem _
    have : Module.Finite F targetSpan :=
      Module.Finite.span_of_finite F ((Finset.finite_toSet Tset).image fT)
    exact (Submodule.finrank_mono hsub).trans (finrank_span_image_le F Tset fT)

/-- **THE 3-LINE `SimpleUB` SOUND LOCAL CONTACT RANK THEOREM (Arbitrary Order `r` and Field `F`):**
`finrank F (LinearMap.range (localEval F r D w S)) ≤ simpleUB r D w S`. -/
theorem localEval_finrank_le_simpleUB (r D w S : ℕ) :
    Module.finrank F (LinearMap.range (localEval F r D w S)) ≤ simpleUB r D w S := by
  let Uneg : Finset ℤ := (range S).image (fun m : ℕ => -(m : ℤ))
  let Upos : Finset ℤ := (Icc 1 w).image (fun u : ℕ => (u : ℤ))
  let Uall : Finset ℤ := Uneg ∪ Upos
  let Big : Submodule F (Fin S → MvPolynomial ℕ F) :=
    ⨆ q ∈ range (D + 1), ⨆ u ∈ Uall, blockSub F r D w S q u
  have hrange_le : LinearMap.range (localEval F r D w S) ≤ Big := by
    rintro v ⟨c, rfl⟩
    have hfun : localEval F r D w S c =
        ∑ p : boxPairs r D w S, c p • evalVec F r w S p.val.1 p.val.2 := by
      ext i
      simp only [localEval, evalVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply]
    rw [hfun]
    apply Submodule.sum_mem
    intro p _
    apply Submodule.smul_mem
    have hp := p.property
    simp only [boxPairs, mem_product, mem_boxR, mem_range] at hp
    let q := degE p.val.1
    let u : ℤ := (idxE p.val.1 : ℤ) - (p.val.2 : ℤ)
    have hq : q ∈ range (D + 1) := mem_range.mpr (by omega)
    have hu : u ∈ Uall := by
      simp only [Uall, Uneg, Upos, mem_union, mem_image, mem_range, mem_Icc]
      by_cases hpos : (1 : ℤ) ≤ u
      · right
        exact ⟨u.toNat, ⟨by omega, by omega⟩, by omega⟩
      · left
        exact ⟨(-u).toNat, by omega, by omega⟩
    have hmem_blk : evalVec F r w S p.val.1 p.val.2 ∈ blockSub F r D w S q u := by
      unfold blockSub
      apply Submodule.subset_span
      exact ⟨p.val, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨p.property, rfl, rfl⟩), rfl⟩
    exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hq
      (Submodule.mem_iSup_of_mem u (Submodule.mem_iSup_of_mem hu hmem_blk)))
  have hfin_blk : ∀ q u, Module.Finite F (blockSub F r D w S q u) := fun q u =>
    Module.Finite.span_of_finite F ((Finset.finite_toSet _).image _)
  have hfin_q : ∀ q ∈ range (D + 1),
      Module.Finite F (⨆ u ∈ Uall, blockSub F r D w S q u : Submodule F (Fin S → MvPolynomial ℕ F)) :=
    fun q _ => finite_biSup_finset F Uall (fun u => blockSub F r D w S q u) (fun u _ => hfin_blk q u)
  have : Module.Finite F Big :=
    finite_biSup_finset F (range (D + 1))
      (fun q => (⨆ u ∈ Uall, blockSub F r D w S q u : Submodule F (Fin S → MvPolynomial ℕ F)))
      hfin_q
  calc
    Module.finrank F (LinearMap.range (localEval F r D w S))
        ≤ Module.finrank F Big := Submodule.finrank_mono hrange_le
    _ ≤ ∑ q ∈ range (D + 1),
          Module.finrank F (⨆ u ∈ Uall, blockSub F r D w S q u : Submodule F (Fin S → MvPolynomial ℕ F)) :=
        finrank_iSup_finset_le F (range (D + 1)) _ hfin_q
    _ ≤ ∑ q ∈ range (D + 1), ∑ u ∈ Uall, Module.finrank F (blockSub F r D w S q u) :=
        Finset.sum_le_sum fun q _ => finrank_iSup_finset_le F Uall _ (fun u _ => hfin_blk q u)
    _ ≤ simpleUB r D w S := by
        unfold simpleUB
        apply Finset.sum_le_sum
        intro q _
        have hdisj : Disjoint Uneg Upos := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          simp only [Uneg, Upos, mem_image, mem_range, mem_Icc] at h1 h2
          obtain ⟨m, _, rfl⟩ := h1
          obtain ⟨u, hu, heq⟩ := h2
          omega
        rw [Finset.sum_union hdisj]
        apply Nat.add_le_add
        · rw [Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj (neg_inj.mp h))]
          calc
            ∑ m ∈ range S, Module.finrank F (blockSub F r D w S q (-(m : ℤ)))
                ≤ ∑ m ∈ range S, ((layerR r q w).filter fun a => q + idxE a + m < S).card :=
                  Finset.sum_le_sum fun m _ => blockSub_finrank_le_neg F r D w S q m
            _ = ∑ a ∈ layerR r q w, (S - (q + idxE a)) := by
                  simp only [Finset.card_filter]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro a _
                  have hfil : ((range S).filter fun m => q + idxE a + m < S) =
                      range (S - (q + idxE a)) := by
                    ext m; simp only [mem_filter, mem_range]; omega
                  rw [← Finset.card_filter, hfil, Finset.card_range]
        · rw [Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h)]
          exact Finset.sum_le_sum fun u hu =>
            blockSub_finrank_le_pos F r D w S q u (Finset.mem_Icc.mp hu).1

end TBasis

/-! ### 5. Fast Computable `Nat` DP Evaluators (Verified Bit-Exact Against `exp2_order4_boxes.c`) -/

/-- Exact DP table `P[nu][qt] = ∑_{c=0}^{qt} partCnt r c nu` (matching `exp2_order4_boxes.c`). -/
def buildBoxPTable (r w : ℕ) : Array (Array ℕ) :=
  Id.run do
    let w1 := w + 1
    let mut dp : Array (Array ℕ) := Array.replicate w1 (Array.replicate w1 0)
    dp := dp.set! 0 ((dp[0]!).set! 0 1)
    for j in [1 : r + 1] do
      for nu in [j : w1] do
        let prev := dp[nu - j]!
        let mut cur := dp[nu]!
        for qt in [1 : nu + 1] do
          cur := cur.set! qt (cur[qt]! + prev[qt - 1]!)
        dp := dp.set! nu cur
    let mut P : Array (Array ℕ) := Array.replicate w1 (Array.replicate w1 0)
    for nu in [0 : w1] do
      let row := dp[nu]!
      let mut pRow := Array.replicate w1 0
      let mut acc := 0
      for qt in [0 : w1] do
        acc := acc + row[qt]!
        pRow := pRow.set! qt acc
      P := P.set! nu pRow
    return P

/-- Exact prefix table `Pref[qc][nu] = ∑_{m=0}^{nu} P[m][qc]` (matching `exp2_order4_boxes.c`). -/
def buildBoxPrefTable (P : Array (Array ℕ)) (w : ℕ) : Array (Array ℕ) :=
  Id.run do
    let w1 := w + 1
    let mut Pref : Array (Array ℕ) := Array.replicate w1 (Array.replicate w1 0)
    for qc in [0 : w1] do
      let mut prefRow := Array.replicate w1 0
      let mut acc := 0
      for nu in [0 : w1] do
        acc := acc + (P[nu]!)[qc]!
        prefRow := prefRow.set! nu acc
      Pref := Pref.set! qc prefRow
    return Pref

/-- Fast computable `SimpleUB` evaluator matching `boxr_rank_ub_c` in `exp2_order4_boxes.c`
bit-for-bit for ANY order `r` and box `(D, w, S)`. -/
def simpleUBFast (r D w S : ℕ) : ℕ :=
  Id.run do
    let P := buildBoxPTable r w
    let Pref := buildBoxPrefTable P w
    let mut tot := 0
    for q in [0 : D + 1] do
      let qc := min q w
      let pr := Pref[qc]!
      let totQ := pr[w]!
      -- u <= 0 exact contribution
      if q < S then
        let nuMax := min w (S - q - 1)
        for nu in [0 : nuMax + 1] do
          tot := tot + (P[nu]!)[qc]! * (S - q - nu)
      -- u in [1, w] sound UB
      for u in [1 : w + 1] do
        if q < S + u then
          let wtCap := S + u - q
          let active := totQ - pr[u - 1]!
          if 0 < active then
            let loNu := u - q
            let hiNu := min (w + 1) wtCap
            let avail :=
              if loNu < hiNu then
                pr[hiNu - 1]! - (if 0 < loNu then pr[loNu - 1]! else 0)
              else 0
            tot := tot + min active avail
    return tot

/-- Fast computable Order-3 `SimpleUB` evaluator (`Track A`). -/
def simpleUB3 (D w S : ℕ) : ℕ := simpleUBFast 3 D w S

/-- Fast computable Order-4 `SimpleUB` evaluator (`Track B`). -/
def simpleUB4 (D w S : ℕ) : ℕ := simpleUBFast 4 D w S

/-- Pure kernel-reducible `Nat` summation `∑_{i=0}^{n-1} f i`. -/
def sumNat : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_eq_sum (n : ℕ) (f : ℕ → ℕ) :
    sumNat n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, Finset.sum_range_succ, ih]

/-- Pure kernel-reducible `shellCountRec r q ν = ∑_{qt ≤ min q ν} partCnt r qt ν`. -/
def shellCountRec (r q ν : ℕ) : ℕ :=
  sumNat (min q ν + 1) fun qt => partCnt r qt ν

/-- Pure functional recursive version of `simpleUB` via `partCnt` (proven identically equal
to the Finset definition `simpleUB r D w S`!). -/
def shellCount (r q ν : ℕ) : ℕ :=
  ∑ qt ∈ range (min q ν + 1), partCnt r qt ν

theorem shellCount_eq_rec (r q ν : ℕ) : shellCount r q ν = shellCountRec r q ν := by
  unfold shellCount shellCountRec
  rw [sumNat_eq_sum]

theorem shellCount_eq_card (r q ν : ℕ) : shellCount r q ν = (layerRNu r q ν).card :=
  (card_layerRNu r q ν).symm

theorem activeCount_eq_sum (r q w u : ℕ) :
    activeCount r q w u = ∑ ν ∈ Icc u w, shellCount r q ν := by
  unfold activeCount
  rw [layerR_eq_biUnion_layerRNu, Finset.filter_biUnion, Finset.card_biUnion]
  · calc
      ∑ ν ∈ range (w + 1), ((layerRNu r q ν).filter fun e => u ≤ idxE e).card
          = ∑ ν ∈ range (w + 1), if u ≤ ν then (layerRNu r q ν).card else 0 := by
            apply Finset.sum_congr rfl
            intro ν _
            by_cases h : u ≤ ν
            · rw [ite_eq_left h]
              congr 1
              rw [Finset.filter_eq_self]
              intro e he; rw [mem_layerRNu] at he; omega
            · rw [ite_eq_right h, card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he; rw [mem_layerRNu] at he; omega
      _ = ∑ ν ∈ (range (w + 1)).filter (fun ν => u ≤ ν), (layerRNu r q ν).card := by
            rw [Finset.sum_filter]
      _ = ∑ ν ∈ Icc u w, shellCount r q ν := by
            have hset : (range (w + 1)).filter (fun ν => u ≤ ν) = Icc u w := by
              ext ν; simp only [mem_filter, mem_range, mem_Icc]; omega
            rw [hset]
            exact Finset.sum_congr rfl fun ν _ => (shellCount_eq_card r q ν).symm
  · intro ν₁ _ ν₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [mem_filter, mem_layerRNu] at h1 h2
    exact hne (h1.1.2.symm.trans h2.1.2)

theorem availCount_eq_sum (r q w S u : ℕ) :
    availCount r q w S u =
      ∑ ν ∈ (range (w + 1)).filter (fun ν => u - q ≤ ν ∧ q + ν < S + u), shellCount r q ν := by
  unfold availCount
  rw [layerR_eq_biUnion_layerRNu, Finset.filter_biUnion, Finset.card_biUnion]
  · calc
      ∑ ν ∈ range (w + 1),
            ((layerRNu r q ν).filter fun a => u - q ≤ idxE a ∧ q + idxE a < S + u).card
          = ∑ ν ∈ range (w + 1),
              if u - q ≤ ν ∧ q + ν < S + u then (layerRNu r q ν).card else 0 := by
            apply Finset.sum_congr rfl
            intro ν _
            by_cases h : u - q ≤ ν ∧ q + ν < S + u
            · rw [ite_eq_left h]
              congr 1
              rw [Finset.filter_eq_self]
              intro e he; rw [mem_layerRNu] at he; omega
            · rw [ite_eq_right h, card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he; rw [mem_layerRNu] at he; omega
      _ = ∑ ν ∈ (range (w + 1)).filter (fun ν => u - q ≤ ν ∧ q + ν < S + u),
            shellCount r q ν := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro ν _
            split_ifs <;> simp [shellCount_eq_card]
  · intro ν₁ _ ν₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [mem_filter, mem_layerRNu] at h1 h2
    exact hne (h1.1.2.symm.trans h2.1.2)

/-- Pure `shellCount`-based `SimpleUB` formula proven identically equal to `simpleUB r D w S`. -/
def simpleUBSpec (r D w S : ℕ) : ℕ :=
  ∑ q ∈ range (D + 1),
    ((∑ ν ∈ range (w + 1), shellCount r q ν * (S - (q + ν))) +
      ∑ u ∈ Icc 1 w,
        min (∑ ν ∈ Icc u w, shellCount r q ν)
            (∑ ν ∈ (range (w + 1)).filter (fun ν => u - q ≤ ν ∧ q + ν < S + u),
              shellCount r q ν))

theorem simpleUB_eq_spec (r D w S : ℕ) : simpleUB r D w S = simpleUBSpec r D w S := by
  unfold simpleUB simpleUBSpec
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  · rw [layerR_eq_biUnion_layerRNu, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro ν _
      have hcongr : ∑ a ∈ layerRNu r q ν, (S - (q + idxE a)) =
          ∑ _a ∈ layerRNu r q ν, (S - (q + ν)) :=
        Finset.sum_congr rfl fun a ha => by rw [(mem_layerRNu.mp ha).2]
      rw [hcongr, Finset.sum_const, smul_eq_mul, shellCount_eq_card]
    · intro ν₁ _ ν₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [mem_layerRNu] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  · apply Finset.sum_congr rfl
    intro u _
    rw [activeCount_eq_sum, availCount_eq_sum]

/-- Pure kernel-reducible `SimpleUB` evaluator proven identically equal to `simpleUB r D w S`. -/
def simpleUBRec (r D w S : ℕ) : ℕ :=
  sumNat (D + 1) fun q =>
    (sumNat (w + 1) fun ν => shellCountRec r q ν * (S - (q + ν))) +
    sumNat w fun u0 =>
      let u := u0 + 1
      min (sumNat (w + 1) fun ν => if u ≤ ν then shellCountRec r q ν else 0)
          (sumNat (w + 1) fun ν => if u - q ≤ ν ∧ q + ν < S + u then shellCountRec r q ν else 0)

theorem simpleUB_eq_rec (r D w S : ℕ) : simpleUB r D w S = simpleUBRec r D w S := by
  rw [simpleUB_eq_spec]
  unfold simpleUBSpec simpleUBRec
  simp only [sumNat_eq_sum, ← shellCount_eq_rec]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  symm
  refine Finset.sum_bij (fun u0 _ => u0 + 1) ?_ ?_ ?_ ?_
  · intro u0 hu0
    rw [mem_range] at hu0
    rw [mem_Icc]; omega
  · intro a _ b _ h; omega
  · intro u hu
    rw [mem_Icc] at hu
    exact ⟨u - 1, mem_range.mpr (by omega), by omega⟩
  · intro u0 _
    congr 1
    · rw [← Finset.sum_filter]
      congr 1
      ext ν; simp only [mem_filter, mem_range, mem_Icc]; omega
    · rw [← Finset.sum_filter]

/-! ### 6. Kernel-Verified Cross-Checks Against `exp2_order4_boxes.c` (`r = 2, 3, 4`) -/

theorem check_r2_D8 : simpleUBFast 2 8 4 6 = 125 ∧ simpleUBRec 2 8 4 6 = 125 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem check_r2_D12 : simpleUBFast 2 12 5 9 = 359 ∧ simpleUBRec 2 12 5 9 = 359 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem check_r3_D8 : simpleUB3 8 4 6 = 153 ∧ simpleUBRec 3 8 4 6 = 153 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem check_r3_D12 : simpleUB3 12 5 9 = 481 ∧ simpleUBRec 3 12 5 9 = 481 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem check_r3_D20 : simpleUB3 20 8 15 = 3222 := by
  decide +kernel

theorem check_r3_D40 : simpleUB3 40 17 30 = 68470 := by
  decide +kernel

theorem check_r4_D8 : simpleUB4 8 4 6 = 169 ∧ simpleUBRec 4 8 4 6 = 169 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem check_r4_D12 : simpleUB4 12 6 9 = 773 ∧ simpleUBRec 4 12 6 9 = 773 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem check_r4_D18 : simpleUB4 18 9 13 = 3937 := by
  decide +kernel

theorem check_r4_D30 : simpleUB4 30 15 22 = 44279 := by
  decide +kernel

end K72Core.SimpleUB
