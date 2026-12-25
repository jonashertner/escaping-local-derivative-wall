/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ProximityPrize.SubmissionLower.K72SimpleUB
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Universal `g = 0` Plucker Identity, Exact Order-3 / Order-4 Contact Weights, and `Scale.valid`

Formalizes the shared Plucker and 2-pole contact-weight infrastructure for both Track A
(Order-3 `L_v`, `71.50b..71.90b`) and Track B (Order-4 + Order-3 `L_v`, `72.00b`):

1. Universal `Box_r(D, w)` exact moments (`boxCount`, `boxDegSum`, `boxIdxSum`) and
   exact `g = 0` Plucker quantities (`pluckerUR`, `pluckerGR`, `greedyFill`) for arbitrary
   differential jet order `r : ℕ`.
2. Universal `g = 0` Plucker identity `pluckerUR r D w L = boxDegSum r D w` for all
   `D + w ≤ L` and all `r : ℕ`, with immediate corollaries:
   - Exact 1-Pole obstruction `((A + 1) * pU - pG) - (A + 1) * degSum = -pG ≤ 0`
   - Exact 2-Pole Plucker surplus `2 * pU - degSum = +degSum`
3. Fast computable `Nat` DP evaluators `boxMomentsFast` and `pluckerG0Fast` matching
   `exp2_order4_boxes.c` bit-for-bit across `r = 2, 3, 4` (`decide +kernel` verified).
4. Full polynomial-level Order-`r` locator-line contact theorem `alongN` and 2-pole
   contact-weight theorem `two_orderN` over any infinite field `L`, with exact contact
   weights `C = (r + 1) * h`, `G = (A - K + r) + h`, instantiated explicitly as
   `two_order3` (`C = 4 h`, `G = A - K + 3 + h`) and `two_order4` (`C = 5 h`, `G = A - K + 4 + h`).
5. Exact `Scale.valid` (`horizon < p = 2,130,706,433`) kernel-verified horizon safety
   certificates for `D = 4000, 6000, 8000, 10000` and exact polytope volume formulas
   `vol4_num`, `vol5_num`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace K72Core.PluckerN

open Finset Polynomial K72Core.SimpleUB

/-! ### 1. Universal `Box_r(D, w)` Exact Moments -/

/-- Cardinality `|Box_r(D, w)|`. -/
def boxCount (r D w : ℕ) : ℕ := (boxR r D w).card

/-- Degree sum `∑_{e ∈ Box_r(D, w)} degE e`. -/
def boxDegSum (r D w : ℕ) : ℕ := ∑ e ∈ boxR r D w, degE e

/-- Index sum `∑_{e ∈ Box_r(D, w)} idxE e`. -/
def boxIdxSum (r D w : ℕ) : ℕ := ∑ e ∈ boxR r D w, idxE e

theorem boxCount_eq_sum_layerR (r D w : ℕ) :
    boxCount r D w = ∑ q ∈ range (D + 1), (layerR r q w).card := by
  unfold boxCount
  rw [boxR_eq_biUnion_layerR, Finset.card_biUnion]
  intro q₁ _ q₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [mem_layerR] at h1 h2
  exact hne (h1.1.symm.trans h2.1)

theorem boxDegSum_eq_sum_layerR (r D w : ℕ) :
    boxDegSum r D w = ∑ q ∈ range (D + 1), q * (layerR r q w).card := by
  unfold boxDegSum
  rw [boxR_eq_biUnion_layerR, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro q _
    have hcongr : ∑ e ∈ layerR r q w, degE e = ∑ _e ∈ layerR r q w, q :=
      Finset.sum_congr rfl fun e he => (mem_layerR.mp he).1
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro q₁ _ q₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_layerR] at h1 h2
    exact hne (h1.1.symm.trans h2.1)

theorem boxDegSum_eq_sum_shell (r D w : ℕ) :
    boxDegSum r D w = ∑ q ∈ range (D + 1), ∑ ν ∈ range (w + 1), q * (layerRNu r q ν).card := by
  rw [boxDegSum_eq_sum_layerR]
  apply Finset.sum_congr rfl
  intro q _
  rw [card_layerR_eq_sum, Finset.mul_sum]

theorem boxIdxSum_eq_sum_shell (r D w : ℕ) :
    boxIdxSum r D w = ∑ q ∈ range (D + 1), ∑ ν ∈ range (w + 1), ν * (layerRNu r q ν).card := by
  unfold boxIdxSum
  rw [boxR_eq_biUnion_layerR, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro q _
    rw [layerR_eq_biUnion_layerRNu, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro ν _
      have hcongr : ∑ e ∈ layerRNu r q ν, idxE e = ∑ _e ∈ layerRNu r q ν, ν :=
        Finset.sum_congr rfl fun e he => (mem_layerRNu.mp he).2
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro ν₁ _ ν₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [mem_layerRNu] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  · intro q₁ _ q₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_layerR] at h1 h2
    exact hne (h1.1.symm.trans h2.1)

/-! ### 2. Universal `g = 0` Plucker Definitions and Exact Identity `pluckerUR = boxDegSum` -/

/-- Active slice count `cCountR r w L q k = ∑_{ν ≤ w, w ≤ k + ν < w + L} shellCount r q ν`. -/
def cCountR (r w L q k : ℕ) : ℕ :=
  ∑ ν ∈ (range (w + 1)).filter (fun ν => w ≤ k + ν ∧ k + ν < w + L), shellCount r q ν

/-- `g = 0` kernel slice count `rCountR r w L q k = ∑_{ν ≤ w, q + ν + k < w + L} shellCount r q ν`. -/
def rCountR (r w L q k : ℕ) : ℕ :=
  ∑ ν ∈ (range (w + 1)).filter (fun ν => q + ν + k < w + L), shellCount r q ν

/-- Excess rank `uCountR r w L q k = cCountR r w L q k - rCountR r w L q k`. -/
def uCountR (r w L q k : ℕ) : ℕ :=
  cCountR r w L q k - rCountR r w L q k

/-- Greedy minimum degree-sum fill matching `LegacyPart166.lean`'s `greedyFillGo`. -/
def greedyFillGo (c : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | rem + 1, q, z =>
    let take := min z (c q)
    q * take + greedyFillGo c rem (q + 1) (z - take)

def greedyFill (c : ℕ → ℕ) (D z : ℕ) : ℕ :=
  greedyFillGo c (D + 1) 0 z

def gradeUR (r D w L k : ℕ) : ℕ :=
  ∑ q ∈ range (D + 1), uCountR r w L q k

def gradeNumR (r D w L k : ℕ) : ℕ :=
  ∑ q ∈ range (D + 1), q * uCountR r w L q k

def gradeGR (r D w L k : ℕ) : ℕ :=
  gradeNumR r D w L k - greedyFill (fun q => cCountR r w L q k) D (gradeUR r D w L k)

/-- Universal `g = 0` Plucker linear term `pU_r(D, w, L)`. -/
def pluckerUR (r D w L : ℕ) : ℕ :=
  ∑ k ∈ range (w + L), gradeUR r D w L k

/-- Universal `g = 0` Plucker degree-loss term `pG_r(D, w, L)`. -/
def pluckerGR (r D w L : ℕ) : ℕ :=
  ∑ k ∈ range (w + L), gradeGR r D w L k

/-- Exact slice formula for `uCountR` at `g = 0` when `q + w ≤ L`. -/
theorem uCountR_eq_filter_sum {r w L q k : ℕ} (hqL : q + w ≤ L) (_hk : k < w + L) :
    uCountR r w L q k =
      ∑ ν ∈ (range (w + 1)).filter (fun ν => w + L - q ≤ k + ν ∧ k + ν < w + L),
        shellCount r q ν := by
  unfold uCountR cCountR rCountR
  by_cases hkw : k < w
  · have hrc : ((range (w + 1)).filter fun ν => q + ν + k < w + L) = range (w + 1) := by
      ext ν; simp only [mem_filter, mem_range]; omega
    have hle : ∑ ν ∈ (range (w + 1)).filter (fun ν => w ≤ k + ν ∧ k + ν < w + L), shellCount r q ν ≤
        ∑ ν ∈ range (w + 1), shellCount r q ν :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hempty : ((range (w + 1)).filter fun ν => w + L - q ≤ k + ν ∧ k + ν < w + L) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro ν hν
      simp only [mem_filter, mem_range] at hν
      omega
    rw [hrc, Nat.sub_eq_zero_of_le hle, hempty, Finset.sum_empty]
  · have hwk : w ≤ k := by omega
    let S := (range (w + 1)).filter (fun ν => k + ν < w + L)
    let S1 := (range (w + 1)).filter (fun ν => q + ν + k < w + L)
    let S2 := (range (w + 1)).filter (fun ν => w + L - q ≤ k + ν ∧ k + ν < w + L)
    have hC : ((range (w + 1)).filter fun ν => w ≤ k + ν ∧ k + ν < w + L) = S := by
      ext ν; simp only [S, mem_filter, mem_range]; omega
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro ν h1 h2
      simp only [S1, S2, mem_filter, mem_range] at h1 h2
      omega
    have hunion : S1 ∪ S2 = S := by
      ext ν
      simp only [S, S1, S2, mem_union, mem_filter, mem_range]
      omega
    rw [hC, ← hunion, Finset.sum_union hdisj, Nat.add_sub_cancel_left]

/-- **UNIVERSAL `g = 0` PLUCKER IDENTITY (Arbitrary Order `r : ℕ`, `D + w ≤ L`):**
`pluckerUR r D w L = boxDegSum r D w` identically! -/
theorem pluckerUR_eq_degSum (r D w L : ℕ) (hL : D + w ≤ L) :
    pluckerUR r D w L = boxDegSum r D w := by
  unfold pluckerUR gradeUR
  rw [Finset.sum_comm, boxDegSum_eq_sum_shell]
  apply Finset.sum_congr rfl
  intro q hq
  have hqD : q ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have hqL : q + w ≤ L := by omega
  have hrew : ∑ k ∈ range (w + L), uCountR r w L q k =
      ∑ k ∈ range (w + L),
        ∑ ν ∈ (range (w + 1)).filter (fun ν => w + L - q ≤ k + ν ∧ k + ν < w + L),
          shellCount r q ν :=
    Finset.sum_congr rfl fun k hk => uCountR_eq_filter_sum hqL (Finset.mem_range.mp hk)
  rw [hrew]
  have hsum_ite : ∀ k ∈ range (w + L),
      (∑ ν ∈ (range (w + 1)).filter (fun ν => w + L - q ≤ k + ν ∧ k + ν < w + L),
          shellCount r q ν) =
        ∑ ν ∈ range (w + 1),
          if w + L - q ≤ k + ν ∧ k + ν < w + L then shellCount r q ν else 0 :=
    fun k _ => Finset.sum_filter _ _
  rw [Finset.sum_congr rfl hsum_ite, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ν hν
  have hνw : ν ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, shellCount_eq_card]
  have hfil : ((range (w + L)).filter fun k => w + L - q ≤ k + ν ∧ k + ν < w + L) =
      Ico (w + L - q - ν) (w + L - ν) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hfil, Nat.card_Ico, show w + L - ν - (w + L - q - ν) = q by omega]

theorem pluckerUR_order3_eq_degSum (D w : ℕ) :
    pluckerUR 3 D w (D + w) = boxDegSum 3 D w :=
  pluckerUR_eq_degSum 3 D w (D + w) le_rfl

theorem pluckerUR_order4_eq_degSum (D w : ℕ) :
    pluckerUR 4 D w (D + w) = boxDegSum 4 D w :=
  pluckerUR_eq_degSum 4 D w (D + w) le_rfl

/-- Exact 1-Pole obstruction at `g = 0`: for every order `r` and `D + w ≤ L`,
`(A + 1) * (pU - degSum) - pG = -pG ≤ 0`. -/
theorem one_pole_obstruction_g0 (r D w L A : ℕ) (hL : D + w ≤ L) :
    ((A + 1 : ℤ) * (pluckerUR r D w L : ℤ) - (pluckerGR r D w L : ℤ)) -
      (A + 1 : ℤ) * (boxDegSum r D w : ℤ) = -(pluckerGR r D w L : ℤ) := by
  rw [pluckerUR_eq_degSum r D w L hL]
  ring

/-- Exact 2-Pole Plucker surplus identity at `g = 0`:
both pole blocks together yield `+(A + 1)(B + 1) * degSum - ((A + 1) + (B + 1)) * pG`. -/
theorem two_pole_surplus_g0 (r D w L A B : ℕ) (hL : D + w ≤ L) :
    (B + 1 : ℤ) * ((A + 1 : ℤ) * (pluckerUR r D w L : ℤ) - (pluckerGR r D w L : ℤ)) +
      (A + 1 : ℤ) * ((B + 1 : ℤ) * (pluckerUR r D w L : ℤ) - (pluckerGR r D w L : ℤ)) -
      (A + 1 : ℤ) * (B + 1 : ℤ) * (boxDegSum r D w : ℤ) =
    (A + 1 : ℤ) * (B + 1 : ℤ) * (boxDegSum r D w : ℤ) -
      ((A + 1 : ℤ) + (B + 1 : ℤ)) * (pluckerGR r D w L : ℤ) := by
  rw [pluckerUR_eq_degSum r D w L hL]
  ring

/-! ### 3. Greedy Fill Optimality Theorem (Generalized from `LegacyPart166.lean`) -/

private lemma exists_sub_trim (m : ℕ → ℕ) (rem q Δ : ℕ)
    (hΔ : Δ ≤ ∑ i ∈ range rem, m (q + i)) :
    ∃ m' : ℕ → ℕ,
      (∀ i < rem, m' (q + i) ≤ m (q + i)) ∧
      (∑ i ∈ range rem, m' (q + i)) + Δ = ∑ i ∈ range rem, m (q + i) := by
  induction rem generalizing q Δ with
  | zero =>
    simp at hΔ
    exact ⟨m, fun _ hi => (Nat.not_lt_zero _ hi).elim, by simp [hΔ]⟩
  | succ rem ih =>
    rw [Finset.sum_range_succ', add_zero] at hΔ
    let d0 := min Δ (m q)
    have hrem : Δ - d0 ≤ ∑ i ∈ range rem, m (q + 1 + i) := by
      have : ∑ i ∈ range rem, m (q + 1 + i) = ∑ i ∈ range rem, m (q + (i + 1)) :=
        Finset.sum_congr rfl fun i _ => by congr 1; omega
      rw [this]; dsimp only [d0]; omega
    obtain ⟨m1, hm1_le, hm1_sum⟩ := ih (q + 1) (Δ - d0) hrem
    refine ⟨fun x => if x = q then m q - d0 else m1 x, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp [d0]
      | succ i =>
        have hne : q + (i + 1) ≠ q := by omega
        dsimp only
        simp only [hne, ↓reduceIte]
        have := hm1_le i (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [add_zero, ↓reduceIte]
      have hcongr : ∑ i ∈ range rem, (if q + (i + 1) = q then m q - d0 else m1 (q + (i + 1))) =
          ∑ i ∈ range rem, m1 (q + 1 + i) := by
        apply Finset.sum_congr rfl; intro i _
        have hne : q + (i + 1) ≠ q := by omega
        simp only [hne, ↓reduceIte]; congr 1; omega
      have hcongr2 : ∑ i ∈ range rem, m (q + (i + 1)) = ∑ i ∈ range rem, m (q + 1 + i) :=
        Finset.sum_congr rfl fun i _ => by congr 1; omega
      rw [hcongr, hcongr2]
      omega

theorem greedyFillGo_le (c : ℕ → ℕ) (rem : ℕ) :
    ∀ (m : ℕ → ℕ) q z, (∀ i < rem, m (q + i) ≤ c (q + i)) →
      (∑ i ∈ range rem, m (q + i)) = z →
      greedyFillGo c rem q z ≤ ∑ i ∈ range rem, (q + i) * m (q + i) := by
  induction rem with
  | zero => intro _ _ _ _ _; simp [greedyFillGo]
  | succ rem ih =>
    intro m q z hle hsum
    rw [Finset.sum_range_succ'] at hsum ⊢
    simp only [add_zero] at hsum ⊢
    unfold greedyFillGo
    set take := min z (c q)
    have hm0 : m q ≤ take := le_min (by omega) (by simpa using hle 0 (Nat.zero_lt_succ _))
    set Δ := take - m q
    have hshift_sum : ∑ i ∈ range rem, m (q + 1 + i) = ∑ i ∈ range rem, m (q + (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by congr 1; omega
    have hΔ : Δ ≤ ∑ i ∈ range rem, m (q + 1 + i) := by dsimp only [Δ, take]; omega
    obtain ⟨m', hm'_le, hm'_sum⟩ := exists_sub_trim m rem (q + 1) Δ hΔ
    have hih := ih m' (q + 1) (z - take)
      (fun i hi => (hm'_le i hi).trans (by
        have h1 := hle (i + 1) (by omega)
        have heq : q + 1 + i = q + (i + 1) := by omega
        rwa [heq]))
      (by dsimp only [Δ, take] at *; omega)
    have hdiff : ∑ i ∈ range rem, (q + 1 + i) * m' (q + 1 + i) + q * Δ ≤
        ∑ i ∈ range rem, (q + 1 + i) * m (q + 1 + i) := by
      have h1 : q * Δ = ∑ i ∈ range rem, q * (m (q + 1 + i) - m' (q + 1 + i)) := by
        rw [← Finset.mul_sum]
        congr 1
        have hadd : (∑ i ∈ range rem, (m (q + 1 + i) - m' (q + 1 + i))) +
            (∑ i ∈ range rem, m' (q + 1 + i)) =
            ∑ i ∈ range rem, m (q + 1 + i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i hi =>
            Nat.sub_add_cancel (hm'_le i (Finset.mem_range.mp hi))
        omega
      rw [h1, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i hi
      have hle_i := hm'_le i (Finset.mem_range.mp hi)
      calc (q + 1 + i) * m' (q + 1 + i) + q * (m (q + 1 + i) - m' (q + 1 + i))
          ≤ (q + 1 + i) * m' (q + 1 + i) + (q + 1 + i) * (m (q + 1 + i) - m' (q + 1 + i)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        _ = (q + 1 + i) * (m' (q + 1 + i) + (m (q + 1 + i) - m' (q + 1 + i))) := by rw [Nat.mul_add]
        _ = (q + 1 + i) * m (q + 1 + i) := by rw [Nat.add_sub_cancel' hle_i]
    have hcongr : ∑ i ∈ range rem, (q + 1 + i) * m (q + 1 + i) =
        ∑ i ∈ range rem, (q + (i + 1)) * m (q + (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [show q + 1 + i = q + (i + 1) by omega]
    have hqtake : q * take = q * m q + q * Δ := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hm0]
    dsimp only
    rw [← hcongr]
    change q * take + greedyFillGo c rem (q + 1) (z - take) ≤ _
    omega

/-! ### 4. Fast Computable DP Evaluators Verified Against `exp2_order4_boxes.c` -/

/-- Fast computable `(cnt, degSum, idxSum)` evaluator matching `boxr_moments_c`. -/
def boxMomentsFast (r D w : ℕ) : ℕ × ℕ × ℕ :=
  Id.run do
    let P := buildBoxPTable r w
    let Pref := buildBoxPrefTable P w
    let mut cnt := 0
    let mut deg := 0
    let mut idx := 0
    for q in [0 : D + 1] do
      let qc := min q w
      let cq := (Pref[qc]!)[w]!
      cnt := cnt + cq
      deg := deg + q * cq
      for nu in [0 : w + 1] do
        idx := idx + nu * (P[nu]!)[qc]!
    return (cnt, deg, idx)

/-- Fast computable `g = 0` Plucker `(pU, pG)` evaluator matching `boxr_plucker_g0_c`
in `exp2_order4_boxes.c` bit-for-bit for ANY order `r` and box `(D, w)` (`L = D + w`). -/
def pluckerG0Fast (r D w : ℕ) : ℕ × ℕ :=
  Id.run do
    let P := buildBoxPTable r w
    let Pref := buildBoxPrefTable P w
    let L := D + w
    let K := w + L
    let mut totU := 0
    let mut totG := 0
    for k in [0 : K] do
      let lo := if k < w then w - k else 0
      let hi := min w (w + L - 1 - k)
      if lo ≤ hi then
        let mut cArr : Array ℕ := Array.replicate (D + 1) 0
        let mut gU := 0
        let mut gNum := 0
        for q in [0 : D + 1] do
          let qc := min q w
          let pr := Pref[qc]!
          let cc := pr[hi]! - (if 0 < lo then pr[lo - 1]! else 0)
          cArr := cArr.set! q cc
          let rr :=
            if w + L ≤ q + k then 0
            else
              let remM := w + L - 1 - q - k
              if w ≤ remM then pr[w]! else pr[remM]!
          if rr < cc then
            let uu := cc - rr
            gU := gU + uu
            gNum := gNum + q * uu
        let mut rem := gU
        let mut greedy := 0
        for q in [0 : D + 1] do
          if 0 < rem then
            let take := min rem (cArr[q]!)
            greedy := greedy + q * take
            rem := rem - take
        totU := totU + gU
        totG := totG + (gNum - greedy)
    return (totU, totG)

/-- Pure kernel-reducible `g = 0` Plucker evaluators proven equal to `pluckerUR`/`pluckerGR`. -/
def cCountRec (r w L q k : ℕ) : ℕ :=
  sumNat (w + 1) fun ν => if w ≤ k + ν ∧ k + ν < w + L then shellCountRec r q ν else 0

def rCountRec (r w L q k : ℕ) : ℕ :=
  sumNat (w + 1) fun ν => if q + ν + k < w + L then shellCountRec r q ν else 0

def uCountRec (r w L q k : ℕ) : ℕ := cCountRec r w L q k - rCountRec r w L q k

def pluckerURRec (r D w L : ℕ) : ℕ :=
  sumNat (w + L) fun k => sumNat (D + 1) fun q => uCountRec r w L q k

def pluckerGRRec (r D w L : ℕ) : ℕ :=
  sumNat (w + L) fun k =>
    (sumNat (D + 1) fun q => q * uCountRec r w L q k) -
      greedyFill (fun q => cCountRec r w L q k) D (sumNat (D + 1) fun q => uCountRec r w L q k)

theorem cCountR_eq_rec (r w L q k : ℕ) : cCountR r w L q k = cCountRec r w L q k := by
  unfold cCountR cCountRec; simp only [sumNat_eq_sum, ← shellCount_eq_rec, Finset.sum_filter]

theorem rCountR_eq_rec (r w L q k : ℕ) : rCountR r w L q k = rCountRec r w L q k := by
  unfold rCountR rCountRec; simp only [sumNat_eq_sum, ← shellCount_eq_rec, Finset.sum_filter]

theorem uCountR_eq_rec (r w L q k : ℕ) : uCountR r w L q k = uCountRec r w L q k := by
  unfold uCountR uCountRec; rw [cCountR_eq_rec, rCountR_eq_rec]

theorem pluckerUR_eq_rec (r D w L : ℕ) : pluckerUR r D w L = pluckerURRec r D w L := by
  unfold pluckerUR gradeUR pluckerURRec
  simp only [sumNat_eq_sum, uCountR_eq_rec]

theorem pluckerGR_eq_rec (r D w L : ℕ) : pluckerGR r D w L = pluckerGRRec r D w L := by
  unfold pluckerGR gradeGR gradeNumR gradeUR pluckerGRRec
  simp only [sumNat_eq_sum, uCountR_eq_rec, cCountR_eq_rec]

theorem check_plucker_r2_D8 :
    boxMomentsFast 2 8 4 = (63, 309, 149) ∧ pluckerG0Fast 2 8 4 = (309, 701) := by
  decide +kernel

theorem check_plucker_r2_D12 :
    boxMomentsFast 2 12 5 = (126, 902, 376) ∧ pluckerG0Fast 2 12 5 = (902, 2873) := by
  decide +kernel

theorem check_plucker_r3_D8 :
    boxMomentsFast 3 8 4 = (78, 380, 201) ∧ pluckerG0Fast 3 8 4 = (380, 850) ∧
    pluckerURRec 3 8 4 12 = 380 ∧ pluckerGRRec 3 8 4 12 = 850 := by
  decide +kernel

theorem check_plucker_r3_D12 :
    boxMomentsFast 3 12 5 = (170, 1209, 561) ∧ pluckerG0Fast 3 12 5 = (1209, 3820) := by
  decide +kernel

theorem check_plucker_r3_D20 :
    boxMomentsFast 3 20 8 = (707, 8333, 3902) ∧ pluckerG0Fast 3 20 8 = (8333, 40309) := by
  decide +kernel

theorem check_plucker_r3_D40 :
    boxMomentsFast 3 40 17 = (7848, 186641, 95122) ∧ pluckerG0Fast 3 40 17 = (186641, 1637451) := by
  decide +kernel

theorem check_plucker_r4_D8 :
    boxMomentsFast 4 8 4 = (86, 416, 233) ∧ pluckerG0Fast 4 8 4 = (416, 935) ∧
    pluckerURRec 4 8 4 12 = 416 ∧ pluckerGRRec 4 8 4 12 = 935 := by
  decide +kernel

theorem check_plucker_r4_D12 :
    boxMomentsFast 4 12 6 = (278, 2018, 1174) ∧ pluckerG0Fast 4 12 6 = (2018, 6069) := by
  decide +kernel

theorem check_plucker_r4_D18 :
    boxMomentsFast 4 18 9 = (1067, 11602, 6983) ∧ pluckerG0Fast 4 18 9 = (11602, 48144) := by
  decide +kernel

theorem check_plucker_r4_D30 :
    boxMomentsFast 4 30 15 = (7229, 130839, 81365) ∧ pluckerG0Fast 4 30 15 = (130839, 842919) := by
  decide +kernel

/-! ### 5. Exact Order-`r` 2-Pole Contact Weights (`two_orderN`, `two_order3`, `two_order4`) -/

section ContactWeights

variable {L : Type*} [Field L]

/-- Order-`r` Hasse jet vector `(f, f^[1], ..., f^[r])`. -/
noncomputable def jetN (r : ℕ) (f : Polynomial L) : Fin (r + 1) → Polynomial L :=
  fun j => Polynomial.hasseDeriv j.val f

/-- Evaluation of an Order-`r` jet polynomial `Q : MvPolynomial (Fin (r + 1)) (Polynomial L)`
along `f`. -/
noncomputable def atJetN (r : ℕ) (Q : MvPolynomial (Fin (r + 1)) (Polynomial L))
    (f : Polynomial L) : Polynomial L :=
  MvPolynomial.eval (jetN r f) Q

/-- Shifted Taylor jet polynomial `Q(Y + jetN r f)`. -/
noncomputable def shiftJetN (r : ℕ) (Q : MvPolynomial (Fin (r + 1)) (Polynomial L))
    (f : Polynomial L) : MvPolynomial (Fin (r + 1)) (Polynomial L) :=
  MvPolynomial.eval₂ MvPolynomial.C (fun j => MvPolynomial.X j + MvPolynomial.C (jetN r f j)) Q

/-- Jet vanishing order `≥ d` at `f`: every surviving monomial of `shiftJetN r Q f` has
total degree `≥ d`. Matches `K1_13.OrderAt` verbatim for `n = r + 1`. -/
def OrderAtN (r : ℕ) (Q : MvPolynomial (Fin (r + 1)) (Polynomial L))
    (f : Polynomial L) (d : ℕ) : Prop :=
  ∀ m ∈ (shiftJetN r Q f).support, d ≤ m.sum (fun _ a => a)

/-- Weighted degree `< W` of `Q` with weight `1` on `X` and `k - j` on the `j`-th Hasse jet. -/
def WeightedDegN (r : ℕ) (Q : MvPolynomial (Fin (r + 1)) (Polynomial L)) (k W : ℕ) : Prop :=
  ∀ e ∈ Q.support, (Q.coeff e).natDegree + (∑ j : Fin (r + 1), (k - j.val) * e j) < W

/-- Directional line polynomial `t ↦ Q(jetN r f + t * jetN r U)` in `Polynomial (Polynomial L)`. -/
noncomputable def lineN (r : ℕ) (Q : MvPolynomial (Fin (r + 1)) (Polynomial L))
    (f U : Polynomial L) : Polynomial (Polynomial L) :=
  MvPolynomial.eval₂ Polynomial.C
    (fun j => Polynomial.C (jetN r f j) + Polynomial.C (jetN r U j) * Polynomial.X) Q

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R]
    (x : R) (s : Finset ι) (f : ι → Polynomial R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

theorem eval_lineN (r : ℕ) (Q : MvPolynomial (Fin (r + 1)) (Polynomial L))
    (f U : Polynomial L) (c : L) :
    (lineN r Q f U).eval (Polynomial.C c) = atJetN r Q (f + Polynomial.C c * U) := by
  unfold lineN atJetN
  change Polynomial.evalRingHom (Polynomial.C c) _ = _
  rw [MvPolynomial.hom_eval₂]
  have hC : (Polynomial.evalRingHom (Polynomial.C c)).comp Polynomial.C =
      RingHom.id (Polynomial L) :=
    RingHom.ext fun p => by simp
  rw [hC]
  change MvPolynomial.eval _ Q = MvPolynomial.eval (jetN r (f + Polynomial.C c * U)) Q
  refine congrArg (fun g => MvPolynomial.eval g Q) (funext fun j => ?_)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, jetN, map_add]
  congr 1
  rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul, mul_comm]

/-- Exact homogeneous-degree decomposition of `lineN` via `shiftJetN`. -/
theorem lineN_eq_shiftJetN (r : ℕ) (Q : MvPolynomial (Fin (r + 1)) (Polynomial L))
    (f U : Polynomial L) :
    lineN r Q f U =
      MvPolynomial.eval₂ Polynomial.C (fun j => Polynomial.C (jetN r U j) * Polynomial.X)
        (shiftJetN r Q f) := by
  unfold lineN shiftJetN
  change _ = MvPolynomial.eval₂Hom Polynomial.C (fun j => Polynomial.C (jetN r U j) * Polynomial.X)
    (MvPolynomial.eval₂ MvPolynomial.C (fun j => MvPolynomial.X j + MvPolynomial.C (jetN r f j)) Q)
  rw [MvPolynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun p => by simp
  · funext j
    simp [add_comm]

theorem lineN_coeff_eq_sum (r : ℕ) (Q : MvPolynomial (Fin (r + 1)) (Polynomial L))
    (f U : Polynomial L) (d : ℕ) :
    (lineN r Q f U).coeff d =
      ∑ m ∈ (shiftJetN r Q f).support.filter (fun m => m.sum (fun _ a => a) = d),
        (shiftJetN r Q f).coeff m * ∏ j : Fin (r + 1), (jetN r U j) ^ (m j) := by
  rw [lineN_eq_shiftJetN, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ (shiftJetN r Q f).support,
      (Polynomial.C ((shiftJetN r Q f).coeff m) *
          ∏ j : Fin (r + 1), (Polynomial.C (jetN r U j) * Polynomial.X) ^ (m j)).coeff d =
        if m.sum (fun _ a => a) = d then
          (shiftJetN r Q f).coeff m * ∏ j : Fin (r + 1), (jetN r U j) ^ (m j)
        else 0 := by
    intro m _
    have hprod : ∏ j : Fin (r + 1), (Polynomial.C (jetN r U j) * Polynomial.X) ^ (m j) =
        Polynomial.C (∏ j : Fin (r + 1), (jetN r U j) ^ (m j)) *
          Polynomial.X ^ (m.sum fun _ a => a) := by
      have h1 : ∏ j : Fin (r + 1), (Polynomial.C (jetN r U j) * Polynomial.X) ^ (m j) =
          (∏ j : Fin (r + 1), Polynomial.C ((jetN r U j) ^ (m j))) *
            (∏ j : Fin (r + 1), (Polynomial.X : Polynomial (Polynomial L)) ^ (m j)) := by
        simp only [mul_pow, Finset.prod_mul_distrib, map_pow]
      rw [h1, ← map_prod, Finset.prod_pow_eq_pow_sum]
      congr 2
      exact (Finsupp.sum_fintype m (fun _ a => a) (fun _ => rfl)).symm
    rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases h : (m.sum fun _ a => a) = d
    · simp [h]
    · have h' : d ≠ m.sum fun _ a => a := fun e => h e.symm
      simp [h, h']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]

/-- `natDegree` bound on Hasse derivatives: `(hasseDeriv j f).natDegree ≤ f.natDegree - j`. -/
lemma natDegree_hasseDeriv_le (j : ℕ) (f : Polynomial L) :
    (Polynomial.hasseDeriv j f).natDegree ≤ f.natDegree - j := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [Polynomial.hasseDeriv_coeff]
  have hgt : f.natDegree < n + j := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

private lemma lineBound_mul {P₁ P₂ : Polynomial (Polynomial L)} {b₁ b₂ τ : ℕ}
    (h₁ : ∀ j, (P₁.coeff j).natDegree ≤ b₁ + τ * j)
    (h₂ : ∀ j, (P₂.coeff j).natDegree ≤ b₂ + τ * j) (j : ℕ) :
    ((P₁ * P₂).coeff j).natDegree ≤ b₁ + b₂ + τ * j := by
  rw [Polynomial.coeff_mul]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun p hp => ?_⟩
  have hsum : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
  exact Polynomial.natDegree_mul_le.trans (by
    have ha := h₁ p.1
    have hb := h₂ p.2
    have hmul : τ * p.1 + τ * p.2 = τ * j := by rw [← Nat.mul_add, hsum]
    omega)

private lemma lineBound_pow {P : Polynomial (Polynomial L)} {b τ : ℕ}
    (h : ∀ j, (P.coeff j).natDegree ≤ b + τ * j) (e : ℕ) :
    ∀ j, ((P ^ e).coeff j).natDegree ≤ b * e + τ * j := by
  induction e with
  | zero =>
    intro j
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ e ih =>
    intro j
    rw [pow_succ]
    have hm := lineBound_mul ih h j
    have heq : b * e + b = b * (e + 1) := by ring
    omega

private lemma lineBound_prod {ι : Type*} (s : Finset ι)
    (F : ι → Polynomial (Polynomial L)) (b : ι → ℕ) {τ : ℕ}
    (h : ∀ i ∈ s, ∀ j, ((F i).coeff j).natDegree ≤ b i + τ * j) :
    ∀ j, ((∏ i ∈ s, F i).coeff j).natDegree ≤ (∑ i ∈ s, b i) + τ * j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    intro j
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact lineBound_mul (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) j

/-- Exact degree bound along a directional line `lineN r Q f U` for ANY order `r : ℕ`. -/
theorem lineN_coeff_natDegree_lt {r k W τ : ℕ} {Q : MvPolynomial (Fin (r + 1)) (Polynomial L)}
    (hQ : WeightedDegN r Q k W) (hk : r ≤ k) (hW : 0 < W)
    {f U : Polynomial L} (hf : f.natDegree ≤ k) (hU : U.natDegree ≤ k + τ) (j : ℕ) :
    ((lineN r Q f U).coeff j).natDegree < W + τ * j := by
  have hle : ((lineN r Q f U).coeff j).natDegree ≤ (W - 1) + τ * j := by
    let F : Fin (r + 1) → Polynomial (Polynomial L) :=
      fun i => Polynomial.C (jetN r f i) + Polynomial.C (jetN r U i) * Polynomial.X
    let b : Fin (r + 1) → ℕ := fun i => k - i.val
    have hF : ∀ i : Fin (r + 1), ∀ j0, ((F i).coeff j0).natDegree ≤ b i + τ * j0 := by
      intro i j0
      have ht : (jetN r f i).natDegree ≤ b i :=
        (natDegree_hasseDeriv_le i.val f).trans (by dsimp [b]; omega)
      have hu : (jetN r U i).natDegree ≤ b i + τ := by
        have h1 := (natDegree_hasseDeriv_le i.val U).trans (Nat.sub_le_sub_right hU i.val)
        have hi : i.val ≤ k := Nat.le_trans (Nat.le_of_lt_succ i.isLt) hk
        dsimp only [jetN, b]; omega
      dsimp only [F]
      rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      cases j0 with
      | zero => simpa using ht
      | succ j1 =>
        cases j1 with
        | zero => simpa using hu
        | succ j2 => simp
    unfold lineN
    rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun e he => ?_⟩
    have hC : ∀ j0, ((Polynomial.C (Q.coeff e)).coeff j0).natDegree ≤
        (Q.coeff e).natDegree + τ * j0 := by
      intro j0
      rw [Polynomial.coeff_C]
      split_ifs <;> simp
    have hprod := lineBound_prod Finset.univ (fun i => F i ^ e i) (fun i => b i * e i)
      (fun i _ => lineBound_pow (hF i) (e i))
    have hterm := lineBound_mul hC hprod j
    have hQe := hQ e he
    dsimp only [Function.comp_apply, F, b] at hterm ⊢
    omega
  omega

/-- Over an infinite field `L`, if `d ∣ F.eval (C c)` for all `c : L`, then `d ∣ F.coeff j`
for every `j : ℕ`. Proved by elementary induction on `F.natDegree` peeling one root at a time. -/
theorem coeff_dvd_of_eval_dvd [Infinite L] (F : Polynomial (Polynomial L))
    {d : Polynomial L} (h : ∀ c : L, d ∣ F.eval (Polynomial.C c)) (j : ℕ) :
    d ∣ F.coeff j := by
  have hgen : ∀ (n : ℕ) (P : Polynomial (Polynomial L)) (S : Set L),
      P.natDegree ≤ n → S.Infinite → (∀ c ∈ S, d ∣ P.eval (Polynomial.C c)) →
      ∀ k, d ∣ P.coeff k := by
    intro n
    induction n with
    | zero =>
      intro P S hdeg hS hdiv k
      obtain ⟨c₀, hc₀⟩ := hS.nonempty
      have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      cases k with
      | zero =>
        have hev := hdiv c₀ hc₀
        rw [hP, Polynomial.eval_C] at hev
        exact hev
      | succ k =>
        rw [hP, Polynomial.coeff_C_succ]
        exact dvd_zero d
    | succ n ih =>
      intro P S hdeg hS hdiv k
      obtain ⟨c₀, hc₀⟩ := hS.nonempty
      have h0 : d ∣ P.eval (Polynomial.C c₀) := hdiv c₀ hc₀
      have hdvd : (Polynomial.X - Polynomial.C (Polynomial.C c₀)) ∣
          (P - Polynomial.C (P.eval (Polynomial.C c₀))) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, sub_self]
      obtain ⟨G, hG⟩ := hdvd
      have hPeq : P = Polynomial.C (P.eval (Polynomial.C c₀)) +
          (Polynomial.X - Polynomial.C (Polynomial.C c₀)) * G := by
        rw [← hG]; ring
      have hGdeg : G.natDegree ≤ n := by
        by_cases hG0 : G = 0
        · simp [hG0]
        have hsub_deg : (P - Polynomial.C (P.eval (Polynomial.C c₀))).natDegree ≤ n + 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg (by simp))
        rw [hG, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hG0,
          Polynomial.natDegree_X_sub_C] at hsub_deg
        omega
      have hGdiv : ∀ c ∈ S \ {c₀}, d ∣ G.eval (Polynomial.C c) := by
        intro c hc
        have hne : c - c₀ ≠ 0 := sub_ne_zero.mpr hc.2
        have hdiff : d ∣ P.eval (Polynomial.C c) - P.eval (Polynomial.C c₀) :=
          dvd_sub (hdiv c hc.1) h0
        have hev : P.eval (Polynomial.C c) - P.eval (Polynomial.C c₀) =
            Polynomial.C (c - c₀) * G.eval (Polynomial.C c) := by
          have := congrArg (Polynomial.eval (Polynomial.C c)) hG
          simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
            Polynomial.eval_X, ← map_sub] at this
          exact this
        rw [hev] at hdiff
        have hinv : G.eval (Polynomial.C c) =
            Polynomial.C (c - c₀)⁻¹ * (Polynomial.C (c - c₀) * G.eval (Polynomial.C c)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
        rw [hinv]
        exact dvd_mul_of_dvd_right hdiff _
      have hGcoeff : ∀ m, d ∣ G.coeff m :=
        ih G (S \ {c₀}) hGdeg (hS.sdiff (Set.finite_singleton c₀)) hGdiv
      rw [hPeq, Polynomial.coeff_add, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      apply dvd_add
      · rw [Polynomial.coeff_C]; split_ifs
        · exact h0
        · exact dvd_zero d
      · apply dvd_sub
        · cases k with
          | zero => rw [Polynomial.coeff_X_mul_zero]; exact dvd_zero d
          | succ k => rw [Polynomial.coeff_X_mul]; exact hGcoeff k
        · exact dvd_mul_of_dvd_right (hGcoeff k) _
  exact hgen F.natDegree F Set.univ le_rfl Set.infinite_univ (fun c _ => h c) j

private lemma hasseDeriv_X_sub_C_pow (x₀ : L) (m : ℕ) :
    ∀ a : ℕ, Polynomial.hasseDeriv a ((Polynomial.X - Polynomial.C x₀) ^ m) =
      Polynomial.C (Nat.choose m a : L) * (Polynomial.X - Polynomial.C x₀) ^ (m - a) := by
  have h1 : ∀ t : ℕ, Polynomial.hasseDeriv t (Polynomial.X - Polynomial.C x₀) =
      if t = 0 then Polynomial.X - Polynomial.C x₀ else if t = 1 then 1 else 0 := by
    intro t
    cases t with
    | zero => simp [Polynomial.hasseDeriv_zero]
    | succ t =>
      cases t with
      | zero => simp [Polynomial.hasseDeriv_one]
      | succ t =>
        apply AddMonoidAlgebra.ext
        ext n
        change (Polynomial.hasseDeriv (t + 1 + 1) (Polynomial.X - Polynomial.C x₀)).coeff n =
          (if t + 1 + 1 = 0 then Polynomial.X - Polynomial.C x₀
            else if t + 1 + 1 = 1 then 1 else 0).coeff n
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_eq_right,
          Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero, Polynomial.coeff_sub,
          Polynomial.coeff_X, Polynomial.coeff_C]
        have h1 : 1 ≠ n + (t + 1 + 1) := by omega
        simp [h1]
  induction m with
  | zero =>
    intro a
    cases a with
    | zero => simp [Polynomial.hasseDeriv_zero]
    | succ a =>
      apply AddMonoidAlgebra.ext
      ext n
      change (Polynomial.hasseDeriv (a + 1) ((Polynomial.X - Polynomial.C x₀) ^ 0)).coeff n =
        (Polynomial.C (Nat.choose 0 (a + 1) : L) * (Polynomial.X - Polynomial.C x₀) ^ (0 - (a + 1))).coeff n
      rw [pow_zero, Polynomial.hasseDeriv_coeff, Polynomial.coeff_one]
      simp
  | succ k ihk =>
    intro a
    rw [pow_succ, Polynomial.hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    cases a with
    | zero =>
      simp [Polynomial.hasseDeriv_zero, pow_succ]
    | succ a =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hrest : ∑ x ∈ range a,
          Polynomial.hasseDeriv x ((Polynomial.X - Polynomial.C x₀) ^ k) *
            Polynomial.hasseDeriv (a + 1 - x) (Polynomial.X - Polynomial.C x₀) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hxlt : x < a := Finset.mem_range.mp hx
        have hne0 : a + 1 - x ≠ 0 := by omega
        have hne1 : a + 1 - x ≠ 1 := by omega
        rw [h1 (a + 1 - x)]
        simp [hne0, hne1]
      rw [hrest, zero_add, Nat.sub_self, show a + 1 - a = 1 by omega, h1 0, h1 1]
      simp only [↓reduceIte, one_ne_zero, mul_one]
      rw [ihk a, ihk (a + 1)]
      by_cases hak : a + 1 ≤ k
      · have hexp : k - a = (k - (a + 1)) + 1 := by omega
        rw [hexp, pow_succ, Nat.choose_succ_succ k a, Nat.cast_add, map_add,
          show k + 1 - (a + 1) = k - a by omega, hexp, pow_succ]
        ring
      · have hgt : k < a + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, map_zero, zero_mul, zero_mul, add_zero,
          show k + 1 - (a + 1) = 0 by omega, pow_zero, mul_one]
        rcases eq_or_lt_of_le (show k ≤ a by omega) with rfl | hklt
        · simp
        · rw [Nat.choose_eq_zero_of_lt hklt,
            Nat.choose_eq_zero_of_lt (by omega : k + 1 < a + 1)]
          simp

/-- Surjectivity of Order-`r` Hasse jets of `P * V` (`deg V ≤ r`) at any non-root `x₀` of `P`. -/
theorem exists_poly_jet_eval [Infinite L] (r : ℕ) {P : Polynomial L} {x₀ : L}
    (hx₀ : P.eval x₀ ≠ 0) (u : Fin (r + 1) → L) :
    ∃ V : Polynomial L, V.natDegree ≤ r ∧
      ∀ j : Fin (r + 1), (Polynomial.hasseDeriv j.val (P * V)).eval x₀ = u j := by
  have hbuild : ∀ m : ℕ, m ≤ r →
      ∃ V : Polynomial L, V.natDegree ≤ m ∧
        ∀ j : Fin (r + 1), j.val ≤ m → (Polynomial.hasseDeriv j.val (P * V)).eval x₀ = u j := by
    intro m
    induction m with
    | zero =>
      intro _
      let c0 := u ⟨0, Nat.succ_pos r⟩ * (P.eval x₀)⁻¹
      refine ⟨Polynomial.C c0, Polynomial.natDegree_C c0 ▸ le_rfl, ?_⟩
      intro j hj
      have hj0 : j = ⟨0, Nat.succ_pos r⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
      subst hj0
      simp [c0, Polynomial.hasseDeriv_zero, mul_comm (P.eval x₀), mul_assoc, inv_mul_cancel₀ hx₀]
    | succ m ih =>
      intro hm
      obtain ⟨V₀, hV₀deg, hV₀⟩ := ih (by omega)
      let jm : Fin (r + 1) := ⟨m + 1, by omega⟩
      let diff := u jm - (Polynomial.hasseDeriv (m + 1) (P * V₀)).eval x₀
      let cm := diff * (P.eval x₀)⁻¹
      let W := Polynomial.C cm * (Polynomial.X - Polynomial.C x₀) ^ (m + 1)
      refine ⟨V₀ + W, ?_, ?_⟩
      · have hWdeg : W.natDegree ≤ m + 1 := by
          refine Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_C, zero_add]
          refine Polynomial.natDegree_pow_le.trans ?_
          rw [Polynomial.natDegree_X_sub_C, mul_one]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) hWdeg)
      · intro j hj
        rw [mul_add, map_add, Polynomial.eval_add]
        have hW_hd : ∀ a ≤ j.val,
            (Polynomial.hasseDeriv a W).eval x₀ = if a = m + 1 then cm else 0 := by
          intro a _
          dsimp only [W]
          rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.eval_smul, smul_eq_mul,
            hasseDeriv_X_sub_C_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
          split_ifs with ham
          · subst ham; simp
          · by_cases hlt : a < m + 1
            · rw [zero_pow (by omega : m + 1 - a ≠ 0), mul_zero, mul_zero]
            · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < a), Nat.cast_zero, zero_mul, mul_zero]
        conv_lhs => rhs; rw [Polynomial.hasseDeriv_mul, eval_finset_sum]
        have hsum_W : ∑ x ∈ Finset.antidiagonal j.val,
            Polynomial.eval x₀ (Polynomial.hasseDeriv x.1 P * Polynomial.hasseDeriv x.2 W) =
            if j.val = m + 1 then P.eval x₀ * cm else 0 := by
          have hterm : ∀ x ∈ Finset.antidiagonal j.val,
              Polynomial.eval x₀ (Polynomial.hasseDeriv x.1 P * Polynomial.hasseDeriv x.2 W) =
                if x.2 = m + 1 then (Polynomial.hasseDeriv x.1 P).eval x₀ * cm else 0 := by
            intro x hx
            have hxsum : x.1 + x.2 = j.val := Finset.mem_antidiagonal.mp hx
            rw [Polynomial.eval_mul, hW_hd x.2 (by omega)]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl hterm]
          split_ifs with hjm
          · rw [Finset.sum_eq_single (0, m + 1)]
            · simp [Polynomial.hasseDeriv_zero]
            · intro x hx hne
              have hxsum := Finset.mem_antidiagonal.mp hx
              have hne2 : x.2 ≠ m + 1 := fun h2 => hne (by ext <;> omega)
              simp [hne2]
            · intro hmem
              exact (hmem (Finset.mem_antidiagonal.mpr (by omega))).elim
          · apply Finset.sum_eq_zero
            intro x hx
            have hxsum := Finset.mem_antidiagonal.mp hx
            have hne2 : x.2 ≠ m + 1 := by omega
            simp [hne2]
        rw [hsum_W]
        rcases Nat.lt_or_eq_of_le hj with hjlt | hjeq
        · have hne : j.val ≠ m + 1 := by omega
          simp only [hne, ↓reduceIte, add_zero]
          exact hV₀ j (by omega)
        · simp only [hjeq, ↓reduceIte]
          have hje : j = jm := Fin.ext hjeq
          subst hje
          dsimp only [cm, diff]
          rw [mul_comm (P.eval x₀), mul_assoc, inv_mul_cancel₀ hx₀, mul_one]
          ring
  obtain ⟨V, hVdeg, hV⟩ := hbuild r le_rfl
  exact ⟨V, hVdeg, fun j => hV j (Nat.le_of_lt_succ j.isLt)⟩

/-- Vanishing of a multivariate polynomial over an infinite field from evaluation on all vectors. -/
private lemma mvPolynomial_eq_zero_of_eval_eq_zero [Infinite L] {n : ℕ}
    (P : MvPolynomial (Fin n) L) (h : ∀ u : Fin n → L, MvPolynomial.eval u P = 0) : P = 0 :=
  MvPolynomial.funext fun u => by rw [h u, map_zero]

/-- Master Order-`r` locator-line vanishing criterion (`order_of_locator_linesN`):
over an infinite field `L`, if `(lineN r Q f (G * V)).coeff j = 0` for all `V` of degree `≤ r`
and all `j ≤ m` (for some nonzero `G : Polynomial L`), then `OrderAtN r Q f (m + 1)`. -/
theorem order_of_locator_linesN [Infinite L] (r m : ℕ)
    (Q : MvPolynomial (Fin (r + 1)) (Polynomial L)) (f G : Polynomial L) (hG : G ≠ 0)
    (h : ∀ V : Polynomial L, V.natDegree ≤ r → ∀ j ≤ m, (lineN r Q f (G * V)).coeff j = 0) :
    OrderAtN r Q f (m + 1) := by
  intro α hα
  by_contra hlt
  have hd : α.sum (fun _ a => a) ≤ m := by omega
  let d := α.sum (fun _ a => a)
  let cα : Polynomial L := (shiftJetN r Q f).coeff α
  have hcα_ne : cα ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  -- Pick infinitely many `x₀` (in fact one `x₀` outside the roots of `G * cα`).
  have hprod_ne : G * cα ≠ 0 := mul_ne_zero hG hcα_ne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : L, (G * cα).eval x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hfin : (Finset.univ : Finset (Fin (G * cα).natDegree.succ)).card ≤ (G * cα).natDegree := by
      obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq L ((G * cα).natDegree + 1)
      have hle := Polynomial.card_le_degree_of_subset_roots (p := G * cα) (Z := S)
        (fun a _ => (Polynomial.mem_roots hprod_ne).mpr (hall a))
      rw [hScard] at hle
      simp at hle
    simp at hfin
  rw [Polynomial.eval_mul] at hx₀
  have hGx₀ : G.eval x₀ ≠ 0 := left_ne_zero_of_mul hx₀
  have hcαx₀ : cα.eval x₀ ≠ 0 := right_ne_zero_of_mul hx₀
  -- Define the degree-`d` homogeneous part of `shiftJetN r Q f` evaluated at `x₀`.
  let P_d : MvPolynomial (Fin (r + 1)) L :=
    ∑ m' ∈ (shiftJetN r Q f).support.filter (fun m' => m'.sum (fun _ a => a) = d),
      MvPolynomial.monomial m' (((shiftJetN r Q f).coeff m').eval x₀)
  have hPd_zero : P_d = 0 := by
    apply mvPolynomial_eq_zero_of_eval_eq_zero
    intro u
    obtain ⟨V, hVdeg, hVu⟩ := exists_poly_jet_eval r hGx₀ u
    have hcoeff0 := h V hVdeg d hd
    have heval0 : ((lineN r Q f (G * V)).coeff d).eval x₀ = 0 := by
      rw [hcoeff0, Polynomial.eval_zero]
    rw [lineN_coeff_eq_sum, eval_finset_sum] at heval0
    dsimp only [P_d]
    rw [map_sum]
    rw [← heval0]
    apply Finset.sum_congr rfl
    intro m' _
    rw [MvPolynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_prod]
    congr 1
    rw [Finsupp.prod_fintype m' (fun n e => u n ^ e) (fun _ => pow_zero _)]
    apply Finset.prod_congr rfl
    intro j _
    rw [Polynomial.eval_pow]
    exact congrArg (· ^ m' j) (hVu j).symm
  have hcoeff_α : P_d.coeff α = cα.eval x₀ := by
    dsimp only [P_d]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', mem_filter, hα, true_and, d,
      ↓reduceIte]
    rfl
  rw [hPd_zero] at hcoeff_α
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff_α
  exact hcαx₀ hcoeff_α.symm

/-- Generalized `eq_zero_of_many_contacts`: if `P` is divisible by `(X - C (node i))^S` for all
`i ∈ A` (injective `node`) and `P.natDegree < S * A.card`, then `P = 0`. -/
theorem eq_zero_of_many_contacts {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (node : ι → L) (hinj : Function.Injective node) (S : ℕ) {P : Polynomial L}
    (hdiv : ∀ i ∈ A, (Polynomial.X - Polynomial.C (node i)) ^ S ∣ P)
    (hdeg : P.natDegree < S * A.card) : P = 0 := by
  by_contra hP
  have hprod_dvd : (∏ i ∈ A, (Polynomial.X - Polynomial.C (node i)) ^ S) ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (node i))
          (Polynomial.X - Polynomial.C (node j)) :=
        (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
          exact fun heq => hij (hinj heq))
      exact hcop.pow
    · exact hdiv
  have hdeg_prod : (∏ i ∈ A, (Polynomial.X - Polynomial.C (node i)) ^ S).natDegree = S * A.card := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => pow_ne_zero S (Polynomial.X_sub_C_ne_zero _))]
    simp [Polynomial.natDegree_pow, mul_comm]
  have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hP
  omega

/-- **MASTER ORDER-`r` LOCATOR-LINE CONTACT THEOREM (`alongN`, Arbitrary Order `r : ℕ`):**
Turns `T` physical contacts of order `S` plus shifted pole divisibility `Bpole ∣ atJetN r Q F`
(for `H ∣ F - f`) into `OrderAtN r Q f (m + 1)`.
Exact jet weight constraint: `T + H.natDegree + r ≤ k + τ`, `W + τ * m ≤ S * T + Bpole.natDegree`. -/
theorem alongN [Infinite L] {ι : Type*} [DecidableEq ι]
    {r k W m τ S T : ℕ} {Q : MvPolynomial (Fin (r + 1)) (Polynomial L)}
    {node : ι → L} (hinj : Function.Injective node) {word : ι → L} {f : Polynomial L}
    (hQ : WeightedDegN r Q k W) (hk : r ≤ k) (hW : 0 < W)
    (hphys : ∀ i : ι, ∀ F : Polynomial L, F.eval (node i) = word i →
      (Polynomial.X - Polynomial.C (node i)) ^ S ∣ atJetN r Q F)
    (hdeg : f.natDegree ≤ k)
    (hits : Finset ι) (hcard : T ≤ hits.card)
    (hhits : ∀ i ∈ hits, f.eval (node i) = word i)
    {H Bpole : Polynomial L} (hH : H ≠ 0) (hB : Bpole ≠ 0)
    (hnode : ∀ i : ι, Bpole.eval (node i) ≠ 0)
    (hPole : ∀ F : Polynomial L, H ∣ F - f → Bpole ∣ atJetN r Q F)
    (hsize : T + H.natDegree + r ≤ k + τ)
    (hcost : W + τ * m ≤ S * T + Bpole.natDegree) :
    OrderAtN r Q f (m + 1) := by
  obtain ⟨A, hsub, hcardA⟩ := Finset.exists_subset_card_eq hcard
  let R : Polynomial L := ∏ i ∈ A, (Polynomial.X - Polynomial.C (node i))
  have hR_monic : R.Monic := Polynomial.monic_prod_of_monic A _ fun i _ => Polynomial.monic_X_sub_C _
  have hR : R ≠ 0 := hR_monic.ne_zero
  have hR_deg : R.natDegree = T := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp [hcardA]
  have hR_eval : ∀ i ∈ A, R.eval (node i) = 0 := by
    intro i hi
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  apply order_of_locator_linesN r m Q f (R * H) (mul_ne_zero hR hH)
  intro V hV j hj
  let U := R * H * V
  let F := lineN r Q f U
  have hU : U.natDegree ≤ k + τ := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_mul hR hH, hR_deg]
    omega
  have hA : ∀ i ∈ A, (Polynomial.X - Polynomial.C (node i)) ^ S ∣ F.coeff j := by
    intro i hi
    apply coeff_dvd_of_eval_dvd F
    intro c
    rw [eval_lineN]
    apply hphys i
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, U, hR_eval i hi,
      zero_mul, mul_zero, add_zero]
    exact hhits i (hsub hi)
  have hpole : Bpole ∣ F.coeff j := by
    apply coeff_dvd_of_eval_dvd F
    intro c
    rw [eval_lineN]
    apply hPole
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left H R) V) _
  by_contra hne
  have hlt : (F.coeff j).natDegree < S * T + Bpole.natDegree :=
    (lineN_coeff_natDegree_lt hQ hk hW hdeg hU j).trans_le
      ((Nat.add_le_add_left (Nat.mul_le_mul_left τ hj) W).trans hcost)
  obtain ⟨q, hq⟩ := hpole
  have hnq : q ≠ 0 := fun e => hne (by rw [hq, e, mul_zero])
  rw [hq, Polynomial.natDegree_mul hB hnq] at hlt
  apply hnq
  apply eq_zero_of_many_contacts A node hinj S
  · intro i hi
    have hcop : IsCoprime (Polynomial.X - Polynomial.C (node i)) Bpole :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
        rw [Polynomial.dvd_iff_isRoot]; exact hnode i)
    exact hcop.pow_left.dvd_of_dvd_mul_left (hq ▸ hA i hi)
  · rw [hcardA]; omega

/-- Universal 2-pole cost inequality for arbitrary order `r : ℕ`:
`C_r(h) = (r + 1) * h`, matching `two_cost` at `r = 2` (`3 h`), `two_order3` at `r = 3` (`4 h`),
and `two_order4` at `r = 4` (`5 h`). -/
theorem two_costN (r n h a b : ℕ) :
    2 * h * n ≤ (n - (r + 1) * a) * h + (n - (r + 1) * b) * h + (r + 1) * h * (a + b) := by
  have h0 := Nat.mul_le_mul_right h (show n ≤ (n - (r + 1) * a) + (r + 1) * a by omega)
  have h1 := Nat.mul_le_mul_right h (show n ≤ (n - (r + 1) * b) + (r + 1) * b by omega)
  nlinarith

/-- **UNIVERSAL 2-POLE ORDER-`r` CONTACT THEOREM (`two_orderN`):**
Exact pole derivative weight `C = (r + 1) * h` and jet derivative weight `G = (T - k_base + r) + h`
(`T + 2 * h + r ≤ k + τ` where `k = k_base + h`). -/
theorem two_orderN [Infinite L] {ι : Type*} [DecidableEq ι]
    {r k W m τ S T h a b n v : ℕ} {Q : MvPolynomial (Fin (r + 1)) (Polynomial L)}
    {node : ι → L} (hinj : Function.Injective node) {word : ι → L} {f : Polynomial L}
    {B₀ B₁ : Polynomial L} (hB₀ : B₀ ≠ 0) (hB₁ : B₁ ≠ 0)
    (hdeg₀ : B₀.natDegree = h) (hdeg₁ : B₁.natDegree = h) (hcop : IsCoprime B₀ B₁)
    (hnode₀ : ∀ i : ι, B₀.eval (node i) ≠ 0) (hnode₁ : ∀ i : ι, B₁.eval (node i) ≠ 0)
    (hQ : WeightedDegN r Q k W) (hk : r ≤ k) (hW : 0 < W)
    (hphys : ∀ i : ι, ∀ F : Polynomial L, F.eval (node i) = word i →
      (Polynomial.X - Polynomial.C (node i)) ^ S ∣ atJetN r Q F)
    (hdeg : f.natDegree ≤ k)
    (hits : Finset ι) (hcard : T ≤ hits.card)
    (hhits : ∀ i ∈ hits, f.eval (node i) = word i)
    (hpole₀ : ∀ F : Polynomial L, B₀ ∣ F - f → B₀ ^ (n - (r + 1) * a) ∣ atJetN r Q F)
    (hpole₁ : ∀ F : Polynomial L, B₁ ∣ F - f → B₁ ^ (n - (r + 1) * b) ∣ atJetN r Q F)
    (hsize : T + 2 * h + r ≤ k + τ)
    (hbase : W + v ≤ S * T + 2 * h * n)
    (hcost : τ * m + (r + 1) * h * (a + b) ≤ v) :
    OrderAtN r Q f (m + 1) := by
  let H := B₀ * B₁
  let Bpole := B₀ ^ (n - (r + 1) * a) * B₁ ^ (n - (r + 1) * b)
  apply alongN (τ := τ) (H := H) (Bpole := Bpole) hinj hQ hk hW hphys hdeg hits hcard hhits
    (mul_ne_zero hB₀ hB₁)
    (mul_ne_zero (pow_ne_zero _ hB₀) (pow_ne_zero _ hB₁))
  · intro i
    dsimp only [Bpole]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow]
    exact mul_ne_zero (pow_ne_zero _ (hnode₀ i)) (pow_ne_zero _ (hnode₁ i))
  · intro F hF
    have hd0 : B₀ ^ (n - (r + 1) * a) ∣ atJetN r Q F :=
      hpole₀ F ((dvd_mul_right B₀ B₁).trans hF)
    have hd1 : B₁ ^ (n - (r + 1) * b) ∣ atJetN r Q F :=
      hpole₁ F ((dvd_mul_left B₁ B₀).trans hF)
    exact (hcop.pow).mul_dvd hd0 hd1
  · dsimp only [H]
    rw [Polynomial.natDegree_mul hB₀ hB₁, hdeg₀, hdeg₁]
    omega
  · dsimp only [Bpole]
    rw [Polynomial.natDegree_mul (pow_ne_zero _ hB₀) (pow_ne_zero _ hB₁),
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, hdeg₀, hdeg₁]
    have hc := two_costN r n h a b
    omega

/-- Explicit Order-3 specialization `two_order3`: `C = 4 * h`, `G = (A - K + 3) + h`
(`T + 2 * h + 3 ≤ (K + h) + τ`, matching `QuadColumns7065.two_order3`). -/
theorem two_order3 [Infinite L] {ι : Type*} [DecidableEq ι]
    {k W m τ S T h a b n v : ℕ} {Q : MvPolynomial (Fin 4) (Polynomial L)}
    {node : ι → L} (hinj : Function.Injective node) {word : ι → L} {f : Polynomial L}
    {B₀ B₁ : Polynomial L} (hB₀ : B₀ ≠ 0) (hB₁ : B₁ ≠ 0)
    (hdeg₀ : B₀.natDegree = h) (hdeg₁ : B₁.natDegree = h) (hcop : IsCoprime B₀ B₁)
    (hnode₀ : ∀ i : ι, B₀.eval (node i) ≠ 0) (hnode₁ : ∀ i : ι, B₁.eval (node i) ≠ 0)
    (hQ : WeightedDegN 3 Q k W) (hk : 3 ≤ k) (hW : 0 < W)
    (hphys : ∀ i : ι, ∀ F : Polynomial L, F.eval (node i) = word i →
      (Polynomial.X - Polynomial.C (node i)) ^ S ∣ atJetN 3 Q F)
    (hdeg : f.natDegree ≤ k)
    (hits : Finset ι) (hcard : T ≤ hits.card)
    (hhits : ∀ i ∈ hits, f.eval (node i) = word i)
    (hpole₀ : ∀ F : Polynomial L, B₀ ∣ F - f → B₀ ^ (n - 4 * a) ∣ atJetN 3 Q F)
    (hpole₁ : ∀ F : Polynomial L, B₁ ∣ F - f → B₁ ^ (n - 4 * b) ∣ atJetN 3 Q F)
    (hsize : T + 2 * h + 3 ≤ k + τ)
    (hbase : W + v ≤ S * T + 2 * h * n)
    (hcost : τ * m + 4 * h * (a + b) ≤ v) :
    OrderAtN 3 Q f (m + 1) :=
  two_orderN (r := 3) hinj hB₀ hB₁ hdeg₀ hdeg₁ hcop hnode₀ hnode₁ hQ hk hW hphys hdeg
    hits hcard hhits hpole₀ hpole₁ hsize hbase hcost

/-- Explicit Order-4 specialization `two_order4`: `C = 5 * h`, `G = (A - K + 4) + h`
(`T + 2 * h + 4 ≤ (K + h) + τ`, Track B `72.00b`). -/
theorem two_order4 [Infinite L] {ι : Type*} [DecidableEq ι]
    {k W m τ S T h a b n v : ℕ} {Q : MvPolynomial (Fin 5) (Polynomial L)}
    {node : ι → L} (hinj : Function.Injective node) {word : ι → L} {f : Polynomial L}
    {B₀ B₁ : Polynomial L} (hB₀ : B₀ ≠ 0) (hB₁ : B₁ ≠ 0)
    (hdeg₀ : B₀.natDegree = h) (hdeg₁ : B₁.natDegree = h) (hcop : IsCoprime B₀ B₁)
    (hnode₀ : ∀ i : ι, B₀.eval (node i) ≠ 0) (hnode₁ : ∀ i : ι, B₁.eval (node i) ≠ 0)
    (hQ : WeightedDegN 4 Q k W) (hk : 4 ≤ k) (hW : 0 < W)
    (hphys : ∀ i : ι, ∀ F : Polynomial L, F.eval (node i) = word i →
      (Polynomial.X - Polynomial.C (node i)) ^ S ∣ atJetN 4 Q F)
    (hdeg : f.natDegree ≤ k)
    (hits : Finset ι) (hcard : T ≤ hits.card)
    (hhits : ∀ i ∈ hits, f.eval (node i) = word i)
    (hpole₀ : ∀ F : Polynomial L, B₀ ∣ F - f → B₀ ^ (n - 5 * a) ∣ atJetN 4 Q F)
    (hpole₁ : ∀ F : Polynomial L, B₁ ∣ F - f → B₁ ^ (n - 5 * b) ∣ atJetN 4 Q F)
    (hsize : T + 2 * h + 4 ≤ k + τ)
    (hbase : W + v ≤ S * T + 2 * h * n)
    (hcost : τ * m + 5 * h * (a + b) ≤ v) :
    OrderAtN 4 Q f (m + 1) :=
  two_orderN (r := 4) hinj hB₀ hB₁ hdeg₀ hdeg₁ hcop hnode₀ hnode₁ hQ hk hW hphys hdeg
    hits hcard hhits hpole₀ hpole₁ hsize hbase hcost

end ContactWeights

/-! ### 6. Exact `Scale.valid` (`H < p`) Horizon Safety and Polytope Volume Checks -/

/-- KoalaBear base prime `p = 2,130,706,433`. -/
abbrev pKoala : ℕ := 2130706433

/-- KoalaBear RS degree `K_base = 131,071`. -/
abbrev kBase : ℕ := 131071

/-- Exact 2-Pole horizon `H(S, A, h, D, w) = S * A + 2 * h * (D + w)`. -/
def horizon (S A h D w : ℕ) : ℕ := S * A + 2 * h * (D + w)

/-- `Scale.valid` Frobenius-safety predicate `horizon < pKoala` (prevents char-`p` collapse). -/
def ScaleValid (S A hMax D w : ℕ) : Prop :=
  ∀ h ≤ hMax, horizon S A h D w < pKoala

theorem scaleValid_of_top {S A hMax D w : ℕ} (htop : horizon S A hMax D w < pKoala) :
    ScaleValid S A hMax D w := by
  intro h hh
  have hmono : horizon S A h D w ≤ horizon S A hMax D w := by
    unfold horizon
    have := Nat.mul_le_mul_right (D + w) (Nat.mul_le_mul_left 2 hh)
    omega
  exact lt_of_le_of_lt hmono htop

/-- Exact contact weight `C_r(h) = (r + 1) * h`. -/
def poleWeight (r h : ℕ) : ℕ := (r + 1) * h

/-- Exact jet derivative weight `G_r(A, h) = (A - kBase + r) + h`. -/
def jetWeight (r A h : ℕ) : ℕ := (A - kBase + r) + h

/-- Exact weight ratio `E_r(A, h) = G_r(A, h) / C_r(h)`. -/
def weightRatio (r A h : ℕ) : ℚ := (jetWeight r A h : ℚ) / (poleWeight r h : ℚ)

/-- Order-3 `D = 4000` (`71.50b`, `A = 177987`, `w = 1760`, `S = 2990`, `h ≤ 6485`) `Scale.valid`. -/
theorem scaleValid_O3_D4000_7150 : ScaleValid 2990 177987 6485 4000 1760 :=
  scaleValid_of_top (by decide +kernel)

/-- Order-3 `D = 4000` (`71.75b`, `A = 177746`, `w = 1760`, `S = 2990`, `h ≤ 7025`) `Scale.valid`. -/
theorem scaleValid_O3_D4000_7175 : ScaleValid 2990 177746 7025 4000 1760 :=
  scaleValid_of_top (by decide +kernel)

/-- Order-3 `D = 6000` (`71.85b`, `A = 177650`, `w = 2640`, `S = 4485`, `h ≤ 7240`) `Scale.valid`. -/
theorem scaleValid_O3_D6000_7185 : ScaleValid 4485 177650 7240 6000 2640 :=
  scaleValid_of_top (by decide +kernel)

/-- Order-3 `D = 8000` (`71.90b`, `A = 177602`, `w = 3516`, `S = 5980`, `h ≤ 7350`) `Scale.valid`. -/
theorem scaleValid_O3_D8000_7190 : ScaleValid 5980 177602 7350 8000 3516 :=
  scaleValid_of_top (by decide +kernel)

/-- Order-3 `D = 8000` (`72.00b`, `A = 177505`, `w = 3516`, `S = 5980`, `h ≤ 7571`) `Scale.valid`. -/
theorem scaleValid_O3_D8000_7200 : ScaleValid 5980 177505 7571 8000 3516 :=
  scaleValid_of_top (by decide +kernel)

/-- Order-4 `D = 6000` (`72.00b`, `A = 177505`, `w = 3120`, `S = 4560`, `h ≤ 6240`) `Scale.valid`. -/
theorem scaleValid_O4_D6000_7200 : ScaleValid 4560 177505 6240 6000 3120 :=
  scaleValid_of_top (by decide +kernel)

/-- Order-4 `D = 10000` (`72.00b`, `A = 177505`, `w = 5200`, `S = 7600`, `h ≤ 1300`) `Scale.valid`. -/
theorem scaleValid_O4_D10000_7200 : ScaleValid 7600 177505 1300 10000 5200 :=
  scaleValid_of_top (by decide +kernel)

/-- Exact 4D polytope volume `Vol_4(D', w') = (w')^3 * (24 D' - 11 w') / 864` (`Order-3`). -/
def vol4 (Dp wp : ℕ) : ℚ := (wp : ℚ) ^ 3 * (24 * (Dp : ℚ) - 11 * (wp : ℚ)) / 864

/-- Exact 5D polytope volume `Vol_5(D', w') = (w')^4 * (12 D' - 5 w') / 6912` (`Order-4`). -/
def vol5 (Dp wp : ℕ) : ℚ := (wp : ℚ) ^ 4 * (12 * (Dp : ℚ) - 5 * (wp : ℚ)) / 6912

/-- Sanity check: `24 * Vol_4(D', w') = w'^3 * (24 D' - 11 w') / 36` and
`120 * Vol_5(D', w') = 5 * w'^4 * (12 D' - 5 w') / 288`. -/
theorem vol4_factorial_eq (Dp wp : ℕ) :
    24 * vol4 Dp wp = (wp : ℚ) ^ 3 * (24 * (Dp : ℚ) - 11 * (wp : ℚ)) / 36 := by
  unfold vol4; ring

theorem vol5_factorial_eq (Dp wp : ℕ) :
    120 * vol5 Dp wp = 5 * (wp : ℚ) ^ 4 * (12 * (Dp : ℚ) - 5 * (wp : ℚ)) / 288 := by
  unfold vol5; ring

end K72Core.PluckerN
