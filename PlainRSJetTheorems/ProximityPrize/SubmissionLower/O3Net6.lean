/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ProximityPrize.SubmissionLower.High031
import ProximityPrize.SubmissionLower.O3PoleBridge7150
import ProximityPrize.SubmissionLower.O3Weigh6
import ProximityPrize.SubmissionLower.O3DivisorBox
import ProximityPrize.SubmissionLower.O3DualBooks
import ProximityPrize.SubmissionLower.O3HyperParent

/-!
# Order-3 `Fin 6` Box3 Ehrhart Geometry, `Net Ω (Fin 6)`, `O3Weigh`, `O3Focus`, and `O3Supply`

Instantiates the concrete Order-3 (`Fin 6`) algebraic geometry and filtration stack on top of
PR #887's `σ`-generic `Atlas71.Multi` core (`High006`..`High031`) and our `K72Core` + `Order3`
modules:

1. **Order-3 Jet Polytope `Box3Jet D m` & Exact Ehrhart Volume Law (`Box3Poly`):**
   - `split_cap3` & `box3_powers`: exact integer decomposition `q • box3 E D (6 * m) A =
     box3 E (q * D) (6 * (q * m)) (fun i => q * A i)` whenever `6 * m ≤ D`.
   - `box3Jet_card`: exact closed-form lattice count
     `2 * card (Box3Jet D m) = (m + 1) * (12 * m^2 + 9 * m + 2) * (D + 1) -
     m * (33 * m^3 + 59 * m^2 + 32 * m + 6)`.
   - `box3_enlarge`: `V ≤ boxSpace3 E K 4000 1764 A → enlarge V ≤ paddedBox3 E K A`
     (`D' = 4004, w' = 1770 = 6 * 295`).
   - `geometry3`, `prepared3`, `prepared3_index`, `LayerData3`, `data3_exists`, `Aligned3.data`:
     lifts `High008` + `High021` to `Fin 4 ⊕ ι` with exact volume matching
     `O3DualBooks.vol4_4004_1770_num / 864`, producing `LayerData3.four : Residual 4 R`,
     `LayerData3.five : Residual5 R`, and `LayerData3.six : Residual6 R`.
2. **Concrete `Fin 6` Filtration `O3Scale` & Mark Stamps (`O3Filtration`):**
   - `physicalPoint6`, `point6`, `stamp6` (`stamp6_prime`, `stamp6_dim = 0`, `stamp6_inj`,
     `stamp6_twoLight`), `sections6`, `filtration6 : Net Ω (Fin 6)`, `sample_top6`,
     `sections6_rank`.
   - `O3Scale`: exact canonical 2-pole weights `G = 46918 + h`, `C = 4 * h` with
     `O3Scale.valid` (`N.Valid p7000` via `O3DualBooks.o3BinCheck_scaleValid`),
     `O3Scale.sample`, and `O3Scale.scaleEq6` (`ScaleEq6.of_two_order3`).
3. **`Fin 6` `O3Weigh` (`O3Weigh.two` = `C^2 * G^(4 - dim)`, `O3Weigh.one` = `G * C`):**
   - Lifts `High031.AtlasWeigh71` directly to `Fin 6` (`jetPlaces6.card = 4`) calling
     `Atlas71.Physical.get_exact_probe`, `exp_two`, `exp_one`, `exp_erase`, and
     `NormalFloor.base` / `NormalFloor.relation` verbatim.
4. **`O3Focus` -> `O3Weigh6.Pane6` & `O3Supply` Interface:**
   - Connects `O3Focus` (`n = 5` on `slots6S`/`slots6T` + `n = 6` on `slots6`) directly to
     `K72Core.ResidualN.Focus 6` and `O3Weigh6.Pane6 rows E`.
   - Extracts unconditional `O3TwoPoleChart h` (`PoleData h` + `CRTLift` + `MarkResidues`) from
     `TwoPole7150 h` via `Koala73.Slices.Orbit.Dual71.charts` for ALL `1 ≤ h ≤ 15091`.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace Order3.O3Net6

open Finset MvPolynomial Module
open scoped Classical Pointwise

open K72Core.ResidualN K72Core.SimpleUB K72Core.PluckerN
open K72Core.FreeL16 (halfBudget BadMarkAt)
open Order3.O3Weigh6 Order3.O3DivisorBox Order3.O3DualBooks Order3.O3HyperParent
open Order3.O3PoleBridge7150

/-! ### 1. Exact `Fin 4 ⊕ ι` Order-3 Box Polytope, Ehrhart Count, and `LayerData3` -/

section Box3Poly

/-- Order-3 jet lattice polytope `{(a, b, c, d) : a + b + c + d ≤ D ∧ b + 2 c + 3 d ≤ 6 m}`
represented as a finite Sigma type when `6 * m ≤ D`. -/
def Box3Jet (D m : ℕ) :=
  Σ d : Fin (2 * m + 1),
    Σ c : Fin ((6 * m - 3 * d.val) / 2 + 1),
      Σ b : Fin (6 * m - 3 * d.val - 2 * c.val + 1),
        Fin (D - d.val - c.val - b.val + 1)

instance instFintypeBox3Jet (D m : ℕ) : Fintype (Box3Jet D m) := by
  unfold Box3Jet; infer_instance

private lemma box3Jet_ext {D m : ℕ} {x y : Box3Jet D m}
    (hd : x.1.val = y.1.val) (hc : x.2.1.val = y.2.1.val)
    (hb : x.2.2.1.val = y.2.2.1.val) (ha : x.2.2.2.val = y.2.2.2.val) : x = y := by
  rcases x with ⟨⟨d, _⟩, ⟨c, _⟩, ⟨b, _⟩, ⟨a, _⟩⟩
  rcases y with ⟨⟨d', _⟩, ⟨c', _⟩, ⟨b', _⟩, ⟨a', _⟩⟩
  dsimp only at hd hc hb ha
  subst d' c' b' a'
  rfl

/-- Exact inner `(c, b)` slice cardinality and `(b + c)` weight sum for `M = 2 * k`. -/
private lemma inner_even_sum (k : ℕ) :
    (∑ c ∈ range (k + 1), (2 * k - 2 * c + 1)) = (k + 1) ^ 2 ∧
    (∑ c ∈ range (k + 1), ((2 * k - 2 * c) * (2 * k - 2 * c + 1) / 2 + c * (2 * k - 2 * c + 1))) =
      k * (k + 1) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ c ∈ range (k + 2), (2 * (k + 1) - 2 * c + 1) =
        (2 * k + 3) + ∑ c ∈ range (k + 1), (2 * k - 2 * c + 1) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.mul_zero, Nat.sub_zero]
      have h0 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [h0]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      have := Finset.mem_range.mp hc
      omega
    have h2 : ∑ c ∈ range (k + 2),
          ((2 * (k + 1) - 2 * c) * (2 * (k + 1) - 2 * c + 1) / 2 +
            c * (2 * (k + 1) - 2 * c + 1)) =
        (k + 1) * (2 * k + 3) +
          ∑ c ∈ range (k + 1),
            (((2 * k - 2 * c) * (2 * k - 2 * c + 1) / 2 + c * (2 * k - 2 * c + 1)) +
              (2 * k - 2 * c + 1)) := by
      rw [Finset.sum_range_succ']
      have h0 : (2 * (k + 1) - 2 * 0) * (2 * (k + 1) - 2 * 0 + 1) / 2 +
          0 * (2 * (k + 1) - 2 * 0 + 1) = (k + 1) * (2 * k + 3) := by
        have : (2 * (k + 1)) * (2 * k + 3) = 2 * ((k + 1) * (2 * k + 3)) := by ring
        simp only [Nat.mul_zero, Nat.sub_zero, zero_mul, add_zero]
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, this, Nat.mul_div_right _ (by decide)]
      rw [h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      have hck : c ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
      have heq : 2 * (k + 1) - 2 * (c + 1) = 2 * k - 2 * c := by omega
      rw [heq]
      ring
    rw [h1, ih.1]
    rw [h2, Finset.sum_add_distrib, ih.1, ih.2]
    constructor <;> ring

/-- Exact inner `(c, b)` slice cardinality and `2 * (b + c)` weight sum for `M = 2 * k + 1`. -/
private lemma inner_odd_sum (k : ℕ) :
    (∑ c ∈ range (k + 1), (2 * k + 1 - 2 * c + 1)) = (k + 1) * (k + 2) ∧
    (2 * ∑ c ∈ range (k + 1),
      ((2 * k + 1 - 2 * c) * (2 * k + 1 - 2 * c + 1) / 2 + c * (2 * k + 1 - 2 * c + 1))) =
      (k + 1) * (k + 2) * (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ c ∈ range (k + 2), (2 * (k + 1) + 1 - 2 * c + 1) =
        (2 * k + 4) + ∑ c ∈ range (k + 1), (2 * k + 1 - 2 * c + 1) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.mul_zero, Nat.sub_zero]
      have h0 : 2 * (k + 1) + 1 + 1 = 2 * k + 4 := by omega
      rw [h0]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      have := Finset.mem_range.mp hc
      omega
    have h2 : ∑ c ∈ range (k + 2),
          ((2 * (k + 1) + 1 - 2 * c) * (2 * (k + 1) + 1 - 2 * c + 1) / 2 +
            c * (2 * (k + 1) + 1 - 2 * c + 1)) =
        (2 * k + 3) * (k + 2) +
          ∑ c ∈ range (k + 1),
            (((2 * k + 1 - 2 * c) * (2 * k + 1 - 2 * c + 1) / 2 + c * (2 * k + 1 - 2 * c + 1)) +
              (2 * k + 1 - 2 * c + 1)) := by
      rw [Finset.sum_range_succ']
      have h0 : (2 * (k + 1) + 1 - 2 * 0) * (2 * (k + 1) + 1 - 2 * 0 + 1) / 2 +
          0 * (2 * (k + 1) + 1 - 2 * 0 + 1) = (2 * k + 3) * (k + 2) := by
        simp only [Nat.mul_zero, Nat.sub_zero, zero_mul, add_zero]
        have : (2 * k + 3) * (2 * k + 4) = 2 * ((2 * k + 3) * (k + 2)) := by ring
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
          show 2 * k + 3 + 1 = 2 * k + 4 by omega, this, Nat.mul_div_right _ (by decide)]
      rw [h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      have hck : c ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
      have heq : 2 * (k + 1) + 1 - 2 * (c + 1) = 2 * k + 1 - 2 * c := by omega
      rw [heq]
      ring
    have h2' : 2 * ∑ c ∈ range (k + 2),
          ((2 * (k + 1) + 1 - 2 * c) * (2 * (k + 1) + 1 - 2 * c + 1) / 2 +
            c * (2 * (k + 1) + 1 - 2 * c + 1)) =
        2 * ((2 * k + 3) * (k + 2)) +
          2 * (∑ c ∈ range (k + 1),
            ((2 * k + 1 - 2 * c) * (2 * k + 1 - 2 * c + 1) / 2 + c * (2 * k + 1 - 2 * c + 1))) +
          2 * (∑ c ∈ range (k + 1), (2 * k + 1 - 2 * c + 1)) := by
      rw [h2, Finset.sum_add_distrib]
      ring
    exact ⟨by rw [h1, ih.1]; ring, by rw [h2', ih.1, ih.2]; ring⟩

/-- Exact row sum over `b ∈ [0..r]` of `(D' - b + 1)`. -/
private lemma row_b_sum {D' r : ℕ} (hr : r ≤ D') :
    ∑ b ∈ range (r + 1), (D' - b + 1) = (r + 1) * (D' + 1) - r * (r + 1) / 2 := by
  have hsum : (∑ b ∈ range (r + 1), (D' - b + 1)) + ∑ b ∈ range (r + 1), b = (r + 1) * (D' + 1) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ b ∈ range (r + 1), (D' - b + 1 + b)
        = ∑ _b ∈ range (r + 1), (D' + 1) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
          omega
      _ = (r + 1) * (D' + 1) := by simp
  have htri : ∑ b ∈ range (r + 1), b = r * (r + 1) / 2 := by
    simp [Finset.sum_range_id, Nat.mul_comm]
  rw [htri] at hsum
  omega

/-- Exact `2 * slice(d)` formula for even `d = 2 * j` (`k = 3 * (m - j)`). -/
private lemma box3_slice_even {D m j : ℕ} (hd : 6 * m ≤ D) (hj : j ≤ m) :
    let d := 2 * j
    let k := 3 * (m - j)
    2 * ∑ c ∈ range ((6 * m - 3 * d) / 2 + 1),
        ∑ b ∈ range (6 * m - 3 * d - 2 * c + 1), (D - d - c - b + 1) =
      2 * ((k + 1) ^ 2 * (D + 1 - d) - k * (k + 1) ^ 2) := by
  intro d k
  have hdiv : (6 * m - 3 * d) / 2 = k := by omega
  have h2k : 6 * m - 3 * d = 2 * k := by omega
  rw [hdiv]
  have hinner : ∑ c ∈ range (k + 1),
      ∑ b ∈ range (6 * m - 3 * d - 2 * c + 1), (D - d - c - b + 1) =
      (k + 1) ^ 2 * (D + 1 - d) - k * (k + 1) ^ 2 := by
    have hsplit : (∑ c ∈ range (k + 1),
          ∑ b ∈ range (2 * k - 2 * c + 1), (D - d - c - b + 1)) +
        (∑ c ∈ range (k + 1),
          ((2 * k - 2 * c) * (2 * k - 2 * c + 1) / 2 + c * (2 * k - 2 * c + 1))) =
        (∑ c ∈ range (k + 1), (2 * k - 2 * c + 1)) * (D + 1 - d) := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hck : c ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
      have hr : 2 * k - 2 * c ≤ D - d - c := by omega
      rw [row_b_sum hr]
      have htri_le : (2 * k - 2 * c) * (2 * k - 2 * c + 1) / 2 ≤
          (2 * k - 2 * c + 1) * (D - d - c + 1) := by
        have h1 : (2 * k - 2 * c) / 2 ≤ D - d - c + 1 := by omega
        have h2 : (2 * k - 2 * c) * (2 * k - 2 * c + 1) / 2 =
            (2 * k - 2 * c + 1) * (k - c) := by
          have : (2 * k - 2 * c) * (2 * k - 2 * c + 1) = 2 * ((2 * k - 2 * c + 1) * (k - c)) := by
            have : 2 * k - 2 * c = 2 * (k - c) := by omega
            rw [this]; ring
          rw [this, Nat.mul_div_right _ (by decide)]
        rw [h2]
        exact Nat.mul_le_mul_left _ (by omega)
      have hDeq : (D - d - c + 1) + c = D + 1 - d := by omega
      have hmul : (2 * k - 2 * c + 1) * (D - d - c + 1) + c * (2 * k - 2 * c + 1) =
          (2 * k - 2 * c + 1) * (D + 1 - d) := by
        rw [mul_comm c, ← mul_add, hDeq]
      omega
    rw [h2k]
    have hev := inner_even_sum k
    rw [hev.1, hev.2] at hsplit
    omega
  rw [hinner]

/-- Exact `2 * slice(d)` formula for odd `d = 2 * j + 1` (`k = 3 * (m - 1 - j) + 1`). -/
private lemma box3_slice_odd {D m j : ℕ} (hd : 6 * m ≤ D) (hj : j < m) :
    let d := 2 * j + 1
    let k := 3 * (m - 1 - j) + 1
    2 * ∑ c ∈ range ((6 * m - 3 * d) / 2 + 1),
        ∑ b ∈ range (6 * m - 3 * d - 2 * c + 1), (D - d - c - b + 1) =
      2 * ((k + 1) * (k + 2) * (D + 1 - d)) - (k + 1) * (k + 2) * (2 * k + 1) := by
  intro d k
  have hdiv : (6 * m - 3 * d) / 2 = k := by omega
  have h2k : 6 * m - 3 * d = 2 * k + 1 := by omega
  rw [hdiv, h2k]
  have hsplit : (∑ c ∈ range (k + 1),
        ∑ b ∈ range (2 * k + 1 - 2 * c + 1), (D - d - c - b + 1)) +
      (∑ c ∈ range (k + 1),
        ((2 * k + 1 - 2 * c) * (2 * k + 1 - 2 * c + 1) / 2 + c * (2 * k + 1 - 2 * c + 1))) =
      (∑ c ∈ range (k + 1), (2 * k + 1 - 2 * c + 1)) * (D + 1 - d) := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hck : c ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
    have hr : 2 * k + 1 - 2 * c ≤ D - d - c := by omega
    rw [row_b_sum hr]
    have htri_le : (2 * k + 1 - 2 * c) * (2 * k + 1 - 2 * c + 1) / 2 ≤
        (2 * k + 1 - 2 * c + 1) * (D - d - c + 1) := by
      have h2 : (2 * k + 1 - 2 * c) * (2 * k + 1 - 2 * c + 1) / 2 =
          (2 * k + 1 - 2 * c) * (k - c + 1) := by
        have : 2 * k + 1 - 2 * c + 1 = 2 * (k - c + 1) := by omega
        rw [this, show (2 * k + 1 - 2 * c) * (2 * (k - c + 1)) =
            2 * ((2 * k + 1 - 2 * c) * (k - c + 1)) by ring,
          Nat.mul_div_right _ (by decide)]
      rw [h2]
      have hlt1 : 2 * k + 1 - 2 * c ≤ 2 * k + 1 - 2 * c + 1 := by omega
      have hlt2 : k - c + 1 ≤ D - d - c + 1 := by omega
      exact Nat.mul_le_mul hlt1 hlt2
    have hDeq : (D - d - c + 1) + c = D + 1 - d := by omega
    have hmul : (2 * k + 1 - 2 * c + 1) * (D - d - c + 1) + c * (2 * k + 1 - 2 * c + 1) =
        (2 * k + 1 - 2 * c + 1) * (D + 1 - d) := by
      rw [mul_comm c, ← mul_add, hDeq]
    omega
  have hodd := inner_odd_sum k
  have hmul2 := congrArg (2 * ·) hsplit
  rw [mul_add, hodd.1, hodd.2] at hmul2
  omega

/-- Closed-form polynomial sums over `i ∈ range (m + 1)` and `i ∈ range m` for `Box3Jet` cardinality. -/
private lemma box3_outer_sums (m : ℕ) :
    2 * (∑ i ∈ range (m + 1), (3 * i + 1) ^ 2) +
        2 * (∑ i ∈ range m, (3 * i + 2) * (3 * i + 3)) =
      (m + 1) * (12 * m ^ 2 + 9 * m + 2) ∧
    2 * (∑ i ∈ range (m + 1), (3 * i + 1) ^ 2 * (2 * (m - i) + 3 * i)) +
        ∑ i ∈ range m, (3 * i + 2) * (3 * i + 3) * (2 * (2 * (m - 1 - i) + 1) + (6 * i + 3)) =
      m * (33 * m ^ 3 + 59 * m ^ 2 + 32 * m + 6) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (∑ i ∈ range (m + 2), (3 * i + 1) ^ 2) +
        2 * (∑ i ∈ range (m + 1), (3 * i + 2) * (3 * i + 3)) =
        (2 * (∑ i ∈ range (m + 1), (3 * i + 1) ^ 2) +
          2 * (∑ i ∈ range m, (3 * i + 2) * (3 * i + 3))) +
        2 * (3 * (m + 1) + 1) ^ 2 + 2 * ((3 * m + 2) * (3 * m + 3)) := by
      conv_lhs =>
        rw [show m + 2 = (m + 1) + 1 by omega,
          Finset.sum_range_succ (f := fun i => (3 * i + 1) ^ 2),
          Finset.sum_range_succ (f := fun i => (3 * i + 2) * (3 * i + 3))]
      ring
    have h2e : ∑ i ∈ range (m + 1), (3 * i + 1) ^ 2 * (2 * (m + 1 - i) + 3 * i) =
        ∑ i ∈ range (m + 1), (3 * i + 1) ^ 2 * (2 * (m - i) + 3 * i) +
        2 * ∑ i ∈ range (m + 1), (3 * i + 1) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have : m + 1 - i = m - i + 1 := by omega
      rw [this]; ring
    have h2o : ∑ i ∈ range m, (3 * i + 2) * (3 * i + 3) * (2 * (2 * (m - i) + 1) + (6 * i + 3)) =
        ∑ i ∈ range m, (3 * i + 2) * (3 * i + 3) * (2 * (2 * (m - 1 - i) + 1) + (6 * i + 3)) +
        4 * ∑ i ∈ range m, (3 * i + 2) * (3 * i + 3) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i < m := Finset.mem_range.mp hi
      have : m - i = m - 1 - i + 1 := by omega
      rw [this]; ring
    constructor
    · rw [h1, ih.1]; ring
    · conv_lhs =>
        rw [show m + 2 = (m + 1) + 1 by omega,
          Finset.sum_range_succ (f := fun i => (3 * i + 1) ^ 2 * (2 * (m + 1 - i) + 3 * i)),
          Finset.sum_range_succ (f := fun i =>
            (3 * i + 2) * (3 * i + 3) * (2 * (2 * (m + 1 - 1 - i) + 1) + (6 * i + 3)))]
        simp only [Nat.add_sub_cancel]
        rw [h2e, h2o]
      simp only [Nat.sub_self, Nat.mul_zero, zero_add]
      have ih1 := ih.1
      have ih2 := ih.2
      linarith only [ih1, ih2]

/-- **Exact Ehrhart Cardinality Formula for `Box3Jet D m` (`w = 6 * m ≤ D`):**
`2 * Fintype.card (Box3Jet D m) = (m + 1) * (12 * m^2 + 9 * m + 2) * (D + 1) -
  m * (33 * m^3 + 59 * m^2 + 32 * m + 6)`.
Matches `O3DualBooks.box3_4000_cnt = 489,657,034,430` at `(4000, 294)` identically! -/
theorem box3Jet_card {D m : ℕ} (hd : 6 * m ≤ D) :
    2 * Fintype.card (Box3Jet D m) =
      (m + 1) * (12 * m ^ 2 + 9 * m + 2) * (D + 1) -
        m * (33 * m ^ 3 + 59 * m ^ 2 + 32 * m + 6) := by
  have hcard : Fintype.card (Box3Jet D m) =
      ∑ d ∈ range (2 * m + 1),
        ∑ c ∈ range ((6 * m - 3 * d) / 2 + 1),
          ∑ b ∈ range (6 * m - 3 * d - 2 * c + 1), (D - d - c - b + 1) := by
    unfold Box3Jet
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun d =>
      ∑ c : Fin ((6 * m - 3 * d) / 2 + 1),
        ∑ b : Fin (6 * m - 3 * d - 2 * c.val + 1), (D - d - c.val - b.val + 1))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun c =>
      ∑ b : Fin (6 * m - 3 * d - 2 * c + 1), (D - d - c - b.val + 1))]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun b => D - d - c - b + 1) _
  rw [hcard]
  let f : ℕ → ℕ := fun d =>
    ∑ c ∈ range ((6 * m - 3 * d) / 2 + 1),
      ∑ b ∈ range (6 * m - 3 * d - 2 * c + 1), (D - d - c - b + 1)
  have hparity_gen : ∀ (n : ℕ) (g : ℕ → ℕ),
      ∑ d ∈ range (2 * n + 1), g d =
        (∑ j ∈ range (n + 1), g (2 * j)) + ∑ j ∈ range n, g (2 * j + 1) := by
    intro n g
    induction n with
    | zero => simp
    | succ k ih =>
      conv_lhs =>
        rw [show 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      conv_rhs =>
        rw [Finset.sum_range_succ (f := fun j => g (2 * j)),
          Finset.sum_range_succ (f := fun j => g (2 * j + 1))]
      rw [ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      ring
  have hparity := hparity_gen m f
  change 2 * ∑ d ∈ range (2 * m + 1), f d = _
  rw [hparity, mul_add, Finset.mul_sum, Finset.mul_sum]
  have heven : ∑ j ∈ range (m + 1), 2 * f (2 * j) =
      ∑ i ∈ range (m + 1), (2 * (3 * i + 1) ^ 2 * (D + 1) -
        2 * ((3 * i + 1) ^ 2 * (2 * (m - i) + 3 * i))) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hsub : m + 1 - 1 - i = m - i := by omega
    rw [hsub]
    have hsl := box3_slice_even (D := D) (m := m) (j := m - i) hd (by omega)
    have hmi : m - (m - i) = i := by omega
    rw [hmi] at hsl
    change 2 * f (2 * (m - i)) = _
    rw [hsl]
    have hD1 : 2 * (m - i) + 3 * i ≤ D + 1 := by omega
    zify [hD1, show 2 * (m - i) ≤ D + 1 by omega,
      show 3 * i * (3 * i + 1) ^ 2 ≤ (3 * i + 1) ^ 2 * (D + 1 - 2 * (m - i)) by
        rw [mul_comm (3 * i)]; exact Nat.mul_le_mul_left _ (by omega),
      show 2 * ((3 * i + 1) ^ 2 * (2 * (m - i) + 3 * i)) ≤ 2 * (3 * i + 1) ^ 2 * (D + 1) by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD1)]
    ring
  have hodd : ∑ j ∈ range m, 2 * f (2 * j + 1) =
      ∑ i ∈ range m, (2 * ((3 * i + 2) * (3 * i + 3)) * (D + 1) -
        (3 * i + 2) * (3 * i + 3) * (2 * (2 * (m - 1 - i) + 1) + (6 * i + 3))) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    have hsl := box3_slice_odd (D := D) (m := m) (j := m - 1 - i) hd (by omega)
    have hmi : m - 1 - (m - 1 - i) = i := by omega
    rw [hmi] at hsl
    change 2 * f (2 * (m - 1 - i) + 1) = _
    rw [hsl]
    have h1 : 3 * i + 1 + 1 = 3 * i + 2 := by omega
    have h2 : 3 * i + 1 + 2 = 3 * i + 3 := by omega
    have h3 : 2 * (3 * i + 1) + 1 = 6 * i + 3 := by omega
    rw [h1, h2, h3]
    have hD1 : 2 * (2 * (m - 1 - i) + 1) + (6 * i + 3) ≤ 2 * (D + 1) := by omega
    have hD2 : 2 * (m - 1 - i) + 1 ≤ D + 1 := by omega
    have hD3 : (3 * i + 2) * (3 * i + 3) * (6 * i + 3) ≤
        2 * ((3 * i + 2) * (3 * i + 3) * (D + 1 - (2 * (m - 1 - i) + 1))) := by
      have : 6 * i + 3 ≤ 2 * (D + 1 - (2 * (m - 1 - i) + 1)) := by omega
      calc (3 * i + 2) * (3 * i + 3) * (6 * i + 3)
          ≤ (3 * i + 2) * (3 * i + 3) * (2 * (D + 1 - (2 * (m - 1 - i) + 1))) :=
            Nat.mul_le_mul_left _ this
        _ = _ := by ring
    have hD4 : (3 * i + 2) * (3 * i + 3) * (2 * (2 * (m - 1 - i) + 1) + (6 * i + 3)) ≤
        2 * ((3 * i + 2) * (3 * i + 3)) * (D + 1) := by
      calc (3 * i + 2) * (3 * i + 3) * (2 * (2 * (m - 1 - i) + 1) + (6 * i + 3))
          ≤ (3 * i + 2) * (3 * i + 3) * (2 * (D + 1)) := Nat.mul_le_mul_left _ hD1
        _ = _ := by ring
    zify [hD2, hD3, hD4]
    ring
  rw [heven, hodd]
  have hsum_sub_e : (∑ i ∈ range (m + 1), (2 * (3 * i + 1) ^ 2 * (D + 1) -
        2 * ((3 * i + 1) ^ 2 * (2 * (m - i) + 3 * i)))) +
      2 * (∑ i ∈ range (m + 1), (3 * i + 1) ^ 2 * (2 * (m - i) + 3 * i)) =
      2 * (∑ i ∈ range (m + 1), (3 * i + 1) ^ 2) * (D + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hle : 2 * ((3 * i + 1) ^ 2 * (2 * (m - i) + 3 * i)) ≤ 2 * (3 * i + 1) ^ 2 * (D + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    omega
  have hsum_sub_o : (∑ i ∈ range m, (2 * ((3 * i + 2) * (3 * i + 3)) * (D + 1) -
        (3 * i + 2) * (3 * i + 3) * (2 * (2 * (m - 1 - i) + 1) + (6 * i + 3)))) +
      (∑ i ∈ range m, (3 * i + 2) * (3 * i + 3) * (2 * (2 * (m - 1 - i) + 1) + (6 * i + 3))) =
      2 * (∑ i ∈ range m, (3 * i + 2) * (3 * i + 3)) * (D + 1) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    have hle : (3 * i + 2) * (3 * i + 3) * (2 * (2 * (m - 1 - i) + 1) + (6 * i + 3)) ≤
        2 * ((3 * i + 2) * (3 * i + 3)) * (D + 1) := by
      calc (3 * i + 2) * (3 * i + 3) * (2 * (2 * (m - 1 - i) + 1) + (6 * i + 3))
          ≤ (3 * i + 2) * (3 * i + 3) * (2 * (D + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    omega
  have hou := box3_outer_sums m
  have htot :
      ((∑ i ∈ range (m + 1), (2 * (3 * i + 1) ^ 2 * (D + 1) -
          2 * ((3 * i + 1) ^ 2 * (2 * (m - i) + 3 * i)))) +
        ∑ i ∈ range m, (2 * ((3 * i + 2) * (3 * i + 3)) * (D + 1) -
          (3 * i + 2) * (3 * i + 3) * (2 * (2 * (m - 1 - i) + 1) + (6 * i + 3)))) +
        m * (33 * m ^ 3 + 59 * m ^ 2 + 32 * m + 6) =
      (m + 1) * (12 * m ^ 2 + 9 * m + 2) * (D + 1) := by
    rw [← hou.1, ← hou.2, add_mul]
    linarith only [hsum_sub_e, hsum_sub_o]
  omega

/-- **Exact Order-3 Greedy Integer Decomposition (`split_cap3`):**
For `6 * m ≤ D`, every exponent `(a, b, c, d)` in `Box3Jet((q + 1) * D, (q + 1) * m)` splits
cleanly into `(a', b', c', d') ∈ Box3Jet(D, m)` plus remainder in `Box3Jet(q * D, q * m)`. -/
theorem split_cap3 {q a b c d m D : ℕ} (hd : 6 * m ≤ D)
    (ht : a + b + c + d ≤ q * D + D) (hw : b + 2 * c + 3 * d ≤ 6 * (q * m + m)) :
    ∃ a' b' c' d' : ℕ, a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧ d' ≤ d ∧
      a' + b' + c' + d' ≤ D ∧ b' + 2 * c' + 3 * d' ≤ 6 * m ∧
      (a - a') + (b - b') + (c - c') + (d - d') ≤ q * D ∧
      (b - b') + 2 * (c - c') + 3 * (d - d') ≤ 6 * (q * m) := by
  have hqD : 6 * (q * m) ≤ q * D := by
    calc 6 * (q * m) = q * (6 * m) := by ring
      _ ≤ q * D := Nat.mul_le_mul_left q hd
  let d' := min d (2 * m)
  let R := 6 * m - 3 * d'
  let c' := min c (R / 2)
  let b' := min b (R - 2 * c')
  let a' := min a (D - b' - c' - d')
  refine ⟨a', b', c', d', Nat.min_le_left _ _, Nat.min_le_left _ _,
    Nat.min_le_left _ _, Nat.min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · dsimp only [a', b', c', R, d']; omega
  · dsimp only [b', c', R, d']; omega
  · have hrem : (b - b') + 2 * (c - c') + 3 * (d - d') ≤ 6 * (q * m) := by
      dsimp only [b', c', R, d']; omega
    dsimp only [a', b', c', R, d'] at hrem ⊢
    omega
  · dsimp only [b', c', R, d']; omega

section Box3Space
universe uB
variable {σ ι : Type uB} [Fintype σ] (E : (Fin 4 ⊕ ι) ≃ σ)

def xSlot3 (i : Fin 4) : σ := E (.inl i)
def seedSlot3 (i : ι) : σ := E (.inr i)

def packExp3 (a b c d : ℕ) (s : ι → ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => Sum.elim ![a, b, c, d] s (E.symm i)

@[simp] theorem pack3_jet (a b c d : ℕ) (s : ι → ℕ) (i : Fin 4) :
    packExp3 E a b c d s (xSlot3 E i) = ![a, b, c, d] i := by
  change Sum.elim ![a, b, c, d] s (E.symm (E _)) = _
  simp

@[simp] theorem pack3_seed (a b c d : ℕ) (s : ι → ℕ) (i : ι) :
    packExp3 E a b c d s (seedSlot3 E i) = s i := by
  change Sum.elim ![a, b, c, d] s (E.symm (E _)) = _
  simp

omit [Fintype σ] in
theorem exp3_ext {p q : σ →₀ ℕ} (h : ∀ i, p (xSlot3 E i) = q (xSlot3 E i))
    (k : ∀ i, p (seedSlot3 E i) = q (seedSlot3 E i)) : p = q := by
  ext j
  obtain ⟨i, rfl⟩ := E.surjective j
  cases i with
  | inl i => exact h i
  | inr i => exact k i

/-- Generic Order-3 exponent box on `E : (Fin 4 ⊕ ι) ≃ σ`. -/
def box3 (D w : ℕ) (A : ι → ℕ) : Set (σ →₀ ℕ) :=
  {e | e (xSlot3 E 0) + e (xSlot3 E 1) + e (xSlot3 E 2) + e (xSlot3 E 3) ≤ D ∧
    e (xSlot3 E 1) + 2 * e (xSlot3 E 2) + 3 * e (xSlot3 E 3) ≤ w ∧
    ∀ i, e (seedSlot3 E i) ≤ A i}

def depack3 {D m : ℕ} {A : ι → ℕ} (e : box3 E D (6 * m) A) :
    Box3Jet D m × (∀ i, Fin (A i + 1)) := by
  let a := e.val (xSlot3 E 0)
  let b := e.val (xSlot3 E 1)
  let c := e.val (xSlot3 E 2)
  let d := e.val (xSlot3 E 3)
  have h : a + b + c + d ≤ D ∧ b + 2 * c + 3 * d ≤ 6 * m := ⟨e.property.1, e.property.2.1⟩
  exact ⟨⟨⟨d, by omega⟩, ⟨c, by dsimp; omega⟩, ⟨b, by dsimp; omega⟩, ⟨a, by dsimp; omega⟩⟩,
    fun i => ⟨_, Nat.lt_succ_of_le (e.property.2.2 i)⟩⟩

def box3Equiv {D m : ℕ} (hd : 6 * m ≤ D) (A : ι → ℕ) :
    ↥(box3 E D (6 * m) A) ≃ (Box3Jet D m × (∀ i, Fin (A i + 1))) where
  toFun := depack3 E
  invFun := by
    rintro ⟨⟨d, c, b, a⟩, s⟩
    refine ⟨packExp3 E a.val b.val c.val d.val (fun i => (s i).val), ?_⟩
    have hd' := d.isLt
    have hc' := c.isLt
    have hb' := b.isLt
    have ha' := a.isLt
    simp only [box3, Set.mem_ofPred_eq, pack3_jet, pack3_seed, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change a.val + b.val + c.val + d.val ≤ D ∧
      b.val + 2 * c.val + 3 * d.val ≤ 6 * m ∧ ∀ i, (s i).val ≤ A i
    exact ⟨by omega, by omega, fun i => Nat.le_of_lt_succ (s i).isLt⟩
  left_inv := by
    intro e
    apply Subtype.ext
    apply exp3_ext E
    · intro i; fin_cases i <;> simp [depack3]
    · intro i; simp [depack3]
  right_inv := by
    rintro ⟨⟨⟨d, _⟩, ⟨c, _⟩, ⟨b, _⟩, ⟨a, _⟩⟩, s⟩
    apply Prod.ext
    · apply box3Jet_ext <;> simp [depack3]
    · funext i; simp [depack3]

theorem box3_card [Fintype ι] [DecidableEq ι] {D m : ℕ} (hd : 6 * m ≤ D) (A : ι → ℕ)
    [Fintype (box3 E D (6 * m) A)] :
    Fintype.card (box3 E D (6 * m) A) = Fintype.card (Box3Jet D m) * ∏ i, (A i + 1) := by
  rw [Fintype.card_congr (box3Equiv E hd A), Fintype.card_prod, Fintype.card_pi]
  simp

omit [Fintype σ] in
theorem box3_zero : box3 E 0 0 (fun _ => 0) = 0 := by
  ext p
  rw [Set.mem_zero]
  constructor
  · rintro ⟨h, _, k⟩
    apply exp3_ext E
    · intro i; fin_cases i <;> simp <;> omega
    · intro i; simpa using k i
  · rintro rfl; simp [box3]

theorem box3_powers {D m : ℕ} (hd : 6 * m ≤ D) (A : ι → ℕ) (q : ℕ) :
    q • box3 E D (6 * m) A = box3 E (q * D) (6 * (q * m)) (fun i => q * A i) := by
  induction q with
  | zero => simp [box3_zero]
  | succ q ih =>
    rw [succ_nsmul, ih]
    simp only [Nat.succ_mul q]
    ext e
    rw [Set.mem_add]
    constructor
    · rintro ⟨u, ⟨hu1, hu2, hu3⟩, v, ⟨hv1, hv2, hv3⟩, rfl⟩
      simp only [box3, Set.mem_ofPred_eq, Finsupp.add_apply]
      exact ⟨by omega, by omega, fun i => Nat.add_le_add (hu3 i) (hv3 i)⟩
    · rintro ⟨ht, hw, hseed⟩
      obtain ⟨a, b, c, d, ha, hb, hc, hd', hm, hn, hu, hv⟩ := split_cap3 hd ht hw
      let v := packExp3 E a b c d (fun i => min (e (seedSlot3 E i)) (A i))
      have hvle : v ≤ e := by
        intro j
        obtain ⟨i, rfl⟩ := E.surjective j
        cases i with
        | inl i =>
          change v (xSlot3 E i) ≤ e (xSlot3 E i)
          fin_cases i <;> simp [v] <;> assumption
        | inr i =>
          change v (seedSlot3 E i) ≤ e (seedSlot3 E i)
          simp [v]
      refine ⟨e - v, ?_, v, ?_, tsub_add_cancel_of_le hvle⟩
      · simp only [v, box3, Set.mem_ofPred_eq, Finsupp.tsub_apply, pack3_jet, pack3_seed]
        refine ⟨hu, hv, fun i => ?_⟩
        have hsi : e (seedSlot3 E i) ≤ q * A i + A i := hseed i
        omega
      · simp only [v, box3, Set.mem_ofPred_eq, pack3_jet, pack3_seed]
        exact ⟨hm, hn, fun i => min_le_right _ _⟩

/-- Generic Order-3 polynomial box subspace `boxSpace3 E K D w A` on `E : (Fin 4 ⊕ ι) ≃ σ`. -/
def boxSpace3 (K : Type uB) [Field K] (D w : ℕ) (A : ι → ℕ) : Submodule K (MvPolynomial σ K) :=
  MvPolynomial.restrictSupport K (box3 E D w A)

variable (K : Type uB) [Field K]

omit [Fintype σ] in
theorem boxSpace3_incl {D w D' w' : ℕ} {A A' : ι → ℕ}
    (hd : D ≤ D') (hw : w ≤ w') (ha : ∀ i, A i ≤ A' i) :
    boxSpace3 E K D w A ≤ boxSpace3 E K D' w' A' := by
  intro p hp e he
  have h1 := ((MvPolynomial.mem_restrictSupport_iff K).mp hp) he
  exact ⟨le_trans h1.1 hd, le_trans h1.2.1 hw, fun i => le_trans (h1.2.2 i) (ha i)⟩

omit [Fintype σ] in
theorem boxSpace3_mul {D w D' w' : ℕ} {A A' : ι → ℕ} {f g : MvPolynomial σ K}
    (hf : f ∈ boxSpace3 E K D w A) (hg : g ∈ boxSpace3 E K D' w' A') :
    f * g ∈ boxSpace3 E K (D + D') (w + w') (fun i => A i + A' i) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold boxSpace3 at *
  rw [← MvPolynomial.restrictSupport_add] at h
  apply (MvPolynomial.mem_restrictSupport_iff K).mpr
  intro e he
  obtain ⟨u, ⟨h0, h1, h2⟩, v, ⟨k0, k1, k2⟩, rfl⟩ :=
    Set.mem_add.mp ((MvPolynomial.mem_restrictSupport_iff K).mp h he)
  simp only [box3, Set.mem_ofPred_eq, Finsupp.add_apply]
  exact ⟨by omega, by omega, fun i => add_le_add (h2 i) (k2 i)⟩

omit [Fintype σ] in
theorem boxSpace3_one {D w : ℕ} {A : ι → ℕ} :
    (1 : MvPolynomial σ K) ∈ boxSpace3 E K D w A := by
  simp [boxSpace3, MvPolynomial.mem_restrictSupport_iff, box3]

omit [Fintype σ] in
theorem boxSpace3_X {D w : ℕ} {A : ι → ℕ}
    (ha : ∀ i, 0 < A i) (hd : 1 ≤ D) (hw : 3 ≤ w) (j : σ) :
    (MvPolynomial.X j : MvPolynomial σ K) ∈ boxSpace3 E K D w A := by
  classical
  apply (MvPolynomial.monomial_mem_restrictSupport K).mpr
  left
  obtain ⟨i, rfl⟩ := E.surjective j
  cases i with
  | inl i =>
    fin_cases i <;> simp [box3, xSlot3, seedSlot3] <;> omega
  | inr i =>
    simp [box3, xSlot3, seedSlot3, Finsupp.single_apply]
    intro k
    split <;> first | exact ha _ | omega

omit [Fintype σ] in
theorem boxSpace3_partial {D w : ℕ} {A : ι → ℕ} {f : MvPolynomial σ K}
    (hf : f ∈ boxSpace3 E K D w A) (j : σ) :
    MvPolynomial.pderiv j f ∈ boxSpace3 E K D w A := by
  apply (MvPolynomial.mem_restrictSupport_iff K).mpr
  intro d hd
  have hsupp : d + Finsupp.single j 1 ∈ f.support := by
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff] at hd
    rw [MvPolynomial.mem_support_iff]
    rw [MvPolynomial.coeff_pderiv] at hd
    intro h0
    exact hd (by simp [h0])
  obtain ⟨ha, hb, hc⟩ := (MvPolynomial.mem_restrictSupport_iff K).mp hf hsupp
  simp only [Finsupp.add_apply] at ha hb hc
  exact ⟨by omega, by omega, fun i => (Nat.le_add_right _ _).trans (hc i)⟩

omit [Fintype σ] in
theorem boxSpace3_enlarge {V : Submodule K (MvPolynomial σ K)} {D w D' w' : ℕ} {A A' : ι → ℕ}
    (hv : V ≤ boxSpace3 E K D w A)
    (hd : D + 4 ≤ D') (hw : w + 6 ≤ w') (ha : ∀ i, A i + 1 ≤ A' i) :
    Atlas71.enlarge V ≤ boxSpace3 E K D' w' A' := by
  apply Atlas71.enlarge_le
  intro f hf e he
  have hb : (MvPolynomial.monomial e 1 : MvPolynomial σ K) ∈
      boxSpace3 E K 4 6 (fun _ => 1) := by
    have h0 := he (xSlot3 E 0)
    have h1 := he (xSlot3 E 1)
    have h2 := he (xSlot3 E 2)
    have h3 := he (xSlot3 E 3)
    exact (MvPolynomial.monomial_mem_restrictSupport K).mpr
      (.inl ⟨by omega, by omega, fun _ => he _⟩)
  exact boxSpace3_incl E K hd hw ha (boxSpace3_mul E K (hv hf) hb)

theorem finite_boxSpace3 [Fintype ι] {D m : ℕ} (hd : 6 * m ≤ D) (A : ι → ℕ) :
    Module.Finite K (boxSpace3 E K D (6 * m) A) := by
  classical
  let _ := Fintype.ofEquiv _ (box3Equiv E hd A).symm
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport K _)

theorem boxSpace3_good [Fintype ι] (D w : ℕ) (A : ι → ℕ) :
    Atlas71.Multi.Good (boxSpace3 E K D w A) := by
  have _ := finite_boxSpace3 E K (by omega : 6 * w ≤ D + 6 * w) A
  exact ⟨boxSpace3_one E K, Submodule.finiteDimensional_of_le
    (boxSpace3_incl E K (by omega : D ≤ D + 6 * w) (by omega : w ≤ 6 * w) (fun _ => le_rfl))⟩

theorem boxSpace3_rank [Fintype ι] {D m : ℕ} (hd : 6 * m ≤ D) (A : ι → ℕ) (q : ℕ) :
    Module.finrank K ((boxSpace3 E K D (6 * m) A) ^ q : Submodule K (MvPolynomial σ K)) =
      Fintype.card (Box3Jet (q * D) (q * m)) * ∏ i, (q * A i + 1) := by
  classical
  unfold boxSpace3
  rw [← MvPolynomial.restrictSupport_nsmul, box3_powers E hd]
  have hD : 6 * (q * m) ≤ q * D := by
    calc 6 * (q * m) = q * (6 * m) := by ring
      _ ≤ q * D := Nat.mul_le_mul_left q hd
  let _ := Fintype.ofEquiv _ (box3Equiv E hD (fun i => q * A i)).symm
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K _), box3_card E hD]

end Box3Space

/-! ### 2. Exact Order-3 Volume Law, `Geometry3`, `LayerData3`, and `Aligned3` -/

/-- Exact 4-jet volume constant `4! * Vol_4(D, 6 * m) = 36 * m^3 * (4 * D - 11 * m)`. -/
def jetLead3 (D m : ℕ) : ℕ := 36 * m ^ 3 * (4 * D - 11 * m)

/-- Exact `4! * Vol_4(4004, 1770) = 11,803,028,440,500 = vol4_4004_1770_num / 36`. -/
theorem jetLead3_4004_295 :
    jetLead3 4004 295 = 11803028440500 ∧ 36 * jetLead3 4004 295 = vol4_4004_1770_num := by
  decide +kernel

/-- Exact rising factorial product `∏_{k < r} (5 + k) = (4 + r)! / 24`. -/
def rise4 (r : ℕ) : ℕ := (4 + r).factorial / 24

theorem rise4_mul_24 (r : ℕ) : 24 * rise4 r = (4 + r).factorial := by
  induction r with
  | zero => decide
  | succ r ih =>
    unfold rise4 at ih ⊢
    have hdiv : 24 ∣ (4 + r).factorial := ⟨(4 + r).factorial / 24, ih.symm⟩
    have hfac : (4 + (r + 1)).factorial = (5 + r) * (4 + r).factorial := by
      rw [show 4 + (r + 1) = (4 + r) + 1 by omega, Nat.factorial_succ]; ring
    rw [hfac, ← ih, show (5 + r) * (24 * ((4 + r).factorial / 24)) =
      24 * ((5 + r) * ((4 + r).factorial / 24)) by ring,
      Nat.mul_div_right _ (by decide)]

theorem rise4_succ (r : ℕ) : rise4 (r + 1) = (4 + r + 1) * rise4 r := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24)
  rw [rise4_mul_24, show 24 * ((4 + r + 1) * rise4 r) = (4 + r + 1) * (24 * rise4 r) by ring,
    rise4_mul_24, show 4 + (r + 1) = (4 + r) + 1 by omega, Nat.factorial_succ]

private lemma diff_iter_two_mul (f : ℕ → ℤ) (d q : ℕ) :
    (Atlas71.diff^[d] (fun k => 2 * f k)) q = 2 * (Atlas71.diff^[d] f) q := by
  induction d generalizing q with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Atlas71.diff, Atlas71.diff,
      ih, ih]
    ring

/-- Degree-4 `Coeff` and `Growth` for `q ↦ Fintype.card (Box3Jet (q * D) (q * m))`. -/
private lemma box3Jet_lead_and_bounds {D m : ℕ} (hd : 6 * m ≤ D) (hm : 0 < m) :
    (∀ q : ℕ, q ^ 4 ≤ Fintype.card (Box3Jet (q * D) (q * m))) ∧
    Atlas71.Upper (fun q => Fintype.card (Box3Jet (q * D) (q * m))) 4 ∧
    Atlas71.Coeff (fun q => (Fintype.card (Box3Jet (q * D) (q * m)) : ℤ)) 4 (jetLead3 D m : ℤ) := by
  have hcast : ∀ q : ℕ,
      2 * (Fintype.card (Box3Jet (q * D) (q * m)) : ℤ) =
        ((q * m : ℤ) + 1) * (12 * (q * m : ℤ) ^ 2 + 9 * (q * m : ℤ) + 2) * ((q * D : ℤ) + 1) -
          (q * m : ℤ) * (33 * (q * m : ℤ) ^ 3 + 59 * (q * m : ℤ) ^ 2 + 32 * (q * m : ℤ) + 6) := by
    intro q
    have hqD : 6 * (q * m) ≤ q * D := by
      calc 6 * (q * m) = q * (6 * m) := by ring
        _ ≤ q * D := Nat.mul_le_mul_left q hd
    have hc := box3Jet_card hqD
    have hle : (q * m) * (33 * (q * m) ^ 3 + 59 * (q * m) ^ 2 + 32 * (q * m) + 6) ≤
        (q * m + 1) * (12 * (q * m) ^ 2 + 9 * (q * m) + 2) * (q * D + 1) := by
      have h1 : 6 * (q * m) + 1 ≤ q * D + 1 := by omega
      set x := q * m
      have hpol : x * (33 * x ^ 3 + 59 * x ^ 2 + 32 * x + 6) ≤
          (x + 1) * (12 * x ^ 2 + 9 * x + 2) * (6 * x + 1) := by
        have hdiff : (x + 1) * (12 * x ^ 2 + 9 * x + 2) * (6 * x + 1) =
            x * (33 * x ^ 3 + 59 * x ^ 2 + 32 * x + 6) +
              (39 * x ^ 4 + 79 * x ^ 3 + 55 * x ^ 2 + 17 * x + 2) := by ring
        omega
      exact hpol.trans (Nat.mul_le_mul_left _ h1)
    have hcZ := congrArg (Int.ofNat) hc
    simp only [Int.ofNat_eq_natCast, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcZ
    exact hcZ
  refine ⟨?_, ?_, ?_⟩
  · intro q
    have hZ := hcast q
    have hDq : 6 * (q * m : ℤ) ≤ (q * D : ℤ) := by
      have : 6 * (q * m) ≤ q * D := by
        calc 6 * (q * m) = q * (6 * m) := by ring
          _ ≤ q * D := Nat.mul_le_mul_left q hd
      exact_mod_cast this
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hq0 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
    have hqm : (q : ℤ) ≤ (q * m : ℤ) := by nlinarith
    have hlow : 2 * (q : ℤ) ^ 4 ≤ 2 * (Fintype.card (Box3Jet (q * D) (q * m)) : ℤ) := by
      rw [hZ]
      have hmul : ((q * m : ℤ) + 1) * (12 * (q * m : ℤ) ^ 2 + 9 * (q * m : ℤ) + 2) *
          (6 * (q * m : ℤ) + 1) ≤
          ((q * m : ℤ) + 1) * (12 * (q * m : ℤ) ^ 2 + 9 * (q * m : ℤ) + 2) * ((q * D : ℤ) + 1) := by
        have hpos : 0 ≤ ((q * m : ℤ) + 1) * (12 * (q * m : ℤ) ^ 2 + 9 * (q * m : ℤ) + 2) := by
          positivity
        nlinarith
      have hpol : 2 * (q : ℤ) ^ 4 ≤
          ((q * m : ℤ) + 1) * (12 * (q * m : ℤ) ^ 2 + 9 * (q * m : ℤ) + 2) *
            (6 * (q * m : ℤ) + 1) -
          (q * m : ℤ) * (33 * (q * m : ℤ) ^ 3 + 59 * (q * m : ℤ) ^ 2 + 32 * (q * m : ℤ) + 6) := by
        have hq4 : (q : ℤ) ^ 4 ≤ (q * m : ℤ) ^ 4 := by
          have : q ^ 4 ≤ (q * m) ^ 4 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right q hm) 4
          exact_mod_cast this
        nlinarith [sq_nonneg ((q * m : ℤ)), sq_nonneg ((q * m : ℤ) ^ 2), hq4]
      linarith
    exact_mod_cast (show (q : ℤ) ^ 4 ≤ (Fintype.card (Box3Jet (q * D) (q * m)) : ℤ) by omega)
  · refine ⟨1, (m + 1) * (12 * m ^ 2 + 9 * m + 2) * (D + 1), fun q hq => ?_⟩
    have hZ := hcast q
    have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hq3 : (q * m : ℤ) + 1 ≤ (q : ℤ) * ((m : ℤ) + 1) := by nlinarith
    have hqD1 : (q * D : ℤ) + 1 ≤ (q : ℤ) * ((D : ℤ) + 1) := by nlinarith
    have hq2 : 12 * (q * m : ℤ) ^ 2 + 9 * (q * m : ℤ) + 2 ≤
        (q : ℤ) ^ 2 * (12 * (m : ℤ) ^ 2 + 9 * (m : ℤ) + 2) := by
      have : (q : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith
      have : (1 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (m : ℤ)]
    have hsub : 0 ≤ (q * m : ℤ) * (33 * (q * m : ℤ) ^ 3 + 59 * (q * m : ℤ) ^ 2 +
        32 * (q * m : ℤ) + 6) := by positivity
    have hprod : ((q * m : ℤ) + 1) * (12 * (q * m : ℤ) ^ 2 + 9 * (q * m : ℤ) + 2) *
        ((q * D : ℤ) + 1) ≤
        ((m + 1 : ℤ) * (12 * (m : ℤ) ^ 2 + 9 * (m : ℤ) + 2) * (D + 1 : ℤ)) * (q : ℤ) ^ 4 := by
      have h12 : ((q * m : ℤ) + 1) * (12 * (q * m : ℤ) ^ 2 + 9 * (q * m : ℤ) + 2) ≤
          ((q : ℤ) * ((m : ℤ) + 1)) * ((q : ℤ) ^ 2 * (12 * (m : ℤ) ^ 2 + 9 * (m : ℤ) + 2)) :=
        mul_le_mul hq3 hq2 (by positivity) (by positivity)
      have h123 : ((q * m : ℤ) + 1) * (12 * (q * m : ℤ) ^ 2 + 9 * (q * m : ℤ) + 2) *
          ((q * D : ℤ) + 1) ≤
          (((q : ℤ) * ((m : ℤ) + 1)) * ((q : ℤ) ^ 2 * (12 * (m : ℤ) ^ 2 + 9 * (m : ℤ) + 2))) *
            ((q : ℤ) * ((D : ℤ) + 1)) :=
        mul_le_mul h12 hqD1 (by positivity) (by positivity)
      linarith [h123]
    have hfin : (Fintype.card (Box3Jet (q * D) (q * m)) : ℤ) ≤
        ((m + 1 : ℤ) * (12 * (m : ℤ) ^ 2 + 9 * (m : ℤ) + 2) * (D + 1 : ℤ)) * (q : ℤ) ^ 4 := by
      have hnn : (0 : ℤ) ≤ (Fintype.card (Box3Jet (q * D) (q * m)) : ℤ) := Int.natCast_nonneg _
      linarith
    exact_mod_cast hfin
  · refine ⟨0, fun q _ => ?_⟩
    have h2 : (Atlas71.diff^[4] (fun k => 2 * (Fintype.card (Box3Jet (k * D) (k * m)) : ℤ))) q =
        2 * (jetLead3 D m : ℤ) := by
      have hfun : (fun k : ℕ => 2 * (Fintype.card (Box3Jet (k * D) (k * m)) : ℤ)) =
          fun k : ℕ => ((k * m : ℤ) + 1) * (12 * (k * m : ℤ) ^ 2 + 9 * (k * m : ℤ) + 2) *
            ((k * D : ℤ) + 1) -
            (k * m : ℤ) * (33 * (k * m : ℤ) ^ 3 + 59 * (k * m : ℤ) ^ 2 + 32 * (k * m : ℤ) + 6) :=
        funext hcast
      rw [hfun]
      have h4D : 11 * m ≤ 4 * D := by omega
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Atlas71.diff,
        jetLead3, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h4D, Nat.cast_ofNat,
        Nat.cast_add, Nat.cast_one]
      ring
    rw [diff_iter_two_mul] at h2
    omega

/-- Exact Order-3 growth & leading difference for `Box3Jet(q*D, q*m) * ∏ i ∈ s, (q * A i + 1)`. -/
private lemma box3_prod_law {ι : Type*} {D m : ℕ} (hd : 6 * m ≤ D) (hm : 0 < m)
    (A : ι → ℕ) (ha : ∀ i, 0 < A i) (s : Finset ι) :
    (∀ q, q ^ (4 + s.card) ≤ Fintype.card (Box3Jet (q * D) (q * m)) * ∏ i ∈ s, (q * A i + 1)) ∧
    Atlas71.Upper (fun q => Fintype.card (Box3Jet (q * D) (q * m)) * ∏ i ∈ s, (q * A i + 1))
      (4 + s.card) ∧
    Atlas71.Coeff
      (fun q => ((Fintype.card (Box3Jet (q * D) (q * m)) * ∏ i ∈ s, (q * A i + 1) : ℕ) : ℤ))
      (4 + s.card) ((rise4 s.card * jetLead3 D m * ∏ i ∈ s, A i : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, show rise4 0 = 1 by decide]
    simpa using box3Jet_lead_and_bounds hd hm
  | @insert a s has ih =>
    obtain ⟨hlo, hup, hco⟩ := ih
    have ha_pos := ha a
    refine ⟨?_, ?_, ?_⟩
    · intro q
      rw [Finset.card_insert_of_notMem has, Finset.prod_insert has, ← Nat.add_assoc, pow_succ]
      calc q ^ (4 + s.card) * q
          ≤ (Fintype.card (Box3Jet (q * D) (q * m)) * ∏ i ∈ s, (q * A i + 1)) * (q * A a + 1) :=
            Nat.mul_le_mul (hlo q)
              (le_trans (Nat.le_mul_of_pos_right q ha_pos) (Nat.le_succ _))
        _ = _ := by ring
    · obtain ⟨k, C, hC⟩ := hup
      refine ⟨k + 1, (A a + 1) * C, fun q hq => ?_⟩
      dsimp only
      rw [Finset.card_insert_of_notMem has, Finset.prod_insert has, ← Nat.add_assoc, pow_succ]
      have hqA : q * A a + 1 ≤ (A a + 1) * q := by
        rw [add_mul, one_mul, mul_comm (A a) q]; omega
      calc Fintype.card (Box3Jet (q * D) (q * m)) * ((q * A a + 1) * ∏ i ∈ s, (q * A i + 1))
          = (q * A a + 1) * (Fintype.card (Box3Jet (q * D) (q * m)) * ∏ i ∈ s, (q * A i + 1)) := by ring
        _ ≤ ((A a + 1) * q) * (C * q ^ (4 + s.card)) := Nat.mul_le_mul hqA (hC q (by omega))
        _ = (A a + 1) * C * (q ^ (4 + s.card) * q) := by ring
    · obtain ⟨k, hk⟩ := hco
      refine ⟨k, fun q hq => ?_⟩
      rw [Finset.card_insert_of_notMem has, ← Nat.add_assoc]
      have hfun : (fun n : ℕ => ((Fintype.card (Box3Jet (n * D) (n * m)) *
            ∏ i ∈ insert a s, (n * A i + 1) : ℕ) : ℤ)) =
          fun n : ℕ => ((n : ℤ) * (A a : ℤ) + 1) *
            ((Fintype.card (Box3Jet (n * D) (n * m)) * ∏ i ∈ s, (n * A i + 1) : ℕ) : ℤ) := by
        funext n
        rw [Finset.prod_insert has]
        push_cast
        ring
      rw [hfun, Atlas71.diff_mul_linear, Function.iterate_succ_apply', Atlas71.diff,
        hk (q + 1) (by omega), hk q hq, rise4_succ, Finset.prod_insert has]
      push_cast
      ring

theorem boxSpace3_growth_and_lead.{uB} {σ ι K L : Type uB} [Field K] [Field L] [Algebra K L]
    [Fintype σ] [Fintype ι] (E : (Fin 4 ⊕ ι) ≃ σ) {φ : MvPolynomial σ K →ₐ[K] L}
    (hφ : Function.Injective φ) {D m : ℕ} (hd : 6 * m ≤ D) (hm : 0 < m)
    (A : ι → ℕ) (ha : ∀ i, 0 < A i) :
    Atlas71.Growth (Atlas71.Rk ((boxSpace3 E K D (6 * m) A).map φ.toLinearMap)) (Fintype.card σ) ∧
    Atlas71.Coeff
      (fun q => (Atlas71.Rk ((boxSpace3 E K D (6 * m) A).map φ.toLinearMap) q : ℤ))
      (Fintype.card σ)
      ((rise4 (Fintype.card ι) * jetLead3 D m * ∏ i, A i : ℕ) : ℤ) := by
  have hcard : Fintype.card σ = 4 + Fintype.card ι := by
    rw [← Fintype.card_congr E, Fintype.card_sum, Fintype.card_fin]
  have hfn : Atlas71.Rk ((boxSpace3 E K D (6 * m) A).map φ.toLinearMap) =
      fun q => Fintype.card (Box3Jet (q * D) (q * m)) * ∏ i, (q * A i + 1) := by
    funext q
    exact (Atlas71.map_rank hφ (boxSpace3 E K D (6 * m) A) q).trans (boxSpace3_rank E K hd A q)
  rw [hcard, hfn]
  obtain ⟨hlo, hup, hco⟩ := box3_prod_law hd hm A ha Finset.univ
  refine ⟨⟨hup, ?_⟩, by simpa using hco⟩
  rintro j hj ⟨k, B, hB⟩
  let n := k + B + 1
  have hn : B < n := by omega
  have hp : 0 < n := by omega
  have hlo' : n ^ (4 + Fintype.card ι) ≤
      Fintype.card (Box3Jet (n * D) (n * m)) * ∏ i, (n * A i + 1) := by
    simpa using hlo n
  have h1 : n ^ (4 + Fintype.card ι) ≤ B * n ^ j :=
    hlo'.trans (hB n (by omega))
  rw [hj, pow_succ, mul_comm (n ^ j)] at h1
  exact (Nat.not_le_of_gt hn) (Nat.le_of_mul_le_mul_right h1 (pow_pos hp j))

/-! ### 3. Padded Order-3 Box `(4004, 1770 = 6 * 295)`, `Geometry3`, `LayerData3`, `Aligned3` -/

section Geometry3Sec
universe uK
variable {σ ι K L : Type uK} [Field K] [Field L] [Algebra K L] [Fintype σ] [Fintype ι]

/-- Padded Order-3 box `boxSpace3 E K 4004 1770 (fun i => A i + 1)` (`1770 = 6 * 295`),
the exact `enlarge`-ambient of `Box_3(4000, 1764, A)`. -/
abbrev paddedBox3 (E : (Fin 4 ⊕ ι) ≃ σ) (K : Type uK) [Field K] (A : ι → ℕ) :
    Submodule K (MvPolynomial σ K) :=
  boxSpace3 E K 4004 1770 (fun i => A i + 1)

theorem paddedBox3_good (E : (Fin 4 ⊕ ι) ≃ σ) (K : Type uK) [Field K] (A : ι → ℕ) :
    Atlas71.Multi.Good (paddedBox3 E K A) :=
  boxSpace3_good E K 4004 1770 _

theorem paddedBox3_coords (E : (Fin 4 ⊕ ι) ≃ σ) (K : Type uK) [Field K] (A : ι → ℕ) (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ K) ∈ paddedBox3 E K A :=
  boxSpace3_X E K (fun j => Nat.succ_pos (A j)) (by decide) (by decide) i

theorem paddedBox3_ample (E : (Fin 4 ⊕ ι) ≃ σ) (K : Type uK) [Field K] (A : ι → ℕ) :
    Atlas71.Multi.Ample (paddedBox3 E K A) :=
  Atlas71.Multi.ample_coords (boxSpace3_one E K) (paddedBox3_coords E K A)

/-- Exact ambient mass `d 0` of `paddedBox3 E K A` in dimension `4 + card ι`:
`spaceMass3 A = rise4 (card ι) * 11,803,028,440,500 * ∏ i, (A i + 1)`. -/
def spaceMass3 {κ : Type*} [Fintype κ] (A : κ → ℕ) : ℕ :=
  rise4 (Fintype.card κ) * jetLead3 4004 295 * ∏ i, (A i + 1)

theorem spaceMass3_pos {κ : Type*} [Fintype κ] (A : κ → ℕ) : 0 < spaceMass3 A := by
  unfold spaceMass3
  have h1 : 0 < rise4 (Fintype.card κ) := by
    have := rise4_mul_24 (Fintype.card κ)
    have := Nat.factorial_pos (4 + Fintype.card κ)
    omega
  have h2 : 0 < jetLead3 4004 295 := by decide +kernel
  have h3 : 0 < ∏ i : κ, (A i + 1) := Finset.prod_pos fun _ _ => Nat.succ_pos _
  exact Nat.mul_pos (Nat.mul_pos h1 h2) h3

/-- Exact identity tying `spaceMass3` to `O3DualBooks.vol4_4004_1770_num / 864`. -/
theorem spaceMass3_rat_eq {κ : Type*} [Fintype κ] (A : κ → ℕ) :
    (spaceMass3 A : ℚ) =
      ((4 + Fintype.card κ).factorial : ℚ) * ((vol4_4004_1770_num : ℚ) / 864) *
        ∏ i : κ, ((A i : ℚ) + 1) := by
  unfold spaceMass3
  have hfac : (24 : ℚ) * (rise4 (Fintype.card κ) : ℚ) = ((4 + Fintype.card κ).factorial : ℚ) := by
    exact_mod_cast rise4_mul_24 (Fintype.card κ)
  have hvol : (36 : ℚ) * (jetLead3 4004 295 : ℚ) = (vol4_4004_1770_num : ℚ) := by
    exact_mod_cast jetLead3_4004_295.2
  push_cast
  rw [← hfac, ← hvol]
  ring

/-- Order-3 ambient map `paddedBox3 E K A` pushed into `L`. -/
abbrev ambient3 (E : (Fin 4 ⊕ ι) ≃ σ) (φ : MvPolynomial σ K →ₐ[K] L) (A : ι → ℕ) :=
  (paddedBox3 E K A).map φ.toLinearMap

/-- Order-3 Khovanskii-Teissier profile geometry for `V ≤ boxSpace3 E K 4000 1764 A`. -/
structure Geometry3 (E : (Fin 4 ⊕ ι) ≃ σ) (φ : MvPolynomial σ K →ₐ[K] L) (A : ι → ℕ)
    (V : Submodule K (MvPolynomial σ K)) where
  c : L
  nc : c ≠ 0
  p : Atlas71.Profile (ambient3 E φ A) (Atlas71.scaled φ (Atlas71.enlarge V) c) (Fintype.card σ)
  rank : ∀ m, finrank K V * m ^ Fintype.card σ ≤
    Atlas71.Rk (Atlas71.scaled φ (Atlas71.enlarge V) c) m
  volume : p.d 0 = spaceMass3 A

/-- Construct `Geometry3` unconditionally via `Atlas71.polynomial_profile` (`High006.lean:622`). -/
noncomputable def geometry3 [Infinite K] (E : (Fin 4 ⊕ ι) ≃ σ) (ord : MonomialOrder σ)
    {φ : MvPolynomial σ K →ₐ[K] L} (mod : Atlas71.RationalModel φ)
    {A : ι → ℕ} {V : Submodule K (MvPolynomial σ K)}
    (hv : V ≤ boxSpace3 E K 4000 1764 A) (hn : V ≠ ⊥) : Geometry3 E φ A V := by
  let M := paddedBox3 E K A
  have hM : Module.Finite K M :=
    finite_boxSpace3 E K (m := 295) (by decide : 6 * 295 ≤ 4004) (fun i => A i + 1)
  have hV : Module.Finite K V := Submodule.finiteDimensional_of_le
    (hv.trans (boxSpace3_incl E K (by decide : 4000 ≤ 4004) (by decide : 1764 ≤ 1770)
      (fun i => Nat.le_succ _)))
  have hv' : Atlas71.enlarge V ≤ M :=
    boxSpace3_enlarge E K hv (by decide) (by decide) (fun _ => le_rfl)
  have hlaw := boxSpace3_growth_and_lead E mod.injective (D := 4004) (m := 295)
    (by decide) (by decide) (fun i => A i + 1) (fun i => Nat.succ_pos (A i))
  have hp := Atlas71.polynomial_profile ord mod M V (boxSpace3_one E K)
    (paddedBox3_coords E K A) hn hv' hlaw.1
  let c := hp.choose
  let p := hp.choose_spec.choose
  have hd := hp.choose_spec.choose_spec
  refine ⟨c, hd.1, p, hd.2.1, ?_⟩
  exact Int.ofNat_inj.mp (Atlas71.Coeff.unique p.left hlaw.2)

/-- Exact Order-3 normalized density bound from `Geometry3`, matching `O3DualBooks.vol4_4004_1770_num`! -/
theorem Geometry3.bound {E : (Fin 4 ⊕ ι) ≃ σ} {φ : MvPolynomial σ K →ₐ[K] L} {A : ι → ℕ}
    {V : Submodule K (MvPolynomial σ K)} (G : Geometry3 E φ A V) :
    864 * (finrank K V : ℚ) / ((vol4_4004_1770_num : ℚ) * ∏ i, ((A i : ℚ) + 1)) ≤
      G.p.val (Fintype.card σ) := by
  have h := G.p.rank_bound (Atlas71.general_monomial (finrank K V) _)
    (fun q => by unfold Atlas71.term; exact_mod_cast G.rank q)
  have hcard : Fintype.card σ = 4 + Fintype.card ι := by
    rw [← Fintype.card_congr E, Fintype.card_sum, Fintype.card_fin]
  rw [G.volume] at h
  have hmass := spaceMass3_rat_eq A
  rw [hmass, ← hcard] at h
  have hfac_pos : (0 : ℚ) < ((Fintype.card σ).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos _
  have hvol_pos : (0 : ℚ) < (vol4_4004_1770_num : ℚ) := by
    have : 0 < vol4_4004_1770_num := by decide +kernel
    exact_mod_cast this
  have hprod_pos : (0 : ℚ) < ∏ i : ι, ((A i : ℚ) + 1) :=
    Finset.prod_pos fun i _ => by positivity
  refine le_trans (le_of_eq ?_) h
  push_cast
  field_simp [hfac_pos.ne', hvol_pos.ne', hprod_pos.ne']

theorem prepared3 [Infinite K] (E : (Fin 4 ⊕ ι) ≃ σ) {φ : MvPolynomial σ K →ₐ[K] L}
    (mod : Atlas71.RationalModel φ) {A : ι → ℕ} {M : Submodule K (MvPolynomial σ K)}
    (hv : M ≤ boxSpace3 E K 4000 1764 A) (G : Geometry3 E φ A M) {n : ℕ}
    (hn : Fintype.card σ = n) :
    Atlas71.Multi.Stage (paddedBox3 E K A) (Atlas71.enlarge M) ⊥ n G.p.d := by
  subst n
  have hD := paddedBox3_good E K A
  have he : Atlas71.enlarge M ≤ paddedBox3 E K A :=
    boxSpace3_enlarge E K hv (by decide) (by decide) (fun _ => le_rfl)
  have _ := hD.2
  have _ : Module.Finite K (Atlas71.enlarge M) := Submodule.finiteDimensional_of_le he
  have hne : Atlas71.enlarge M ≠ ⊥ := by
    intro hh
    have hz := G.p.sys.oneB
    simp [Atlas71.scaled, hh] at hz
  exact Atlas71.Multi.Stage.initial hD (paddedBox3_ample E K A) hne
    (Atlas71.Multi.dim_zero_ideal K σ).le
    (Atlas71.Multi.scaled_motion (A := paddedBox3 E K A) mod G.nc G.p) G.p.pos

theorem prepared3_index [Infinite K] (E : (Fin 4 ⊕ ι) ≃ σ) {φ : MvPolynomial σ K →ₐ[K] L}
    (mod : Atlas71.RationalModel φ) {A : ι → ℕ} {M : Submodule K (MvPolynomial σ K)}
    (G : Geometry3 E φ A M) {n : ℕ} (hn : Fintype.card σ = n + 2) :
    Atlas71.Multi.IndexTwo (paddedBox3 E K A) n := by
  intro B hB
  apply Atlas71.Multi.mixed_index_any mod (paddedBox3_good E K A) hB (paddedBox3_coords E K A)
  · rw [← hn]; exact G.p.sys.growth
  · rw [Atlas71.Multi.dim_zero_ideal, hn]

end Geometry3Sec

section LayerData3Sec
variable {σ ι K : Type} [Field K] [Fintype σ] [Fintype ι]

/-- Order-3 lift of `High021.LayerData` on `paddedBox3 E K A` (`4004, 1770`), carrying the
log-concave Khovanskii-Teissier sequence `ratio d 0..n` in dimension `n ∈ {4, 5, 6}`. -/
structure LayerData3 (E : (Fin 4 ⊕ ι) ≃ σ) (A : ι → ℕ) (V : Submodule K (MvPolynomial σ K))
    (n : ℕ) (R : ℚ) (d : ℕ → ℕ) : Prop where
  size : Fintype.card σ = n
  large : 4 ≤ n
  volume : d 0 = spaceMass3 A
  stage : Atlas71.Multi.Stage (paddedBox3 E K A) (Atlas71.enlarge V) ⊥ n d
  second : Atlas71.Multi.IndexTwo (paddedBox3 E K A) (n - 2)
  sub : Atlas71.enlarge V ≤ paddedBox3 E K A
  pos : Atlas71.enlarge V ≠ ⊥
  step : ∀ i, i + 1 ≤ n → Atlas71.Multi.ratio d (i + 1) ≤ Atlas71.Multi.ratio d i
  hodge : ∀ i, i + 2 ≤ n →
    Atlas71.Multi.ratio d i * Atlas71.Multi.ratio d (i + 2) ≤ Atlas71.Multi.ratio d (i + 1) ^ 2
  bound : R ≤ Atlas71.Multi.ratio d n

theorem data3_exists [Infinite K] {E : (Fin 4 ⊕ ι) ≃ σ} {A : ι → ℕ}
    {V : Submodule K (MvPolynomial σ K)} {n : ℕ} {R : ℚ}
    (ord : MonomialOrder σ) (hcard : Fintype.card σ = n)
    (hv : V ≤ boxSpace3 E K 4000 1764 A) (hn : V ≠ ⊥)
    (hr : R ≤ 864 * (finrank K V : ℚ) / ((vol4_4004_1770_num : ℚ) * ∏ i, ((A i : ℚ) + 1))) :
    ∃ d, LayerData3 E A V n R d := by
  subst n
  let φ := Atlas71.Multi.coeffMap K σ
  have m : Atlas71.RationalModel φ := Atlas71.fraction_model K σ
  let G := geometry3 E ord m hv hn
  have H := prepared3 E m hv G rfl
  have hh : 4 ≤ Fintype.card σ := by
    rw [← Fintype.card_congr E, Fintype.card_sum, Fintype.card_fin]; omega
  have hs : Atlas71.enlarge V ≤ paddedBox3 E K A :=
    boxSpace3_enlarge E K hv (by decide) (by decide) (fun _ => le_rfl)
  have _ := H.good.2
  have _ := H.finite
  have _ : Module.Finite K (ambient3 E φ A) := by unfold ambient3; infer_instance
  have _ : Module.Finite K (Atlas71.scaled φ (Atlas71.enlarge V) G.c) := by
    unfold Atlas71.scaled; infer_instance
  refine ⟨G.p.d, rfl, hh, G.volume, H, prepared3_index E m G (by omega), hs, ?_,
    G.p.step, G.p.norm_index, hr.trans G.bound⟩
  intro h
  have h1 := G.p.sys.oneB
  simp [Atlas71.scaled, h] at h1

theorem LayerData3.unit {E : (Fin 4 ⊕ ι) ≃ σ} {A : ι → ℕ} {V : Submodule K (MvPolynomial σ K)}
    {n : ℕ} {R : ℚ} {d : ℕ → ℕ} (p : LayerData3 E A V n R d) :
    Atlas71.Multi.ratio d 0 = 1 :=
  div_self (by exact_mod_cast (p.stage.positive 0 (Nat.zero_le _)).ne')

/-- Extract `K72Core.ResidualN.Residual n R` directly from `LayerData3 E A V n R d`. -/
def LayerData3.toResidual {E : (Fin 4 ⊕ ι) ≃ σ} {A : ι → ℕ} {V : Submodule K (MvPolynomial σ K)}
    {n : ℕ} {R : ℚ} {d : ℕ → ℕ} (p : LayerData3 E A V n R d) :
    K72Core.ResidualN.Residual n R where
  r := Atlas71.Multi.ratio d
  r_zero := p.unit
  step := p.step
  hodge := p.hodge
  rank := p.bound

/-- Extract `K72Core.ResidualN.Residual5 R` (`A^5` pane!) directly from `LayerData3 ... 5 R d`. -/
def LayerData3.five {E : (Fin 4 ⊕ ι) ≃ σ} {A : ι → ℕ} {V : Submodule K (MvPolynomial σ K)}
    {R : ℚ} {d : ℕ → ℕ} (p : LayerData3 E A V 5 R d) :
    K72Core.ResidualN.Residual5 R where
  r₁ := Atlas71.Multi.ratio d 1
  r₂ := Atlas71.Multi.ratio d 2
  r₃ := Atlas71.Multi.ratio d 3
  r₄ := Atlas71.Multi.ratio d 4
  r₅ := Atlas71.Multi.ratio d 5
  bound := (p.step 0 (by decide)).trans_eq p.unit
  step₂ := p.step 1 (by decide)
  step₃ := p.step 2 (by decide)
  step₄ := p.step 3 (by decide)
  step₅ := p.step 4 (by decide)
  rank₄ := p.bound.trans (p.step 4 (by decide))
  rank₅ := p.bound
  hodge₁ := by simpa only [p.unit, one_mul] using p.hodge 0 (by decide)
  hodge₂ := p.hodge 1 (by decide)
  hodge₃ := p.hodge 2 (by decide)
  hodge₄ := p.hodge 3 (by decide)

/-- Extract `K72Core.ResidualN.Residual6 R` (`A^6` full ambient!) directly from `LayerData3 ... 6 R d`. -/
def LayerData3.six {E : (Fin 4 ⊕ ι) ≃ σ} {A : ι → ℕ} {V : Submodule K (MvPolynomial σ K)}
    {R : ℚ} {d : ℕ → ℕ} (p : LayerData3 E A V 6 R d) :
    K72Core.ResidualN.Residual6 R where
  r₁ := Atlas71.Multi.ratio d 1
  r₂ := Atlas71.Multi.ratio d 2
  r₃ := Atlas71.Multi.ratio d 3
  r₄ := Atlas71.Multi.ratio d 4
  r₅ := Atlas71.Multi.ratio d 5
  r₆ := Atlas71.Multi.ratio d 6
  bound := (p.step 0 (by decide)).trans_eq p.unit
  step₂ := p.step 1 (by decide)
  step₃ := p.step 2 (by decide)
  step₄ := p.step 3 (by decide)
  step₅ := p.step 4 (by decide)
  step₆ := p.step 5 (by decide)
  rank₄ := p.bound.trans ((p.step 5 (by decide)).trans (p.step 4 (by decide)))
  rank₅ := p.bound.trans (p.step 5 (by decide))
  rank₆ := p.bound
  hodge₁ := by simpa only [p.unit, one_mul] using p.hodge 0 (by decide)
  hodge₂ := p.hodge 1 (by decide)
  hodge₃ := p.hodge 2 (by decide)
  hodge₄ := p.hodge 3 (by decide)
  hodge₅ := p.hodge 4 (by decide)

end LayerData3Sec

section Aligned3Sec
variable {σ τ ι κ ν K : Type} [Field K] [Fintype τ] [Fintype κ] [Fintype ν] [Fintype ι]

/-- Order-3 lift of `High021.Aligned` (`Fin 4 ⊕ ι` projecting seed variables `ν` into `Param K ν`). -/
structure Aligned3 (E : (Fin 4 ⊕ ι) ≃ σ) (F : (Fin 4 ⊕ κ) ≃ τ)
    (e : (τ ⊕ ν) ≃ σ) (j : (κ ⊕ ν) ≃ ι) : Prop where
  jet : ∀ i, e (.inl (xSlot3 F i)) = xSlot3 E i
  seed : ∀ i, e (.inl (seedSlot3 F i)) = seedSlot3 E (j (.inl i))
  param : ∀ i, e (.inr i) = seedSlot3 E (j (.inr i))

variable {E : (Fin 4 ⊕ ι) ≃ σ} {F : (Fin 4 ⊕ κ) ≃ τ} {e : (τ ⊕ ν) ≃ σ}
variable {j : (κ ⊕ ν) ≃ ι} {A : ι → ℕ} {D w : ℕ} {V : Submodule K (MvPolynomial σ K)}

theorem Aligned3.keep_mem (h : Aligned3 E F e j) (d : σ →₀ ℕ) (hd : d ∈ box3 E D w A) :
    Atlas71.Multi.keep e d ∈ box3 F D w (Atlas71.Multi.rest j A) := by
  simp only [box3, Set.mem_ofPred_eq, Atlas71.Multi.keep_at, h.jet, h.seed, Atlas71.Multi.rest]
  exact ⟨hd.1, hd.2.1, fun _ => hd.2.2 _⟩

theorem Aligned3.omit_mem (h : Aligned3 E F e j) (d : σ →₀ ℕ) (hd : d ∈ box3 E D w A) :
    Atlas71.Multi.omitExp e d ∈ Atlas71.Multi.cubeSet (Atlas71.Multi.gone j A) := by
  intro i
  rw [Atlas71.Multi.omit_at, h.param]
  exact hd.2.2 _

theorem Aligned3.box_le (h : Aligned3 E F e j) (hv : V ≤ boxSpace3 E K D w A) :
    Atlas71.Multi.liftSystem (Atlas71.Multi.Param K ν) (Atlas71.Multi.generic e K) V ≤
      boxSpace3 F (Atlas71.Multi.Param K ν) D w (Atlas71.Multi.rest j A) :=
  Atlas71.Multi.generic_left_le e h.keep_mem hv

theorem Aligned3.box_eq (h : Aligned3 E F e j) (K : Type) [Field K] (D w : ℕ) (A : ι → ℕ) :
    Atlas71.Multi.liftSystem (Atlas71.Multi.Param K ν) (Atlas71.Multi.generic e K)
      (boxSpace3 E K D w A) =
    boxSpace3 F (Atlas71.Multi.Param K ν) D w (Atlas71.Multi.rest j A) := by
  refine le_antisymm (h.box_le le_rfl) (Atlas71.Multi.generic_lift_le e ?_)
  intro a ha
  let _ := Fintype.ofEquiv (τ ⊕ ν) e
  let d : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x =>
    Sum.elim (fun k => a k) (fun _ => 0) (e.symm x)
  have hl (k : τ) : d (e (.inl k)) = a k := by
    change Sum.elim _ _ (e.symm _) = _; simp
  have hr (k : ν) : d (e (.inr k)) = 0 := by
    change Sum.elim _ _ (e.symm _) = _; simp
  refine ⟨d, ?_, Finsupp.ext hl, Finsupp.ext hr⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [← h.jet, hl]; exact ha.1
  · simp only [← h.jet, hl]; exact ha.2.1
  · intro i
    obtain ⟨k, rfl⟩ := j.surjective i
    cases k with
    | inl k => rw [← h.seed, hl]; exact ha.2.2 _
    | inr k => rw [← h.param, hr]; exact Nat.zero_le _

theorem Aligned3.rank (h : Aligned3 E F e j) (ord : MonomialOrder τ)
    [Module.Finite K V] (hv : V ≤ boxSpace3 E K D w A) :
    finrank K V ≤ (∏ i, (Atlas71.Multi.gone j A i + 1)) *
      finrank (Atlas71.Multi.Param K ν)
        (Atlas71.Multi.liftSystem (Atlas71.Multi.Param K ν) (Atlas71.Multi.generic e K) V) := by
  rw [mul_comm]
  exact Atlas71.Multi.projection_bound e ord h.omit_mem hv

theorem Aligned3.data [Fintype σ] [Infinite K] {n : ℕ} {R : ℚ}
    (h : Aligned3 E F e j) (ord : MonomialOrder τ) (hcard : Fintype.card τ = n)
    [Module.Finite K V] (hv : V ≤ boxSpace3 E K 4000 1764 A) (hp : 0 < R)
    (hr : R ≤ 864 * (finrank K V : ℚ) / ((vol4_4004_1770_num : ℚ) * ∏ i, ((A i : ℚ) + 1))) :
    ∃ d, LayerData3 F (Atlas71.Multi.rest j A)
      (Atlas71.Multi.liftSystem (Atlas71.Multi.Param K ν) (Atlas71.Multi.generic e K) V) n R d := by
  have _ : Infinite (Atlas71.Multi.Param K ν) :=
    Infinite.of_injective _ (algebraMap K (Atlas71.Multi.Param K ν)).injective
  let W := Atlas71.Multi.liftSystem (Atlas71.Multi.Param K ν) (Atlas71.Multi.generic e K) V
  have hc := h.rank ord hv
  let b := ∏ i, (Atlas71.Multi.gone j A i + 1)
  have hb : 0 < (b : ℚ) := by
    exact_mod_cast (show 0 < b from Finset.prod_pos fun _ _ => Nat.succ_pos _)
  have he : (∏ i, ((A i : ℚ) + 1)) = (b : ℚ) * ∏ i, ((Atlas71.Multi.rest j A i : ℚ) + 1) := by
    exact_mod_cast Atlas71.Multi.prod_split j A
  rw [he] at hr
  have hq : (finrank K V : ℚ) ≤ (b : ℚ) * finrank (Atlas71.Multi.Param K ν) W := by
    exact_mod_cast hc
  have hw : R ≤ 864 * (finrank (Atlas71.Multi.Param K ν) W : ℚ) /
      ((vol4_4004_1770_num : ℚ) * ∏ i, ((Atlas71.Multi.rest j A i : ℚ) + 1)) := by
    refine hr.trans ?_
    rw [mul_left_comm (vol4_4004_1770_num : ℚ), div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ hb).mpr
    linarith only [hq]
  refine data3_exists ord hcard (h.box_le hv) ?_ hw
  intro hz
  change W = ⊥ at hz
  rw [hz, finrank_bot, Nat.cast_zero, mul_zero, zero_div] at hw
  exact not_lt_of_ge hw hp

end Aligned3Sec

end Box3Poly

/-! ### 4. Concrete `Fin 6` Ambient, Mark Stamps, `sections6`, `filtration6`, and `O3Scale` -/

section O3Filtration

open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit Koala73.Geometry Algebra
open K1_14 (L liftPoly)
open Iris71.Geo (BaseField p7000 Ω Generic)
open Atlas71.Multi (Net WOrd liftSystem generic Restriction Probe Accounts NormalFloor
  Clocked Site)

/-- Six-variable ambient polynomial ring `Ω[U, V, W, Z, S, T]` over `Ω = AlgebraicClosure BaseField`. -/
abbrev R6Ω := MvPolynomial (Fin 6) Ω

/-- Linear system in `R6Ω`. -/
abbrev System6 := Submodule Ω R6Ω

/-- Slot equivalences for Order-3 `Fin 6` (`4` jet vars `0..3` + `2` seed vars `4, 5`). -/
def slots6 : (Fin 4 ⊕ Fin 2) ≃ Fin 6 := finSumFinEquiv
def slots6T : (Fin 5 ⊕ Fin 1) ≃ Fin 6 := finSumFinEquiv
def slots6S : (Fin 5 ⊕ Fin 1) ≃ Fin 6 := slots6T.trans (Equiv.swap 4 5)
def fourSlots6 : (Fin 4 ⊕ Fin 0) ≃ Fin 4 := finSumFinEquiv
def fiveSlots6 : (Fin 4 ⊕ Fin 1) ≃ Fin 5 := finSumFinEquiv
def orderBoth6 : (Fin 0 ⊕ Fin 2) ≃ Fin 2 := finSumFinEquiv
def orderT6 : (Fin 1 ⊕ Fin 1) ≃ Fin 2 := finSumFinEquiv
def orderS6 : (Fin 1 ⊕ Fin 1) ≃ Fin 2 := orderT6.trans (Equiv.swap 0 1)

theorem alignBoth6 : Aligned3 slots6 fourSlots6 slots6 orderBoth6 :=
  ⟨by intro j; fin_cases j <;> rfl, fun j => Fin.elim0 j, by intro j; fin_cases j <;> rfl⟩

theorem alignT6 : Aligned3 slots6 fiveSlots6 slots6T orderT6 :=
  ⟨by intro j; fin_cases j <;> rfl, by intro j; fin_cases j; rfl, by intro j; fin_cases j; rfl⟩

theorem alignS6 : Aligned3 slots6 fiveSlots6 slots6S orderS6 :=
  ⟨by intro j; fin_cases j <;> rfl, by intro j; fin_cases j; rfl, by intro j; fin_cases j; rfl⟩

/-- Seed cap vector `![b.A_S, b.B_T]` for an Order-3 dual bin `b`. -/
def limits6 (b : O3DualBin) : Fin 2 → ℕ := ![b.A_S, b.B_T]

/-- Order-3 2-pole coordinate weights: `G` on jet slots `0..3`, `C` on seed slots `4, 5`. -/
def loadWeights6 (G C : ℕ) : Fin 6 → ℕ := ![G, G, G, G, C, C]

/-- Order-3 physical 3-jet evaluation point `(g z, D¹(g z), D²(g z), D³(g z), z - w, (z - w)^p)`
in `Fin 6 → BaseField`. -/
def physicalPoint6 (g : Decoders) (w z : K) : Fin 6 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let U := liftPoly (g z)
  let s := ι (Polynomial.C (algebraMap K L (z - w)))
  ![ι U, ι U.derivative, ι (Polynomial.hasseDeriv 2 U), ι (Polynomial.hasseDeriv 3 U),
    s, s ^ p7000]

/-- Order-3 evaluation point lifted to `Ω = AlgebraicClosure BaseField`. -/
def point6 (g : Decoders) (w z : K) : Fin 6 → Ω :=
  fun i => algebraMap BaseField Ω (physicalPoint6 g w z i)

/-- Mark point image set in `Fin 6 → Ω`. -/
def marks6 (g : Decoders) (w : K) (t : Finset K) : Set (Fin 6 → Ω) :=
  point6 g w '' (t : Set K)

/-- Maximal point ideal `ker (aeval (point6 g w z))` in `R6Ω`. -/
def stamp6 (g : Decoders) (w z : K) : Ideal R6Ω :=
  RingHom.ker (MvPolynomial.aeval (R := Ω) (point6 g w z))

/-- `On6 g w P U`: every polynomial in `P` vanishes at `point6 g w z` for all `z ∈ U`. -/
def On6 (g : Decoders) (w : K) (P : Ideal R6Ω) (U : Finset K) : Prop :=
  ∀ z ∈ U, ∀ f ∈ P, MvPolynomial.aeval (point6 g w z) f = 0

/-- `seedIdeal6 P`: contraction of `P` to the 2 seed variables `(S, T)` (`Fin 2`). -/
def seedIdeal6 (P : Ideal R6Ω) : Ideal (MvPolynomial (Fin 2) Ω) :=
  P.comap (MvPolynomial.rename (seedSlot3 slots6) : MvPolynomial (Fin 2) Ω →ₐ[Ω] R6Ω)

/-- `jetIdeal6 P`: contraction of `P` to the 4 jet variables `(U, V, W, Z)` (`Fin 4`). -/
def jetIdeal6 (P : Ideal R6Ω) : Ideal (MvPolynomial (Fin 4) Ω) :=
  P.comap (MvPolynomial.rename (xSlot3 slots6) : MvPolynomial (Fin 4) Ω →ₐ[Ω] R6Ω)

/-- Coordinate `i : Fin 6` is nonconstant modulo `P`. -/
def Nonconstant6 (P : Ideal R6Ω) (i : Fin 6) : Prop :=
  ∀ a : Ω, MvPolynomial.X i - MvPolynomial.C a ∉ P

/-- `OneLight6 P`: at least one seed partial (`∂_S` or `∂_T`) does not vanish identically on `P`. -/
def OneLight6 (P : Ideal R6Ω) : Prop :=
  ∃ f ∈ P, MvPolynomial.pderiv 4 f ∉ P ∨ MvPolynomial.pderiv 5 f ∉ P

/-- `TwoLight6Ideal P`: the `(S, T)` Jacobian of two elements of `P` is nonzero modulo `P`. -/
def TwoLight6Ideal (P : Ideal R6Ω) : Prop :=
  ∃ f ∈ P, ∃ g ∈ P,
    MvPolynomial.pderiv 4 f * MvPolynomial.pderiv 5 g -
      MvPolynomial.pderiv 5 f * MvPolynomial.pderiv 4 g ∉ P

theorem stamp6_prime (g : Decoders) (w z : K) : (stamp6 g w z).IsPrime :=
  RingHom.ker_isPrime _

theorem stamp6_dim (g : Decoders) (w z : K) : dim (stamp6 g w z) = 0 := by
  let φ := (MvPolynomial.aeval (R := Ω) (point6 g w z) : R6Ω →ₐ[Ω] Ω)
  let J := RingHom.ker φ
  let f := Ideal.Quotient.liftₐ J φ (fun _ h => h)
  have hg : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have he := trdeg_le_of_injective f hg
  rw [Atlas71.Multi.quotient_dimension (RingHom.ker_isPrime φ),
    show trdeg Ω Ω = 0 from trdeg_eq_zero] at he
  exact Nat.eq_zero_of_le_zero (show dim J ≤ 0 by exact_mod_cast he)

def shiftCoord6 (i : Fin 6) (x : Fin 6 → Ω) : R6Ω :=
  MvPolynomial.X i - MvPolynomial.C (x i)

theorem shiftCoord6_in (x : Fin 6 → Ω) (i : Fin 6) :
    shiftCoord6 i x ∈ RingHom.ker (MvPolynomial.aeval (R := Ω) x) := by
  simp [RingHom.mem_ker, shiftCoord6]

theorem seed6_injective (g : Decoders) (w : K) :
    Function.Injective (fun z => point6 g w z 4) := by
  intro a b hab
  have h1 : physicalPoint6 g w a 4 = physicalPoint6 g w b 4 :=
    (algebraMap BaseField Ω).injective hab
  have h2 : Polynomial.C (algebraMap K L (a - w)) = Polynomial.C (algebraMap K L (b - w)) :=
    IsFractionRing.injective (Polynomial L) BaseField h1
  have h3 : algebraMap K L (a - w) = algebraMap K L (b - w) := Polynomial.C_inj.mp h2
  have h4 : a - w = b - w := (algebraMap K L).injective h3
  exact sub_left_inj.mp h4

theorem stamp6_inj (g : Decoders) (w : K) : Function.Injective (stamp6 g w) := by
  intro v v' he
  have hv : shiftCoord6 4 (point6 g w v) ∈ stamp6 g w v' := by
    rw [← he]; exact shiftCoord6_in _ _
  apply seed6_injective g w
  simp only [stamp6, RingHom.mem_ker, shiftCoord6, map_sub, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, sub_eq_zero] at hv
  exact hv.symm

theorem stamp6_twoLight (g : Decoders) (w z : K) : TwoLight6Ideal (stamp6 g w z) := by
  refine ⟨_, shiftCoord6_in (point6 g w z) 4, _, shiftCoord6_in (point6 g w z) 5, ?_⟩
  norm_num [stamp6, shiftCoord6, RingHom.mem_ker, MvPolynomial.pderiv_X_of_ne]

/-- Order-3 filtration section space inside `boxSpace3 E Ω 4000 1764 A` vanishing to weighted
order `t` along `Γ : Set (σ → Ω)`. -/
def sections3 {σ ι : Type} (E : (Fin 4 ⊕ ι) ≃ σ) (A : ι → ℕ) (Γ : Set (σ → Ω))
    (w : σ → ℕ) (t : ℕ) : Submodule Ω (MvPolynomial σ Ω) where
  carrier := {f | f ∈ boxSpace3 E Ω 4000 1764 A ∧ ∀ x ∈ Γ, WOrd w x f t}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => WOrd.zero _ _ _⟩
  add_mem' hf hg := ⟨Submodule.add_mem _ hf.1 hg.1, fun x hx => (hf.2 x hx).add (hg.2 x hx)⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, fun x hx => (hf.2 x hx).smul c⟩

theorem sections3_le {σ ι : Type} (E : (Fin 4 ⊕ ι) ≃ σ) (A : ι → ℕ) (Γ : Set (σ → Ω))
    (w : σ → ℕ) (t : ℕ) :
    sections3 E A Γ w t ≤ boxSpace3 E Ω 4000 1764 A := fun _ hf => hf.1

instance finite_sections3 {σ ι : Type} [Fintype σ] [Fintype ι]
    (E : (Fin 4 ⊕ ι) ≃ σ) (A : ι → ℕ) (Γ : Set (σ → Ω)) (w : σ → ℕ) (t : ℕ) :
    Module.Finite Ω (sections3 E A Γ w t) := by
  have _ := (boxSpace3_good E Ω 4000 1764 A).2
  exact Submodule.finiteDimensional_of_le (sections3_le E A Γ w t)

/-- Concrete `Atlas71.Multi.Net Ω σ` built on `sections3` (Order-3 lift of `High028.filtration`). -/
def filtration3 {σ ι : Type} (E : (Fin 4 ⊕ ι) ≃ σ) (A : ι → ℕ) (Γ : Set (σ → Ω))
    (w : σ → ℕ) (T : ℕ) (hw : ∀ i, 0 < w i) : Net Ω σ where
  w := w
  T := T
  V := sections3 E A Γ w
  initial := ⟨boxSpace3_one E Ω, fun _ _ _ _ => Nat.zero_le _⟩
  nested := fun _ _ h _ hf => ⟨hf.1, fun x hx => (hf.2 x hx).lower h⟩
  derive := fun _ _ hf i => ⟨boxSpace3_partial E Ω hf.1 i, fun x hx => (hf.2 x hx).partial i⟩
  bound := hw

theorem sample_top3 {σ ι : Type} (E : (Fin 4 ⊕ ι) ≃ σ) (A : ι → ℕ) (Γ : Set (σ → Ω))
    (w : σ → ℕ) {x : σ → Ω} (hx : x ∈ Γ) (T : ℕ) (hw : ∀ i, 0 < w i) :
    (filtration3 E A Γ w T hw).top (RingHom.ker (MvPolynomial.aeval (R := Ω) x)) = 0 := by
  let N := filtration3 E A Γ w T hw
  let I := RingHom.ker (MvPolynomial.aeval (R := Ω) x)
  have hh : I ≠ ⊤ := by
    intro h
    have h1 : MvPolynomial.aeval (R := Ω) x (1 : MvPolynomial σ Ω) = 0 :=
      (Ideal.eq_top_iff_one I).mp h
    simp at h1
  obtain ⟨f, hf, hn⟩ := N.attain hh
  exact Nat.eq_zero_of_not_pos fun ht => hn ((hf.2 x hx).vanish ht)

theorem sections3_rank {σ ι L' : Type} [Fintype σ] [Fintype ι] [Field L'] [Algebra L' Ω]
    (E : (Fin 4 ⊕ ι) ≃ σ) (A : ι → ℕ) (Γ : Set (σ → Ω)) (w : σ → ℕ) (t : ℕ)
    (ord : MonomialOrder σ) (n : ℕ) (p : Fin n → MvPolynomial σ L')
    (li : LinearIndependent L' p) (hb : ∀ j, p j ∈ boxSpace3 E L' 4000 1764 A)
    (ho : ∀ j x, x ∈ Γ → ∃ y : σ → L', algebraMap L' Ω ∘ y = x ∧ WOrd w y (p j) t) :
    n ≤ Module.finrank Ω (sections3 E A Γ w t) := by
  let V := Submodule.span L' (Set.range p)
  have hn : n = Module.finrank L' V := by
    simpa [V] using (finrank_span_eq_card li).symm
  rw [hn]
  have _ : Module.Finite L' V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  apply Atlas71.Multi.larger_rank Ω ord
  have h : V ≤ ((sections3 E A Γ w t).restrictScalars L').comap
      (MvPolynomial.mapAlgHom (Algebra.ofId L' Ω)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change MvPolynomial.map (algebraMap L' Ω) (p j) ∈ sections3 E A Γ w t
    refine ⟨(MvPolynomial.mem_restrictSupport_iff _).mpr
      (Set.Subset.trans (MvPolynomial.support_map_subset _ _)
        ((MvPolynomial.mem_restrictSupport_iff _).mp (hb j))), ?_⟩
    intro x hx
    obtain ⟨y, rfl, hy⟩ := ho j x hx
    exact hy.map _
  exact fun f hf => h hf

/-- Canonical Order-3 2-pole scale for `b : O3DualBin` at height `h ∈ [b.hLo..b.hHi]` (`1 ≤ h ≤ 15091`):
uses EXACT integer weights `G = jetWeight 3 177987 h = 46919 + h` and `C = poleWeight 3 h = 4 * h`,
requiring ZERO rational approximation multiplier (`b₀ = 1`) because `4 * h < 46919 + h` holds for
every `h ≤ 15639`! -/
structure O3Scale (b : O3DualBin) (h : ℕ) : Prop where
  posH : 0 < h
  hiH : h ≤ b.hHi
  capH : h ≤ 15091
  boxD : b.D = 4000
  boxW : b.w = 1764
  validH : ScaleValid b.S_opt 177987 b.hHi b.D b.w

namespace O3Scale

/-- Exact jet coordinate weight `G = jetWeight 3 177987 h = 46919 + h`. -/
def G (h : ℕ) : ℕ := jetWeight 3 177987 h

/-- Exact seed coordinate weight `C = poleWeight 3 h = 4 * h`. -/
def C (h : ℕ) : ℕ := poleWeight 3 h

/-- Exact horizon `H = horizon b.S_opt 177987 h 4000 1764`. -/
def H (b : O3DualBin) (h : ℕ) : ℕ := K72Core.PluckerN.horizon b.S_opt 177987 h b.D b.w

/-- Exact Order-3 normalized clock denominator `Λ = 4 * h * (b.D + 4)` (`= 4 * h * 4004`). -/
def factor6 (b : O3DualBin) (h : ℕ) : ℚ := (C h : ℚ) * ((b.D + 4 : ℕ) : ℚ)

theorem C_lt_G {b : O3DualBin} {h : ℕ} (s : O3Scale b h) : C h < G h := by
  have := s.capH
  unfold C G poleWeight jetWeight kBase
  omega

theorem C_pos {b : O3DualBin} {h : ℕ} (s : O3Scale b h) : 0 < C h := by
  have := s.posH; unfold C poleWeight; omega

theorem factor6_pos {b : O3DualBin} {h : ℕ} (s : O3Scale b h) : 0 < factor6 b h := by
  unfold factor6
  have hC : (0 : ℚ) < (C h : ℚ) := Nat.cast_pos.mpr s.C_pos
  positivity

theorem weights_ge_C {b : O3DualBin} {h : ℕ} (s : O3Scale b h) (j : Fin 6) :
    C h ≤ loadWeights6 (G h) (C h) j := by
  have hlt := s.C_lt_G.le
  fin_cases j <;> simp [loadWeights6, hlt]

theorem weights_le_G {b : O3DualBin} {h : ℕ} (s : O3Scale b h) (j : Fin 6) :
    loadWeights6 (G h) (C h) j ≤ G h := by
  have hlt := s.C_lt_G.le
  fin_cases j <;> simp [loadWeights6, hlt]

theorem weights_pos {b : O3DualBin} {h : ℕ} (s : O3Scale b h) (j : Fin 6) :
    0 < loadWeights6 (G h) (C h) j :=
  lt_of_lt_of_le s.C_pos (s.weights_ge_C j)

/-- Concrete Order-3 `Net Ω (Fin 6)` associated to `O3Scale b h` on mark set `t : Finset K`. -/
def net {b : O3DualBin} {h : ℕ} (s : O3Scale b h) (g : Decoders) (w : K) (t : Finset K) :
    Net Ω (Fin 6) :=
  filtration3 slots6 (limits6 b) (marks6 g w t) (loadWeights6 (G h) (C h)) (H b h) s.weights_pos

theorem horizon_lt_p7000 {b : O3DualBin} {h : ℕ} (s : O3Scale b h) : H b h < p7000 :=
  s.validH h s.hiH

/-- `s.net g w t` satisfies `Net.Valid p7000` unconditionally across all 24 bins! -/
theorem valid {b : O3DualBin} {h : ℕ} (s : O3Scale b h) (g : Decoders) (w : K) (t : Finset K) :
    (s.net g w t).Valid p7000 := by
  intro j
  have hH : H b h ≤ p7000 := s.horizon_lt_p7000.le
  have hw : 1 ≤ loadWeights6 (G h) (C h) j := s.weights_pos j
  exact hH.trans (Nat.le_mul_of_pos_right p7000 hw)

/-- Every sample mark `z ∈ t` has `N.top (stamp6 g w z) = 0`. -/
theorem sample {b : O3DualBin} {h : ℕ} (s : O3Scale b h) {g : Decoders} {w : K} {t : Finset K}
    {z : K} (hz : z ∈ t) :
    (s.net g w t).top (stamp6 g w z) = 0 :=
  sample_top3 slots6 (limits6 b) (marks6 g w t) (loadWeights6 (G h) (C h))
    ⟨z, hz, rfl⟩ (H b h) s.weights_pos

/-- Exact `ScaleEq6` link directly to `K72Core.PluckerN.two_order3`. -/
theorem scaleEq6 {b : O3DualBin} {h : ℕ} (s : O3Scale b h) :
    ScaleEq6 (G h) (C h) (weightRatio 3 177987 h) :=
  ScaleEq6.of_two_order3 s.posH

/-- Every bin in `book7150_full` yields an `O3Scale b h` for every `h ∈ [b.hLo..b.hHi]`. -/
theorem of_bin {b : O3DualBin} {h : ℕ}
    (hchk : o3BinCheck 177987 b = true) (hlo : b.hLo ≤ h) (hhi : h ≤ b.hHi)
    (hcap : h ≤ 15091) (hD : b.D = 4000) (hW : b.w = 1764) :
    O3Scale b h := by
  have hpos : 0 < b.hLo := by
    unfold o3BinCheck at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk.1.1.1.1.1.1.1.1.1.1.1
  exact ⟨lt_of_lt_of_le hpos hlo, hhi, hcap, hD, hW, o3BinCheck_scaleValid hchk⟩

end O3Scale

end O3Filtration

/-! ### 5. `O3Weigh` (`Fin 6` Lift of `High031.AtlasWeigh71`, Calling `get_exact_probe` Verbatim!) -/

section O3WeighSec

open Iris71.Geo (p7000 Ω)
open Koala73.Geometry (dim)
open Atlas71.Multi (Net Restriction Probe Accounts NormalFloor ker_geomPoint geomPoint
  normalProduct get_exact_probe)
open Atlas71.Physical (exp_erase exp_one exp_two)

/-- `Fin 6` Order-3 weighted net structure (`High031.Weigh` lifted to `Fin 6`):
jet coordinates `0..3` have large weight `G`, seed coordinates `4, 5` have small weight `C ≤ G`. -/
structure O3Weigh (N : Net Ω (Fin 6)) (G C : ℕ) : Prop where
  valid : N.Valid p7000
  high : ∀ i : Fin 6, N.w i ≤ G
  low : ∀ i : Fin 6, C ≤ N.w i
  jet : ∀ i : Fin 4, N.w (xSlot3 slots6 i) = G
  first : N.w 4 = C
  second : N.w 5 = C

/-- `HyperParent6` (`dim 4`, codim 2 in `A^6`), the exact Order-3 lift of `High006.Parent`. -/
structure HyperParent6 (P : Ideal R6Ω) (axis : Bool) : Prop where
  prime : P.IsPrime
  size : dim P = 4
  seeds : seedIdeal6 P = ⊥
  value : Nonconstant6 P 0
  jets : dim (jetIdeal6 P) = if axis then 4 else 3
  light : if axis then TwoLight6Ideal P else OneLight6 P

/-- `Parent3` (`dim 3`, codim 3 in `A^6`). -/
structure Parent3Ideal (P : Ideal R6Ω) : Prop where
  prime : P.IsPrime
  size : dim P = 3
  seeds : seedIdeal6 P = ⊥
  value : Nonconstant6 P 0
  light : TwoLight6Ideal P

/-- `Surface3` (`dim 2`, codim 4 in `A^6`). -/
structure Surface3Ideal (C : Ideal R6Ω) : Prop where
  prime : C.IsPrime
  size : dim C = 2
  seeds : seedIdeal6 C = ⊥
  value : Nonconstant6 C 0
  light : TwoLight6Ideal C

/-- `Line3` (`dim 1`, codim 5 in `A^6`). -/
structure Line3Ideal (L : Ideal R6Ω) : Prop where
  prime : L.IsPrime
  size : dim L = 1
  value : Nonconstant6 L 0
  seed : Nonconstant6 L 4
  other : Nonconstant6 L 5
  light : TwoLight6Ideal L

theorem O3Scale.weigh {b : O3DualBin} {h : ℕ} (s : O3Scale b h)
    (g : Koala73.Slices.Decoders) (w : Koala73.Protocol.K) (t : Finset Koala73.Protocol.K) :
    O3Weigh (s.net g w t) (O3Scale.G h) (O3Scale.C h) :=
  ⟨s.valid g w t, s.weights_le_G, s.weights_ge_C,
   fun i => by fin_cases i <;> rfl, rfl, rfl⟩

/-- Jet coordinate places in `Fin 6` (`{0, 1, 2, 3}`, card 4). -/
def jetPlaces6Fin : Finset (Fin 6) := (Finset.univ.erase 4).erase 5

theorem jetPlaces6Fin_card : jetPlaces6Fin.card = 4 := by decide

namespace O3Weigh

variable {N : Net Ω (Fin 6)} {G C : ℕ} {P : Ideal R6Ω} {axis : Bool}

theorem pos (q : O3Weigh N G C) : 0 < C := q.first ▸ N.bound 4

theorem floor (q : O3Weigh N G C) (hp : HyperParent6 P axis) :
    NormalFloor P N.w 4 (normal2_6 axis G C) := by
  cases axis with
  | true => exact NormalFloor.base _ q.low (by decide)
  | false =>
    apply NormalFloor.relation (s := xSlot3 slots6) q.low (by decide)
      (fun _ _ h => Sum.inl.inj (slots6.injective h)) (fun i => (q.jet i).ge)
    intro he
    have hj : dim (jetIdeal6 P) = 3 := hp.jets
    rw [jetIdeal6, he, Atlas71.Multi.dim_zero_ideal, Fintype.card_fin] at hj
    omega

theorem solves (_q : O3Weigh N G C) (hp : P.IsPrime) (h : TwoLight6Ideal P) :
    letI := hp; Atlas71.Multi.Solves (geomPoint P) N.w jetPlaces6Fin := by
  let _ := hp
  obtain ⟨f, hf, g, hg, hfg⟩ := h
  exact exp_two (δ := geomPoint P) (i := 4) (j := 5) (f := f) (g := g) N.bound
    (by rw [ker_geomPoint]; exact hf)
    (by rw [ker_geomPoint]; exact hg)
    (by norm_num)
    (by rw [ker_geomPoint]; exact hfg)

/-- **Exact `Fin 6` Two-Light Probe (`O3Weigh.two`):**
Produces a `Probe N π J n (C * C * G ^ (4 - dim (J.comap π)))` with `Accounts Q r` directly via
`High031.get_exact_probe`! -/
theorem two {τ F : Type} [Field F] [Algebra Ω F] [Fintype τ]
    {π : R6Ω →ₐ[Ω] MvPolynomial τ F} {J : Ideal (MvPolynomial τ F)} {r n : ℕ}
    (q : O3Weigh N G C) (hπ : Restriction π) (hj : J.IsPrime)
    (h : TwoLight6Ideal (J.comap π)) (hd : dim (J.comap π) ≤ 4)
    (hn : dim J + r = dim (J.comap π)) (hn' : 6 = n + r) :
    ∃ Q : Probe N π J n (C * C * G ^ (4 - dim (J.comap π))), Accounts Q r := by
  have hc : jetPlaces6Fin.card = 4 := jetPlaces6Fin_card
  apply get_exact_probe hπ hj q.valid (q.solves (hj.comap π) h) (fun i _ => q.high i)
    (hd.trans hc.ge) hn ((Fintype.card_fin _).trans hn')
  rw [hc, jetPlaces6Fin]
  erw [exp_erase N.w (show (5 : Fin 6) ∈ Finset.univ.erase 4 by simp),
    exp_erase N.w (Finset.mem_univ (4 : Fin 6))]
  rw [q.first, q.second, show normalProduct N.w Finset.univ = 1 by simp [normalProduct], one_mul]

/-- **Exact `Fin 6` One-Light Probe (`O3Weigh.one`):**
Produces a `Probe N π J n (G * C)` with `Accounts Q r` for `dim 4` `OneLight6` primes! -/
theorem one {τ F : Type} [Field F] [Algebra Ω F] [Fintype τ]
    {π : R6Ω →ₐ[Ω] MvPolynomial τ F} {J : Ideal (MvPolynomial τ F)} {r n : ℕ}
    (q : O3Weigh N G C) (hπ : Restriction π) (hj : J.IsPrime)
    (h : OneLight6 (J.comap π)) (hd : dim (J.comap π) = 4)
    (hn : dim J + r = dim (J.comap π)) (hn' : 6 = n + r) :
    ∃ Q : Probe N π J n (G * C), Accounts Q r := by
  obtain ⟨f, hf, hg⟩ := h
  obtain ⟨i, hi, hw⟩ : ∃ i : Fin 6, MvPolynomial.pderiv i f ∉ J.comap π ∧ N.w i = C := by
    rcases hg with ht | ht
    · exact ⟨4, ht, q.first⟩
    · exact ⟨5, ht, q.second⟩
  have he : (Finset.univ.erase i).card = 5 := by simp
  refine get_exact_probe (u := Finset.univ.erase i) hπ hj q.valid ?_ (fun j _ => q.high j)
    (by omega) hn ((Fintype.card_fin _).trans hn') ?_
  · let _ := hj.comap π
    apply exp_one (f := f) N.bound
    · rwa [ker_geomPoint]
    · rwa [ker_geomPoint]
  · erw [exp_erase N.w (Finset.mem_univ i)]
    rw [he, hd, hw, show normalProduct N.w Finset.univ = 1 by simp [normalProduct], one_mul,
      show 5 - 4 = 1 by decide, pow_one, mul_comm]

/-- Unified `HyperParent6` probe giving `normal2_6 axis G C` (`C^2` or `G * C`). -/
theorem hyperParent {τ F : Type} [Field F] [Algebra Ω F] [Fintype τ]
    {π : R6Ω →ₐ[Ω] MvPolynomial τ F} {J : Ideal (MvPolynomial τ F)} {r n : ℕ}
    (q : O3Weigh N G C) (hπ : Restriction π) (hj : J.IsPrime)
    (hp : HyperParent6 (J.comap π) axis)
    (hn : dim J + r = dim (J.comap π)) (hn' : 6 = n + r) :
    ∃ Q : Probe N π J n (normal2_6 axis G C), Accounts Q r := by
  cases axis with
  | false => exact q.one hπ hj hp.light hp.size hn hn'
  | true =>
    have hu := q.two hπ hj hp.light hp.size.le hn hn'
    rw [hp.size, Nat.sub_self, pow_zero, mul_one] at hu
    exact hu

end O3Weigh

end O3WeighSec

/-! ### 6. `O3Focus` -> `Pane6` & Concrete `O3Supply` + `TwoPole7150` Chart Bridge -/

section O3FocusAndSupply

open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo (p7000 Ω Generic)
open Atlas71.Multi (Net WOrd liftSystem generic Clocked)

/-- Order-3 `Focus` structure (`High030.Focus` lifted to `paddedBox3 E F lim` and
`K72Core.ResidualN.Layers μ`): couples a clocked `Net` with `LayerData3` at every positive layer. -/
structure O3Focus {τ κ F : Type} [Field F] [Algebra Ω F] [Fintype τ] [Fintype κ]
    (N : Net Ω (Fin 6)) (π : R6Ω →ₐ[Ω] MvPolynomial τ F) (E : (Fin 4 ⊕ κ) ≃ τ)
    (lim : κ → ℕ) (Λ : ℚ) (n : ℕ) {μ : ℚ} (rows : K72Core.ResidualN.Layers μ) : Prop where
  clock : Clocked N π (paddedBox3 E F lim) Λ
  layer : ∀ i < rows.n, 0 < rows.R i →
    ∃ t d, t ≤ N.T ∧ (t : ℚ) / Λ = rows.level i ∧
      LayerData3 E lim (liftSystem F π (N.V t)) n (rows.R i) d

/-- Build `K72Core.ResidualN.Focus 6 rows` directly from a full-ambient `O3Focus ... 6 rows`. -/
noncomputable def O3Focus.toFocus6 {μ : ℚ} {rows : K72Core.ResidualN.Layers μ}
    {N : Net Ω (Fin 6)} {lim : Fin 2 → ℕ} {Λ : ℚ}
    (hf : O3Focus N (AlgHom.id Ω R6Ω) slots6 lim Λ 6 rows) :
    K72Core.ResidualN.Focus 6 rows where
  layer i hi hR :=
    let h := hf.layer i hi hR
    h.choose_spec.choose_spec.2.2.toResidual

/-- Build a complete **`O3Weigh6.Pane6 rows E`** directly from a 5D pane `O3Focus` (on `slots6S`
or `slots6T`) + 6D ambient `O3Focus` (on `slots6`)! -/
noncomputable def O3Focus.toPane6 {μ E : ℚ} {rows : K72Core.ResidualN.Layers μ}
    {N : Net Ω (Fin 6)} {lim : Fin 2 → ℕ} {Λ : ℚ}
    {π : R6Ω →ₐ[Ω] MvPolynomial (Fin 5) (Generic 1)} {lim5 : Fin 1 → ℕ}
    (h5 : O3Focus N π fiveSlots6 lim5 Λ 5 rows)
    (h6 : O3Focus N (AlgHom.id Ω R6Ω) slots6 lim Λ 6 rows)
    (hE : 0 < E) :
    Pane6 rows E where
  res5 i hi hR :=
    let h := h5.layer i hi hR
    h.choose_spec.choose_spec.2.2.five
  focus6 := h6.toFocus6
  posE := hE

/-- Exact normalized layer density `864 * rank(i) / (vol4_4004_1770_num * (A_S + 1) * (B_T + 1))`
for an Order-3 filtration slice of rank `rk : ℕ → ℕ`. -/
def levelRank6 (b : O3DualBin) (rk : ℕ → ℕ) (i : ℕ) : ℚ :=
  864 * (rk i : ℚ) /
    ((vol4_4004_1770_num : ℚ) * ((b.A_S + 1 : ℕ) : ℚ) * ((b.B_T + 1 : ℕ) : ℚ))

/-- Concrete Order-3 filtration supply interface for bin `b` at height `h`, connecting the
physical rank sequence `rk : ℕ → ℕ` directly into `O3Scale.net`, `Layers (val b.mInt)`,
`O3Focus` (all 4 projections: `All`, `S`, `T`, `Both`), and **`Pane6`**! -/
structure O3Supply (b : O3DualBin) (h : ℕ) (g : Decoders) (w : K) (t : Finset K) where
  scale : O3Scale b h
  rk : ℕ → ℕ
  rk_le_box : ∀ i < O3Scale.H b h,
    864 * (rk i : ℚ) ≤ (vol4_4004_1770_num : ℚ) * ((b.A_S + 1 : ℕ) : ℚ) * ((b.B_T + 1 : ℕ) : ℚ)
  rk_le_net : ∀ i < O3Scale.H b h, rk i ≤ Module.finrank Ω ((scale.net g w t).V (i + 1))
  mass_sum : O3DualBooks.val b.mInt ≤
    (∑ i ∈ Finset.range (O3Scale.H b h), levelRank6 b rk i) / O3Scale.factor6 b h

namespace O3Supply

variable {b : O3DualBin} {h : ℕ} {g : Decoders} {w : K} {t : Finset K}

private lemma prod_limits6 (b : O3DualBin) :
    (∏ j : Fin 2, ((limits6 b j : ℚ) + 1)) =
      ((b.A_S + 1 : ℕ) : ℚ) * ((b.B_T + 1 : ℕ) : ℚ) := by
  simp [limits6, Fin.prod_univ_two]

/-- Build `K72Core.ResidualN.Layers (val b.mInt)` unconditionally from `O3Supply`. -/
def layers (S : O3Supply b h g w t) : K72Core.ResidualN.Layers (O3DualBooks.val b.mInt) where
  n := O3Scale.H b h
  scale := O3Scale.factor6 b h
  R := levelRank6 b S.rk
  pos := S.scale.factor6_pos
  lower := fun i _ => by unfold levelRank6; positivity
  upper := fun i hi => by
    unfold levelRank6
    have hden : (0 : ℚ) < (vol4_4004_1770_num : ℚ) * ((b.A_S + 1 : ℕ) : ℚ) *
        ((b.B_T + 1 : ℕ) : ℚ) := by
      have hv : 0 < vol4_4004_1770_num := by decide +kernel
      positivity
    exact (div_le_one hden).mpr (S.rk_le_box i hi)
  total := (le_div_iff₀ S.scale.factor6_pos).mp S.mass_sum

theorem bound_at (S : O3Supply b h g w t) {i : ℕ} (hi : i < O3Scale.H b h) :
    levelRank6 b S.rk i ≤
      864 * (Module.finrank Ω ((S.scale.net g w t).V (i + 1)) : ℚ) /
        ((vol4_4004_1770_num : ℚ) * ∏ j : Fin 2, ((limits6 b j : ℚ) + 1)) := by
  rw [prod_limits6, ← mul_assoc]
  unfold levelRank6
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (S.rk_le_net i hi)) (by norm_num)

theorem layer6 (S : O3Supply b h g w t) {i : ℕ} (hi : i < O3Scale.H b h)
    (hr : 0 < levelRank6 b S.rk i) :
    ∃ d, LayerData3 slots6 (limits6 b) ((S.scale.net g w t).V (i + 1)) 6
      (levelRank6 b S.rk i) d := by
  have hv := S.bound_at hi
  refine data3_exists MonomialOrder.lex (by simp) (sections3_le _ _ _ _ _) ?_ hv
  intro hz
  rw [hz, finrank_bot, Nat.cast_zero, mul_zero, zero_div] at hv
  exact not_lt_of_ge hv hr

theorem layer5S (S : O3Supply b h g w t) {i : ℕ} (hi : i < O3Scale.H b h)
    (hr : 0 < levelRank6 b S.rk i) :
    ∃ d, LayerData3 fiveSlots6 (Atlas71.Multi.rest orderS6 (limits6 b))
      (liftSystem (Generic 1) (generic slots6S Ω) ((S.scale.net g w t).V (i + 1))) 5
      (levelRank6 b S.rk i) d := by
  have _ : Module.Finite Ω ((S.scale.net g w t).V (i + 1)) := finite_sections3 _ _ _ _ _
  exact alignS6.data MonomialOrder.lex (by simp) (sections3_le _ _ _ _ _) hr (S.bound_at hi)

theorem layer5T (S : O3Supply b h g w t) {i : ℕ} (hi : i < O3Scale.H b h)
    (hr : 0 < levelRank6 b S.rk i) :
    ∃ d, LayerData3 fiveSlots6 (Atlas71.Multi.rest orderT6 (limits6 b))
      (liftSystem (Generic 1) (generic slots6T Ω) ((S.scale.net g w t).V (i + 1))) 5
      (levelRank6 b S.rk i) d := by
  have _ : Module.Finite Ω ((S.scale.net g w t).V (i + 1)) := finite_sections3 _ _ _ _ _
  exact alignT6.data MonomialOrder.lex (by simp) (sections3_le _ _ _ _ _) hr (S.bound_at hi)

theorem layer4Both (S : O3Supply b h g w t) {i : ℕ} (hi : i < O3Scale.H b h)
    (hr : 0 < levelRank6 b S.rk i) :
    ∃ d, LayerData3 fourSlots6 (Atlas71.Multi.rest orderBoth6 (limits6 b))
      (liftSystem (Generic 2) (generic slots6 Ω) ((S.scale.net g w t).V (i + 1))) 4
      (levelRank6 b S.rk i) d := by
  have _ : Module.Finite Ω ((S.scale.net g w t).V (i + 1)) := finite_sections3 _ _ _ _ _
  exact alignBoth6.data MonomialOrder.lex (by simp) (sections3_le _ _ _ _ _) hr (S.bound_at hi)

private theorem sameSystem6 (V : System6) : liftSystem Ω (AlgHom.id Ω R6Ω) V = V := by
  change Submodule.span Ω (V.map LinearMap.id : Set R6Ω) = _
  rw [Submodule.map_id, Submodule.span_eq]

private theorem focus_mk {τ κ F : Type} [Field F] [Algebra Ω F] [Fintype τ] [Fintype κ]
    (S : O3Supply b h g w t) {π : R6Ω →ₐ[Ω] MvPolynomial τ F} {E : (Fin 4 ⊕ κ) ≃ τ}
    {lim : κ → ℕ} {n : ℕ}
    (hc : ∀ j, liftSystem F π ((S.scale.net g w t).V j) ≤ boxSpace3 E F 4000 1764 lim)
    (hd : ∀ i < O3Scale.H b h, 0 < levelRank6 b S.rk i →
      ∃ d, LayerData3 E lim (liftSystem F π ((S.scale.net g w t).V (i + 1))) n
        (levelRank6 b S.rk i) d) :
    O3Focus (S.scale.net g w t) π E lim (O3Scale.factor6 b h) n S.layers := by
  refine ⟨⟨S.scale.factor6_pos, fun j _ =>
    boxSpace3_enlarge E F (hc j) (by decide) (by decide) (fun _ => le_rfl)⟩, ?_⟩
  intro i hi hr
  obtain ⟨d, hd'⟩ := hd i hi hr
  exact ⟨i + 1, d, hi, by simp [K72Core.ResidualN.Layers.level, layers], hd'⟩

theorem eyesAll (S : O3Supply b h g w t) :
    O3Focus (S.scale.net g w t) (AlgHom.id Ω R6Ω) slots6 (limits6 b)
      (O3Scale.factor6 b h) 6 S.layers :=
  S.focus_mk
    (fun _ => by rw [sameSystem6]; exact sections3_le _ _ _ _ _)
    (fun _ hi hr => by rw [sameSystem6]; exact S.layer6 hi hr)

theorem eyesS (S : O3Supply b h g w t) :
    O3Focus (S.scale.net g w t) (generic slots6S Ω) fiveSlots6
      (Atlas71.Multi.rest orderS6 (limits6 b)) (O3Scale.factor6 b h) 5 S.layers :=
  S.focus_mk (fun _ => alignS6.box_le (sections3_le _ _ _ _ _)) (fun _ hi => S.layer5S hi)

theorem eyesT (S : O3Supply b h g w t) :
    O3Focus (S.scale.net g w t) (generic slots6T Ω) fiveSlots6
      (Atlas71.Multi.rest orderT6 (limits6 b)) (O3Scale.factor6 b h) 5 S.layers :=
  S.focus_mk (fun _ => alignT6.box_le (sections3_le _ _ _ _ _)) (fun _ hi => S.layer5T hi)

theorem eyesBoth (S : O3Supply b h g w t) :
    O3Focus (S.scale.net g w t) (generic slots6 Ω) fourSlots6
      (Atlas71.Multi.rest orderBoth6 (limits6 b)) (O3Scale.factor6 b h) 4 S.layers :=
  S.focus_mk (fun _ => alignBoth6.box_le (sections3_le _ _ _ _ _)) (fun _ hi => S.layer4Both hi)

/-- **Unconditional `O3Weigh6.Pane6` on `S.layers`** (using `eyesS` for `Residual5` and
`eyesAll` for `Focus 6`, with exact ratio `weightRatio 3 177987 h`!). -/
noncomputable def pane6S (S : O3Supply b h g w t) :
    Pane6 S.layers (weightRatio 3 177987 h) :=
  S.eyesS.toPane6 S.eyesAll S.scale.scaleEq6.posE

/-- Symmetric `T`-pane `O3Weigh6.Pane6` on `S.layers` (using `eyesT` + `eyesAll`). -/
noncomputable def pane6T (S : O3Supply b h g w t) :
    Pane6 S.layers (weightRatio 3 177987 h) :=
  S.eyesT.toPane6 S.eyesAll S.scale.scaleEq6.posE

end O3Supply

/-- **Unconditional 2-Pole `Chart h` (`PoleData h` + `CRTLift` + `MarkResidues`) from `TwoPole7150 h`:**
Works uniformly for ALL `h ∈ [1..15091]`, including `B.natDegree ≤ a` (`h = 1`), by calling
PR #887's `Koala73.Slices.Orbit.Dual71.charts` with `h ≤ P.B.natDegree`! -/
theorem chart_of_twoPole7150 {h : ℕ} (P : TwoPole7150 h) :
    Dual71.Chart h P.w P.g P.t := by
  have hle : h ≤ P.B.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd P.D₀_dvd
      (Polynomial.map_ne_zero P.chord.nonzero)
    rw [P.D₀_deg, Polynomial.natDegree_map_eq_of_injective
      (algebraMap K (AlgebraicClosure K)).injective] at h1
    exact h1
  exact Dual71.charts P.chord hle

end O3FocusAndSupply

end Order3.O3Net6
