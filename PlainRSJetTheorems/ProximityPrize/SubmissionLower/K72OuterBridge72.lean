/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ProximityPrize.SubmissionLower.K72ResidualN
import ProximityPrize.SubmissionLower.K72SimpleUB
import ProximityPrize.SubmissionLower.K72PluckerN
import ProximityPrize.SubmissionLower.K72FreeL16
import Mathlib.Tactic

/-!
# Upgraded Outer Bridge Cleared Through `72.00b` (`RankStep72`, `Far72`, `GoalPacket72`)

Parameter-generalized outer bridge lemmas ready for BOTH Track A (`71.50b`, `71.75b`, `71.90b`
pure Order-3 `L_v`) and Track B (`72.00b` hybrid Order-4 + Order-3 `L_v`):

1. **`TargetSpec` & `WedgeBounds` Degree Cap:**
   Exact target records (`71.00b`, `71.50b`, `71.75b`, `71.90b`, `72.00b`) and the general
   `WedgeBounds` degree-cap theorem proving `d > floor(L / (L - H))` forces `H < originalFloor d L`
   (`d_max = 4` at `71.00b..71.50b`, `d_max = 5` at `71.75b..72.00b`).
2. **`RankStep72` (Mixed-Degree `(9,7)+(5,4)` & `RankThree (9,7)/(12,9)` Through `72.00b`):**
   Pure kernel-reducible `Nat` formulas (`countR4`, `gradeR4`, `jetDimR4`, `sourceDimR3`), strict
   `V_affine` legality (`b * 131071 + lo <= m * A - 1`, `b * E^2 <= 262144`), and `decide +kernel`
   fee certificates clearing `RankThree` and every `RankFour` degree `d in 2..d_max` at `71.50b`,
   `71.75b`, `71.90b`, and `72.00b`.
3. **`Far72` (Generalized `Estuary047` Weights, Bumped `rho_ceil`, and `Far7000FactorPrice` Guard):**
   Parametric `section_incidence_general`, `rhoA`, `densityA`, `far_weights`, `rhoA_le_ceil`,
   `rhoA_at_endpoint`, and Frobenius-safe `12330 * dEnd < p` checks clearing `h in [6241..38205]`
   with `rho_ceil = 10` (`71.50b`), `11` (`71.75b`, `71.90b`), and `12` (`72.00b`).
4. **`GoalPacket72.split` / `split3` / `split4` Connecting Windows to `ProtocolClaim`:**
   Clean parametric height-window assembly connecting `LowWindow` + `MiddleWindow` + `FarWindow`
   (and Track B's 4-way split `Aster + Order-4 + Order-3 + Far72`) directly to
   `ProximityPrize.Benchmark.ProtocolClaim` at `71.50b`, `71.75b`, `71.90b`, and `72.00b` via
   `FreeL16`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace K72Core.OuterBridge72

open Finset Polynomial ProximityPrize.Benchmark
open K72Core.SimpleUB K72Core.FreeL16

/-! ### 1. Exact Target Specifications and `WedgeBounds` Degree Cap -/

/-- Exact integer ceiling division `ceil(a / b)` for `b > 0`. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem le_mul_ceilDiv {a b : ℕ} (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
  omega

theorem ceilDiv_le_iff {a b c : ℕ} (hb : 0 < b) : ceilDiv a b ≤ c ↔ a ≤ b * c := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul_add_pred hb]
  constructor <;> intro h
  · omega
  · have : 1 ≤ b := hb
    omega

/-- Original height floor `ceil((d - 1) * L / d)` for degree-`d` chords (`WedgeBounds`). -/
def originalFloor (d L : ℕ) : ℕ := ceilDiv ((d - 1) * L) d

/-- General `WedgeBounds` degree-cap theorem: whenever `H < L` and `d > L / (L - H)`,
every degree-`d` chord floor strictly exceeds the maximum possible chord height `H`. -/
theorem wedge_degree_cap {d L H : ℕ} (hd : 1 ≤ d) (hHL : H < L) (hgt : L / (L - H) < d) :
    H < originalFloor d L := by
  unfold originalFloor
  have hpos : 0 < L - H := Nat.sub_pos_of_lt hHL
  have hmul : L < d * (L - H) := by
    have h1 := Nat.div_add_mod L (L - H)
    have h2 : L % (L - H) < L - H := Nat.mod_lt L hpos
    have h3 : L / (L - H) + 1 ≤ d := hgt
    have h4 : (L / (L - H) + 1) * (L - H) ≤ d * (L - H) := Nat.mul_le_mul_right _ h3
    rw [Nat.add_mul, one_mul] at h4
    have h5 : (L - H) * (L / (L - H)) = (L / (L - H)) * (L - H) := Nat.mul_comm _ _
    omega
  have hdH : d * H < (d - 1) * L := by
    have hsub : d * (L - H) = d * L - d * H := Nat.mul_sub_left_distrib d L H
    have hd1 : (d - 1) * L + L = d * L := by
      have : (d - 1) * L + 1 * L = (d - 1 + 1) * L := (Nat.add_mul (d - 1) 1 L).symm
      rw [one_mul, Nat.sub_add_cancel hd] at this
      exact this
    have hle : d * H ≤ d * L := Nat.mul_le_mul_left d hHL.le
    omega
  have hceil := le_mul_ceilDiv (a := (d - 1) * L) (b := d) (by omega)
  by_contra hle
  have hle' : ceilDiv ((d - 1) * L) d ≤ H := by omega
  have hmul' : d * ceilDiv ((d - 1) * L) d ≤ d * H := Nat.mul_le_mul_left d hle'
  omega

/-- Target-score specification record for KoalaBear `Lower` (`71.00b..72.00b`). -/
structure TargetSpec where
  centiBits : ℕ
  num : ℕ
  den : ℕ
  A : ℕ
  L : ℕ
  H : ℕ
  dEnd : ℕ
  dMax : ℕ
  deriving DecidableEq, Repr

/-- Exact algebraic consistency predicate for a `TargetSpec`. -/
abbrev TargetSpec.Valid (spec : TargetSpec) : Prop :=
  spec.L = spec.A - k ∧
  spec.H = kBase + N - 2 * spec.A ∧
  spec.dEnd = kBase + spec.H ∧
  spec.H < spec.L ∧
  spec.dMax = spec.L / (spec.L - spec.H) ∧
  (spec.A - 1) * spec.den < N * (spec.den - spec.num)

def spec7100 : TargetSpec := ⟨7100, 143, 448, 178469, 47397, 36277, 167348, 4⟩
def spec7150 : TargetSpec := ⟨7150, 322, 1003, 177987, 46915, 37241, 168312, 4⟩
def spec7175 : TargetSpec := ⟨7175, 349, 1084, 177746, 46674, 37723, 168794, 5⟩
def spec7190 : TargetSpec := ⟨7190, 139, 431, 177602, 46530, 38011, 169082, 5⟩
def spec7200 : TargetSpec := ⟨7200, 247, 765, 177505, 46433, 38205, 169276, 5⟩

theorem specs_valid :
    spec7100.Valid ∧ spec7150.Valid ∧ spec7175.Valid ∧ spec7190.Valid ∧ spec7200.Valid := by
  decide +kernel

theorem wedge_cap_7150 {d : ℕ} (hd : 5 ≤ d) :
    spec7150.H < originalFloor d spec7150.L :=
  wedge_degree_cap (by omega) (by decide +kernel) (by change 4 < d; omega)

theorem wedge_cap_7175 {d : ℕ} (hd : 6 ≤ d) :
    spec7175.H < originalFloor d spec7175.L :=
  wedge_degree_cap (by omega) (by decide +kernel) (by change 5 < d; omega)

theorem wedge_cap_7190 {d : ℕ} (hd : 6 ≤ d) :
    spec7190.H < originalFloor d spec7190.L :=
  wedge_degree_cap (by omega) (by decide +kernel) (by change 5 < d; omega)

theorem wedge_cap_7200 {d : ℕ} (hd : 6 ≤ d) :
    spec7200.H < originalFloor d spec7200.L :=
  wedge_degree_cap (by omega) (by decide +kernel) (by change 5 < d; omega)

/-! ### 2. `RankStep72`: Pure Order-0 Mixed-Degree `(9,7)+(5,4)` & `RankThree (9,7)/(12,9)` -/

/-- Exact monomial count `countR4 b s t = ∑_{i+j ≤ b} (s + 1 - i)(t + 1 - j)`. -/
def countR4 (b s t : ℕ) : ℕ :=
  sumNat (b + 1) fun i =>
    sumNat (b + 1 - i) fun j => (s + 1 - i) * (t + 1 - j)

/-- Exact degree weight `gradeR4 b s t = ∑_{i+j ≤ b} (i + j)(s + 1 - i)(t + 1 - j)`. -/
def gradeR4 (b s t : ℕ) : ℕ :=
  sumNat (b + 1) fun i =>
    sumNat (b + 1 - i) fun j => (i + j) * (s + 1 - i) * (t + 1 - j)

/-- Exact jet constraint count `jetDimR4 m s t = ∑_{i+j < m} (m - i - j)(s + 1 - i)(t + 1 - j)`. -/
def jetDimR4 (m s t : ℕ) : ℕ :=
  sumNat m fun i =>
    sumNat (m - i) fun j => (m - i - j) * (s + 1 - i) * (t + 1 - j)

/-- Exact `RankThree` source dimension `sourceDimR3 d b s t`. -/
def sourceDimR3 (d b s t : ℕ) : ℕ :=
  sumNat (b + 1) fun i =>
    sumNat (b + 1 - i) fun j => (d + 1 - kBase * (i + j)) * (s + 1 - i) * (t + 1 - j)

/-- Exact `RankFour` left-hand (constraint) and right-hand (parameter) dimension counts. -/
def rankFourLHS (A lo b m s t : ℕ) : ℕ :=
  let wcut := m * A - 1
  let wcutSub := wcut - kBase + 1
  let g := gradeR4 b s t
  let cp := countR4 (b - 1) (s - 1) (t - 2)
  let j := jetDimR4 m s t - jetDimR4 (m - 1) (s - 1) (t - 2)
  N * j + (wcutSub - lo) * cp + kBase * g

def rankFourRHS (A b m s t : ℕ) : ℕ :=
  let wcut := m * A - 1
  let c := countR4 b s t
  let gp := gradeR4 (b - 1) (s - 1) (t - 2)
  (wcut + 1) * c + kBase * gp

/-- Strict `V_affine` legality and dimension-surplus certificate for `RankFour` (`Order-0`). -/
abbrev RankFourCert (A lo b m s t : ℕ) : Prop :=
  m < b ∧
  1 ≤ s ∧ 2 ≤ t ∧
  b * kBase + lo ≤ m * A - 1 ∧
  b * (s + t + 2 * b) ^ 2 ≤ N ∧
  countR4 (b - 1) (s - 1) (t - 2) ≤ jetDimR4 m s t - jetDimR4 (m - 1) (s - 1) (t - 2) ∧
  rankFourLHS A lo b m s t < rankFourRHS A b m s t

/-- Joined `RankFour` exception fee (`zeroFee + ceil((E + 1) * (131073 * M)^2 / gap^2)`). -/
def rankFourFee (A b s t : ℕ) : ℕ :=
  let aB := s + b
  let bB := t + b
  let eB := aB + bB
  let mB := (2 * kBase - 1) * (eB - 1) + 1
  let gap := A - kBase
  let zf := aB + p * bB
  zf + ceilDiv ((eB + 1) * (131073 * mB) ^ 2) (gap ^ 2)

/-- Strict `V_affine` legality and dimension-surplus certificate for `RankThree` (`Order-0`). -/
abbrev RankThreeCert (A lo b m s : ℕ) : Prop :=
  let wcut := m * A - 1
  let mcut := wcut - kBase - lo
  let jq := jetDimR4 m s s - jetDimR4 (m - 1) (s - 1) (s - 1)
  m < b ∧
  1 ≤ s ∧
  b * kBase + lo ≤ wcut ∧
  b * (2 * s + b) ^ 2 ≤ N ∧
  sourceDimR3 mcut (b - 1) (s - 1) (s - 1) ≤ sourceDimR3 wcut b s s ∧
  N * jq < sourceDimR3 wcut b s s - sourceDimR3 mcut (b - 1) (s - 1) (s - 1)

/-- Joined `RankThree` exception fee (`zeroFee + ceil((E + 1) * ((N - kBase) * M)^2 / gap^2)`). -/
def rankThreeFee (A b s : ℕ) : ℕ :=
  let eB := 2 * s + b
  let cutDeg := (2 * kBase - 1) * (eB - 1) + 1
  let num := (N - kBase) * cutDeg
  let gap := A - kBase
  (s + b + p * s) + ceilDiv ((eB + 1) * num ^ 2) (gap ^ 2)

/-- Positive interpolation dimension surplus directly implied by `RankFourCert`. -/
theorem rankFourCert_surplus {A lo b m s t : ℕ} (h : RankFourCert A lo b m s t) :
    0 < rankFourRHS A b m s t - rankFourLHS A lo b m s t := by
  have hlt := h.2.2.2.2.2.2
  omega

/-- Positive interpolation dimension surplus directly implied by `RankThreeCert`. -/
theorem rankThreeCert_surplus {A lo b m s : ℕ} (h : RankThreeCert A lo b m s) :
    0 < (sourceDimR3 (m * A - 1) b s s - sourceDimR3 (m * A - 1 - kBase - lo) (b - 1) (s - 1) (s - 1)) -
      N * (jetDimR4 m s s - jetDimR4 (m - 1) (s - 1) (s - 1)) := by
  have hlt := h.2.2.2.2.2
  omega

/-- Kernel-verified `RankStep72` certificates at `71.50b` (`A = 177987`, `d_max = 4`):
- `RankThree (b=9, m=7, s=29)` fee `< 159e15 < countBudget`
- `RankFour d=2 (b=9, m=7, s=28, t=12)` fee `< 103e15 < halfBudget`
- `RankFour d=3 (b=5, m=4, s=15, t=9)` fee `< 21e15`
- `RankFour d=4 (b=5, m=4, s=12, t=8)` fee `< 14e15`
- Total mixed `RankFour` (`d=2..4`) fee `< halfBudget`! -/
theorem rankStep_7150_certs :
    let A := spec7150.A
    let L := spec7150.L
    RankThreeCert A (originalFloor 2 L) 9 7 29 ∧
    rankThreeFee A 9 29 < 159000000000000000 ∧
    RankFourCert A (originalFloor 2 L) 9 7 28 12 ∧
    RankFourCert A (originalFloor 3 L) 5 4 15 9 ∧
    RankFourCert A (originalFloor 4 L) 5 4 12 8 ∧
    rankFourFee A 9 28 12 + rankFourFee A 5 15 9 + rankFourFee A 5 12 8 < halfBudget := by
  decide +kernel

/-- Kernel-verified `RankStep72` certificates at `71.75b` (`A = 177746`, `d_max = 5`):
- `RankThree (b=12, m=9, s=29)` fee `< 184e15 < countBudget`
- `RankFour d=2 (b=9, m=7, s=30, t=13)` + `d=3..5 (b=5, m=4)` all valid, sum `< 172e15 < countBudget`. -/
theorem rankStep_7175_certs :
    let A := spec7175.A
    let L := spec7175.L
    RankThreeCert A (originalFloor 2 L) 12 9 29 ∧
    rankThreeFee A 12 29 < 184000000000000000 ∧
    RankFourCert A (originalFloor 2 L) 9 7 30 13 ∧
    RankFourCert A (originalFloor 3 L) 5 4 15 10 ∧
    RankFourCert A (originalFloor 4 L) 5 4 13 8 ∧
    RankFourCert A (originalFloor 5 L) 5 4 11 8 ∧
    rankFourFee A 9 30 13 + rankFourFee A 5 15 10 +
      rankFourFee A 5 13 8 + rankFourFee A 5 11 8 < 172000000000000000 := by
  decide +kernel

/-- Kernel-verified `RankStep72` certificates at `71.90b` (`A = 177602`, `d_max = 5`):
- `RankThree (b=12, m=9, s=30)` fee `< 201e15 < countBudget`
- `RankFour d=2 (b=9, m=7, s=31, t=14)` + `d=3..5 (b=5, m=4)` all valid, sum `< 189e15 < countBudget`. -/
theorem rankStep_7190_certs :
    let A := spec7190.A
    let L := spec7190.L
    RankThreeCert A (originalFloor 2 L) 12 9 30 ∧
    rankThreeFee A 12 30 < 201000000000000000 ∧
    RankFourCert A (originalFloor 2 L) 9 7 31 14 ∧
    RankFourCert A (originalFloor 3 L) 5 4 16 10 ∧
    RankFourCert A (originalFloor 4 L) 5 4 12 9 ∧
    RankFourCert A (originalFloor 5 L) 5 4 12 8 ∧
    rankFourFee A 9 31 14 + rankFourFee A 5 16 10 +
      rankFourFee A 5 12 9 + rankFourFee A 5 12 8 < 189000000000000000 := by
  decide +kernel

/-- Kernel-verified `RankStep72` certificates at `72.00b` (`A = 177505`, `d_max = 5`):
- `RankThree (b=12, m=9, s=31)` fee `< 219e15 < countBudget`
- `RankFour d=2 (b=9, m=7, s=30, t=16)` + `d=3..5 (b=5, m=4)` all valid, sum `< 200e15 < countBudget`. -/
theorem rankStep_7200_certs :
    let A := spec7200.A
    let L := spec7200.L
    RankThreeCert A (originalFloor 2 L) 12 9 31 ∧
    rankThreeFee A 12 31 < 219000000000000000 ∧
    RankFourCert A (originalFloor 2 L) 9 7 30 16 ∧
    RankFourCert A (originalFloor 3 L) 5 4 17 10 ∧
    RankFourCert A (originalFloor 4 L) 5 4 14 8 ∧
    RankFourCert A (originalFloor 5 L) 5 4 12 8 ∧
    rankFourFee A 9 30 16 + rankFourFee A 5 17 10 +
      rankFourFee A 5 14 8 + rankFourFee A 5 12 8 < 200000000000000000 := by
  decide +kernel

/-! ### 3. `Far72`: Parametric `Estuary047` Weights, Bumped `rho_ceil`, and Frobenius Guards -/

/-- Parametric rational density `N / A` for agreement threshold `A`. -/
def densityA (A : ℕ) : ℚ := (N : ℚ) / (A : ℚ)

/-- Parametric persistent-node ratio `rhoA A s = (N - s) / (A - s)` (generalizing `Estuary047.rho`). -/
def rhoA (A s : ℕ) : ℚ := ((N - s : ℕ) : ℚ) / ((A - s : ℕ) : ℚ)

/-- Parametric `Estuary047.weights` inequality: for ANY `A ≤ N`, `s ≤ d < A`, and
`rhoA A d ≤ densityA A * d`, BOTH `rhoA A s ≤ rhoA A d` AND
`rhoA A s * max 1 (d - s) ≤ densityA A * d` hold identically! -/
theorem far_weights {A s d : ℕ} (hAN : A ≤ N) (hs : s ≤ d) (hd : d < A)
    (haux : rhoA A d ≤ densityA A * d) :
    rhoA A s ≤ rhoA A d ∧ rhoA A s * (max 1 (d - s) : ℕ) ≤ densityA A * d := by
  have hsA : s < A := hs.trans_lt hd
  have hdN : d ≤ N := hd.le.trans hAN
  have hsN : s ≤ N := hs.trans hdN
  have hAs : (0 : ℚ) < (A : ℚ) - s := sub_pos.mpr (by exact_mod_cast hsA)
  have hAd : (0 : ℚ) < (A : ℚ) - d := sub_pos.mpr (by exact_mod_cast hd)
  have hmain : rhoA A s ≤ rhoA A d := by
    unfold rhoA
    rw [Nat.cast_sub hsN, Nat.cast_sub hsA.le, Nat.cast_sub hdN, Nat.cast_sub hd.le]
    apply (div_le_div_iff₀ hAs hAd).mpr
    have h := mul_nonneg (sub_nonneg.mpr (show (s : ℚ) ≤ d by exact_mod_cast hs))
      (sub_nonneg.mpr (show (A : ℚ) ≤ N by exact_mod_cast hAN))
    nlinarith only [h]
  refine ⟨hmain, ?_⟩
  by_cases heq : s = d
  · subst s
    simpa using haux
  have hpos : 1 ≤ d - s := by omega
  rw [max_eq_right hpos]
  have hApos : 0 < A := by omega
  have hden : (0 : ℚ) < (A : ℚ) := by exact_mod_cast hApos
  have hfrac : ((d - s : ℕ) : ℚ) / ((A - s : ℕ) : ℚ) ≤ (d : ℚ) / A := by
    rw [Nat.cast_sub hs, Nat.cast_sub hsA.le]
    apply (div_le_div_iff₀ hAs hden).mpr
    have h := mul_nonneg (Nat.cast_nonneg s : (0 : ℚ) ≤ s) hAd.le
    nlinarith only [h]
  calc
    rhoA A s * ((d - s : ℕ) : ℚ)
        = ((N - s : ℕ) : ℚ) * (((d - s : ℕ) : ℚ) / ((A - s : ℕ) : ℚ)) := by
          unfold rhoA; ring
    _ ≤ (N : ℚ) * ((d : ℚ) / A) :=
          mul_le_mul (by exact_mod_cast Nat.sub_le N s) hfrac (by positivity) (by positivity)
    _ = densityA A * d := by unfold densityA; ring

/-- Parametric ceiling bound `rhoA A d ≤ rhoCeil` for all `d ≤ dEnd < A` whenever
`N - dEnd ≤ rhoCeil * (A - dEnd)`. -/
theorem rhoA_le_ceil {A d dEnd rhoCeil : ℕ} (hAN : A ≤ N) (hd : d ≤ dEnd) (hdEnd : dEnd < A)
    (hceil : N - dEnd ≤ rhoCeil * (A - dEnd)) :
    rhoA A d ≤ (rhoCeil : ℚ) := by
  have hdA : d < A := hd.trans_lt hdEnd
  have hdN : d ≤ N := hdA.le.trans hAN
  have hdEndN : dEnd ≤ N := hdEnd.le.trans hAN
  have hAd : (0 : ℚ) < (A : ℚ) - d := sub_pos.mpr (by exact_mod_cast hdA)
  have hAdEnd : (0 : ℚ) < (A : ℚ) - dEnd := sub_pos.mpr (by exact_mod_cast hdEnd)
  have hmono : rhoA A d ≤ rhoA A dEnd := by
    unfold rhoA
    rw [Nat.cast_sub hdN, Nat.cast_sub hdA.le, Nat.cast_sub hdEndN, Nat.cast_sub hdEnd.le]
    apply (div_le_div_iff₀ hAd hAdEnd).mpr
    have h := mul_nonneg (sub_nonneg.mpr (show (d : ℚ) ≤ dEnd by exact_mod_cast hd))
      (sub_nonneg.mpr (show (A : ℚ) ≤ N by exact_mod_cast hAN))
    nlinarith only [h]
  refine hmono.trans ?_
  unfold rhoA
  have hp : (0 : ℚ) < ((A - dEnd : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hdEnd
  rw [div_le_iff₀ hp]
  exact_mod_cast hceil

/-- Parametric endpoint dominance `rhoA A d ≤ densityA A * d` generalizing
`Estuary047.rho_at_endpoint` for any `(A, dLo, dEnd, rhoCeil)`. -/
theorem rhoA_at_endpoint {A d dLo dEnd rhoCeil : ℕ} (hAN : A ≤ N)
    (hl : dLo ≤ d) (hh : d ≤ dEnd) (hdEnd : dEnd < A)
    (hceil : N - dEnd ≤ rhoCeil * (A - dEnd))
    (hdom : rhoCeil * A ≤ N * dLo) :
    rhoA A d ≤ densityA A * d := by
  have hrho : rhoA A d ≤ (rhoCeil : ℚ) := rhoA_le_ceil hAN hh hdEnd hceil
  have hApos : (0 : ℚ) < (A : ℚ) := by exact_mod_cast (by omega : 0 < A)
  have hdens : (rhoCeil : ℚ) ≤ densityA A * d := by
    unfold densityA
    rw [mul_comm, ← mul_div_assoc, le_div_iff₀ hApos]
    have h1 : rhoCeil * A ≤ d * N := by
      have := Nat.mul_le_mul_left N hl
      rw [Nat.mul_comm N d] at this
      omega
    exact_mod_cast h1
  exact hrho.trans hdens

/-- Exact `Far72` parameter certificate bundling `rho_ceil`, endpoint dominance, and the
`Far7000FactorPrice` Frobenius guard `12330 * dEnd < p` (`p = 2,130,706,433`). -/
abbrev Far72Cert (spec : TargetSpec) (rhoCeil : ℕ) : Prop :=
  spec.A ≤ N ∧
  spec.dEnd < spec.A ∧
  N - spec.dEnd ≤ rhoCeil * (spec.A - spec.dEnd) ∧
  rhoCeil * spec.A ≤ N * kBase ∧
  12330 * spec.dEnd < p

/-- Kernel-verified `Far72` certificates across `71.00b`, `71.50b`, `71.75b`, `71.90b`, `72.00b`:
- `71.00b`: `rho_ceil = 9`  (`d_end = 167348`, `12330 * d_end = 2,063,400,840 < p`)
- `71.50b`: `rho_ceil = 10` (`d_end = 168312`, `12330 * d_end = 2,075,286,960 < p`)
- `71.75b`: `rho_ceil = 11` (`d_end = 168794`, `12330 * d_end = 2,081,230,020 < p`)
- `71.90b`: `rho_ceil = 11` (`d_end = 169082`, `12330 * d_end = 2,084,781,060 < p`)
- `72.00b`: `rho_ceil = 12` (`d_end = 169276`, `12330 * d_end = 2,087,173,080 < p`) -/
theorem far72_certs :
    Far72Cert spec7100 9 ∧
    Far72Cert spec7150 10 ∧
    Far72Cert spec7175 11 ∧
    Far72Cert spec7190 11 ∧
    Far72Cert spec7200 12 := by
  decide +kernel

/-- Concrete `Far72` weights corollary: any `Far72Cert spec rhoCeil` supplies BOTH
`rhoA spec.A s ≤ rhoCeil` and `rhoA spec.A s * max 1 (d - s) ≤ densityA spec.A * d`
for every `s ≤ d` in `[kBase, spec.dEnd]`. -/
theorem far72_weights_of_cert {spec : TargetSpec} {rhoCeil s d : ℕ}
    (hc : Far72Cert spec rhoCeil) (hl : kBase ≤ d) (hh : d ≤ spec.dEnd) (hs : s ≤ d) :
    rhoA spec.A s ≤ (rhoCeil : ℚ) ∧
      rhoA spec.A s * (max 1 (d - s) : ℕ) ≤ densityA spec.A * d := by
  have haux := rhoA_at_endpoint hc.1 hl hh hc.2.1 hc.2.2.1 hc.2.2.2.1
  have hw := far_weights hc.1 hs (hh.trans_lt hc.2.1) haux
  exact ⟨hw.1.trans (rhoA_le_ceil hc.1 hh hc.2.1 hc.2.2.1), hw.2⟩

/-- Parametric `FixedWordA` structure and `section_incidence_general` (self-contained
generalization of `Estuary047.FixedWord` and `Estuary047.section_incidence` for arbitrary `A`). -/
structure FixedWordA (A : ℕ) (w : I → K) (U : Finset K) (s : K → Polynomial K) (d : ℕ) : Prop where
  distinct : Set.InjOn s (U : Set K)
  degree : ∀ γ ∈ U, (s γ).natDegree ≤ d
  hits : ∀ γ ∈ U, ∃ B : Finset I, A ≤ B.card ∧ ∀ i ∈ B, (s γ).eval (node i) = w i

open Classical in
def persistentNodesA (w : I → K) (U : Finset K) (s : K → Polynomial K) : Finset I :=
  Finset.univ.filter fun i : I => ∀ γ ∈ U, (s γ).eval (node i) = w i

theorem persistent_card_le_general {A d : ℕ} {w : I → K} {U : Finset K} {s : K → Polynomial K}
    (hw : FixedWordA A w U s d) (hU : 1 < U.card) :
    (persistentNodesA w U s).card ≤ d := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hU
  let P := s a - s b
  have hp : P ≠ 0 := sub_ne_zero.mpr fun eq => hab (hw.distinct ha hb eq)
  refine (card_le_natDegree_of_eval_eq_zero hp node.injective.injOn ?_).trans
    ((Polynomial.natDegree_sub_le _ _).trans (max_le (hw.degree a ha) (hw.degree b hb)))
  intro i hi
  have hpers := (Finset.mem_filter.mp hi).2
  change (s a - s b).eval (node i) = 0
  rw [Polynomial.eval_sub, hpers a ha, hpers b hb, sub_self]

theorem section_incidence_general {A d : ℕ} {w : I → K} {U : Finset K} {s : K → Polynomial K}
    (hw : FixedWordA A w U s d) (D : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ U, (s γ).eval (node i) ≠ w i) →
      (U.filter fun γ => (s γ).eval (node i) = w i).card ≤ D) :
    (A - (persistentNodesA w U s).card) * U.card ≤
      (N - (persistentNodesA w U s).card) * D := by
  classical
  let sites := persistentNodesA w U s
  let nodes : Finset I := Finset.univ \ sites
  let hits (γ : K) := nodes.filter fun i => (s γ).eval (node i) = w i
  let occ (i : I) := U.filter fun γ => (s γ).eval (node i) = w i
  have hhit (γ : K) (hγ : γ ∈ U) : A - sites.card ≤ (hits γ).card := by
    obtain ⟨B, hB, hvals⟩ := hw.hits γ hγ
    let good : Finset I := Finset.univ.filter fun i => (s γ).eval (node i) = w i
    have hgood : A ≤ good.card :=
      hB.trans (Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvals i hi⟩)
    have hZG : sites ⊆ good := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 γ hγ⟩
    have heq : hits γ = good \ sites := by
      ext i
      simp only [hits, nodes, good, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact and_comm
    rw [heq, Finset.card_sdiff_of_subset hZG]
    exact Nat.sub_le_sub_right hgood _
  have hnodes : nodes.card = N - sites.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ sites), Finset.card_univ,
      IRSProfile.card_index]
  calc
    (A - sites.card) * U.card
        = ∑ _γ ∈ U, (A - sites.card) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ γ ∈ U, (hits γ).card := Finset.sum_le_sum hhit
    _ = ∑ i ∈ nodes, (occ i).card := by
          simp only [hits, occ, Finset.card_filter]
          rw [Finset.sum_comm]
    _ ≤ ∑ _i ∈ nodes, D := by
          apply Finset.sum_le_sum
          intro i hi
          apply hsection i
          by_contra! h
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    _ = (N - sites.card) * D := by rw [Finset.sum_const, smul_eq_mul, hnodes, Nat.mul_comm]

/-! ### 4. `GoalPacket72` & Window Splitting (`split`, `split3`, `split4`) to `ProtocolClaim` -/

/-- Height-window exclusion predicate matching `GoalPacket71.Exclude`:
no witness `P h` can occur at any height `h ∈ [lo, hi]`. -/
def HeightExclude (P : ℕ → Prop) (lo hi : ℕ) : Prop :=
  ∀ h, lo ≤ h → h ≤ hi → ¬ P h

/-- 2-way window split (`GoalPacket72.split`, matching `GoalPacket71.split`):
`[l, b]` and `[b, u]` cover `[l, u]`. -/
theorem split {P : ℕ → Prop} {l b u : ℕ}
    (hLow : HeightExclude P l b) (hHigh : HeightExclude P b u) :
    HeightExclude P l u := by
  intro h hl hu
  by_cases hle : h ≤ b
  · exact hLow h hl hle
  · exact hHigh h (by omega) hu

/-- 2-way strict-adjacent split: `[l, b]` and `[b + 1, u]` cover `[l, u]`. -/
theorem splitAdj {P : ℕ → Prop} {l b u : ℕ}
    (hLow : HeightExclude P l b) (hHigh : HeightExclude P (b + 1) u) :
    HeightExclude P l u := by
  intro h hl hu
  by_cases hle : h ≤ b
  · exact hLow h hl hle
  · exact hHigh h (by omega) hu

/-- 3-way window split (`LowWindow` + `MiddleWindow` + `FarWindow`):
`[lo, b1]` + `[b1, b2]` + `[b2, hi]` → `[lo, hi]`. -/
theorem split3 {P : ℕ → Prop} {lo b1 b2 hi : ℕ}
    (hLow : HeightExclude P lo b1)
    (hMid : HeightExclude P b1 b2)
    (hFar : HeightExclude P b2 hi) :
    HeightExclude P lo hi :=
  split hLow (split hMid hFar)

/-- 4-way window split for Track B Hybrid (`Aster` + `Order-4` + `Order-3` + `Far72`):
`[lo, b1]` + `[b1, b2]` + `[b2, b3]` + `[b3, hi]` → `[lo, hi]`. -/
theorem split4 {P : ℕ → Prop} {lo b1 b2 b3 hi : ℕ}
    (hAster : HeightExclude P lo b1)
    (hO4 : HeightExclude P b1 b2)
    (hO3 : HeightExclude P b2 b3)
    (hFar : HeightExclude P b3 hi) :
    HeightExclude P lo hi :=
  split hAster (split3 hO4 hO3 hFar)

/-- Unified `FarWindow` composition gluing `FarShort [fsLo, f7Lo - 1]` and
`Far7000 [f7Lo, H]` into `HeightExclude P fsLo H`. -/
theorem farWindow_glue {P : ℕ → Prop} {fsLo f7Lo H : ℕ} (hf7 : 1 ≤ f7Lo)
    (hShort : HeightExclude P fsLo (f7Lo - 1))
    (hFar7000 : HeightExclude P f7Lo H) :
    HeightExclude P fsLo H := by
  have h : f7Lo - 1 + 1 = f7Lo := by omega
  rw [← h] at hFar7000
  exact splitAdj hShort hFar7000

/-- Parametric chord-extraction interface generalizing `Estuary001.mere_chord_large71` +
`Moss71.floor` + `dobby_tight71`: whenever a word pair `u` has more than `mCap` bad marks at
agreement `A`, it produces a chord witness `Chord u Γ h` at some height `h ∈ [lo, hi]`. -/
structure ChordBridge (A mCap lo hi : ℕ) where
  Chord : Words → Finset K → ℕ → Prop
  extract : ∀ (u : Words) (Γ : Finset K),
    (∀ γ ∈ Γ, Nonempty (BadMarkAt A u γ)) →
    mCap < Γ.card →
    ∃ h, lo ≤ h ∧ h ≤ hi ∧ Chord u Γ h

/-- Global `GoalPacket72` exclusion over all `(u, Γ)` for a `ChordBridge`. -/
def GoalPacket72 (A mCap lo hi : ℕ) (B : ChordBridge A mCap lo hi) (wLo wHi : ℕ) : Prop :=
  ∀ (u : Words) (Γ : Finset K), HeightExclude (B.Chord u Γ) wLo wHi

theorem GoalPacket72.split {A mCap lo hi l b u : ℕ} {B : ChordBridge A mCap lo hi}
    (hLow : GoalPacket72 A mCap lo hi B l b)
    (hHigh : GoalPacket72 A mCap lo hi B b u) :
    GoalPacket72 A mCap lo hi B l u :=
  fun w Γ => OuterBridge72.split (hLow w Γ) (hHigh w Γ)

theorem GoalPacket72.split3 {A mCap lo hi l b1 b2 u : ℕ} {B : ChordBridge A mCap lo hi}
    (hLow : GoalPacket72 A mCap lo hi B l b1)
    (hMid : GoalPacket72 A mCap lo hi B b1 b2)
    (hFar : GoalPacket72 A mCap lo hi B b2 u) :
    GoalPacket72 A mCap lo hi B l u :=
  fun w Γ => OuterBridge72.split3 (hLow w Γ) (hMid w Γ) (hFar w Γ)

theorem GoalPacket72.split4 {A mCap lo hi l b1 b2 b3 u : ℕ} {B : ChordBridge A mCap lo hi}
    (hAster : GoalPacket72 A mCap lo hi B l b1)
    (hO4 : GoalPacket72 A mCap lo hi B b1 b2)
    (hO3 : GoalPacket72 A mCap lo hi B b2 b3)
    (hFar : GoalPacket72 A mCap lo hi B b3 u) :
    GoalPacket72 A mCap lo hi B l u :=
  fun w Γ => OuterBridge72.split4 (hAster w Γ) (hO4 w Γ) (hO3 w Γ) (hFar w Γ)

/-- Any full `[lo, hi]` `GoalPacket72` exclusion directly establishes `MarkBoundAt A mCap`. -/
theorem markBound_of_goalPacket72 {A mCap lo hi : ℕ} {B : ChordBridge A mCap lo hi}
    (hFull : GoalPacket72 A mCap lo hi B lo hi) :
    MarkBoundAt A mCap := by
  intro u Γ hΓ
  by_contra! hbig
  obtain ⟨h, hlo, hhi, hchord⟩ := B.extract u Γ hΓ hbig
  exact hFull u Γ h hlo hhi hchord

/-- Direct `MarkBoundAt A mCap` from `LowWindow` + `MiddleWindow` + `FarWindow`. -/
theorem markBound_of_windows3 {A mCap lo b1 b2 hi : ℕ} {B : ChordBridge A mCap lo hi}
    (hLow : GoalPacket72 A mCap lo hi B lo b1)
    (hMid : GoalPacket72 A mCap lo hi B b1 b2)
    (hFar : GoalPacket72 A mCap lo hi B b2 hi) :
    MarkBoundAt A mCap :=
  markBound_of_goalPacket72 (GoalPacket72.split3 hLow hMid hFar)

/-- Direct `MarkBoundAt A mCap` from Track B's 4-way hybrid windows
(`Aster` + `Order-4` + `Order-3` + `Far72`). -/
theorem markBound_of_windows4 {A mCap lo b1 b2 b3 hi : ℕ} {B : ChordBridge A mCap lo hi}
    (hAster : GoalPacket72 A mCap lo hi B lo b1)
    (hO4 : GoalPacket72 A mCap lo hi B b1 b2)
    (hO3 : GoalPacket72 A mCap lo hi B b2 b3)
    (hFar : GoalPacket72 A mCap lo hi B b3 hi) :
    MarkBoundAt A mCap :=
  markBound_of_goalPacket72 (GoalPacket72.split4 hAster hO4 hO3 hFar)

/-! ### 5. End-to-End `ProtocolClaim` Assembly Theorems (`71.50b`, `71.75b`, `71.90b`, `72.00b`) -/

/-- **Track A `71.50b` End-to-End Assembly (Free `L_{16}` via `halfBudget`):**
`LowWindow [1..b1]` + `MiddleWindow [b1..b2]` + `FarWindow [b2..37241]` at `mCap ≤ halfBudget`
immediately yields `ProtocolClaim 7150 322 1003` with ZERO separate `L_{16}` proof! -/
theorem protocolClaim_7150_of_windows {b1 b2 : ℕ}
    {B : ChordBridge spec7150.A halfBudget 1 spec7150.H}
    (hLow : GoalPacket72 spec7150.A halfBudget 1 spec7150.H B 1 b1)
    (hMid : GoalPacket72 spec7150.A halfBudget 1 spec7150.H B b1 b2)
    (hFar : GoalPacket72 spec7150.A halfBudget 1 spec7150.H B b2 spec7150.H) :
    ProtocolClaim 7150 322 1003 :=
  protocolClaim_7150_of_halfBudget (markBound_of_windows3 hLow hMid hFar)

/-- **Track A `71.75b` End-to-End Assembly (Free `L_{16}` via `halfBudget`):**
`LowWindow [1..b1]` + `MiddleWindow [b1..b2]` + `FarWindow [b2..37723]` at `mCap ≤ halfBudget`
immediately yields `ProtocolClaim 7175 349 1084` with ZERO separate `L_{16}` proof! -/
theorem protocolClaim_7175_of_windows {b1 b2 : ℕ}
    {B : ChordBridge spec7175.A halfBudget 1 spec7175.H}
    (hLow : GoalPacket72 spec7175.A halfBudget 1 spec7175.H B 1 b1)
    (hMid : GoalPacket72 spec7175.A halfBudget 1 spec7175.H B b1 b2)
    (hFar : GoalPacket72 spec7175.A halfBudget 1 spec7175.H B b2 spec7175.H) :
    ProtocolClaim 7175 349 1084 :=
  protocolClaim_7175_of_halfBudget (markBound_of_windows3 hLow hMid hFar)

/-- **Track A `71.90b` End-to-End Assembly (Full Budget `mCap + lCap ≤ countBudget`):**
`LowWindow` + `MiddleWindow` + `FarWindow` + `ScalarListAt 177602 lCap` yields
`ProtocolClaim 7190 139 431`! -/
theorem protocolClaim_7190_of_windows_and_list {mCap lCap b1 b2 : ℕ}
    {B : ChordBridge spec7190.A mCap 1 spec7190.H}
    (hbudget : mCap + lCap ≤ countBudget)
    (hList : ScalarListAt spec7190.A lCap)
    (hLow : GoalPacket72 spec7190.A mCap 1 spec7190.H B 1 b1)
    (hMid : GoalPacket72 spec7190.A mCap 1 spec7190.H B b1 b2)
    (hFar : GoalPacket72 spec7190.A mCap 1 spec7190.H B b2 spec7190.H) :
    ProtocolClaim 7190 139 431 :=
  protocolClaim_7190_of_list_and_marks hbudget hList (markBound_of_windows3 hLow hMid hFar)

/-- **Track B `72.00b` Hybrid 4-Window Assembly (Free `L_{16}` via `halfBudget`):**
`Aster [1..b1]` + `Order-4 [b1..b2]` + `Order-3 [b2..b3]` + `Far72 [b3..38205]` at `halfBudget`
immediately yields `ProtocolClaim 7200 247 765`! -/
theorem protocolClaim_7200_of_hybrid_windows {b1 b2 b3 : ℕ}
    {B : ChordBridge spec7200.A halfBudget 1 spec7200.H}
    (hAster : GoalPacket72 spec7200.A halfBudget 1 spec7200.H B 1 b1)
    (hO4 : GoalPacket72 spec7200.A halfBudget 1 spec7200.H B b1 b2)
    (hO3 : GoalPacket72 spec7200.A halfBudget 1 spec7200.H B b2 b3)
    (hFar : GoalPacket72 spec7200.A halfBudget 1 spec7200.H B b3 spec7200.H) :
    ProtocolClaim 7200 247 765 :=
  protocolClaim_7200_of_halfBudget (markBound_of_windows4 hAster hO4 hO3 hFar)

/-- **Track B `72.00b` Hybrid 4-Window Assembly (Full Budget `mCap + lCap ≤ countBudget`):**
`Aster [1..b1]` + `Order-4 [b1..b2]` + `Order-3 [b2..b3]` + `Far72 [b3..38205]` +
`ScalarListAt 177505 lCap` yields `ProtocolClaim 7200 247 765`! -/
theorem protocolClaim_7200_of_hybrid_windows_and_list {mCap lCap b1 b2 b3 : ℕ}
    {B : ChordBridge spec7200.A mCap 1 spec7200.H}
    (hbudget : mCap + lCap ≤ countBudget)
    (hList : ScalarListAt spec7200.A lCap)
    (hAster : GoalPacket72 spec7200.A mCap 1 spec7200.H B 1 b1)
    (hO4 : GoalPacket72 spec7200.A mCap 1 spec7200.H B b1 b2)
    (hO3 : GoalPacket72 spec7200.A mCap 1 spec7200.H B b2 b3)
    (hFar : GoalPacket72 spec7200.A mCap 1 spec7200.H B b3 spec7200.H) :
    ProtocolClaim 7200 247 765 :=
  protocolClaim_7200_of_list_and_marks hbudget hList
    (markBound_of_windows4 hAster hO4 hO3 hFar)

end K72Core.OuterBridge72
