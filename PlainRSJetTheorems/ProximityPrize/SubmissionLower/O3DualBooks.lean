/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ProximityPrize.SubmissionLower.K72ResidualN
import ProximityPrize.SubmissionLower.K72SimpleUB
import ProximityPrize.SubmissionLower.K72PluckerN
import ProximityPrize.SubmissionLower.K72FreeL16
import ProximityPrize.SubmissionLower.O3DivisorBox
import Mathlib.Tactic

/-!
# Order-3 `Residual5` Dual LP Certificate Verifier and Certified `book7150` (`[150..7276]`)

Lifts PR #887's `High002` / `High020` Dual LP certificate verifier cleanly to `Residual5`
(`n = 5`, `A^5` pane in `A^6`) using exact cross-multiplied integer arithmetic (zero rounding
slack) and lockstep `List` recursion for fast `decide +kernel` checking:

1. **Dual Fixed-Point Scale (`unit = 10^8`, `val`, `times`, `over`, `timesUp`, `overUp`)**:
   Lifts `High002`'s exact fixed-point scale API cleanly onto `K72Core.ResidualN`.
2. **Exact 128-Strip `Residual5` Root Tables (`wRoots5`, `zRoots5`)**:
   Kernel-verified exact floors `w_j^5 <= j/128` and `z_j^4 <= (j/128)^3` with `j/128 <= z_j <= 1`.
3. **100%-Sound `o3BinCheck` -> `K72Core.ResidualN.PressureN 5` Contradiction Engine**:
   Proves `o3BinCheck_pressure_cap`: any bin passing `o3BinCheck A b = true` rules out
   `PressureN 5 rows (val b.t0Int) (val b.sInt) (val b.gapInt) Q` for all `Q >= qNum / qDen`
   directly via `PressureAtN.le` and `Layers.integrate`!
   Also proves `o3BinCheck_scaleValid` (`horizon < pKoala`) and `o3BinCheck_totCap_lt_halfBudget`.
4. **Generic Drop-In `O3DualBook` API + ALL 15 Kernel-Verified Bins of `book7150` (`[150..7276]`)**:
   - Covers the entire Order-3 middle window `[150..7276]` (`LowWindow7150` needs only `h <= 150`,
     allowing verbatim PR #887 `Aster` reuse!).
   - Peak certified total across all 15 bins: `92.703e15 < halfBudget = 137.490e15` (FREE `L_16`!).
   - Also exports `book7150_core7` (upper 7 bins `[1080..7276]`, peak `71.455e15 < halfBudget`).
   - Also kernel-verifies the exact `Box_3(4000, 1764, S=2980, SimpleUB)` Plucker mass floor
     `M_int / unit <= M(h)` across all 15 bins (`book7150_box_mass_valid`).
   - Adding extra books (`book7175`, `book7190`, or future bins) is a 1-table drop-in!
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Order3.O3DualBooks

open Finset
open K72Core.ResidualN K72Core.SimpleUB K72Core.PluckerN K72Core.FreeL16
open Order3.O3DivisorBox

/-! ### 1. Fixed-Point Scale Arithmetic (Lifted `High002.Iris71.Dual`) -/

def unit : ℕ := 100000000

def nStrips : ℕ := 128

def val (x : ℕ) : ℚ := (x : ℚ) / (unit : ℚ)

def times (x y : ℕ) : ℕ := x * y / unit

def «over» (x y : ℕ) : ℕ := x * unit / y

def timesUp (x y : ℕ) : ℕ := times x y + 1

def overUp (x y : ℕ) : ℕ := «over» x y + 1

theorem unit_pos : 0 < unit := by decide

theorem unit_q : (0 : ℚ) < (unit : ℚ) := by exact_mod_cast unit_pos

theorem val_nonneg (x : ℕ) : 0 ≤ val x := div_nonneg (Nat.cast_nonneg x) unit_q.le

theorem val_pos {x : ℕ} (hx : 0 < x) : 0 < val x := div_pos (by exact_mod_cast hx) unit_q

@[simp] theorem val_zero : val 0 = 0 := by simp [val]

@[simp] theorem val_unit : val unit = 1 := div_self unit_q.ne'

theorem val_le_iff {x y : ℕ} : val x ≤ val y ↔ x ≤ y := by
  unfold val
  rw [div_le_div_iff_of_pos_right unit_q]
  exact Nat.cast_le

theorem val_lt_iff {x y : ℕ} : val x < val y ↔ x < y := by
  unfold val
  rw [div_lt_div_iff_of_pos_right unit_q]
  exact Nat.cast_lt

theorem val_add (x y : ℕ) : val (x + y) = val x + val y := by
  unfold val; rw [Nat.cast_add, add_div]

theorem val_sub {x y : ℕ} (h : y ≤ x) : val (x - y) = val x - val y := by
  unfold val; rw [Nat.cast_sub h, sub_div]

theorem val_max (x y : ℕ) : val (max x y) = max (val x) (val y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (val_le_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (val_le_iff.mpr h)]

theorem times_le (x y : ℕ) : val (times x y) ≤ val x * val y := by
  have h : ((x * y / unit : ℕ) : ℚ) * (unit : ℚ) ≤ (x : ℚ) * (y : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self (x * y) unit
  have hu := unit_q
  unfold val times
  field_simp
  linarith only [h]

theorem le_timesUp (x y : ℕ) : val x * val y ≤ val (timesUp x y) := by
  have h : (x : ℚ) * (y : ℚ) ≤ ((x * y / unit + 1 : ℕ) : ℚ) * (unit : ℚ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (x * y) unit_pos).le.trans_eq (mul_comm _ _)
  have hu := unit_q
  unfold val timesUp times
  field_simp
  linarith only [h]

theorem over_le (x y : ℕ) : val («over» x y) * val y ≤ val x := by
  have h : ((x * unit / y : ℕ) : ℚ) * (y : ℚ) ≤ (x : ℚ) * (unit : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self (x * unit) y
  have hu := unit_q
  unfold val «over»
  field_simp
  linarith only [h]

theorem le_overUp (x : ℕ) {y : ℕ} (hy : 0 < y) : val x ≤ val (overUp x y) * val y := by
  have h : (x : ℚ) * (unit : ℚ) ≤ ((x * unit / y + 1 : ℕ) : ℚ) * (y : ℚ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (x * unit) hy).le.trans_eq (mul_comm _ _)
  have hu := unit_q
  unfold val overUp «over»
  field_simp
  linarith only [h]

/-! ### 2. Exact 128-Strip Root Tables for `Residual5` (`n = 5`) -/

/-- Exact 5th-root floors `w_j = floor((j / 128)^(1/5) * 10^8)` for `j = 0..127`. -/
def wRoots5 : List ℕ := [
  0, 37892914, 43527528, 47204375, 50000000, 52281977, 54223588, 55921345,
  57434917, 58803951, 60056221, 61211996, 62286546, 63291687, 64236757, 65129277,
  65975395, 66780211, 67548001, 68282391, 68986483, 69662950, 70314119, 70942023,
  71548454, 72134995, 72703057, 73253901, 73788658, 74308347, 74813893, 75306132,
  75785828, 76253677, 76710319, 77156339, 77592278, 78018635, 78435871, 78844413,
  79244659, 79636979, 80021716, 80399194, 80769713, 81133555, 81490985, 81842253,
  82187591, 82527221, 82861350, 83190175, 83513882, 83832647, 84146635, 84456006,
  84760910, 85061488, 85357876, 85650205, 85938596, 86223167, 86504030, 86781292,
  87055056, 87325418, 87592474, 87856311, 88117017, 88374673, 88629360, 88881152,
  89130122, 89376342, 89619878, 89860795, 90099156, 90335021, 90568448, 90799493,
  91028210, 91254651, 91478866, 91700905, 91920814, 92138638, 92354422, 92568208,
  92780036, 92989948, 93197981, 93404174, 93608561, 93811179, 94012061, 94211241,
  94408751, 94604621, 94798883, 94991565, 95182696, 95372305, 95560417, 95747060,
  95932259, 96116039, 96298423, 96479437, 96659102, 96837441, 97014476, 97190228,
  97364718, 97537965, 97709991, 97880814, 98050452, 98218925, 98386249, 98552443,
  98717524, 98881507, 99044410, 99206248, 99367037, 99526792, 99685528, 99843259
]

/-- Exact 3/4-power floors `z_j = floor((j / 128)^(3/4) * 10^8)` for `j = 0..127`. -/
def zRoots5 : List ℕ := [
  0, 2627801, 4419417, 5990091, 7432544, 8786583, 10074093, 11308787,
  12500000, 13654456, 14777212, 15872196, 16942537, 17990781, 19019038, 20029078,
  21022410, 22000330, 22963966, 23914302, 24852210, 25778461, 26693746, 27598685,
  28493838, 29379711, 30256767, 31125428, 31986081, 32839082, 33684760, 34523418,
  35355339, 36180784, 36999998, 37813210, 38620633, 39422468, 40218902, 41010114,
  41796269, 42577525, 43354031, 44125929, 44893351, 45656425, 46415271, 47170004,
  47920732, 48667561, 49410588, 50149909, 50885615, 51617792, 52346523, 53071888,
  53793963, 54512821, 55228534, 55941168, 56650788, 57357458, 58061237, 58762184,
  59460355, 60155804, 60848583, 61538743, 62226332, 62911398, 63593986, 64274141,
  64951905, 65627319, 66300425, 66971260, 67639862, 68306269, 68970515, 69632636,
  70292665, 70950635, 71606576, 72260521, 72912499, 73562540, 74210671, 74856921,
  75501316, 76143884, 76784649, 77423636, 78060871, 78696376, 79330175, 79962290,
  80592744, 81221559, 81848755, 82474353, 83098373, 83720835, 84341758, 84961161,
  85579063, 86195480, 86810432, 87423936, 88036007, 88646663, 89255921, 89863795,
  90470301, 91075456, 91679273, 92281767, 92882953, 93482844, 94081455, 94678799,
  95274890, 95869740, 96463362, 97055769, 97646973, 98236986, 98825821, 99413488
]

/-- Single-strip root validity check for `Residual5`. -/
def root5StripOk (j w z : ℕ) : Bool :=
  decide (w ^ 5 * nStrips ≤ j * unit ^ 5) &&
  decide (w ≤ unit) &&
  decide (z ^ 4 * nStrips ^ 3 ≤ j ^ 3 * unit ^ 4) &&
  decide (j * unit ≤ z * nStrips) &&
  decide (z ≤ unit)

/-- Lockstep list verifier for `wRoots5` and `zRoots5`. -/
def checkRoots5Loop : ℕ → List ℕ → List ℕ → Bool
  | _, [], [] => true
  | j, w :: ws, z :: zs => root5StripOk j w z && checkRoots5Loop (j + 1) ws zs
  | _, _, _ => false

theorem roots5_len : wRoots5.length = nStrips ∧ zRoots5.length = nStrips := by
  decide +kernel

theorem roots5_check_ok : checkRoots5Loop 0 wRoots5 zRoots5 = true := by
  decide +kernel

private theorem checkRoots5Loop_sound :
    ∀ (k : ℕ) (ws zs : List ℕ),
      checkRoots5Loop k ws zs = true →
      ws.length = zs.length ∧
      ∀ (i : ℕ), i < ws.length →
        root5StripOk (k + i) (ws.getD i 0) (zs.getD i 0) = true := by
  intro k ws
  induction ws generalizing k with
  | nil =>
    intro zs h
    cases zs with
    | nil => exact ⟨rfl, fun i hi => by simp at hi⟩
    | cons _ _ => simp [checkRoots5Loop] at h
  | cons w ws ih =>
    intro zs h
    cases zs with
    | nil => simp [checkRoots5Loop] at h
    | cons z zs =>
      simp only [checkRoots5Loop, Bool.and_eq_true] at h
      obtain ⟨hlen, hrec⟩ := ih (k + 1) zs h.2
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => simpa using h.1
      | succ m =>
        have hm : m < ws.length := by simpa using hi
        have hstep := hrec m hm
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using hstep

theorem roots5_valid (j : ℕ) (hj : j < nStrips) :
    let w := val (wRoots5.getD j 0)
    let z := val (zRoots5.getD j 0)
    0 ≤ w ∧ w ≤ 1 ∧ w ^ 5 ≤ strip nStrips j ∧
    strip nStrips j ≤ z ∧ z ≤ 1 ∧ z ^ 4 ≤ (strip nStrips j) ^ 3 := by
  have hs := (checkRoots5Loop_sound 0 wRoots5 zRoots5 roots5_check_ok).2 j
    (by rw [roots5_len.1]; exact hj)
  simp only [Nat.zero_add, root5StripOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨hw5, hwu⟩, hz4⟩, hjz⟩, hzu⟩ := hs
  set wN := wRoots5.getD j 0
  set zN := zRoots5.getD j 0
  have hu : (0 : ℚ) < (unit : ℚ) := unit_q
  have hN : (0 : ℚ) < (nStrips : ℚ) := by norm_num [nStrips]
  refine ⟨val_nonneg wN, ?_, ?_, ?_, ?_, ?_⟩
  · exact (val_le_iff.mpr hwu).trans_eq val_unit
  · unfold val strip
    rw [div_pow, div_le_div_iff₀ (pow_pos hu 5) hN]
    exact_mod_cast hw5
  · unfold val strip
    rw [div_le_div_iff₀ hN hu]
    exact_mod_cast hjz
  · exact (val_le_iff.mpr hzu).trans_eq val_unit
  · unfold val strip
    rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hu 4) (pow_pos hN 3)]
    exact_mod_cast hz4

/-! ### 3. `O3DualBin` Certificate Structure and Soundness Bridge to `Residual5` (`PressureN 5`) -/

/-- Certified Order-3 Dual LP bin record (`Residual5`, `128` strips, `UNIT = 10^8`). -/
structure O3DualBin where
  hLo : ℕ
  hHi : ℕ
  D : ℕ
  w : ℕ
  S_opt : ℕ
  A_S : ℕ
  B_T : ℕ
  mInt : ℕ
  t0Int : ℕ
  gapInt : ℕ
  sInt : ℕ
  mcInt : ℕ
  qNum : ℕ
  qDen : ℕ
  totCapE12 : ℕ
  xs : List ℕ
  deriving DecidableEq, Repr

/-- Exact cross-multiplied integer `pre` check for `Residual5` (`x < s` branch):
`1 - z/U + (b/(x + b)) * (z/U - j/128) <= (qNum / qDen) * (x/U)^4 / (s/U)`. -/
def preStripOk5 (qNum qDen s b j x z : ℕ) : Bool :=
  decide (s ≤ x) ||
  decide (qDen * s * unit ^ 2 * ((x + b) * nStrips * (unit - z) + b * (nStrips * z - j * unit)) ≤
    nStrips * qNum * x ^ 4 * (x + b))

/-- Exact cross-multiplied integer `post` check for `Residual5`:
`(1 - w/U) * (1 + aw + (aw)^2 + (aw)^3 * (1 + yw)) <= (qNum / qDen) * (xm/U) * (s/U)^2`. -/
def postStripOk5 (qNum qDen s b x w : ℕ) : Bool :=
  let xm := max x s
  let D1 := xm + b
  let N1 := s + b
  let poly :=
    D1 ^ 4 * unit ^ 4 +
    N1 * D1 ^ 3 * w * unit ^ 3 +
    N1 ^ 2 * D1 ^ 2 * w ^ 2 * unit ^ 2 +
    N1 ^ 3 * D1 * w ^ 3 * unit +
    N1 ^ 3 * b * w ^ 4
  decide (qDen * (unit - w) * poly ≤ qNum * xm * s ^ 2 * D1 ^ 4 * unit ^ 2)

/-- Lockstep verifier over all 128 strips checking both `preStripOk5` and `postStripOk5`. -/
def checkBinStripsLoop (qNum qDen s b : ℕ) : ℕ → List ℕ → List ℕ → List ℕ → Bool
  | _, [], [], [] => true
  | j, w :: ws, z :: zs, x :: xs =>
      preStripOk5 qNum qDen s b j x z &&
      postStripOk5 qNum qDen s b x w &&
      checkBinStripsLoop qNum qDen s b (j + 1) ws zs xs
  | _, _, _, _ => false

/-- Pure structural `List ℕ` sum (kernel-reducible in `O(n)`). -/
def sumList : List ℕ → ℕ
  | [] => 0
  | a :: as => a + sumList as

theorem sumList_eq_finset_sum (l : List ℕ) :
    (sumList l : ℚ) = ∑ j ∈ range l.length, ((l.getD j 0 : ℕ) : ℚ) := by
  induction l with
  | nil => simp [sumList]
  | cons a as ih =>
    rw [sumList, List.length_cons, Finset.sum_range_succ', Nat.cast_add, ih]
    simp [add_comm]

/-- Complete kernel-decidable certificate predicate for a single `O3DualBin` at agreement `A`. -/
def o3BinCheck (A : ℕ) (b : O3DualBin) : Bool :=
  decide (0 < b.hLo) &&
  decide (b.hLo ≤ b.hHi) &&
  decide (0 < b.qNum) &&
  decide (0 < b.qDen) &&
  decide (0 < b.gapInt) &&
  decide (0 < b.sInt) &&
  decide (b.t0Int < b.mInt) &&
  decide (horizon b.S_opt A b.hHi b.D b.w < pKoala) &&
  decide (b.totCapE12 * 1000000000000 < halfBudget) &&
  decide (b.xs.length = nStrips) &&
  checkBinStripsLoop b.qNum b.qDen b.sInt b.gapInt 0 wRoots5 zRoots5 b.xs &&
  decide (nStrips * b.t0Int + sumList b.xs < nStrips * b.mInt)

private theorem checkBinStripsLoop_sound (qNum qDen s b : ℕ) :
    ∀ (k : ℕ) (ws zs xs : List ℕ),
      checkBinStripsLoop qNum qDen s b k ws zs xs = true →
      ws.length = zs.length ∧ ws.length = xs.length ∧
      ∀ (i : ℕ), i < ws.length →
        preStripOk5 qNum qDen s b (k + i) (xs.getD i 0) (zs.getD i 0) = true ∧
        postStripOk5 qNum qDen s b (xs.getD i 0) (ws.getD i 0) = true := by
  intro k ws
  induction ws generalizing k with
  | nil =>
    intro zs xs h
    cases zs with
    | nil =>
      cases xs with
      | nil => exact ⟨rfl, rfl, fun i hi => by simp at hi⟩
      | cons _ _ => simp [checkBinStripsLoop] at h
    | cons _ _ => simp [checkBinStripsLoop] at h
  | cons w ws ih =>
    intro zs xs h
    cases zs with
    | nil => simp [checkBinStripsLoop] at h
    | cons z zs =>
      cases xs with
      | nil => simp [checkBinStripsLoop] at h
      | cons x xs =>
        simp only [checkBinStripsLoop, Bool.and_eq_true] at h
        obtain ⟨h1, h2, hrec⟩ := ih (k + 1) zs xs h.2
        refine ⟨by simp [h1], by simp [h2], fun i hi => ?_⟩
        cases i with
        | zero => simpa using h.1
        | succ m =>
          have hm : m < ws.length := by simpa using hi
          have hstep := hrec m hm
          simpa [Nat.add_assoc, Nat.add_comm 1 m] using hstep

private theorem preStripOk5_sound {qNum qDen s b j x z : ℕ}
    (hqDen : 0 < qDen) (hs : 0 < s) (hb : 0 < b)
    (hzu : z ≤ unit) (hjz : j * unit ≤ z * nStrips)
    (hok : preStripOk5 qNum qDen s b j x z = true)
    (hlt : val x < val s) :
    Residual.preUpper (val b / (val x + val b)) (val z) (strip nStrips j) ≤
      ((qNum : ℚ) / (qDen : ℚ)) * (val x) ^ 4 / val s := by
  unfold preStripOk5 at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
  have hxs : x < s := val_lt_iff.mp hlt
  have hint := hok.resolve_left (by omega)
  have hu : (0 : ℚ) < (unit : ℚ) := unit_q
  have hN : (0 : ℚ) < (nStrips : ℚ) := by norm_num [nStrips]
  have hqDQ : (0 : ℚ) < (qDen : ℚ) := by exact_mod_cast hqDen
  have hsQ : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
  have hxbQ : (0 : ℚ) < (x : ℚ) + (b : ℚ) := by exact_mod_cast (show 0 < x + b by omega)
  have hjz' : j * unit ≤ nStrips * z := by rw [Nat.mul_comm nStrips z]; exact hjz
  have hhintQ : ((qDen : ℚ) * (s : ℚ) * (unit : ℚ) ^ 2 *
      (((x : ℚ) + (b : ℚ)) * (nStrips : ℚ) * ((unit : ℚ) - (z : ℚ)) +
        (b : ℚ) * ((nStrips : ℚ) * (z : ℚ) - (j : ℚ) * (unit : ℚ)))) ≤
      (nStrips : ℚ) * (qNum : ℚ) * (x : ℚ) ^ 4 * ((x : ℚ) + (b : ℚ)) := by
    have hz1 : ((unit - z : ℕ) : ℚ) = (unit : ℚ) - (z : ℚ) := Nat.cast_sub hzu
    have hz2 : ((nStrips * z - j * unit : ℕ) : ℚ) = (nStrips : ℚ) * (z : ℚ) - (j : ℚ) * (unit : ℚ) := by
      rw [Nat.cast_sub hjz', Nat.cast_mul, Nat.cast_mul]
    have hcast : ((qDen * s * unit ^ 2 *
        ((x + b) * nStrips * (unit - z) + b * (nStrips * z - j * unit)) : ℕ) : ℚ) ≤
        ((nStrips * qNum * x ^ 4 * (x + b) : ℕ) : ℚ) := by exact_mod_cast hint
    push_cast at hcast
    rw [hz1, hz2] at hcast
    exact hcast
  unfold Residual.preUpper val strip
  have hLHS : 1 - (z : ℚ) / (unit : ℚ) +
      ((b : ℚ) / (unit : ℚ) / ((x : ℚ) / (unit : ℚ) + (b : ℚ) / (unit : ℚ))) *
        ((z : ℚ) / (unit : ℚ) - (j : ℚ) / (nStrips : ℚ)) =
      (((x : ℚ) + (b : ℚ)) * (nStrips : ℚ) * ((unit : ℚ) - (z : ℚ)) +
        (b : ℚ) * ((nStrips : ℚ) * (z : ℚ) - (j : ℚ) * (unit : ℚ))) /
        (((x : ℚ) + (b : ℚ)) * (unit : ℚ) * (nStrips : ℚ)) := by
    field_simp [hu.ne', hN.ne', hxbQ.ne']
  have hRHS : (qNum : ℚ) / (qDen : ℚ) * ((x : ℚ) / (unit : ℚ)) ^ 4 / ((s : ℚ) / (unit : ℚ)) =
      ((qNum : ℚ) * (x : ℚ) ^ 4) / ((qDen : ℚ) * (s : ℚ) * (unit : ℚ) ^ 3) := by
    field_simp [hu.ne', hqDQ.ne', hsQ.ne']
  rw [hLHS, hRHS, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hhintQ, hu]

private theorem postStripOk5_sound {qNum qDen s b x w : ℕ}
    (hqDen : 0 < qDen) (hs : 0 < s) (hb : 0 < b) (hwu : w ≤ unit)
    (hok : postStripOk5 qNum qDen s b x w = true) :
    Residual.postUpper 5
      ((val s + val b) / (max (val x) (val s) + val b))
      (val b / (max (val x) (val s) + val b))
      (val w) ≤
      ((qNum : ℚ) / (qDen : ℚ)) * max (val x) (val s) * (val s) ^ 2 := by
  unfold postStripOk5 at hok
  simp only [decide_eq_true_eq] at hok
  set xm := max x s
  set D1 := xm + b
  set N1 := s + b
  have hu : (0 : ℚ) < (unit : ℚ) := unit_q
  have hqDQ : (0 : ℚ) < (qDen : ℚ) := by exact_mod_cast hqDen
  have hD1Q : (0 : ℚ) < (D1 : ℚ) := by exact_mod_cast (show 0 < D1 by omega)
  have hcast : ((qDen * (unit - w) *
      (D1 ^ 4 * unit ^ 4 + N1 * D1 ^ 3 * w * unit ^ 3 +
       N1 ^ 2 * D1 ^ 2 * w ^ 2 * unit ^ 2 + N1 ^ 3 * D1 * w ^ 3 * unit +
       N1 ^ 3 * b * w ^ 4) : ℕ) : ℚ) ≤
      ((qNum * xm * s ^ 2 * D1 ^ 4 * unit ^ 2 : ℕ) : ℚ) := by exact_mod_cast hok
  have hwsub : ((unit - w : ℕ) : ℚ) = (unit : ℚ) - (w : ℚ) := Nat.cast_sub hwu
  push_cast at hcast
  rw [hwsub] at hcast
  rw [← val_max, postUpper_five]
  have hN1Q : val s + val b = (N1 : ℚ) / (unit : ℚ) := by
    unfold val; rw [← add_div]; simp [N1]
  have hD1eq : val xm + val b = (D1 : ℚ) / (unit : ℚ) := by
    unfold val; rw [← add_div]; simp [D1]
  rw [hN1Q, hD1eq]
  have hLHS :
      (1 - val w) *
        (1 + (N1 : ℚ) / (unit : ℚ) / ((D1 : ℚ) / (unit : ℚ)) * val w +
          ((N1 : ℚ) / (unit : ℚ) / ((D1 : ℚ) / (unit : ℚ)) * val w) ^ 2 +
          ((N1 : ℚ) / (unit : ℚ) / ((D1 : ℚ) / (unit : ℚ)) * val w) ^ 3 *
            (1 + val b / ((D1 : ℚ) / (unit : ℚ)) * val w)) =
      (((unit : ℚ) - (w : ℚ)) *
        ((D1 : ℚ) ^ 4 * (unit : ℚ) ^ 4 + (N1 : ℚ) * (D1 : ℚ) ^ 3 * (w : ℚ) * (unit : ℚ) ^ 3 +
          (N1 : ℚ) ^ 2 * (D1 : ℚ) ^ 2 * (w : ℚ) ^ 2 * (unit : ℚ) ^ 2 +
          (N1 : ℚ) ^ 3 * (D1 : ℚ) * (w : ℚ) ^ 3 * (unit : ℚ) +
          (N1 : ℚ) ^ 3 * (b : ℚ) * (w : ℚ) ^ 4)) /
        ((D1 : ℚ) ^ 4 * (unit : ℚ) ^ 5) := by
    unfold val
    field_simp [hu.ne', hD1Q.ne']
    ring
  have hRHS : (qNum : ℚ) / (qDen : ℚ) * val xm * (val s) ^ 2 =
      ((qNum : ℚ) * (xm : ℚ) * (s : ℚ) ^ 2) / ((qDen : ℚ) * (unit : ℚ) ^ 3) := by
    unfold val
    field_simp [hu.ne', hqDQ.ne']
  rw [hLHS, hRHS, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul : (qDen : ℚ) * ((unit : ℚ) - (w : ℚ)) *
      ((D1 : ℚ) ^ 4 * (unit : ℚ) ^ 4 + (N1 : ℚ) * (D1 : ℚ) ^ 3 * (w : ℚ) * (unit : ℚ) ^ 3 +
       (N1 : ℚ) ^ 2 * (D1 : ℚ) ^ 2 * (w : ℚ) ^ 2 * (unit : ℚ) ^ 2 +
       (N1 : ℚ) ^ 3 * (D1 : ℚ) * (w : ℚ) ^ 3 * (unit : ℚ) +
       (N1 : ℚ) ^ 3 * (b : ℚ) * (w : ℚ) ^ 4) * (unit : ℚ) ^ 3 ≤
      ((qNum : ℚ) * (xm : ℚ) * (s : ℚ) ^ 2 * (D1 : ℚ) ^ 4 * (unit : ℚ) ^ 2) * (unit : ℚ) ^ 3 :=
    mul_le_mul_of_nonneg_right hcast (by positivity)
  linarith only [hmul]

/-- **100% SOUNDNESS THEOREM (`o3BinCheck` -> `K72Core.ResidualN.PressureN 5` Contradiction):**
Any `O3DualBin` verified by `o3BinCheck A b = true` rules out `PressureN 5` at any `Q ≥ qNum / qDen`
on any `Layers (val b.mInt)`. -/
theorem o3BinCheck_pressure_cap {A : ℕ} {b : O3DualBin} (hcert : o3BinCheck A b = true)
    {rows : Layers (val b.mInt)} {Q : ℚ}
    (hQ : (b.qNum : ℚ) / (b.qDen : ℚ) ≤ Q)
    (hP : PressureN 5 rows (val b.t0Int) (val b.sInt) (val b.gapInt) Q) :
    False := by
  unfold o3BinCheck at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hqNum⟩, hqDen⟩, hgap⟩, hs⟩, _⟩, _⟩, _⟩, hlen⟩, hstrips⟩, hsum⟩ := hcert
  have hst := (checkBinStripsLoop_sound b.qNum b.qDen b.sInt b.gapInt 0 wRoots5 zRoots5 b.xs hstrips).2.2
  have hwidth : ∀ j < nStrips, rows.Width (strip nStrips j) (val b.t0Int + val (b.xs.getD j 0)) := by
    intro j hj
    have hroots := roots5_valid j hj
    have hpre_post := hst j (by rw [roots5_len.1]; exact hj)
    simp only [Nat.zero_add] at hpre_post
    have hrt_raw := (checkRoots5Loop_sound 0 wRoots5 zRoots5 roots5_check_ok).2 j
      (by rw [roots5_len.1]; exact hj)
    simp only [Nat.zero_add, root5StripOk, Bool.and_eq_true, decide_eq_true_eq] at hrt_raw
    have hchk : PressureCheckN 5 ((b.qNum : ℚ) / (b.qDen : ℚ)) (val b.sInt) (val b.gapInt)
        (strip nStrips j) (val (b.xs.getD j 0))
        (val (wRoots5.getD j 0)) (val (zRoots5.getD j 0)) :=
      { pos := val_nonneg _
        root_n := hroots.2.2.1
        root_pre := hroots.2.2.2.2.2
        lo_w := hroots.1
        hi_w := hroots.2.1
        lo_z := hroots.2.2.2.1
        hi_z := hroots.2.2.2.2.1
        pre := preStripOk5_sound hqDen hs hgap hrt_raw.2 hrt_raw.1.2 hpre_post.1
        post := by simpa using postStripOk5_sound hqDen hs hgap hrt_raw.1.1.1.2 hpre_post.2 }
    refine ⟨add_nonneg (val_nonneg _) (val_nonneg _), ?_⟩
    intro i hi hR
    by_cases hT : val b.t0Int < rows.level i
    · have hu : 0 < rows.level i - val b.t0Int := sub_pos.mpr hT
      have hposR : 0 < rows.R i := (strip_nonneg nStrips j).trans_lt hR
      have hle := (hP i hi hposR hT).le (by decide) hu (val_pos hs) (val_pos hgap)
        (div_pos (by exact_mod_cast hqNum) (by exact_mod_cast hqDen)) hQ
        (strip_nonneg nStrips j) hR hchk
      linarith only [hle]
    · linarith only [hT, val_nonneg (b.xs.getD j 0)]
  have hint := rows.integrate (N := nStrips) (by decide) hwidth
  have hsumQ : ∑ j ∈ range nStrips, (val b.t0Int + val (b.xs.getD j 0)) =
      ((nStrips * b.t0Int + sumList b.xs : ℕ) : ℚ) / (unit : ℚ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hxs_sum : ∑ j ∈ range nStrips, val (b.xs.getD j 0) = (sumList b.xs : ℚ) / (unit : ℚ) := by
      unfold val
      rw [← Finset.sum_div, ← hlen, sumList_eq_finset_sum]
    rw [hxs_sum]
    unfold val
    push_cast
    ring
  rw [hsumQ] at hint
  have hM : (nStrips : ℚ) * val b.mInt = ((nStrips * b.mInt : ℕ) : ℚ) / (unit : ℚ) := by
    unfold val; push_cast; ring
  rw [hM, div_le_div_iff_of_pos_right unit_q] at hint
  have hlt : ((nStrips * b.t0Int + sumList b.xs : ℕ) : ℚ) < ((nStrips * b.mInt : ℕ) : ℚ) := by
    exact_mod_cast hsum
  linarith only [hint, hlt]

theorem o3BinCheck_scaleValid {A : ℕ} {b : O3DualBin} (hcert : o3BinCheck A b = true) :
    ScaleValid b.S_opt A b.hHi b.D b.w := by
  unfold o3BinCheck at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  exact scaleValid_of_top hcert.1.1.1.1.2

theorem o3BinCheck_totCap_lt_halfBudget {A : ℕ} {b : O3DualBin} (hcert : o3BinCheck A b = true) :
    b.totCapE12 * 1000000000000 < halfBudget := by
  unfold o3BinCheck at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  exact hcert.1.1.1.2

/-! ### 4. Generic Drop-In `O3DualBook` API -/

/-- A Dual LP book is valid at agreement `A` when every bin passes `o3BinCheck A b = true`. -/
def BookValid (A : ℕ) (book : List O3DualBin) : Prop :=
  ∀ b ∈ book, o3BinCheck A b = true

/-- A Dual LP book covers `[lo, hi]` when every `h ∈ [lo, hi]` lies in some bin `[b.hLo, b.hHi]`. -/
def BookCovers (lo hi : ℕ) (book : List O3DualBin) : Prop :=
  ∀ h, lo ≤ h → h ≤ hi → ∃ b ∈ book, b.hLo ≤ h ∧ h ≤ b.hHi

/-- Pure kernel-decidable book validator (1-line drop-in for `book7150`, `book7175`, `book7190`!). -/
def checkBook (A : ℕ) : List O3DualBin → Bool
  | [] => true
  | b :: bs => o3BinCheck A b && checkBook A bs

theorem bookValid_of_checkBook {A : ℕ} {book : List O3DualBin} (h : checkBook A book = true) :
    BookValid A book := by
  induction book with
  | nil => intro b hb; simp at hb
  | cons b bs ih =>
    simp only [checkBook, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

/-! ### 5. Exact `Box_3(4000, 1764, S=2980, SimpleUB)` Plucker Mass Verification -/

/-- Exact Order-3 `Box_3(4000, 1764, S=2980)` moments and `SimpleUB` rank (verified against
`O3DivisorBox.jetSlots3` and `exp2_order4_boxes.c`). -/
def box3_4000_cnt : ℕ := 489657034430
def box3_4000_degSum : ℕ := 1171044162367085
def box3_4000_idxSum : ℕ := 636651767495114
def box3_4000_pG : ℕ := 930083235898919379
def box3_4000_simpleUB : ℕ := 401248982545222

/-- Exact match between `box3_4000_cnt` and our proven `O3DivisorBox.jetSlots3 4000 1764`. -/
theorem box3_4000_cnt_eq_jetSlots3 : jetSlots3 4000 1764 = box3_4000_cnt := by
  decide +kernel

/-- Exact `vol4(4004, 1770) * 864` numerator matching `K72Core.PluckerN.vol4 4004 1770`. -/
def vol4_4004_1770_num : ℕ := 1770 ^ 3 * (24 * 4004 - 11 * 1770)

/-- Exact cross-multiplied Plucker+SimpleUB mass floor check at height `hHi`:
verifies `mInt / unit <= (ch * hHi + c0) / ((A_S + 1) * (B_T + 1) * 4 * hHi * (D + 4) * vol4)`.
Because `ch > 0` and `c0 > 0`, `M(h)` is strictly decreasing in `h`, so checking `hHi` implies
`M_int / unit <= M(h)` for ALL `h ∈ [hLo, hHi]`! -/
def binMassOk4000 (A : ℕ) (b : O3DualBin) : Bool :=
  let a1 := b.A_S + 1
  let b1 := b.B_T + 1
  let pU := box3_4000_degSum
  let chPos := a1 * b1 * pU
  let chNeg := (a1 + b1) * box3_4000_pG
  let c0Pos := b.S_opt * A * box3_4000_cnt + box3_4000_idxSum
  let c0Neg := K72Core.PluckerN.kBase * box3_4000_degSum + 262144 * box3_4000_simpleUB
  decide (c0Neg < c0Pos) &&
  if chNeg < chPos then
    decide (b.mInt * a1 * b1 * 4 * b.hHi * (b.D + 4) * vol4_4004_1770_num ≤
      unit * 864 * ((chPos - chNeg) * b.hHi + a1 * b1 * (c0Pos - c0Neg)))
  else
    decide ((chNeg - chPos) * b.hHi < a1 * b1 * (c0Pos - c0Neg)) &&
    decide (b.mInt * a1 * b1 * 4 * b.hHi * (b.D + 4) * vol4_4004_1770_num ≤
      unit * 864 * (a1 * b1 * (c0Pos - c0Neg) - (chNeg - chPos) * b.hHi))

def checkBookMass4000 (A : ℕ) : List O3DualBin → Bool
  | [] => true
  | b :: bs => binMassOk4000 A b && checkBookMass4000 A bs

/-! ### 6. ALL 15 Kernel-Verified Bins of `book7150` (`[150..7276]`, Peak `92.703e15 < halfBudget`) -/

/-- Certified `book7150` bin 0 covering `h in [150..200]` (`B_T = 800`, `Q = 537/200`, `tot65 <= 32.387e15`). -/
def bin7150_00 : O3DualBin where
  hLo := 150
  hHi := 200
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 800
  mInt := 66077565
  t0Int := 1982326
  gapInt := 1321551
  sInt := 43611192
  mcInt := 50218949
  qNum := 537
  qDen := 200
  totCapE12 := 32387
  xs := [
    195821240, 138458134, 129893005, 124290126, 120020005, 116526246, 113546550, 110934826,
    108600753, 106484318, 104543481, 102747560, 101073440, 99503234, 98022804, 96620762,
    95287798, 94016187, 92799452, 91632096, 90509418, 89427363, 88382401, 87371444,
    86391772, 85440976, 84516911, 83617655, 82741484, 81886843, 81052317, 80236627,
    79438601, 78657170, 77891349, 77140235, 76402991, 75678844, 74967075, 74267020,
    73578053, 72899594, 72231101, 71572060, 70921991, 70280444, 69646991, 69021225,
    68402767, 67791252, 67186336, 66587689, 65994996, 65407956, 64826285, 64249702,
    63677941, 63110750, 62547880, 61989090, 61434151, 60882837, 60334929, 59790214,
    59248482, 58709532, 58173159, 57639171, 57107371, 56577569, 56049571, 55523192,
    54998246, 54474540, 53951891, 53430111, 52909009, 52388396, 51868079, 51347863,
    50827550, 50306938, 49785821, 49263984, 48741211, 48217278, 47691951, 47164989,
    46636145, 46105151, 45571738, 45035612, 44496478, 43954008, 42896198, 42565580,
    42227932, 41882849, 41529897, 41168595, 40798421, 40418798, 40029090, 39628595,
    39216530, 38792025, 38354097, 37901646, 37433422, 36947998, 36443738, 35918751,
    35370833, 34797388, 34195336, 33560970, 32889776, 32176166, 31413104, 30591531,
    29699488, 28720675, 27631971, 26398829, 24965847, 23234602, 20999184, 17669033
]

/-- Certified `book7150` bin 1 covering `h in [200..260]` (`B_T = 800`, `Q = 1178/200`, `tot65 <= 41.948e15`). -/
def bin7150_01 : O3DualBin where
  hLo := 200
  hHi := 260
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 800
  mInt := 50836588
  t0Int := 1525097
  gapInt := 1016731
  sInt := 33552148
  mcInt := 38635806
  qNum := 1178
  qDen := 200
  totCapE12 := 41948
  xs := [
    150814830, 106622107, 100023589, 95707200, 92417576, 89726066, 87430594, 85418610,
    83620532, 81990124, 80494999, 79111520, 77821878, 76612293, 75471874, 74391847,
    73365039, 72385499, 71448237, 70549018, 69684221, 68850721, 68045799, 67267077,
    66512458, 65780086, 65068310, 64375647, 63700771, 63042483, 62399693, 61771416,
    61156749, 60554868, 59965014, 59386492, 58818657, 58260913, 57712707, 57173526,
    56642890, 56120351, 55605490, 55097913, 54597250, 54103153, 53615293, 53133357,
    52657053, 52186100, 51720232, 51259195, 50802746, 50350655, 49902701, 49458669,
    49018354, 48581561, 48148099, 47717782, 47290434, 46865880, 46443952, 46024486,
    45607320, 45192300, 44779267, 44368074, 43958568, 43550604, 43144032, 42738710,
    42334494, 41931236, 41528795, 41127025, 40725781, 40324916, 39924283, 39523730,
    39123105, 38722254, 38321016, 37919227, 37516720, 37113323, 36708856, 36303134,
    35895965, 35487145, 35076464, 34663699, 34248620, 33830978, 33010827, 32756400,
    32496561, 32231003, 31959387, 31681347, 31396479, 31104339, 30804439, 30496237,
    30179132, 29852452, 29515445, 29167260, 28806937, 28433378, 28045324, 27641319,
    27219668, 26778372, 26315062, 25826885, 25310366, 24761206, 24173990, 23541747,
    22855274, 22102027, 21264213, 20315246, 19212492, 17880210, 16159940, 13597217
]

/-- Certified `book7150` bin 2 covering `h in [260..340]` (`B_T = 1400`, `Q = 1676/200`, `tot65 <= 55.276e15`). -/
def bin7150_02 : O3DualBin where
  hLo := 260
  hHi := 340
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 1400
  mInt := 45196321
  t0Int := 1355889
  gapInt := 903926
  sInt := 29829571
  mcInt := 34349203
  qNum := 1676
  qDen := 200
  totCapE12 := 55276
  xs := [
    134110249, 94810018, 88942024, 85103510, 82178090, 79784568, 77743240, 75954016,
    74355017, 72905127, 71575542, 70345243, 69198394, 68122739, 67108592, 66148152,
    65235039, 64363962, 63530483, 62730835, 61961799, 61220595, 60504806, 59812316,
    59141260, 58489990, 57857035, 57241079, 56640939, 56055552, 55483947, 54925249,
    54378654, 53843430, 53318901, 52804451, 52299504, 51803532, 51316042, 50836578,
    50364714, 49900049, 49442214, 48990856, 48545647, 48106277, 47672455, 47243900,
    46820355, 46401568, 45987303, 45577335, 45171448, 44769436, 44371104, 43976260,
    43584721, 43196315, 42810872, 42428225, 42048219, 41670698, 41295513, 40922518,
    40551568, 40182527, 39815254, 39449617, 39085481, 38722716, 38361190, 38000776,
    37641346, 37282768, 36924917, 36567664, 36210878, 35854431, 35498189, 35142020,
    34785787, 34429353, 34072577, 33715310, 33357406, 32998712, 32639066, 32278304,
    31916257, 31552741, 31187573, 30820551, 30451473, 30080115, 29349848, 29123637,
    28892615, 28656507, 28415015, 28167810, 27914534, 27654793, 27388153, 27114131,
    26832193, 26541744, 26242111, 25932541, 25612178, 25280048, 24935030, 24575830,
    24200941, 23808586, 23396658, 22962621, 22503385, 22015128, 21493036, 20930910,
    20320568, 19650858, 18905959, 18062235, 17081779, 15897250, 14367762, 12089251
]

/-- Certified `book7150` bin 3 covering `h in [340..440]` (`B_T = 1400`, `Q = 3217/200`, `tot65 <= 69.200e15`). -/
def bin7150_03 : O3DualBin where
  hLo := 340
  hHi := 440
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 1400
  mInt := 36366878
  t0Int := 1091006
  gapInt := 727337
  sInt := 24002139
  mcInt := 27638827
  qNum := 3217
  qDen := 200
  totCapE12 := 69200
  xs := [
    107914311, 76290350, 71568517, 68479758, 66125744, 64199736, 62557130, 61117386,
    59830711, 58664021, 57594138, 56604149, 55681308, 54815757, 53999699, 53226858,
    52492101, 51791168, 51120490, 50477035, 49858212, 49261786, 48685810, 48128582,
    47588603, 47064544, 46555222, 46059580, 45576665, 45105620, 44645666, 44196098,
    43756269, 43325590, 42903517, 42489554, 42083239, 41684145, 41291876, 40906066,
    40526371, 40152470, 39784064, 39420870, 39062624, 38709078, 38359994, 38015150,
    37674337, 37337352, 37004007, 36674119, 36347515, 36024029, 35703504, 35385786,
    35070728, 34758191, 34448037, 34140135, 33834357, 33530579, 33228680, 32928544,
    32630054, 32333099, 32037567, 31743352, 31450345, 31158441, 30867534, 30577521,
    30288301, 29999767, 29711817, 29424348, 29137256, 28850436, 28563782, 28277186,
    27990539, 27703730, 27416645, 27129167, 26841175, 26552547, 26263154, 25972863,
    25681538, 25389032, 25095195, 24799867, 24502885, 24204068, 23616325, 23434305,
    23248413, 23058430, 22864113, 22665200, 22461401, 22252401, 22037849, 21817358,
    21590497, 21356787, 21115688, 20866592, 20608813, 20341565, 20063946, 19774917,
    19473262, 19157554, 18826097, 18476849, 18107326, 17714451, 17294349, 16842035,
    16350924, 15812043, 15212661, 14533759, 13744836, 12791706, 11561005, 9727603
]

/-- Certified `book7150` bin 4 covering `h in [440..560]` (`B_T = 2000`, `Q = 4524/200`, `tot65 <= 79.595e15`). -/
def bin7150_04 : O3DualBin where
  hLo := 440
  hHi := 560
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 2000
  mInt := 32461268
  t0Int := 973838
  gapInt := 649225
  sInt := 21424436
  mcInt := 24670563
  qNum := 4524
  qDen := 200
  totCapE12 := 79595
  xs := [
    96313819, 68090286, 63876171, 61119531, 59018631, 57299714, 55833725, 54548786,
    53400457, 52359211, 51404362, 50520816, 49697198, 48924709, 48196392, 47506645,
    46850886, 46225315, 45626745, 45052471, 44500180, 43967877, 43453826, 42956507,
    42474581, 42006864, 41552300, 41109943, 40678946, 40258542, 39848037, 39446800,
    39054255, 38669876, 38293178, 37923718, 37561083, 37204892, 36854793, 36510459,
    36171581, 35837874, 35509071, 35184920, 34865185, 34549644, 34238085, 33930311,
    33626133, 33325372, 33027859, 32733432, 32441936, 32153222, 31867150, 31583584,
    31302391, 31023448, 30746633, 30471825, 30198914, 29927788, 29658340, 29390463,
    29124056, 28859019, 28595252, 28332659, 28071145, 27810615, 27550974, 27292132,
    27033997, 26776473, 26519471, 26262899, 26006662, 25750668, 25494822, 25239027,
    24983187, 24727202, 24470970, 24214387, 23957346, 23699737, 23441444, 23182350,
    22922333, 22661261, 22399001, 22135411, 21870343, 21603638, 21079452, 20916985,
    20751062, 20581486, 20408043, 20230497, 20048591, 19862042, 19670537, 19473731,
    19271240, 19062635, 18847435, 18625097, 18395008, 18156468, 17908671, 17650690,
    17381439, 17099645, 16803792, 16492061, 16162232, 15811559, 15436585, 15032859,
    14594504, 14113509, 13578513, 12972539, 12268362, 11417618, 10319119, 8682662
]

/-- Certified `book7150` bin 5 covering `h in [560..720]` (`B_T = 2000`, `Q = 7672/200`, `tot65 <= 92.702e15`). -/
def bin7150_05 : O3DualBin where
  hLo := 560
  hHi := 720
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 2000
  mInt := 27219662
  t0Int := 816589
  gapInt := 544393
  sInt := 17964976
  mcInt := 20686943
  qNum := 7672
  qDen := 200
  totCapE12 := 92702
  xs := [
    80773355, 57102773, 53568475, 51256536, 49494554, 48052936, 46823444, 45745795,
    44782719, 43909451, 43108643, 42367636, 41676890, 41029025, 40418206, 39839735,
    39289770, 38765123, 38263120, 37781495, 37318307, 36871883, 36440765, 36023682,
    35619508, 35227251, 34846025, 34475037, 34113577, 33761001, 33416727, 33080226,
    32751015, 32428653, 32112733, 31802883, 31498758, 31200037, 30906426, 30617649,
    30333448, 30053585, 29777834, 29505985, 29237840, 28973212, 28711925, 28453811,
    28198714, 27946483, 27696976, 27450056, 27205595, 26963468, 26723557, 26485747,
    26249928, 26015996, 25783848, 25553385, 25324512, 25097136, 24871168, 24646518,
    24423100, 24200832, 23979628, 23759411, 23540097, 23321609, 23103868, 22886796,
    22670317, 22454352, 22238824, 22023656, 21808770, 21594088, 21379530, 21165016,
    20950464, 20735790, 20520910, 20305735, 20090177, 19874142, 19657534, 19440254,
    19222201, 19003263, 18783329, 18562280, 18339992, 18116331, 17676330, 17540092,
    17400956, 17258757, 17113315, 16964432, 16811894, 16655461, 16494874, 16329841,
    16160040, 15985113, 15804655, 15618212, 15425270, 15225240, 15017448, 14801116,
    14575334, 14339033, 14090944, 13829539, 13552958, 13258899, 12944462, 12605915,
    12238328, 11834986, 11386361, 10878217, 10287725, 9574327, 8653173, 7280910
]

/-- Certified `book7150` bin 6 covering `h in [720..900]` (`B_T = 2800`, `Q = 9628/200`, `tot65 <= 91.794e15`). -/
def bin7150_06 : O3DualBin where
  hLo := 720
  hHi := 900
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 2800
  mInt := 25235986
  t0Int := 757079
  gapInt := 504719
  sInt := 16655750
  mcInt := 19179349
  qNum := 9628
  qDen := 200
  totCapE12 := 91794
  xs := [
    74879947, 52937012, 49660669, 47517467, 45884084, 44547681, 43407922, 42408923,
    41516134, 40706600, 39964236, 39277308, 38636974, 38036390, 37470148, 36933893,
    36424063, 35937704, 35472336, 35025858, 34596472, 34182626, 33782969, 33396322,
    33021642, 32658010, 32304603, 31960687, 31625603, 31298755, 30979603, 30667656,
    30362468, 30063628, 29770761, 29483520, 29201585, 28924661, 28652474, 28384767,
    28121304, 27861860, 27606230, 27354216, 27105635, 26860315, 26618091, 26378810,
    26142325, 25908496, 25677193, 25448289, 25221663, 24997201, 24774793, 24554332,
    24335718, 24118852, 23903641, 23689991, 23477815, 23267027, 23057543, 22849282,
    22642163, 22436109, 22231043, 22026890, 21823575, 21621025, 21419168, 21217931,
    21017243, 20817031, 20617225, 20417753, 20218542, 20019519, 19820612, 19621745,
    19422842, 19223827, 19024621, 18825140, 18625304, 18425027, 18224218, 18022786,
    17820637, 17617668, 17413775, 17208848, 17002772, 16795424, 16387762, 16261455,
    16132462, 16000629, 15865789, 15727760, 15586341, 15441312, 15292431, 15139429,
    14982006, 14819831, 14652528, 14479677, 14300799, 14115351, 13922707, 13722145,
    13512822, 13293747, 13063743, 12821394, 12564975, 12292353, 12000838, 11686969,
    11346179, 10972240, 10556319, 10085218, 9537771, 8876378, 8022375, 6750147
]

/-- Certified `book7150` bin 7 covering `h in [900..1080]` (`B_T = 2800`, `Q = 13072/200`, `tot65 <= 81.903e15`). -/
def bin7150_07 : O3DualBin where
  hLo := 900
  hHi := 1080
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 2800
  mInt := 22789903
  t0Int := 683697
  gapInt := 455798
  sInt := 15041335
  mcInt := 17320326
  qNum := 13072
  qDen := 200
  totCapE12 := 81903
  xs := [
    67626232, 47808574, 44849562, 42913942, 41438762, 40231799, 39202433, 38300195,
    37493880, 36762755, 36092296, 35471903, 34893590, 34351178, 33839783, 33355470,
    32895022, 32455772, 32035480, 31632249, 31244454, 30870694, 30509749, 30160554,
    29822167, 29493757, 29174583, 28863980, 28561354, 28266167, 27977929, 27696200,
    27420574, 27150682, 26886184, 26626767, 26372143, 26122044, 25876223, 25634449,
    25396507, 25162196, 24931328, 24703727, 24479227, 24257671, 24038912, 23822810,
    23609234, 23398057, 23189161, 22982431, 22777760, 22575042, 22374180, 22175077,
    21977641, 21781784, 21587422, 21394469, 21202849, 21012481, 20823292, 20635207,
    20448153, 20262061, 20076862, 19892487, 19708869, 19525943, 19343641, 19161901,
    18980656, 18799841, 18619393, 18439246, 18259335, 18079595, 17899958, 17720358,
    17540726, 17360993, 17181087, 17000933, 16820459, 16639586, 16458233, 16276317,
    16093754, 15910450, 15726312, 15541240, 15355131, 15167873, 14799556, 14685490,
    14568998, 14449942, 14328170, 14203518, 14075804, 13944831, 13810378, 13672204,
    13530038, 13383580, 13232491, 13076391, 12914850, 12747374, 12573400, 12392275,
    12203238, 12005395, 11797681, 11578820, 11347252, 11101050, 10837787, 10554337,
    10246574, 9908875, 9533263, 9107818, 8613426, 8016132, 7244893, 6095962
]

/-- Certified `book7150` bin 8 covering `h in [1080..1240]` (`B_T = 2800`, `Q = 16212/200`, `tot65 <= 71.455e15`). -/
def bin7150_08 : O3DualBin where
  hLo := 1080
  hHi := 1240
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 2800
  mInt := 21211785
  t0Int := 636353
  gapInt := 424235
  sInt := 13999778
  mcInt := 16120956
  qNum := 16212
  qDen := 200
  totCapE12 := 71455
  xs := [
    62943532, 44498110, 41743990, 39942398, 38569364, 37445975, 36487886, 35648121,
    34897638, 34217139, 33593104, 33015670, 32477401, 31972548, 31496563, 31045786,
    30617221, 30208386, 29817197, 29441887, 29080944, 28733064, 28397113, 28072097,
    27757141, 27451471, 27154398, 26865302, 26583631, 26308883, 26040604, 25778383,
    25521843, 25270639, 25024455, 24783002, 24546009, 24313228, 24084428, 23859396,
    23637929, 23419843, 23204962, 22993120, 22784165, 22577951, 22374340, 22173202,
    21974414, 21777860, 21583429, 21391014, 21200515, 21011834, 20824880, 20639564,
    20455799, 20273504, 20092600, 19913009, 19734657, 19557471, 19381382, 19206321,
    19032219, 18859014, 18686638, 18515030, 18344127, 18173867, 18004189, 17835032,
    17666338, 17498044, 17330090, 17162418, 16994965, 16827670, 16660472, 16493309,
    16326115, 16158827, 15991379, 15823700, 15655723, 15487374, 15318579, 15149260,
    14979338, 14808727, 14637340, 14465083, 14291861, 14117569, 13774750, 13668583,
    13560158, 13449345, 13336006, 13219985, 13101115, 12979211, 12854069, 12725463,
    12593141, 12456824, 12316198, 12170907, 12020552, 11864673, 11702746, 11534163,
    11358216, 11174073, 10980743, 10777036, 10561503, 10332350, 10087317, 9823494,
    9537043, 9222728, 8873125, 8477140, 8016984, 7461049, 6743215, 5673843
]

/-- Certified `book7150` bin 9 covering `h in [1240..1440]` (`B_T = 2800`, `Q = 20139/200`, `tot65 <= 70.015e15`). -/
def bin7150_09 : O3DualBin where
  hLo := 1240
  hHi := 1440
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 2800
  mInt := 19732300
  t0Int := 591969
  gapInt := 394646
  sInt := 13023318
  mcInt := 14996548
  qNum := 20139
  qDen := 200
  totCapE12 := 70015
  xs := [
    58552954, 41394211, 38832206, 37156286, 35879029, 34834003, 33942746, 33161560,
    32463427, 31830397, 31249892, 30712737, 30212016, 29742378, 29299596, 28880263,
    28481593, 28101276, 27737375, 27388244, 27052479, 26728866, 26416349, 26114004,
    25821018, 25536671, 25260319, 24991390, 24729366, 24473784, 24224219, 23980289,
    23741643, 23507962, 23278951, 23054340, 22833878, 22617335, 22404495, 22195159,
    21989141, 21786267, 21586375, 21389310, 21194931, 21003101, 20813692, 20626584,
    20441663, 20258820, 20077951, 19898958, 19721746, 19546227, 19372314, 19199924,
    19028977, 18859398, 18691113, 18524049, 18358137, 18193311, 18029505, 17866655,
    17704697, 17543573, 17383221, 17223584, 17064602, 16906218, 16748375, 16591018,
    16434091, 16277535, 16121297, 15965320, 15809548, 15653923, 15498387, 15342884,
    15187353, 15031734, 14875965, 14719982, 14563722, 14407116, 14250094, 14092586,
    13934516, 13775806, 13616373, 13456132, 13294993, 13132858, 12813965, 12715203,
    12614340, 12511257, 12405823, 12297895, 12187316, 12073915, 11957501, 11837865,
    11714773, 11587964, 11457146, 11321990, 11182121, 11037115, 10886483, 10729658,
    10565984, 10394684, 10214839, 10025341, 9824841, 9611671, 9383729, 9138308,
    8871837, 8579445, 8254227, 7885862, 7457801, 6940643, 6272878, 5278094
]

/-- Certified `book7150` bin 10 covering `h in [1440..1700]` (`B_T = 2800`, `Q = 25126/200`, `tot65 <= 67.449e15`). -/
def bin7150_10 : O3DualBin where
  hLo := 1440
  hHi := 1700
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 2800
  mInt := 18329399
  t0Int := 549881
  gapInt := 366587
  sInt := 12097403
  mcInt := 13930343
  qNum := 25126
  qDen := 200
  totCapE12 := 67449
  xs := [
    54390412, 38451455, 36071579, 34514798, 33328339, 32357602, 31529704, 30804051,
    30155548, 29567518, 29028281, 28529311, 28064186, 27627935, 27216630, 26827106,
    26456777, 26103497, 25765465, 25441154, 25129258, 24828650, 24538349, 24257498,
    23985340, 23721207, 23464501, 23214690, 22971294, 22733880, 22502057, 22275467,
    22053787, 21836718, 21623988, 21415344, 21210555, 21009406, 20811696, 20617243,
    20425871, 20237419, 20051737, 19868682, 19688120, 19509928, 19333984, 19160178,
    18988403, 18818558, 18650547, 18484278, 18319665, 18156624, 17995074, 17834940,
    17676146, 17518622, 17362301, 17207113, 17052996, 16899888, 16747727, 16596454,
    16446010, 16296341, 16147388, 15999099, 15851419, 15704296, 15557674, 15411504,
    15265732, 15120307, 14975176, 14830288, 14685589, 14541028, 14396550, 14252101,
    14107627, 13963071, 13818376, 13673483, 13528331, 13382859, 13237000, 13090689,
    12943857, 12796430, 12648332, 12499482, 12349799, 12199191, 11902955, 11811214,
    11717523, 11621768, 11523830, 11423575, 11320858, 11215519, 11107381, 10996251,
    10881910, 10764117, 10642599, 10517052, 10387128, 10252431, 10112507, 9966832,
    9814794, 9655673, 9488614, 9312588, 9126343, 8928329, 8716592, 8488619,
    8241093, 7969489, 7667392, 7325216, 6927588, 6447197, 5826907, 4902847
]

/-- Certified `book7150` bin 11 covering `h in [1700..2050]` (`B_T = 3600`, `Q = 26800/200`, `tot65 <= 62.334e15`). -/
def bin7150_11 : O3DualBin where
  hLo := 1700
  hHi := 2050
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 3600
  mInt := 17939397
  t0Int := 538181
  gapInt := 358787
  sInt := 11840002
  mcInt := 13633941
  qNum := 26800
  qDen := 200
  totCapE12 := 62334
  xs := [
    53234313, 37634047, 35304743, 33781042, 32619796, 31669687, 30859381, 30149149,
    29514426, 28938893, 28411115, 27922748, 27467507, 27040527, 26637963, 26256717,
    25894258, 25548486, 25217637, 24900219, 24594951, 24300732, 24016601, 23741718,
    23475345, 23216825, 22965575, 22721073, 22482849, 22250482, 22023585, 21801812,
    21584843, 21372388, 21164178, 20959969, 20759533, 20562659, 20369152, 20178831,
    19991527, 19807080, 19625345, 19446181, 19269458, 19095052, 18922849, 18752737,
    18584613, 18418378, 18253939, 18091205, 17930091, 17770515, 17612399, 17455669,
    17300250, 17146075, 16993077, 16841188, 16690348, 16540494, 16391567, 16243510,
    16096265, 15949777, 15803991, 15658855, 15514314, 15370318, 15226814, 15083751,
    14941079, 14798745, 14656699, 14514892, 14373269, 14231781, 14090375, 13948997,
    13807595, 13666112, 13524494, 13382681, 13240615, 13098236, 12955479, 12812279,
    12668569, 12524276, 12379327, 12233642, 12087141, 11939736, 11649756, 11559967,
    11468268, 11374551, 11278696, 11180573, 11080041, 10976943, 10871106, 10762339,
    10650431, 10535143, 10416211, 10293334, 10166173, 10034342, 9897394, 9754818,
    9606015, 9450278, 9286773, 9114491, 8932208, 8738406, 8531173, 8308050,
    8065789, 7799962, 7504292, 7169394, 6780225, 6310053, 5702957, 4798554
]

/-- Certified `book7150` bin 12 covering `h in [2050..2600]` (`B_T = 3600`, `Q = 33970/200`, `tot65 <= 57.042e15`). -/
def bin7150_12 : O3DualBin where
  hLo := 2050
  hHi := 2600
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 3600
  mInt := 16576383
  t0Int := 497291
  gapInt := 331527
  sInt := 10940412
  mcInt := 12598051
  qNum := 33970
  qDen := 200
  totCapE12 := 57042
  xs := [
    49188899, 34774200, 32621914, 31214010, 30141013, 29263109, 28514383, 27858126,
    27271639, 26739844, 26252175, 25800922, 25380278, 24985746, 24613774, 24261502,
    23926588, 23607092, 23301387, 23008090, 22726021, 22454161, 22191623, 21937630,
    21691499, 21452625, 21220469, 20994548, 20774428, 20559719, 20350065, 20145145,
    19944664, 19748355, 19555968, 19367277, 19182073, 19000160, 18821358, 18645500,
    18472430, 18302000, 18134075, 17968526, 17805233, 17644081, 17484964, 17327779,
    17172431, 17018829, 16866885, 16716518, 16567647, 16420198, 16274098, 16129277,
    15985670, 15843211, 15701838, 15561492, 15422114, 15283648, 15146039, 15009232,
    14873176, 14737820, 14603113, 14469005, 14335449, 14202395, 14069795, 13937604,
    13805773, 13674255, 13543004, 13411972, 13281112, 13150375, 13019714, 12889080,
    12758423, 12627691, 12496834, 12365798, 12234527, 12102967, 11971058, 11838739,
    11705950, 11572621, 11438687, 11304072, 11168704, 11032499, 10764581, 10681614,
    10596883, 10510286, 10421715, 10331048, 10238154, 10142890, 10045094, 9944592,
    9841187, 9734659, 9624763, 9511223, 9393724, 9271909, 9145368, 9013625,
    8876128, 8732224, 8581142, 8421952, 8253519, 8074442, 7882955, 7676785,
    7452931, 7207303, 6934098, 6624648, 6265048, 5830601, 5269634, 4433949
]

/-- Certified `book7150` bin 13 covering `h in [2600..3600]` (`B_T = 3600`, `Q = 44363/200`, `tot65 <= 49.348e15`). -/
def bin7150_13 : O3DualBin where
  hLo := 2600
  hHi := 3600
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 3600
  mInt := 15165181
  t0Int := 454955
  gapInt := 303303
  sInt := 10009019
  mcInt := 11525537
  qNum := 44363
  qDen := 200
  totCapE12 := 49348
  xs := [
    45001404, 31813832, 29844770, 28556721, 27575069, 26771901, 26086915, 25486525,
    24949966, 24463443, 24017289, 23604452, 23219617, 22858671, 22518366, 22196082,
    21889680, 21597383, 21317703, 21049375, 20791318, 20542602, 20302413, 20070043,
    19844866, 19626327, 19413935, 19207246, 19005865, 18809434, 18617628, 18430153,
    18246740, 18067142, 17891133, 17718506, 17549068, 17382642, 17219062, 17058175,
    16899838, 16743917, 16590288, 16438832, 16289440, 16142007, 15996436, 15852632,
    15710509, 15569983, 15430975, 15293408, 15157211, 15022314, 14888652, 14756160,
    14624778, 14494447, 14365110, 14236711, 14109198, 13982520, 13856625, 13731466,
    13606992, 13483159, 13359919, 13237229, 13115042, 12993315, 12872004, 12751066,
    12630459, 12510137, 12390059, 12270182, 12150462, 12030855, 11911318, 11791805,
    11672270, 11552668, 11432951, 11313070, 11192975, 11072615, 10951935, 10830881,
    10709396, 10587418, 10464886, 10341731, 10217887, 10093278, 9848164, 9772260,
    9694742, 9615518, 9534486, 9451538, 9366553, 9279398, 9189929, 9097982,
    9003380, 8905921, 8805381, 8701507, 8594011, 8482567, 8366798, 8246271,
    8120479, 7988827, 7850607, 7704968, 7550874, 7387043, 7211858, 7023240,
    6818444, 6593726, 6343780, 6060674, 5731688, 5334226, 4821016, 4056475
]

/-- Certified `book7150` bin 14 covering `h in [3600..7276]` (`B_T = 4400`, `Q = 57519/200`, `tot65 <= 42.564e15`). -/
def bin7150_14 : O3DualBin where
  hLo := 3600
  hHi := 7276
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 4400
  mInt := 13907532
  t0Int := 417225
  gapInt := 278150
  sInt := 9178971
  mcInt := 10569724
  qNum := 57519
  qDen := 200
  totCapE12 := 42564
  xs := [
    41269640, 29175636, 27369858, 26188619, 25288370, 24551804, 23923620, 23373017,
    22880952, 22434773, 22025617, 21647014, 21294091, 20963077, 20650991, 20355433,
    20074439, 19806381, 19549892, 19303816, 19067159, 18839067, 18618796, 18405695,
    18199190, 17998774, 17803994, 17614445, 17429764, 17249622, 17073722, 16901793,
    16733589, 16568885, 16407471, 16249159, 16093772, 15941147, 15791131, 15643586,
    15498379, 15355388, 15214499, 15075603, 14938599, 14803392, 14669892, 14538014,
    14407677, 14278804, 14151323, 14025164, 13900261, 13776550, 13653972, 13532467,
    13411980, 13292457, 13173845, 13056094, 12939156, 12822982, 12707528, 12592747,
    12478595, 12365031, 12252011, 12139495, 12027441, 11915808, 11804557, 11693648,
    11583042, 11472698, 11362578, 11252642, 11142850, 11033162, 10923537, 10813935,
    10704313, 10594629, 10484840, 10374900, 10264764, 10154385, 10043713, 9932698,
    9821287, 9709424, 9597053, 9484111, 9370537, 9256261, 9031466, 8961857,
    8890768, 8818113, 8743802, 8667733, 8589795, 8509868, 8427818, 8343497,
    8256740, 8167363, 8075161, 7979901, 7881320, 7779117, 7672949, 7562417,
    7447057, 7326322, 7199565, 7066004, 6924689, 6774444, 6613787, 6440811,
    6252998, 6046916, 5817698, 5558069, 5256365, 4891865, 4421214, 3720076
]

/-- Certified `book7150` bin covering `h in [30..60]` (`B_T = 200`, `Q = 308/2000`, `tot65 <= 32.701e15`). -/
def bin7150_low0 : O3DualBin where
  hLo := 30
  hHi := 60
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 200
  mInt := 176175150
  t0Int := 5285254
  gapInt := 3523503
  sInt := 109228593
  mcInt := 126846108
  qNum := 308
  qDen := 2000
  totCapE12 := 32701
  xs := [
    544260230, 380306561, 355850192, 339861911, 327683907, 317725739, 309237624, 301801955,
    295160539, 289141821, 283625615, 278524209, 273771521, 269316411, 265118460, 261145108,
    257369738, 253770261, 250328157, 247027711, 243855480, 240799872, 237850790, 234999410,
    232237948, 229559524, 226957999, 224427881, 221964243, 219562637, 217219021, 214929738,
    212691439, 210501070, 208355815, 206253097, 204190525, 202165889, 200177141, 198222381,
    196299828, 194407824, 192544823, 190709360, 188900072, 187115672, 185354943, 183616729,
    181899952, 180203573, 178526616, 176868144, 175227264, 173603125, 171994920, 170401856,
    168823184, 167258190, 165706173, 164166453, 162638388, 161121344, 159614706, 158117877,
    156630271, 155151327, 153680475, 152217182, 150760897, 149311097, 147867246, 146428836,
    144995348, 143566259, 142141063, 140719247, 139300292, 137883681, 136468892, 135055396,
    133642658, 132230131, 130817262, 129403474, 127988188, 126570807, 125150704, 123727239,
    122299755, 120867541, 119429884, 117986011, 116535138, 115076407, 113608934, 112131761,
    110643877, 107674026, 106766752, 105838016, 104886470, 103910634, 102908875, 101879384,
    100820151, 99728936, 98603219, 97440165, 96236563, 94988746, 93692508, 92342989,
    90934519, 89460429, 87912798, 86282099, 84556725, 82722315, 80760777, 78648827,
    76355719, 73839554, 71040892, 67870922, 64187224, 59736779, 53990245, 45429437
  ]

/-- Certified `book7150` bin covering `h in [60..100]` (`B_T = 400`, `Q = 956/2000`, `tot65 <= 28.595e15`). -/
def bin7150_low1 : O3DualBin where
  hLo := 60
  hHi := 100
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 400
  mInt := 117416676
  t0Int := 3522500
  gapInt := 2348333
  sInt := 77495006
  mcInt := 89236673
  qNum := 956
  qDen := 2000
  totCapE12 := 28595
  xs := [
    348357104, 246277431, 231035689, 221065383, 213466774, 207249735, 201947493, 197300075,
    193146751, 189380727, 185927190, 182731539, 179752642, 176958667, 174324455, 171829741,
    169457958, 167195359, 165030416, 162953349, 160955791, 159030528, 157171275, 155372541,
    153629480, 151937811, 150293712, 148693766, 147134904, 145614359, 144129613, 142678389,
    141258602, 139868351, 138505881, 137169586, 135857977, 134569677, 133303410, 132057989,
    130832306, 129625324, 128436081, 127263661, 126107212, 124965931, 123839057, 122725867,
    121625686, 120537864, 119461788, 118396873, 117342556, 116298304, 115263610, 114237974,
    113220924, 112212011, 111210792, 110216837, 109229740, 108249098, 107274523, 106305634,
    105342058, 104383438, 103429409, 102479631, 101533750, 100591430, 99652327, 98716112,
    97782450, 96851003, 95921443, 94993434, 94066639, 93140722, 92215338, 91290142,
    90364780, 89438893, 88512116, 87584065, 86654357, 85722595, 84788360, 83851226,
    82910752, 81966462, 81017877, 80064478, 79105735, 78141070, 76245916, 75658259,
    75058104, 74444736, 73817380, 73175183, 72517216, 71842453, 71149766, 70437905,
    69705479, 68950940, 68172545, 67368334, 66536087, 65673269, 64776970, 63843831,
    62869933, 61850662, 60780542, 59652988, 58459971, 57191564, 55835256, 54374949,
    52789384, 51049591, 49114471, 46922619, 44375562, 41298357, 37325008, 31405823
  ]

/-- Certified `book7150` bin covering `h in [100..150]` (`B_T = 800`, `Q = 2264/2000`, `tot65 <= 32.660e15`). -/
def bin7150_low2 : O3DualBin where
  hLo := 100
  hHi := 150
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 800
  mInt := 88092309
  t0Int := 2642769
  gapInt := 1761846
  sInt := 58140923
  mcInt := 66950154
  qNum := 2264
  qDen := 2000
  totCapE12 := 32660
  xs := [
    261330278, 184754427, 173320703, 165841387, 160141217, 155477442, 151499910, 148013597,
    144897934, 142072806, 139482092, 137084833, 134850173, 132754234, 130778142, 128906696,
    127127466, 125430142, 123806075, 122247928, 120749426, 119305155, 117910403, 116561049,
    115253459, 113984420, 112751067, 111550834, 110381421, 109240751, 108126936, 107038268,
    105973182, 104930253, 103908163, 102905709, 101921773, 100955322, 100005398, 99071113,
    98151634, 97246184, 96354039, 95474515, 94606972, 93750806, 92905448, 92070354,
    91245020, 90428956, 89621704, 88822823, 88031893, 87248512, 86472301, 85702885,
    84939909, 84183037, 83431937, 82686285, 81945778, 81210113, 80478998, 79752149,
    79029285, 78310138, 77594436, 76881921, 76172329, 75465409, 74760901, 74058560,
    73358134, 72659368, 71962017, 71265830, 70570553, 69875934, 69181714, 68487635,
    67793431, 67098833, 66403567, 65707344, 65009878, 64310870, 63610006, 62906967,
    62201422, 61493015, 60781384, 60066141, 59346888, 58623192, 57202371, 56761489,
    56311232, 55851063, 55380397, 54898599, 54404969, 53898738, 53379060, 52844997,
    52295505, 51729423, 51145444, 50542097, 49917716, 49270399, 48597964, 47897891,
    47167238, 46402545, 45599704, 44753773, 43858729, 42907126, 41889576, 40794002,
    39604456, 38299202, 36847407, 35203003, 33292110, 30983483, 28002537, 23561756
  ]

/-- Certified `book7150` bin covering `h in [7276..15091]` (`B_T = 4400`, `Q = 77017/200`, `tot65 <= 20.611e15`). -/
def bin7150_15 : O3DualBin where
  hLo := 7276
  hHi := 15091
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 4400
  mInt := 12967412
  t0Int := 389022
  gapInt := 259348
  sInt := 8039795
  mcInt := 9336536
  qNum := 77017
  qDen := 200
  totCapE12 := 20611
  xs := [
    40174775, 28063686, 26257165, 25076175, 24176648, 23441099, 22814143, 22264931,
    21774391, 21329850, 20922431, 20545653, 20194636, 19865602, 19555565, 19262120,
    18983300, 18717475, 18463276, 18219542, 17985280, 17759633, 17541857, 17331299,
    17127384, 16929604, 16737505, 16550682, 16368771, 16191443, 16018400, 15849371,
    15684109, 15522389, 15364003, 15208759, 15056482, 14907009, 14760187, 14615877,
    14473947, 14334275, 14196746, 14061252, 13927694, 13795974, 13666004, 13537699,
    13410978, 13285764, 13161987, 13039576, 12918466, 12798594, 12679900, 12562325,
    12445815, 12330316, 12215778, 12102148, 11989381, 11877430, 11766248, 11655793,
    11546020, 11436888, 11328356, 11220383, 11112929, 11005956, 10899424, 10793296,
    10687533, 10582096, 10476949, 10372053, 10267370, 10162862, 10058491, 9954217,
    9850001, 9745803, 9641581, 9537294, 9432899, 9328351, 9223605, 9118613,
    9013326, 8907693, 8801661, 8695172, 8588170, 8480590, 8372368, 8263433,
    8153711, 8043122, 7864182, 7795773, 7725685, 7653807, 7580019, 7504189,
    7426169, 7345792, 7262874, 7177207, 7088552, 6996641, 6901163, 6801760,
    6698015, 6589437, 6475442, 6355329, 6228241, 6093123, 5948641, 5793079,
    5624174, 5438839, 5232696, 4999204, 4727871, 4400061, 3976785, 3346216
  ]

/-- Certified `book7150_full` ultra-low bin covering `h in [1..2]` (`B_T = 5`, `Q = 167/20000000`, `tot65 <= 30.230e15`). -/
def bin7150_u0 : O3DualBin where
  hLo := 1
  hHi := 2
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 5
  mInt := 4651156945
  t0Int := 139534708
  gapInt := 93023138
  sInt := 2883717305
  mcInt := 3348833000
  qNum := 167
  qDen := 20000000
  totCapE12 := 30230
  xs := [
    14401514212, 10060676198, 9413182304, 8989890165, 8667479367, 8403841369, 8179124880, 7982273291,
    7806450726, 7647115022, 7501084170, 7366035896, 7240220579, 7122284240, 7011156742, 6905976055,
    6806037404, 6710756022, 6619641502, 6532277855, 6448309080, 6367428295, 6289368197, 6213895139,
    6140803027, 6069909693, 6001052616, 5934086422, 5868880595, 5805317414, 5743289863, 5682701107,
    5623462499, 5565493153, 5508718534, 5453070389, 5398485439, 5344905168, 5292275374, 5240545703,
    5189669054, 5139601485, 5090302117, 5041732140, 4993855474, 4946638030, 4900047590, 4854053575,
    4808627447, 4763741683, 4719370447, 4675488937, 4632073534, 4589101677, 4546552011, 4504403582,
    4462636523, 4421231927, 4380171306, 4339436588, 4299010819, 4258877195, 4219019474, 4179421845,
    4140068779, 4100945463, 4062036789, 4023328653, 3984806496, 3946456469, 3908264395, 3870216801,
    3832300018, 3794500157, 3756803865, 3719197545, 3681667493, 3644200039, 3606781363, 3569397480,
    3532034210, 3494677152, 3457311653, 3419922434, 3382494222, 3345011209, 3307456816, 3269814161,
    3232065825, 3194193069, 3156176995, 3117997203, 3079632963, 3041061616, 3002259751, 2963202095,
    2923861920, 2884210846, 2820318325, 2795785064, 2770649277, 2744871839, 2718409620, 2691214852,
    2663234422, 2634409161, 2604672507, 2573949562, 2542155523, 2509193524, 2474952423, 2439303868,
    2402098110, 2363158919, 2322277104, 2279201000, 2233623953, 2185166682, 2133351191, 2077562490,
    2016988366, 1950522013, 1876593319, 1792856254, 1695548677, 1577986936, 1426188080, 1200048153
  ]

/-- Certified `book7150_full` ultra-low bin covering `h in [2..4]` (`B_T = 8`, `Q = 209/2000000`, `tot65 <= 30.427e15`). -/
def bin7150_u1 : O3DualBin where
  hLo := 2
  hHi := 4
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 8
  mInt := 2004959132
  t0Int := 60148773
  gapInt := 40099182
  sInt := 1243074661
  mcInt := 1443570575
  qNum := 209
  qDen := 2000000
  totCapE12 := 30427
  xs := [
    6192831764, 4327380619, 4049117649, 3867203863, 3728643065, 3615339366, 3518761796, 3434158847,
    3358592845, 3290111824, 3227348339, 3169304408, 3115228143, 3064537683, 3016773144, 2971564075,
    2928607605, 2887652435, 2848487816, 2810934980, 2774840939, 2740073813, 2706518731, 2674075284,
    2642654906, 2612179311, 2582578656, 2553790469, 2525758661, 2498432641, 2471766421, 2445718386,
    2420250440, 2395327822, 2370918501, 2346993146, 2323524562, 2300487601, 2277858970, 2255617029,
    2233741535, 2212213604, 2191015667, 2170131045, 2149544231, 2129240575, 2109206231, 2089428054,
    2069893781, 2050591582, 2031510351, 2012639429, 1993968664, 1975488358, 1957189333, 1939062581,
    1921099563, 1903292150, 1885632395, 1868112529, 1850725264, 1833463375, 1816319879, 1799287979,
    1782360998, 1765532566, 1748796186, 1732145795, 1715575130, 1699078237, 1682649018, 1666281680,
    1649970341, 1633709029, 1617491999, 1601313403, 1585167344, 1569047942, 1552949251, 1536865253,
    1520789847, 1504716836, 1488639913, 1472552504, 1456448036, 1440319703, 1424160372, 1407962773,
    1391719410, 1375422215, 1359063052, 1342633139, 1326123550, 1309524530, 1292825998, 1276017072,
    1259086242, 1225327890, 1215003139, 1204434145, 1193605581, 1182500591, 1171100596, 1159385017,
    1147330972, 1134912971, 1122102339, 1108866809, 1095169849, 1080969729, 1066218567, 1050861069,
    1034832724, 1018057611, 1000445609, 981888300, 962253578, 941378046, 919055782, 895021847,
    868926337, 840292436, 808443736, 772369558, 730449161, 679803206, 614407792, 516986002
  ]

/-- Certified `book7150_full` ultra-low bin covering `h in [4..8]` (`B_T = 20`, `Q = 125/200000`, `tot65 <= 29.650e15`). -/
def bin7150_u2 : O3DualBin where
  hLo := 4
  hHi := 8
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 20
  mInt := 1103583445
  t0Int := 33107503
  gapInt := 22071668
  sInt := 684221735
  mcInt := 794580080
  qNum := 125
  qDen := 200000
  totCapE12 := 29650
  xs := [
    3417639505, 2387465785, 2233801864, 2133345826, 2056831097, 1994264418, 1940934651, 1894217829,
    1852491649, 1814678160, 1780022204, 1747972653, 1718114286, 1690125775, 1663753153, 1638791841,
    1615074583, 1592462598, 1570839505, 1550106579, 1530179334, 1510984940, 1492459960, 1474548945,
    1457202985, 1440378847, 1424037961, 1408145827, 1392671471, 1377586955, 1362866881, 1348488270,
    1334430082, 1320673122, 1307199702, 1293993623, 1281039867, 1268324549, 1255834805, 1243558683,
    1231485008, 1219603350, 1207904007, 1196377770, 1185016075, 1173810833, 1162754399, 1151839514,
    1141059406, 1130407544, 1119877796, 1109464276, 1099161379, 1088963750, 1078866323, 1068864124,
    1058952438, 1049126778, 1039382757, 1029716087, 1020122743, 1010598738, 1001140217, 991743428,
    982404687, 973120477, 963887214, 954701549, 945560029, 936459367, 927396199, 918367327,
    909369507, 900399444, 891453968, 882529854, 873623849, 864732709, 855853154, 846981867,
    838115482, 829250582, 820383689, 811511178, 802629425, 793734679, 784823005, 775890397,
    766932723, 757945535, 748924349, 739864324, 730760541, 721607624, 712400017, 703131724,
    693796402, 684387316, 669207422, 663386149, 657421908, 651305416, 645026438, 638573641,
    631934421, 625094739, 618038800, 610748834, 603204718, 595383467, 587258710, 578799991,
    569971777, 560732253, 551031782, 540810648, 529996088, 518498106, 506203283, 492965693,
    478592615, 462821423, 445279561, 425410360, 402321137, 374425990, 338407031, 284748362
  ]

/-- Certified `book7150_full` ultra-low bin covering `h in [8..15]` (`B_T = 35`, `Q = 920/200000`, `tot65 <= 25.871e15`). -/
def bin7150_u3 : O3DualBin where
  hLo := 8
  hHi := 15
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 35
  mInt := 567358057
  t0Int := 17020741
  gapInt := 11347161
  sInt := 351761995
  mcInt := 408497801
  qNum := 920
  qDen := 200000
  totCapE12 := 25871
  xs := [
    1756889055, 1227323271, 1148331534, 1096691565, 1057358739, 1025195974, 997781487, 973766415,
    952316805, 932878532, 915063401, 898588105, 883239197, 868851495, 855294448, 842462890,
    830270843, 818646966, 807531432, 796873492, 786629714, 776762661, 767239723, 758032395,
    749115535, 740466919, 732066720, 723897202, 715942444, 708188085, 700621067, 693229579,
    686002805, 678930877, 672004703, 665215956, 658556916, 652020444, 645599929, 639289226,
    633082591, 626974661, 620960451, 615035225, 609194581, 603434362, 597750637, 592139674,
    586597993, 581122236, 575709251, 570356013, 565059639, 559817378, 554626624, 549484821,
    544389545, 539338491, 534329401, 529360073, 524428437, 519532443, 514670110, 509839510,
    505038747, 500266014, 495519470, 490797392, 486098005, 481419619, 476760505, 472119019,
    467493494, 462882236, 458283615, 453695972, 449117637, 444546941, 439982198, 435421703,
    430863725, 426306508, 421748264, 417187130, 412621242, 408048671, 403467397, 398875357,
    394270430, 389650327, 385012744, 380355192, 375675142, 370969831, 366236402, 361471773,
    356672683, 351835669, 344036347, 341043659, 337977471, 334833012, 331605019, 328287667,
    324874476, 321358228, 317730804, 313983067, 310104673, 306083806, 301906907, 297558320,
    293019778, 288269783, 283282817, 278028181, 272468468, 266557410, 260236701, 253431319,
    246042188, 237934294, 228916107, 218701446, 206831387, 192490625, 173973451, 146387786
  ]

/-- Certified `book7150_full` ultra-low bin covering `h in [15..30]` (`B_T = 100`, `Q = 435/20000`, `tot65 <= 29.866e15`). -/
def bin7150_u4 : O3DualBin where
  hLo := 15
  hHi := 30
  D := 4000
  w := 1764
  S_opt := 2980
  A_S := 128000
  B_T := 100
  mInt := 338156743
  t0Int := 10144702
  gapInt := 6763134
  sInt := 209657180
  mcInt := 243472854
  qNum := 435
  qDen := 20000
  totCapE12 := 29866
  xs := [
    1045974891, 730783958, 683768601, 653032651, 629621743, 610478352, 594161063, 579867050,
    567099956, 555529972, 544926051, 535119572, 525983493, 517419501, 509349894, 501712078,
    494454880, 487535840, 480919349, 474575201, 468477548, 462604107, 456935468, 451454666,
    446146737, 440998454, 435998016, 431134866, 426399529, 421783456, 417278877, 412878761,
    408576671, 404366734, 400243537, 396202125, 392237903, 388346622, 384524346, 380767420,
    377072422, 373436163, 369855674, 366328137, 362850931, 359421583, 356037751, 352697217,
    349397907, 346137823, 342915088, 339727903, 336574551, 333453395, 330362883, 327301495,
    324267787, 321260386, 318277950, 315319166, 312382804, 309467642, 306572501, 303696233,
    300837710, 297995857, 295169576, 292357842, 289559598, 286773839, 283999534, 281235706,
    278481360, 275735489, 272997122, 270265272, 267538942, 264817141, 262098864, 259383095,
    256668804, 253954944, 251240452, 248524217, 245805129, 243082040, 240353745, 237619017,
    234876592, 232125106, 229363188, 226589354, 223802098, 220999774, 218180681, 215342981,
    212484732, 206737552, 204995556, 203212351, 201385352, 199511714, 197588302, 195611645,
    193577882, 191482713, 189321298, 187088195, 184777238, 182381389, 179892568, 177301445,
    174597137, 171766834, 168795331, 165664336, 162351559, 158829432, 155063212, 151008199,
    146605356, 141774235, 136400712, 130314265, 123241443, 114696442, 103662909, 87225877
  ]

/-- Complete 16-bin certified Order-3 `Residual5` Dual LP book for `71.50b` covering `[150..15091]`
(peak `92.702e15 < halfBudget = 137.490e15`, FREE `L_16`, reaching the `scale_joint` ceiling `15091`!). -/
def book7150 : List O3DualBin :=
  [bin7150_00, bin7150_01, bin7150_02, bin7150_03, bin7150_04, bin7150_05, bin7150_06, bin7150_07,
   bin7150_08, bin7150_09, bin7150_10, bin7150_11, bin7150_12, bin7150_13, bin7150_14, bin7150_15]

/-- Full 19-bin certified book covering `[30..15091]` (peak `92.702e15 < halfBudget`). -/
def book7150_30 : List O3DualBin :=
  [bin7150_low0, bin7150_low1, bin7150_low2] ++ book7150

/-- **UNIFIED 24-BIN CERTIFIED BOOK COVERING THE ENTIRE RANGE `[1..15091]` (3,072 STRIPS!):**
Peak `92.702e15 < halfBudget = 137.490e15` (`[1..30]` peaks at `30.427e15`!), eliminating `Aster71`,
`Moss71`, and `Far7000` completely for `71.50b`! -/
def book7150_full : List O3DualBin :=
  [bin7150_u0, bin7150_u1, bin7150_u2, bin7150_u3, bin7150_u4] ++ book7150_30

/-- Original 15-bin subset covering `[150..7276]`. -/
def book7150_7276 : List O3DualBin :=
  [bin7150_00, bin7150_01, bin7150_02, bin7150_03, bin7150_04, bin7150_05, bin7150_06, bin7150_07,
   bin7150_08, bin7150_09, bin7150_10, bin7150_11, bin7150_12, bin7150_13, bin7150_14]

/-- Upper 7-bin subset covering `[1080..7276]` (peak `71.455e15 < halfBudget`). -/
def book7150_core7 : List O3DualBin :=
  [bin7150_08, bin7150_09, bin7150_10, bin7150_11, bin7150_12, bin7150_13, bin7150_14]

/-- Per-bin kernel certificates for all 24 bins (`[1..15091]`, 3,072 strips total!). -/
theorem bin7150_u0_ok : o3BinCheck 177987 bin7150_u0 = true := by decide +kernel
theorem bin7150_u1_ok : o3BinCheck 177987 bin7150_u1 = true := by decide +kernel
theorem bin7150_u2_ok : o3BinCheck 177987 bin7150_u2 = true := by decide +kernel
theorem bin7150_u3_ok : o3BinCheck 177987 bin7150_u3 = true := by decide +kernel
theorem bin7150_u4_ok : o3BinCheck 177987 bin7150_u4 = true := by decide +kernel
theorem bin7150_low0_ok : o3BinCheck 177987 bin7150_low0 = true := by decide +kernel
theorem bin7150_low1_ok : o3BinCheck 177987 bin7150_low1 = true := by decide +kernel
theorem bin7150_low2_ok : o3BinCheck 177987 bin7150_low2 = true := by decide +kernel
theorem bin7150_00_ok : o3BinCheck 177987 bin7150_00 = true := by decide +kernel
theorem bin7150_01_ok : o3BinCheck 177987 bin7150_01 = true := by decide +kernel
theorem bin7150_02_ok : o3BinCheck 177987 bin7150_02 = true := by decide +kernel
theorem bin7150_03_ok : o3BinCheck 177987 bin7150_03 = true := by decide +kernel
theorem bin7150_04_ok : o3BinCheck 177987 bin7150_04 = true := by decide +kernel
theorem bin7150_05_ok : o3BinCheck 177987 bin7150_05 = true := by decide +kernel
theorem bin7150_06_ok : o3BinCheck 177987 bin7150_06 = true := by decide +kernel
theorem bin7150_07_ok : o3BinCheck 177987 bin7150_07 = true := by decide +kernel
theorem bin7150_08_ok : o3BinCheck 177987 bin7150_08 = true := by decide +kernel
theorem bin7150_09_ok : o3BinCheck 177987 bin7150_09 = true := by decide +kernel
theorem bin7150_10_ok : o3BinCheck 177987 bin7150_10 = true := by decide +kernel
theorem bin7150_11_ok : o3BinCheck 177987 bin7150_11 = true := by decide +kernel
theorem bin7150_12_ok : o3BinCheck 177987 bin7150_12 = true := by decide +kernel
theorem bin7150_13_ok : o3BinCheck 177987 bin7150_13 = true := by decide +kernel
theorem bin7150_14_ok : o3BinCheck 177987 bin7150_14 = true := by decide +kernel
theorem bin7150_15_ok : o3BinCheck 177987 bin7150_15 = true := by decide +kernel

/-- **Kernel-Verified `book7150` Dual LP Certificate (ALL 16 bins `[150..15091]` = 2,048 strips!):** -/
theorem book7150_check_ok : checkBook 177987 book7150 = true := by
  simp only [book7150, checkBook, bin7150_00_ok, bin7150_01_ok, bin7150_02_ok, bin7150_03_ok,
    bin7150_04_ok, bin7150_05_ok, bin7150_06_ok, bin7150_07_ok, bin7150_08_ok, bin7150_09_ok,
    bin7150_10_ok, bin7150_11_ok, bin7150_12_ok, bin7150_13_ok, bin7150_14_ok, bin7150_15_ok,
    Bool.and_self]

/-- **Kernel-Verified `book7150_30` Dual LP Certificate (ALL 19 bins `[30..15091]` = 2,432 strips!):** -/
theorem book7150_30_check_ok : checkBook 177987 book7150_30 = true := by
  simp only [book7150_30, List.cons_append, List.nil_append, checkBook, bin7150_low0_ok,
    bin7150_low1_ok, bin7150_low2_ok, book7150_check_ok, Bool.and_self]

/-- **Kernel-Verified `book7150_full` Dual LP Certificate (ALL 24 bins `[1..15091]` = 3,072 strips!):** -/
theorem book7150_full_check_ok : checkBook 177987 book7150_full = true := by
  simp only [book7150_full, List.cons_append, List.nil_append, checkBook, bin7150_u0_ok,
    bin7150_u1_ok, bin7150_u2_ok, bin7150_u3_ok, bin7150_u4_ok, book7150_30_check_ok, Bool.and_self]

theorem book7150_valid : BookValid 177987 book7150 :=
  bookValid_of_checkBook book7150_check_ok

theorem book7150_30_valid : BookValid 177987 book7150_30 :=
  bookValid_of_checkBook book7150_30_check_ok

theorem book7150_full_valid : BookValid 177987 book7150_full :=
  bookValid_of_checkBook book7150_full_check_ok

theorem book7150_7276_valid : BookValid 177987 book7150_7276 :=
  bookValid_of_checkBook (by
    simp only [book7150_7276, checkBook, bin7150_00_ok, bin7150_01_ok, bin7150_02_ok, bin7150_03_ok,
      bin7150_04_ok, bin7150_05_ok, bin7150_06_ok, bin7150_07_ok, bin7150_08_ok, bin7150_09_ok,
      bin7150_10_ok, bin7150_11_ok, bin7150_12_ok, bin7150_13_ok, bin7150_14_ok, Bool.and_self])

theorem book7150_core7_valid : BookValid 177987 book7150_core7 :=
  bookValid_of_checkBook (by
    simp only [book7150_core7, checkBook, bin7150_08_ok, bin7150_09_ok, bin7150_10_ok,
      bin7150_11_ok, bin7150_12_ok, bin7150_13_ok, bin7150_14_ok, Bool.and_self])

/-- **Kernel-Verified Plucker + `SimpleUB` Box Mass Floor Across ALL 16 Bins (`[150..15091]`):** -/
theorem book7150_box_mass_valid : checkBookMass4000 177987 book7150 = true := by
  decide +kernel

/-- **Kernel-Verified Plucker + `SimpleUB` Box Mass Floor Across ALL 19 Bins (`[30..15091]`):** -/
theorem book7150_30_box_mass_valid : checkBookMass4000 177987 book7150_30 = true := by
  decide +kernel

/-- **Kernel-Verified Plucker + `SimpleUB` Box Mass Floor Across ALL 24 Bins (`[1..15091]`):** -/
theorem book7150_full_box_mass_valid : checkBookMass4000 177987 book7150_full = true := by
  decide +kernel

/-- **Full Coverage Proof (`[150..15091]`):**
Every height `h` with `150 ≤ h ≤ 15091` falls inside an explicit certified bin of `book7150`. -/
theorem book7150_covers : BookCovers 150 15091 book7150 := by
  intro h hlo hhi
  by_cases h0 : h ≤ 200
  · exact ⟨bin7150_00, by simp [book7150], by change 150 ≤ h; omega, h0⟩
  by_cases h1 : h ≤ 260
  · exact ⟨bin7150_01, by simp [book7150], by change 200 ≤ h; omega, h1⟩
  by_cases h2 : h ≤ 340
  · exact ⟨bin7150_02, by simp [book7150], by change 260 ≤ h; omega, h2⟩
  by_cases h3 : h ≤ 440
  · exact ⟨bin7150_03, by simp [book7150], by change 340 ≤ h; omega, h3⟩
  by_cases h4 : h ≤ 560
  · exact ⟨bin7150_04, by simp [book7150], by change 440 ≤ h; omega, h4⟩
  by_cases h5 : h ≤ 720
  · exact ⟨bin7150_05, by simp [book7150], by change 560 ≤ h; omega, h5⟩
  by_cases h6 : h ≤ 900
  · exact ⟨bin7150_06, by simp [book7150], by change 720 ≤ h; omega, h6⟩
  by_cases h7 : h ≤ 1080
  · exact ⟨bin7150_07, by simp [book7150], by change 900 ≤ h; omega, h7⟩
  by_cases h8 : h ≤ 1240
  · exact ⟨bin7150_08, by simp [book7150], by change 1080 ≤ h; omega, h8⟩
  by_cases h9 : h ≤ 1440
  · exact ⟨bin7150_09, by simp [book7150], by change 1240 ≤ h; omega, h9⟩
  by_cases h10 : h ≤ 1700
  · exact ⟨bin7150_10, by simp [book7150], by change 1440 ≤ h; omega, h10⟩
  by_cases h11 : h ≤ 2050
  · exact ⟨bin7150_11, by simp [book7150], by change 1700 ≤ h; omega, h11⟩
  by_cases h12 : h ≤ 2600
  · exact ⟨bin7150_12, by simp [book7150], by change 2050 ≤ h; omega, h12⟩
  by_cases h13 : h ≤ 3600
  · exact ⟨bin7150_13, by simp [book7150], by change 2600 ≤ h; omega, h13⟩
  by_cases h14 : h ≤ 7276
  · exact ⟨bin7150_14, by simp [book7150], by change 3600 ≤ h; omega, h14⟩
  exact ⟨bin7150_15, by simp [book7150], by change 7276 ≤ h; omega, hhi⟩

/-- **Full Coverage Proof (`[30..15091]`):** -/
theorem book7150_30_covers : BookCovers 30 15091 book7150_30 := by
  intro h hlo hhi
  by_cases hl0 : h ≤ 60
  · exact ⟨bin7150_low0, by simp [book7150_30], by change 30 ≤ h; omega, hl0⟩
  by_cases hl1 : h ≤ 100
  · exact ⟨bin7150_low1, by simp [book7150_30], by change 60 ≤ h; omega, hl1⟩
  by_cases hl2 : h ≤ 150
  · exact ⟨bin7150_low2, by simp [book7150_30], by change 100 ≤ h; omega, hl2⟩
  obtain ⟨b, hb, h1, h2⟩ := book7150_covers h (by omega) hhi
  exact ⟨b, List.mem_append_right _ hb, h1, h2⟩

/-- **COMPLETE COVERAGE PROOF (`[1..15091]`):**
Every positive height `h ∈ [1..15091]` falls inside an explicit certified bin of `book7150_full`! -/
theorem book7150_full_covers : BookCovers 1 15091 book7150_full := by
  intro h hlo hhi
  by_cases hu0 : h ≤ 2
  · exact ⟨bin7150_u0, by simp [book7150_full], by change 1 ≤ h; omega, hu0⟩
  by_cases hu1 : h ≤ 4
  · exact ⟨bin7150_u1, by simp [book7150_full], by change 2 ≤ h; omega, hu1⟩
  by_cases hu2 : h ≤ 8
  · exact ⟨bin7150_u2, by simp [book7150_full], by change 4 ≤ h; omega, hu2⟩
  by_cases hu3 : h ≤ 15
  · exact ⟨bin7150_u3, by simp [book7150_full], by change 8 ≤ h; omega, hu3⟩
  by_cases hu4 : h ≤ 30
  · exact ⟨bin7150_u4, by simp [book7150_full], by change 15 ≤ h; omega, hu4⟩
  obtain ⟨b, hb, h1, h2⟩ := book7150_30_covers h (by omega) hhi
  exact ⟨b, List.mem_append_right _ hb, h1, h2⟩

/-- **Upper-7 Coverage Proof (`[1080..7276]`):** -/
theorem book7150_core7_covers : BookCovers 1080 7276 book7150_core7 := by
  intro h hlo hhi
  by_cases h8 : h ≤ 1240
  · exact ⟨bin7150_08, by simp [book7150_core7], by change 1080 ≤ h; omega, h8⟩
  by_cases h9 : h ≤ 1440
  · exact ⟨bin7150_09, by simp [book7150_core7], by change 1240 ≤ h; omega, h9⟩
  by_cases h10 : h ≤ 1700
  · exact ⟨bin7150_10, by simp [book7150_core7], by change 1440 ≤ h; omega, h10⟩
  by_cases h11 : h ≤ 2050
  · exact ⟨bin7150_11, by simp [book7150_core7], by change 1700 ≤ h; omega, h11⟩
  by_cases h12 : h ≤ 2600
  · exact ⟨bin7150_12, by simp [book7150_core7], by change 2050 ≤ h; omega, h12⟩
  by_cases h13 : h ≤ 3600
  · exact ⟨bin7150_13, by simp [book7150_core7], by change 2600 ≤ h; omega, h13⟩
  exact ⟨bin7150_14, by simp [book7150_core7], by change 3600 ≤ h; omega, hhi⟩

/-- **One-Step `book7150` Bin Dispatch (`[150..15091]`):**
For every `h ∈ [150..15091]`, supplies the certified bin `b ∈ book7150` covering `h` along with its
verified `o3BinCheck`, Frobenius safety `ScaleValid`, and `< halfBudget` cap! -/
theorem book7150_dispatch {h : ℕ} (hlo : 150 ≤ h) (hhi : h ≤ 15091) :
    ∃ b ∈ book7150,
      b.hLo ≤ h ∧ h ≤ b.hHi ∧
      o3BinCheck 177987 b = true ∧
      ScaleValid b.S_opt 177987 b.hHi b.D b.w ∧
      b.totCapE12 * 1000000000000 < halfBudget := by
  obtain ⟨b, hb, h1, h2⟩ := book7150_covers h hlo hhi
  have hc := book7150_valid b hb
  exact ⟨b, hb, h1, h2, hc, o3BinCheck_scaleValid hc, o3BinCheck_totCap_lt_halfBudget hc⟩

/-- **One-Step `book7150_30` Bin Dispatch (`[30..15091]`):** -/
theorem book7150_30_dispatch {h : ℕ} (hlo : 30 ≤ h) (hhi : h ≤ 15091) :
    ∃ b ∈ book7150_30,
      b.hLo ≤ h ∧ h ≤ b.hHi ∧
      o3BinCheck 177987 b = true ∧
      ScaleValid b.S_opt 177987 b.hHi b.D b.w ∧
      b.totCapE12 * 1000000000000 < halfBudget := by
  obtain ⟨b, hb, h1, h2⟩ := book7150_30_covers h hlo hhi
  have hc := book7150_30_valid b hb
  exact ⟨b, hb, h1, h2, hc, o3BinCheck_scaleValid hc, o3BinCheck_totCap_lt_halfBudget hc⟩

/-- **One-Step UNIFIED `book7150_full` Bin Dispatch (`[1..15091]`, ALL 24 BINS):** -/
theorem book7150_full_dispatch {h : ℕ} (hlo : 1 ≤ h) (hhi : h ≤ 15091) :
    ∃ b ∈ book7150_full,
      b.hLo ≤ h ∧ h ≤ b.hHi ∧
      o3BinCheck 177987 b = true ∧
      ScaleValid b.S_opt 177987 b.hHi b.D b.w ∧
      b.totCapE12 * 1000000000000 < halfBudget := by
  obtain ⟨b, hb, h1, h2⟩ := book7150_full_covers h hlo hhi
  have hc := book7150_full_valid b hb
  exact ⟨b, hb, h1, h2, hc, o3BinCheck_scaleValid hc, o3BinCheck_totCap_lt_halfBudget hc⟩

end Order3.O3DualBooks
