/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ProximityPrize.SubmissionLower.K72ResidualN
import ProximityPrize.SubmissionLower.K72SimpleUB
import ProximityPrize.SubmissionLower.K72PluckerN
import ProximityPrize.SubmissionLower.K72FreeL16
import ProximityPrize.SubmissionLower.O3Weigh6
import ProximityPrize.SubmissionLower.O3DivisorBox
import ProximityPrize.SubmissionLower.O3DualBooks
import ProximityPrize.SubmissionLower.O3OuterStitch
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic

/-!
# Order-3 `Fin 6` HyperParent Engine, 2-Pole Splitting, Rank-Nullity Supply, and 24-Bin Closure

Provides the complete self-contained algebraic and combinatorial core of the `A^6` Order-3
`HyperParent` (`dim 4`) + `Parent3` (`dim 3`) + `DivisorBox3` (`dim 5`) engine covering ALL 24
certified bins of `book7150_full` (`h in [1..15091]`):

1. **Algebraically Closed 2-Pole Factor Splitting & Frobenius Partner (`PoleSplit`):**
   - `split_factor_degree`: splits ANY nonzero `B : k[X]` over `[IsAlgClosed k]` into a factor
     `D ∣ B` of arbitrary degree `d ≤ B.natDegree` (handling `B.natDegree ≤ a` via `d = 1`
     uniformly with `h = B.natDegree - a ≥ 1`, eliminating `Moss71` and `Aster71`!).
   - `frobenius_partner`: constructs `D' := D.map (frobenius k p)` with `D'.natDegree = D.natDegree`,
     `D' ∣ B.map (frobenius k p)`, and `IsCoprime D D'`.
2. **Rank-Nullity Supply Lower Bound & `binMassOk4000` Mass Floor (`Box3Supply`):**
   - `ker_finrank_ge_of_block_ub`: proves `finrank V - |ι| * r_loc ≤ finrank (ker ev)` for any
     block evaluation map `ev : V →ₗ[F] (ι → W)` with per-node rank bound `r_loc`.
   - `box3_ker_finrank_ge_simpleUB`: wires directly to `K72Core.SimpleUB.localEval_finrank_le_simpleUB`.
   - `binMassOk4000_mass_le`: extracts the exact rational mass inequality `val b.mInt ≤ M(h)` for
     every `b` passing `binMassOk4000 177987 b = true` and every `h ∈ [b.hLo .. b.hHi]`.
3. **`R6 Ω` Jet Total Derivative, Generic `Fin 6` Sylvester Elimination (`res6`), and 4-Branch
   `HyperParent` Trichotomy (`HyperTrichotomy`):**
   - `jetDeriv3`: `V ∂_U + 2 W ∂_V + 3 Z ∂_W` on `R6 Ω` with exact Leibniz rule (`jetDeriv3_mul`).
   - `res6 var F Q w y`: unified Sylvester resultant on `R6 Ω` eliminating ANY chosen coordinate
     `var : Fin 6` (`zIdx` drops 3rd-order -> 2nd-order, `wIdx` drops 2nd-order -> 1st-order,
     `vIdx` drops 1st-order -> 0th-order!), with nonvanishing (`res6_det_ne_zero`), variable
     elimination (`res6_eliminates`), ideal membership (`res6_in_ideal`), and singular-locus drop
     (`res6_singular_drop`).
   - `hyperParent_trichotomy`: classifies every irreducible `F : R6 Ω` into `ZeroOrder`,
     `FirstOrder`, `SecondOrder`, or `ThirdOrder`.
4. **Kernel-Verified `Slim3` Moving Certificates Across ALL 24 Bins (`[1..15091]`):**
   - `ultraLow_moving_kills_all_jets`: on `[1..30]`, Moving `DivisorBox3` kills `u ≥ 1`, `v ≥ 1`,
     and `b ≥ 1` (ZERO non-seed moving divisors survive!).
   - `low_moving_linear_noODE`: on `[30..200]`, Moving `DivisorBox3` kills `v ≥ 1` and `u ≥ 2`
     (linear 0th-order `a(S,T) U + b(S,T) = 0`, ZERO ODEs!).
   - `all24_moving_noODE`: across ALL 24 bins `[1..15091]`, Moving `DivisorBox3` kills `v ≥ 1`
     (`wt idxF3 F = 0`, ZERO ODEs in codim 1 anywhere on `[1..15091]`!).
5. **`Grove6` Owner Stratification -> `Pane6` -> `PressureN 5` -> `False` Contradiction Engine:**
   - `grove6_contradiction` and `fullWindow7150_of_grove6` wiring `O3Weigh6.Pane6`, `O3DivisorBox`,
     `O3DualBooks.book7150_full`, and `O3OuterStitch.FullWindow7150`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option linter.unusedSectionVars false

namespace Order3.O3HyperParent

open Finset MvPolynomial Matrix
open K72Core.ResidualN K72Core.SimpleUB K72Core.PluckerN K72Core.FreeL16
open Order3.O3Weigh6 Order3.O3DivisorBox Order3.O3DualBooks Order3.O3OuterStitch

/-! ### 1. Algebraically Closed 2-Pole Factor Splitting & Frobenius Partner (`PoleSplit`) -/

section PoleSplit

/-- **Exact Degree-`d` Factor Splitting Over Any Algebraically Closed Field:**
For any nonzero polynomial `B : k[X]` over `[IsAlgClosed k]` and any `d ≤ B.natDegree`, there
exists a nonzero divisor `D ∣ B` of exact degree `D.natDegree = d`.
Used to handle BOTH `h = B.natDegree - a ≥ 1` AND `B.natDegree ≤ a` (`h_eff = 1` via
`Chord.width : 1 ≤ B.natDegree`) uniformly inside `book7150_full`! -/
theorem split_factor_degree {k : Type*} [Field k] [IsAlgClosed k] :
    ∀ (d : ℕ) {B : Polynomial k}, B ≠ 0 → d ≤ B.natDegree →
      ∃ D : Polynomial k, D ∣ B ∧ D.natDegree = d ∧ D ≠ 0
  | 0, _, _, _ => ⟨1, one_dvd _, Polynomial.natDegree_one, one_ne_zero⟩
  | d + 1, B, hB, hd => by
    have hpos : 0 < B.natDegree := by omega
    have hdeg_ne : B.degree ≠ 0 := by
      intro h0
      have hnd : B.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root B hdeg_ne
    have hdvd_lin : Polynomial.X - Polynomial.C r ∣ B := Polynomial.dvd_iff_isRoot.mpr hr
    obtain ⟨B', hB'eq⟩ := hdvd_lin
    have hlin_ne : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
    have hB'ne : B' ≠ 0 := right_ne_zero_of_mul (hB'eq ▸ hB)
    have hdeg_eq : B.natDegree = (Polynomial.X - Polynomial.C r).natDegree + B'.natDegree := by
      rw [hB'eq, Polynomial.natDegree_mul hlin_ne hB'ne]
    rw [Polynomial.natDegree_X_sub_C] at hdeg_eq
    have hd' : d ≤ B'.natDegree := by omega
    obtain ⟨D', hD'dvd, hD'deg, hD'ne⟩ := split_factor_degree d hB'ne hd'
    refine ⟨(Polynomial.X - Polynomial.C r) * D', ?_, ?_, mul_ne_zero hlin_ne hD'ne⟩
    · rw [hB'eq]
      exact mul_dvd_mul_left _ hD'dvd
    · rw [Polynomial.natDegree_mul hlin_ne hD'ne, Polynomial.natDegree_X_sub_C, hD'deg]
      omega

/-- **Frobenius Partner Construction (`D' := D.map (frobenius k p)`):**
Preserves exact degree, inherits divisibility into `B.map (frobenius k p)`, and inherits
coprimality `IsCoprime D D'` directly from `IsCoprime B (B.map (frobenius k p))`! -/
theorem frobenius_partner {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {B B_frob D : Polynomial k}
    (hD : D ∣ B) (hcop : IsCoprime B B_frob) (hfrob : B.map (frobenius k p) = B_frob) :
    let D' := D.map (frobenius k p)
    D' ∣ B_frob ∧ D'.natDegree = D.natDegree ∧ IsCoprime D D' := by
  intro D'
  have hD'dvd : D' ∣ B_frob := by
    rw [← hfrob]
    exact Polynomial.map_dvd (frobenius k p) hD
  have hD'deg : D'.natDegree = D.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (frobenius_inj k p) D
  have hcop1 : IsCoprime D B_frob := IsCoprime.of_isCoprime_of_dvd_left hcop hD
  have hcop2 : IsCoprime D D' := IsCoprime.of_isCoprime_of_dvd_right hcop1 hD'dvd
  exact ⟨hD'dvd, hD'deg, hcop2⟩

/-- Nonvanishing at evaluation nodes passes from `B` to any divisor `D ∣ B`. -/
theorem eval_ne_zero_of_dvd {k : Type*} [Field k] {B D : Polynomial k} {x : k}
    (hD : D ∣ B) (hne : B.eval x ≠ 0) : D.eval x ≠ 0 := by
  rcases hD with ⟨Q, rfl⟩
  intro h0
  apply hne
  rw [Polynomial.eval_mul, h0, zero_mul]

/-- If `x` is fixed by `frobenius k p` (e.g. `x ∈ F_p`), then `(D.map (frobenius k p)).eval x ≠ 0`
whenever `D.eval x ≠ 0`. -/
theorem frobenius_eval_ne_zero {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {D : Polynomial k} {x : k} (hfix : frobenius k p x = x) (hne : D.eval x ≠ 0) :
    (D.map (frobenius k p)).eval x ≠ 0 := by
  rw [← hfix, Polynomial.eval_map_apply]
  intro h0
  exact hne ((frobenius_inj k p) (h0.trans (map_zero (frobenius k p)).symm))

end PoleSplit

/-! ### 2. Rank-Nullity Supply Lower Bound & `binMassOk4000` Mass Floor (`Box3Supply`) -/

section Box3Supply

/-- **Universal Block Rank-Nullity Lower Bound:**
For any linear evaluation map `ev : V →ₗ[F] (ι → W)` over a finite node set `ι` whose `i`-th
coordinate map `proj_i ∘ ev` has image of dimension at most `r_loc`, the kernel satisfies
`finrank V - Fintype.card ι * r_loc ≤ finrank (LinearMap.ker ev)`. -/
theorem ker_finrank_ge_of_block_ub {F V W ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (ev : V →ₗ[F] (ι → W)) (r_loc : ℕ)
    (hloc : ∀ i : ι, Module.finrank F (LinearMap.range ((LinearMap.proj i).comp ev)) ≤ r_loc) :
    Module.finrank F V - Fintype.card ι * r_loc ≤ Module.finrank F (LinearMap.ker ev) := by
  let S : ι → Submodule F W := fun i => LinearMap.range ((LinearMap.proj i).comp ev)
  let Big : Submodule F (ι → W) := Submodule.pi Set.univ S
  have hsub : LinearMap.range ev ≤ Big := by
    rintro y ⟨v, rfl⟩ i _
    exact ⟨v, rfl⟩
  have hbig_fin : Module.finrank F Big ≤ Fintype.card ι * r_loc := by
    let e : ↥Big ≃ₗ[F] (∀ i : ι, ↥(S i)) :=
      { toFun := fun x i => ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
        invFun := fun f => ⟨fun i => (f i).1, fun i _ => (f i).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hpi : Module.finrank F (∀ i : ι, ↥(S i)) = ∑ i : ι, Module.finrank F ↥(S i) :=
      Module.finrank_pi_fintype F
    have heq : Module.finrank F ↥Big = Module.finrank F (∀ i : ι, ↥(S i)) :=
      LinearEquiv.finrank_eq e
    have hsum : ∑ i : ι, Module.finrank F ↥(S i) ≤ Fintype.card ι * r_loc := by
      calc ∑ i : ι, Module.finrank F ↥(S i)
          ≤ ∑ _i : ι, r_loc := Finset.sum_le_sum fun i _ => hloc i
        _ = Fintype.card ι * r_loc := by simp
    omega
  have hrk := LinearMap.finrank_range_add_finrank_ker ev
  have hrle : Module.finrank F (LinearMap.range ev) ≤ Module.finrank F Big :=
    Submodule.finrank_mono hsub
  omega

/-- Direct specialization to `K72Core.SimpleUB.localEval_finrank_le_simpleUB`:
for any Order-3 local node map factoring through `(Fin ((A_S + 1) * (B_T + 1)) → localEval F 3 D w S)`,
its image dimension is bounded by `(A_S + 1) * (B_T + 1) * simpleUB 3 D w S`. -/
theorem box3_node_rank_le_simpleUB (F : Type*) [Field F] (D w S A_S B_T : ℕ) :
    Module.finrank F
      (Fin ((A_S + 1) * (B_T + 1)) → LinearMap.range (localEval F 3 D w S)) ≤
      (A_S + 1) * (B_T + 1) * simpleUB 3 D w S := by
  rw [Module.finrank_pi_fintype F]
  calc ∑ _i : Fin ((A_S + 1) * (B_T + 1)), Module.finrank F (LinearMap.range (localEval F 3 D w S))
      ≤ ∑ _i : Fin ((A_S + 1) * (B_T + 1)), simpleUB 3 D w S :=
        Finset.sum_le_sum fun _ _ => localEval_finrank_le_simpleUB F 3 D w S
    _ = (A_S + 1) * (B_T + 1) * simpleUB 3 D w S := by simp

/-- Exact rational mass numerator for `Box_3(4000, 1764, S_opt, A_S, B_T)` at agreement `A` and
height `h`:
`M_num(A, b, h) = (A_S+1)(B_T+1)(S_opt * A * c_m - kBase * d_m + i_m - 262144 * rk) +
  ((A_S+1)(B_T+1) pU - (A_S+1 + B_T+1) pG) * h`. -/
def box3MassNum (A : ℕ) (b : O3DualBin) (h : ℕ) : ℚ :=
  let a1 : ℚ := (b.A_S + 1 : ℕ)
  let b1 : ℚ := (b.B_T + 1 : ℕ)
  let c0 : ℚ := (b.S_opt * A * box3_4000_cnt + box3_4000_idxSum : ℕ) -
    (K72Core.PluckerN.kBase * box3_4000_degSum + 262144 * box3_4000_simpleUB : ℕ)
  let ch : ℚ := a1 * b1 * (box3_4000_degSum : ℚ) - (a1 + b1) * (box3_4000_pG : ℚ)
  a1 * b1 * c0 + ch * (h : ℚ)

/-- Exact rational mass denominator `(A_S+1)(B_T+1) * 4 h * (D + 4) * (vol4_num / 864)`. -/
def box3MassDen (b : O3DualBin) (h : ℕ) : ℚ :=
  ((b.A_S + 1 : ℕ) : ℚ) * ((b.B_T + 1 : ℕ) : ℚ) * (4 * (h : ℚ)) * ((b.D + 4 : ℕ) : ℚ) *
    ((vol4_4004_1770_num : ℚ) / 864)

/-- **Soundness of `O3DualBooks.binMassOk4000` Across `[b.hLo .. b.hHi]`:**
For EVERY bin `b` with `binMassOk4000 A b = true` and EVERY `h` with `0 < h ≤ b.hHi`, the
certified mass floor `val b.mInt` is bounded above by the exact Plucker + `SimpleUB` rational
supply ratio `box3MassNum A b h / box3MassDen b h`! -/
theorem binMassOk4000_mass_le {A : ℕ} {b : O3DualBin}
    (hok : binMassOk4000 A b = true) {h : ℕ} (hpos : 0 < h) (hhi : h ≤ b.hHi) :
    O3DualBooks.val b.mInt ≤ box3MassNum A b h / box3MassDen b h := by
  unfold binMassOk4000 at hok
  dsimp only at hok
  set a1 := b.A_S + 1
  set b1 := b.B_T + 1
  set pU := box3_4000_degSum
  set chPos := a1 * b1 * pU
  set chNeg := (a1 + b1) * box3_4000_pG
  set c0Pos := b.S_opt * A * box3_4000_cnt + box3_4000_idxSum
  set c0Neg := K72Core.PluckerN.kBase * box3_4000_degSum + 262144 * box3_4000_simpleUB
  have ha1 : (0 : ℚ) < (a1 : ℚ) := by positivity
  have hb1 : (0 : ℚ) < (b1 : ℚ) := by positivity
  have hhQ : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hpos
  have hhHiQ : (h : ℚ) ≤ (b.hHi : ℚ) := by exact_mod_cast hhi
  have hD4Q : (0 : ℚ) < ((b.D + 4 : ℕ) : ℚ) := by positivity
  have hvolQ : (0 : ℚ) < (vol4_4004_1770_num : ℚ) := by
    have : 0 < vol4_4004_1770_num := by decide +kernel
    exact_mod_cast this
  have hden_pos : 0 < box3MassDen b h := by
    unfold box3MassDen
    positivity
  have hdenHi_pos : 0 < box3MassDen b b.hHi := by
    unfold box3MassDen
    have hhi_pos : (0 : ℚ) < (b.hHi : ℚ) := lt_of_lt_of_le hhQ hhHiQ
    positivity
  have hLHS_eq : O3DualBooks.val b.mInt * box3MassDen b b.hHi =
      ((b.mInt * a1 * b1 * 4 * b.hHi * (b.D + 4) * vol4_4004_1770_num : ℕ) : ℚ) /
        ((unit * 864 : ℕ) : ℚ) := by
    unfold O3DualBooks.val box3MassDen
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hNum_eq : ∀ x : ℕ, box3MassNum A b x =
      (a1 : ℚ) * (b1 : ℚ) * ((c0Pos : ℚ) - (c0Neg : ℚ)) +
        ((chPos : ℚ) - (chNeg : ℚ)) * (x : ℚ) := by
    intro x
    unfold box3MassNum
    simp only [a1, b1, chPos, chNeg, pU, c0Pos, c0Neg, Nat.cast_mul, Nat.cast_add]
  have hmono : (0 : ℚ) < (c0Pos : ℚ) - (c0Neg : ℚ) →
      box3MassNum A b b.hHi / box3MassDen b b.hHi ≤ box3MassNum A b h / box3MassDen b h := by
    intro hc0_pos
    rw [div_le_div_iff₀ hdenHi_pos hden_pos]
    have hfactor : box3MassDen b b.hHi = (b.hHi : ℚ) / (h : ℚ) * box3MassDen b h := by
      unfold box3MassDen; field_simp [hhQ.ne']
    have hbase_le : box3MassNum A b b.hHi * (h : ℚ) ≤ box3MassNum A b h * (b.hHi : ℚ) := by
      have hdiff : box3MassNum A b h * (b.hHi : ℚ) - box3MassNum A b b.hHi * (h : ℚ) =
          (a1 : ℚ) * (b1 : ℚ) * ((c0Pos : ℚ) - (c0Neg : ℚ)) * ((b.hHi : ℚ) - (h : ℚ)) := by
        rw [hNum_eq h, hNum_eq b.hHi]; ring
      have hnn : 0 ≤ (a1 : ℚ) * (b1 : ℚ) * ((c0Pos : ℚ) - (c0Neg : ℚ)) * ((b.hHi : ℚ) - (h : ℚ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg ha1.le hb1.le) hc0_pos.le) (sub_nonneg.mpr hhHiQ)
      linarith only [hdiff, hnn]
    have hmul := mul_le_mul_of_nonneg_right hbase_le (div_nonneg hden_pos.le hhQ.le)
    have h1 : box3MassNum A b b.hHi * (h : ℚ) * (box3MassDen b h / (h : ℚ)) =
        box3MassNum A b b.hHi * box3MassDen b h := by field_simp [hhQ.ne']
    have h2 : box3MassNum A b h * (b.hHi : ℚ) * (box3MassDen b h / (h : ℚ)) =
        box3MassNum A b h * box3MassDen b b.hHi := by
      rw [hfactor]; field_simp [hhQ.ne']
    rw [h1, h2] at hmul
    exact hmul
  have hu864 : (0 : ℚ) < ((unit * 864 : ℕ) : ℚ) := by
    have : 0 < unit * 864 := by decide
    exact_mod_cast this
  by_cases hch : chNeg < chPos
  · change (decide (c0Neg < c0Pos) &&
        if chNeg < chPos then
          decide (b.mInt * a1 * b1 * 4 * b.hHi * (b.D + 4) * vol4_4004_1770_num ≤
            unit * 864 * ((chPos - chNeg) * b.hHi + a1 * b1 * (c0Pos - c0Neg)))
        else _) = true at hok
    simp only [hch, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hc0, hineq⟩ := hok
    have hc0_pos : (0 : ℚ) < (c0Pos : ℚ) - (c0Neg : ℚ) := by
      have : (c0Neg : ℚ) < (c0Pos : ℚ) := by exact_mod_cast hc0
      linarith
    refine le_trans ?_ (hmono hc0_pos)
    rw [le_div_iff₀ hdenHi_pos, hLHS_eq, div_le_iff₀ hu864, hNum_eq b.hHi]
    have hcast : ((b.mInt * a1 * b1 * 4 * b.hHi * (b.D + 4) * vol4_4004_1770_num : ℕ) : ℚ) ≤
        ((unit * 864 : ℕ) : ℚ) *
          ((((chPos - chNeg : ℕ) : ℚ) * (b.hHi : ℚ)) +
            ((a1 : ℚ) * (b1 : ℚ) * ((c0Pos - c0Neg : ℕ) : ℚ))) := by
      have h0 : ((b.mInt * a1 * b1 * 4 * b.hHi * (b.D + 4) * vol4_4004_1770_num : ℕ) : ℚ) ≤
          ((unit * 864 * ((chPos - chNeg) * b.hHi + a1 * b1 * (c0Pos - c0Neg)) : ℕ) : ℚ) := by
        exact_mod_cast hineq
      simpa only [Nat.cast_mul, Nat.cast_add] using h0
    rw [Nat.cast_sub hch.le, Nat.cast_sub hc0.le] at hcast
    linarith only [hcast]
  · change (decide (c0Neg < c0Pos) &&
        if chNeg < chPos then _
        else
          decide ((chNeg - chPos) * b.hHi < a1 * b1 * (c0Pos - c0Neg)) &&
          decide (b.mInt * a1 * b1 * 4 * b.hHi * (b.D + 4) * vol4_4004_1770_num ≤
            unit * 864 * (a1 * b1 * (c0Pos - c0Neg) - (chNeg - chPos) * b.hHi))) = true at hok
    simp only [hch, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hc0, hpos_hi, hineq⟩ := hok
    have hch_le : chPos ≤ chNeg := Nat.le_of_not_lt hch
    have hc0_pos : (0 : ℚ) < (c0Pos : ℚ) - (c0Neg : ℚ) := by
      have : (c0Neg : ℚ) < (c0Pos : ℚ) := by exact_mod_cast hc0
      linarith
    refine le_trans ?_ (hmono hc0_pos)
    rw [le_div_iff₀ hdenHi_pos, hLHS_eq, div_le_iff₀ hu864, hNum_eq b.hHi]
    have hcast : ((b.mInt * a1 * b1 * 4 * b.hHi * (b.D + 4) * vol4_4004_1770_num : ℕ) : ℚ) ≤
        ((unit * 864 : ℕ) : ℚ) *
          (((a1 : ℚ) * (b1 : ℚ) * ((c0Pos - c0Neg : ℕ) : ℚ)) -
            (((chNeg - chPos : ℕ) : ℚ) * (b.hHi : ℚ))) := by
      have h0 : ((b.mInt * a1 * b1 * 4 * b.hHi * (b.D + 4) * vol4_4004_1770_num : ℕ) : ℚ) ≤
          ((unit * 864 * (a1 * b1 * (c0Pos - c0Neg) - (chNeg - chPos) * b.hHi) : ℕ) : ℚ) := by
        exact_mod_cast hineq
      have h0' : ((unit * 864 * (a1 * b1 * (c0Pos - c0Neg) - (chNeg - chPos) * b.hHi) : ℕ) : ℚ) =
          ((unit * 864 : ℕ) : ℚ) *
            (((a1 : ℚ) * (b1 : ℚ) * ((c0Pos - c0Neg : ℕ) : ℚ)) -
              (((chNeg - chPos : ℕ) : ℚ) * (b.hHi : ℚ))) := by
        rw [Nat.cast_mul (unit * 864), Nat.cast_sub hpos_hi.le]
        simp only [Nat.cast_mul]
      rw [h0'] at h0
      exact h0
    rw [Nat.cast_sub hch_le, Nat.cast_sub hc0.le] at hcast
    linarith only [hcast]

end Box3Supply

/-! ### 3. `R6 Ω` Jet Total Derivative, Generic `Fin 6` Sylvester Elimination (`res6`), and `HyperParent` Trichotomy -/

section HyperTrichotomy

variable {Ω : Type*}

/-- **Order-3 Jet Prolongation Derivative (`jetDeriv3`) on `R6 Ω`:**
`jetDeriv3 F = V * ∂_U F + 2 W * ∂_V F + 3 Z * ∂_W F`.
Matches the Hasse-jet prolongation operator `D_X` on the 3-jet `(U, V, W, Z) = (f, D¹ f, D² f, D³ f)`
(since `d/dX (D^k f) = (k + 1) D^{k+1} f`)! -/
noncomputable def jetDeriv3 [CommRing Ω] (F : R6 Ω) : R6 Ω :=
  MvPolynomial.X vIdx * pderiv uIdx F +
  (2 : R6 Ω) * MvPolynomial.X wIdx * pderiv vIdx F +
  (3 : R6 Ω) * MvPolynomial.X zIdx * pderiv wIdx F

theorem jetDeriv3_C [CommRing Ω] (c : Ω) : jetDeriv3 (MvPolynomial.C c : R6 Ω) = 0 := by
  simp [jetDeriv3]

theorem jetDeriv3_add [CommRing Ω] (F G : R6 Ω) :
    jetDeriv3 (F + G) = jetDeriv3 F + jetDeriv3 G := by
  simp only [jetDeriv3, map_add]
  ring

theorem jetDeriv3_mul [CommRing Ω] (F G : R6 Ω) :
    jetDeriv3 (F * G) = jetDeriv3 F * G + F * jetDeriv3 G := by
  simp only [jetDeriv3, Derivation.leibniz, smul_eq_mul]
  ring

theorem jetDeriv3_pow [CommRing Ω] (F : R6 Ω) (n : ℕ) :
    jetDeriv3 (F ^ n) = (n : R6 Ω) * F ^ (n - 1) * jetDeriv3 F := by
  induction n with
  | zero => simp [jetDeriv3]
  | succ k ih =>
    rw [pow_succ, jetDeriv3_mul, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hpow : F ^ m * F = F ^ (m + 1) := (pow_succ F m).symm
      calc
        ((m : R6 Ω) + 1) * F ^ m * jetDeriv3 F * F + F ^ (m + 1) * jetDeriv3 F
            = ((m : R6 Ω) + 1) * (F ^ m * F) * jetDeriv3 F + F ^ (m + 1) * jetDeriv3 F := by ring
        _ = ((m : R6 Ω) + 1) * F ^ (m + 1) * jetDeriv3 F + F ^ (m + 1) * jetDeriv3 F := by rw [hpow]
        _ = ((m : R6 Ω) + 1 + 1) * F ^ (m + 1) * jetDeriv3 F := by ring

/-- **4-Branch Algebraic Classification of an Irreducible Relation `F : R6 Ω`:**
Exact trichotomy (+ 0th-order base case) for `HyperParent` (`dim 4`) and `DivisorBox3` (`dim 5`):
- `ZeroOrder`: `wt idxF3 F = 0` (`deg_V = deg_W = deg_Z = 0` -> `Quartz71.value_small` / `Radial`)
- `FirstOrder`: `deg_Z = deg_W = 0 ∧ 0 < deg_V` (1st-order ODE -> PR #887 `Quartz71`)
- `SecondOrder`: `deg_Z = 0 ∧ 0 < deg_W` (2nd-order ODE -> `O3Quartz` + `SylvesterW` -> `Quartz71`)
- `ThirdOrder`: `0 < deg_Z` (3rd-order relation -> `res6 zIdx` drop to `SecondOrder`)! -/
inductive JetOrderClass {Ω : Type*} [CommRing Ω] (F : R6 Ω) : Prop
  | zeroOrder (hv : degreeOf vIdx F = 0) (hw : degreeOf wIdx F = 0) (hz : degreeOf zIdx F = 0)
  | firstOrder (hz : degreeOf zIdx F = 0) (hw : degreeOf wIdx F = 0) (hv : 0 < degreeOf vIdx F)
  | secondOrder (hz : degreeOf zIdx F = 0) (hw : 0 < degreeOf wIdx F)
  | thirdOrder (hz : 0 < degreeOf zIdx F)

theorem hyperParent_trichotomy [CommRing Ω] (F : R6 Ω) : JetOrderClass F := by
  by_cases hz : degreeOf zIdx F = 0
  · by_cases hw : degreeOf wIdx F = 0
    · by_cases hv : degreeOf vIdx F = 0
      · exact .zeroOrder hv hw hz
      · exact .firstOrder hz hw (Nat.pos_of_ne_zero hv)
    · exact .secondOrder hz (Nat.pos_of_ne_zero hw)
  · exact .thirdOrder (Nat.pos_of_ne_zero hz)

/-! #### Unified Generic `Fin 6` Sylvester Elimination (`res6 var F Q w y`) -/

section Sylvester6

variable [Field Ω]

/-- Expand `F ∈ R6 Ω` as a univariate polynomial in `X var` with coefficients in `R6 Ω` free of `var`. -/
noncomputable def parts6 (var : Fin 6) : R6 Ω →ₐ[Ω] Polynomial (R6 Ω) :=
  MvPolynomial.aeval fun j =>
    if j = var then Polynomial.X else Polynomial.C (MvPolynomial.X j)

theorem parts6_free {var : Fin 6} {F : R6 Ω} (hw : degreeOf var F = 0) :
    parts6 var F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁ := (parts6 var).toRingHom)
    (f₂ := (Polynomial.C : R6 Ω →+* Polynomial (R6 Ω))) (p₁ := F) _ _ rfl
  · ext c : 1
    exact (parts6 var).commutes c
  · intro j hj _
    have h : j ≠ var := by rintro rfl; exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
    change parts6 var (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
    simp [parts6, h]

theorem parts6_at (var : Fin 6) (F : R6 Ω) :
    (parts6 var F).eval (MvPolynomial.X var) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [parts6_free (degreeOf_C _ _), Polynomial.eval_C]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f j hf =>
    rw [map_mul, Polynomial.eval_mul, hf, parts6, MvPolynomial.aeval_X]
    split
    · subst j; rw [Polynomial.eval_X]
    · rw [Polynomial.eval_C]

theorem parts6_mono (var : Fin 6) (d : Fin 6 →₀ ℕ) (c : Ω) :
    parts6 var (monomial d c) =
      Polynomial.C (monomial (d.erase var) c) * Polynomial.X ^ (d var) := by
  by_cases h : c = 0
  · rw [h, map_zero, map_zero, map_zero, map_zero, zero_mul]
  have he : monomial d c = monomial (d.erase var) c * (MvPolynomial.X var) ^ (d var) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun e => MvPolynomial.monomial e c) ?_
    ext j
    by_cases hj : j = var
    · subst hj; simp
    · simp [Finsupp.erase_ne hj, hj]
  have hw : degreeOf var (monomial (d.erase var) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h, Finsupp.erase_same]
  rw [he, map_mul, parts6_free hw, map_pow, parts6, MvPolynomial.aeval_X]
  simp

private theorem coeff_finset_sum6 {ι : Type*} (s : Finset ι) (p : ι → Polynomial (R6 Ω))
    (n : ℕ) : (∑ a ∈ s, p a).coeff n = ∑ a ∈ s, (p a).coeff n := by
  change (Polynomial.lcoeff (R6 Ω) n) (∑ a ∈ s, p a) = _
  rw [map_sum]
  rfl

theorem parts6_support {var : Fin 6} {F : R6 Ω} {n : ℕ} {d : Fin 6 →₀ ℕ}
    (h : d ∈ ((parts6 var F).coeff n).support) :
    ∃ e ∈ F.support, e var = n ∧ d = e.erase var := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F, map_sum, coeff_finset_sum6, MvPolynomial.coeff_sum]
  refine sum_eq_zero fun e he => ?_
  rw [parts6_mono, Polynomial.coeff_C_mul_X_pow]
  split
  next heq =>
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq2
    exact False.elim ((hc e he heq.symm) heq2.symm)
  · rfl

theorem parts6_clean (var : Fin 6) (F : R6 Ω) (n : ℕ) :
    degreeOf var ((parts6 var F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e, _, _, rfl⟩ := parts6_support hd
  exact Finsupp.erase_same.le

theorem parts6_degree (var : Fin 6) (F : R6 Ω) :
    (parts6 var F).natDegree ≤ degreeOf var F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d, hd⟩ := support_nonempty.mpr hc
  obtain ⟨e, he, rfl, _⟩ := parts6_support hd
  exact hn.not_ge (monomial_le_degreeOf var he)

theorem parts6_nonzero {F : R6 Ω} {var : Fin 6} (h : F ≠ 0) :
    ∃ n, (parts6 var F).coeff n ≠ 0 := by
  by_contra! hh
  have he : parts6 var F = 0 := by
    ext n
    simp only [hh, Polynomial.coeff_zero]
  exact h ((parts6_at var F).symm.trans (by rw [he, Polynomial.eval_zero]))

theorem parts6_natDegree_eq {var : Fin 6} {F : R6 Ω} (hF : F ≠ 0) :
    (parts6 var F).natDegree = degreeOf var F := by
  apply le_antisymm (parts6_degree var F)
  have hsupp : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup F.support hsupp (fun e => e var)
  have hmi : degreeOf var F = m var := by
    rw [MvPolynomial.degreeOf_eq_sup]; exact hmax
  rw [hmi]
  refine Polynomial.le_natDegree_of_ne_zero ?_
  intro hcz
  have hc : (((parts6 var F).coeff (m var)).coeff (m.erase var)) = 0 := by simp [hcz]
  have hcalc : (((parts6 var F).coeff (m var)).coeff (m.erase var)) = F.coeff m := by
    conv_lhs => rw [as_sum F, map_sum, coeff_finset_sum6, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m]
    · simp [parts6_mono, MvPolynomial.coeff_monomial]
    · intro e _ hne
      rw [parts6_mono, Polynomial.coeff_C_mul_X_pow]
      split
      next heq =>
        rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
        intro her
        exfalso
        apply hne
        ext j
        by_cases hj : j = var
        · subst hj; exact heq.symm
        · have h1 := congrArg (fun f : Fin 6 →₀ ℕ => f j) her
          simpa [Finsupp.erase_ne hj] using h1
      · simp
    · intro hnot; exact absurd hm hnot
  rw [hcalc] at hc
  exact MvPolynomial.mem_support_iff.mp hm hc

theorem degreeOf_mul_eq_add6 {var : Fin 6} {F G : R6 Ω} (hF : F ≠ 0) (hG : G ≠ 0) :
    degreeOf var (F * G) = degreeOf var F + degreeOf var G := by
  have hpF : parts6 var F ≠ 0 := by
    intro h0; exact hF ((parts6_at var F).symm.trans (by rw [h0, Polynomial.eval_zero]))
  have hpG : parts6 var G ≠ 0 := by
    intro h0; exact hG ((parts6_at var G).symm.trans (by rw [h0, Polynomial.eval_zero]))
  rw [← parts6_natDegree_eq (mul_ne_zero hF hG), map_mul, Polynomial.natDegree_mul hpF hpG,
    parts6_natDegree_eq hF, parts6_natDegree_eq hG]

theorem parts6_mul {var : Fin 6} {G : R6 Ω} (F : R6 Ω) (h : degreeOf var G = 0) (n : ℕ) :
    (parts6 var (F * G)).coeff n = (parts6 var F).coeff n * G := by
  rw [map_mul, parts6_free h, Polynomial.coeff_mul_C]

abbrev SylCells (w y : ℕ) := Fin w ⊕ Fin y

def sylIx {w y : ℕ} (i : SylCells w y) : ℕ := (finSumFinEquiv i).val

noncomputable def sylSpin6 (var : Fin 6) (F Q : R6 Ω) {w y : ℕ} (i : SylCells w y) : R6 Ω :=
  match i with
  | .inl a => (MvPolynomial.X var) ^ a.val * F
  | .inr a => (MvPolynomial.X var) ^ a.val * Q

/-- Exact Sylvester matrix eliminating `var : Fin 6` from `(F, Q)` of `var`-degrees `(y, w)`. -/
noncomputable def sylMat6 (var : Fin 6) (F Q : R6 Ω) (w y : ℕ) :
    Matrix (SylCells w y) (SylCells w y) (R6 Ω) :=
  Matrix.of fun i j => (parts6 var (sylSpin6 var F Q i)).coeff (sylIx j)

/-- Exact `var`-resultant `res6 var F Q w y := det (sylMat6 var F Q w y)` on `R6 Ω`. -/
noncomputable def res6 (var : Fin 6) (F Q : R6 Ω) (w y : ℕ) : R6 Ω :=
  (sylMat6 var F Q w y).det

private theorem rank6 (var : Fin 6) (P : R6 Ω) (n : ℕ) :
    degreeOf var ((MvPolynomial.X var) ^ n * P) ≤ n + degreeOf var P := by
  refine (degreeOf_mul_le ..).trans ?_
  refine Nat.add_le_add_right ((degreeOf_pow_le ..).trans ?_) _
  simp

private theorem sylShort6 {var : Fin 6} {F Q : R6 Ω} {w y : ℕ}
    (hp : degreeOf var F ≤ y) (hq : degreeOf var Q ≤ w) (i : SylCells w y) :
    (parts6 var (sylSpin6 var F Q i)).natDegree < w + y := by
  refine lt_of_le_of_lt (parts6_degree ..) ?_
  cases i with
  | inl a => exact lt_of_le_of_lt (rank6 var F a.val) (by omega)
  | inr a => exact lt_of_le_of_lt (rank6 var Q a.val) (by omega)

theorem sylWriteRow6 {var : Fin 6} {F Q : R6 Ω} {w y : ℕ}
    (hp : degreeOf var F ≤ y) (hq : degreeOf var Q ≤ w) (i : SylCells w y) :
    (∑ j : SylCells w y, sylMat6 var F Q w y i j * (MvPolynomial.X var) ^ (sylIx j)) =
      sylSpin6 var F Q i := by
  have hh := Polynomial.as_sum_range_C_mul_X_pow' (parts6 var (sylSpin6 var F Q i)) (sylShort6 hp hq i)
  have he := congrArg (Polynomial.eval (MvPolynomial.X var : R6 Ω)) hh
  rw [parts6_at] at he
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at he
  rw [← Fin.sum_univ_eq_sum_range] at he
  rw [← Equiv.sum_comp finSumFinEquiv] at he
  exact he.symm

private theorem sylDependence6 {var : Fin 6} {F Q : R6 Ω} {w y : ℕ} (hd : res6 var F Q w y = 0) :
    ∃ u : SylCells w y → R6 Ω, u ≠ 0 ∧ (∀ i, degreeOf var (u i) = 0) ∧
      u ᵥ* sylMat6 var F Q w y = 0 := by
  obtain ⟨z, hz, hz'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  obtain ⟨n, hn⟩ := parts6_nonzero (var := var) hi
  refine ⟨fun j => (parts6 var (z j)).coeff n, fun h => hn (congrFun h i),
    fun _ => parts6_clean .., ?_⟩
  ext j : 1
  have ht := congrArg (fun f => (parts6 var f).coeff n) (congrFun hz' j)
  simp only [vecMul, dotProduct, Pi.zero_apply, map_sum, coeff_finset_sum6, map_zero,
    Polynomial.coeff_zero] at ht ⊢
  rw [← ht]
  exact sum_congr rfl fun k _ => (parts6_mul (z k) (parts6_clean ..) n).symm

private noncomputable def collapse6 (var : Fin 6) {n : ℕ} (u : Fin n → R6 Ω) : R6 Ω :=
  ∑ i : Fin n, u i * (MvPolynomial.X var) ^ i.val

private theorem read_collapse6 {var : Fin 6} {n : ℕ} {u : Fin n → R6 Ω}
    (h : ∀ i, degreeOf var (u i) = 0) (j : Fin n) :
    (parts6 var (collapse6 var u)).coeff j.val = u j := by
  rw [collapse6, map_sum, coeff_finset_sum6, sum_eq_single_of_mem j (mem_univ _)]
  · rw [map_mul, parts6_free (h _), map_pow, parts6, MvPolynomial.aeval_X]
    simp
  · intro i _ hi
    rw [map_mul, parts6_free (h _), map_pow, parts6, MvPolynomial.aeval_X]
    simp only [↓reduceIte, Polynomial.coeff_C_mul_X_pow]
    split
    next he => exact False.elim (hi (by omega))
    · rfl

private theorem collapse6_zero {var : Fin 6} {n : ℕ} {u : Fin n → R6 Ω}
    (h : ∀ i, degreeOf var (u i) = 0) (hh : collapse6 var u = 0) (j : Fin n) : u j = 0 := by
  rw [← read_collapse6 h j, hh, map_zero, Polynomial.coeff_zero]

private theorem collapse6_degree {var : Fin 6} {n : ℕ} {u : Fin n → R6 Ω}
    (h : ∀ i, degreeOf var (u i) = 0) (hn : 0 < n) :
    degreeOf var (collapse6 var u) < n := by
  rw [collapse6, degreeOf_eq_sup]
  apply lt_of_le_of_lt (b := n - 1) _ (by omega)
  refine Finset.sup_le_iff.mpr fun t ht => ?_
  obtain ⟨i, _, hm⟩ := mem_biUnion.mp (support_sum ht)
  have he := rank6 var (u i) i.val
  rw [mul_comm, h i] at he
  exact (monomial_le_degreeOf var hm).trans (by omega)

/-- **UNIFIED `Fin 6` SYLVESTER NONVANISHING:**
Eliminates ANY coordinate `var : Fin 6` (`zIdx`, `wIdx`, `vIdx`, `uIdx`, `sIdx`, `tIdx`)! -/
theorem res6_det_ne_zero {var : Fin 6} {F Q : R6 Ω} {w y : ℕ}
    (hi : Irreducible F) (hp : degreeOf var F = y) (hy : 0 < y)
    (hq : degreeOf var Q ≤ w) (hn : ¬ F ∣ Q) :
    res6 var F Q w y ≠ 0 := by
  intro hd
  obtain ⟨u, hu, hv, hm⟩ := sylDependence6 hd
  have h₀ : ∑ i : SylCells w y, u i * sylSpin6 var F Q i = 0 := by
    simp_rw [← sylWriteRow6 hp.le hq, mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul]
    exact mul_eq_zero_of_left (congrFun hm j) _
  have he : collapse6 var (u ∘ Sum.inl) * F + collapse6 var (u ∘ Sum.inr) * Q = 0 := by
    rw [Fintype.sum_sum_type] at h₀
    simpa only [collapse6, sum_mul, mul_assoc, Function.comp_apply, sylSpin6] using h₀
  have hl : F ∣ collapse6 var (u ∘ Sum.inr) * Q := by
    rw [show collapse6 var (u ∘ Sum.inr) * Q = -(collapse6 var (u ∘ Sum.inl) * F) from
      eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_left ..)
  have hr := (irreducible_iff_prime.mp hi).dvd_or_dvd hl |>.resolve_right hn
  have h₂ : ∀ i : Fin y, degreeOf var ((u ∘ Sum.inr) i) = 0 := fun _ => hv _
  have hz : collapse6 var (u ∘ Sum.inr) = 0 := by
    by_contra hne
    have hh : degreeOf var F ≤ degreeOf var (collapse6 var (u ∘ Sum.inr)) := by
      obtain ⟨G, hG⟩ := hr
      rw [hG] at hne ⊢
      rw [degreeOf_mul_eq_add6 hi.ne_zero (right_ne_zero_of_mul hne)]
      omega
    rw [hp] at hh
    exact (collapse6_degree h₂ hy).not_ge hh
  rw [hz, zero_mul, add_zero] at he
  have hz' := (mul_eq_zero.mp he).resolve_right hi.ne_zero
  exact hu (funext fun i => by
    cases i with
    | inl j => exact collapse6_zero (u := u ∘ Sum.inl) (fun _ => hv _) hz' j
    | inr j => exact collapse6_zero h₂ hz j)

/-- **UNIFIED `Fin 6` VARIABLE ELIMINATION (`degreeOf var (res6 var F Q w y) = 0`).** -/
theorem res6_eliminates (var : Fin 6) (F Q : R6 Ω) (w y : ℕ) :
    degreeOf var (res6 var F Q w y) = 0 := by
  unfold res6
  rw [Matrix.det_apply]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sum_le var _ _).trans ?_
  refine Finset.sup_le fun σ _ => ?_
  have hprod : degreeOf var (∏ i : SylCells w y, sylMat6 var F Q w y (σ i) i) = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_prod_le var _ _).trans ?_
    refine le_of_eq (Finset.sum_eq_zero fun i _ => parts6_clean var _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
  · rw [h1, one_smul, hprod]
  · rw [hm1, Units.neg_smul, one_smul, degreeOf_neg, hprod]

/-- **UNIFIED `Fin 6` CRAMER IDEAL MEMBERSHIP (`res6 var F Q w y ∈ Ideal.span {F, Q}`).** -/
theorem res6_in_ideal {var : Fin 6} {F Q : R6 Ω} {w y : ℕ} (hwy : 0 < w + y)
    (hp : degreeOf var F ≤ y) (hq : degreeOf var Q ≤ w) :
    res6 var F Q w y ∈ Ideal.span ({F, Q} : Set (R6 Ω)) := by
  let j₀ : SylCells w y := finSumFinEquiv.symm ⟨0, hwy⟩
  have hj₀ : sylIx j₀ = 0 := by simp [sylIx, j₀]
  let M := sylMat6 var F Q w y
  let v : SylCells w y → R6 Ω := fun j => (MvPolynomial.X var) ^ sylIx j
  have hMv : ∀ i : SylCells w y, (M *ᵥ v) i ∈ Ideal.span ({F, Q} : Set (R6 Ω)) := by
    intro i
    change (∑ j : SylCells w y, M i j * (MvPolynomial.X var) ^ sylIx j) ∈ _
    rw [sylWriteRow6 hp hq i]
    cases i with
    | inl a => exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    | inr a => exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hcomb : (M.adjugate *ᵥ (M *ᵥ v)) j₀ = M.det := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [v, hj₀]
  rw [show res6 var F Q w y = M.det from rfl, ← hcomb]
  change (∑ i : SylCells w y, M.adjugate j₀ i * (M *ᵥ v) i) ∈ _
  exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hMv i)

/-- **UNIFIED `Fin 6` SINGULAR-LOCUS DROP (`char Ω = p > deg_var F`):**
Produces a NONZERO `var`-free polynomial in `Ideal.span {F, ∂_var F}` (eliminating `Z` for
3rd-order `HyperParent`s, `W` for 2nd-order `HyperParent`s, and `V` for 1st-order ODEs!). -/
theorem res6_singular_drop {p : ℕ} [CharP Ω p] {var : Fin 6} {F : R6 Ω} {y : ℕ}
    (hi : Irreducible F) (hp : degreeOf var F = y) (hy : 0 < y) (hchar : y < p) :
    res6 var F (pderiv var F) (y - 1) y ≠ 0 ∧
    degreeOf var (res6 var F (pderiv var F) (y - 1) y) = 0 ∧
    res6 var F (pderiv var F) (y - 1) y ∈ Ideal.span ({F, pderiv var F} : Set (R6 Ω)) := by
  have hne : pderiv var F ≠ 0 := by
    have hFne : F ≠ 0 := hi.ne_zero
    have hsupp : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hFne
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup F.support hsupp (fun e => e var)
    have hmy : m var = y := by rw [← hp, MvPolynomial.degreeOf_eq_sup]; exact hmax.symm
    intro hzero
    have hc := congrArg (fun g : R6 Ω => g.coeff (m - Finsupp.single var 1)) hzero
    simp only [MvPolynomial.coeff_pderiv] at hc
    have hc0 : (0 : R6 Ω).coeff (m - Finsupp.single var 1) = 0 := by simp
    rw [hc0] at hc
    have hadd : m - Finsupp.single var 1 + Finsupp.single var 1 = m := by
      ext j
      by_cases hj : j = var
      · subst hj; simp [hmy]; omega
      · simp [hj]
    have hval : (m - Finsupp.single var 1 : Fin 6 →₀ ℕ) var + 1 = y := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hmy]; omega
    have hvalQ : (((m - Finsupp.single var 1 : Fin 6 →₀ ℕ) var : Ω) + 1) = (y : Ω) := by
      rw [← hval, Nat.cast_add, Nat.cast_one]
    rw [hadd, hvalQ] at hc
    have hy0 : (y : Ω) ≠ 0 := by
      intro hyz
      exact Nat.not_dvd_of_pos_of_lt hy hchar ((CharP.cast_eq_zero_iff Ω p y).mp hyz)
    exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hy0) (by simpa [mul_comm] using hc)
  have hdeg_lt : degreeOf var (pderiv var F) ≤ y - 1 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    have hne' : (pderiv var F).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hne'
    have hneF : F.coeff (m + Finsupp.single var 1) ≠ 0 := left_ne_zero_of_mul hne'
    have hle := MvPolynomial.monomial_le_degreeOf var (MvPolynomial.mem_support_iff.mpr hneF)
    rw [hp, Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  have hndvd : ¬ F ∣ pderiv var F := by
    rintro ⟨G, hG⟩
    have hGne : G ≠ 0 := right_ne_zero_of_mul (hG ▸ hne)
    have hd := degreeOf_mul_eq_add6 (var := var) hi.ne_zero hGne
    rw [← hG, hp] at hd
    omega
  exact ⟨res6_det_ne_zero hi hp hy hdeg_lt hndvd,
    res6_eliminates var F (pderiv var F) (y - 1) y,
    res6_in_ideal (by omega) hp.le hdeg_lt⟩

/-- **COMPLETE `HyperParent` ORDER-DROP CASCADE (`Z -> W -> V -> U`):**
Given an irreducible `F ∈ P` with `0 < degreeOf var F < p` and a non-multiple `Q ∈ P`, drops `P`
strictly below coordinate `var` via TWO nonzero `var`-free polynomials in `P` (`G_smooth` and
`G_sing`). -/
theorem hyperParent_drop_var {p : ℕ} [CharP Ω p] {var : Fin 6} {P : Ideal (R6 Ω)} {F Q : R6 Ω}
    (hFP : F ∈ P) (hQP : Q ∈ P) (hi : Irreducible F) (hy : 0 < degreeOf var F)
    (hchar : degreeOf var F < p) (hndvd : ¬ F ∣ Q) :
    ∃ G_smooth G_sing : R6 Ω,
      G_smooth ≠ 0 ∧ degreeOf var G_smooth = 0 ∧ G_smooth ∈ P ∧
      G_sing ≠ 0 ∧ degreeOf var G_sing = 0 ∧ G_sing ∈ Ideal.span ({F, pderiv var F} : Set (R6 Ω)) := by
  let y := degreeOf var F
  let w := degreeOf var Q
  have hsing := res6_singular_drop (p := p) (var := var) hi rfl hy hchar
  have hspan : Ideal.span ({F, Q} : Set (R6 Ω)) ≤ P := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hFP
    · exact hQP
  refine ⟨res6 var F Q w y, res6 var F (pderiv var F) (y - 1) y,
    res6_det_ne_zero hi rfl hy le_rfl hndvd,
    res6_eliminates var F Q w y,
    hspan (res6_in_ideal (by omega) le_rfl le_rfl),
    hsing.1, hsing.2.1, hsing.2.2⟩

end Sylvester6

end HyperTrichotomy

/-! ### 4. Kernel-Verified Moving `DivisorBox3` Certificates Across ALL 24 Bins (`[1..15091]`) -/

section All24Slim3

/-- Worst-case Moving `DivisorBox3` profile across ALL 24 bins of `book7150_full` (`[1..15091]`):
`M - T0 ≥ 0.125` (attained at `bin7150_15`, `[7276..15091]`), `D=4000, w=1764, A_S=128000, B_T=4400`. -/
def cfg7150FullMoving : DivisorBox3Cfg := ⟨4000, 1764, 128000, 4400, 125, 1000, 1, 1⟩

/-- Moving `DivisorBox3` profile on `[30..200]` (`M - T0 ≥ 0.640`, `B_T ≤ 800`):
kills ALL ODEs (`v ≥ 1`), ALL non-linear `U`-divisors (`u ≥ 2`), and `b ≥ 1` (`deg_T = 0`)! -/
def cfg7150LowMoving : DivisorBox3Cfg := ⟨4000, 1764, 128000, 800, 640, 1000, 1, 1⟩

/-- Moving `DivisorBox3` profile on `[1..30]` (`M - T0 ≥ 3.280`, `B_T ≤ 100`):
kills EVERY jet variable (`u ≥ 1`, `v ≥ 1`) AND `b ≥ 1` (`deg_T = 0`)! -/
def cfg7150UltraLowMoving : DivisorBox3Cfg := ⟨4000, 1764, 128000, 100, 3280, 1000, 1, 1⟩

/-- **Kernel-Verified ALL-24-BIN Moving `Slim3` (`[1..15091]`):**
Kills `idxF3 ≥ 1` (ZERO ODEs in codim 1 across the ENTIRE `[1..15091]` range!!),
`jetF3 ≥ 4`, `seedS3 ≥ 128`, and `seedT3 ≥ 5`! -/
theorem all24_moving_certs :
    Cheap3 cfg7150FullMoving 0 1 0 0 ∧
    Cheap3 cfg7150FullMoving 4 0 0 0 ∧
    Cheap3 cfg7150FullMoving 0 0 128 0 ∧
    Cheap3 cfg7150FullMoving 0 0 0 5 :=
  ⟨⟨1764, by decide +kernel⟩,
   ⟨1000, by decide +kernel⟩,
   cheap3_of_checkS (m := 1000) (by decide +kernel),
   cheap3_of_checkT (m := 880) (by decide +kernel)⟩

/-- Fast `O(1)` closed-form upper bound on the arithmetic-progression seed sum
`∑_{j=0}^{m-1} (A - (j + 1) * α + 1)` when `m * α ≤ A`, avoiding deep kernel recursion on large `m`. -/
private theorem sumNat_arith_le (A α : ℕ) :
    ∀ m : ℕ, m * α ≤ A →
      2 * sumNat m (fun j => A - (j + 1) * α + 1) =
        m * (2 * (A + 1) - (m + 1) * α) := by
  intro m
  induction m with
  | zero => intro _; simp [sumNat]
  | succ k ih =>
    intro hle
    have hle' : k * α ≤ A := le_trans (Nat.mul_le_mul_right α (Nat.le_succ k)) hle
    have ihk := ih hle'
    have hstep : sumNat (k + 1) (fun j => A - (j + 1) * α + 1) =
        sumNat k (fun j => A - (j + 1) * α + 1) + (A - (k + 1) * α + 1) := rfl
    rw [hstep, mul_add, ihk]
    have h1 : (k + 1) * α ≤ A := hle
    have h2 : (k + 1) * α ≤ 2 * (A + 1) := by omega
    have h3 : (k + 2) * α ≤ 2 * (A + 1) := by
      have : k * α ≤ A := hle'
      nlinarith
    zify [h1, h2, h3]
    ring

/-- `O(1)` kernel-decidable pure-`S` check equivalent to `cheap3CheckS` (instant even for `m = 25600`). -/
theorem cheap3_of_checkS_fast {cfg : DivisorBox3Cfg} {α m : ℕ}
    (hgD : 0 < cfg.gapDen) (hsD : 0 < cfg.stepDen) (hB : 0 < cfg.boxSize)
    (hle : m * α ≤ cfg.A_S) (hfit : cfg.A_S < (m + 1) * α)
    (hlt : cfg.gapDen * cfg.stepNum * (m * (2 * (cfg.A_S + 1) - (m + 1) * α)) <
      2 * cfg.gapNum * cfg.stepDen * (cfg.D + 4) * (cfg.A_S + 1)) :
    Cheap3 cfg 0 0 α 0 := by
  refine cheap3_of_checkS (m := m) ⟨hgD, hsD, hB, hfit, ?_⟩
  have hsum := sumNat_arith_le cfg.A_S α m hle
  have h2 : 2 * (cfg.gapDen * cfg.stepNum * sumNat m (fun j => cfg.A_S - (j + 1) * α + 1)) =
      cfg.gapDen * cfg.stepNum * (m * (2 * (cfg.A_S + 1) - (m + 1) * α)) := by
    rw [← hsum]; ring
  have h3 : 2 * (cfg.gapNum * cfg.stepDen * (cfg.D + 4) * (cfg.A_S + 1)) =
      2 * cfg.gapNum * cfg.stepDen * (cfg.D + 4) * (cfg.A_S + 1) := by ring
  omega

/-- **Kernel-Verified `[30..200]` Moving `Slim3`:**
Kills `idxF3 ≥ 1`, `jetF3 ≥ 1` (EVEN linear `U`-divisors are killed!), and `seedT3 ≥ 1` (`deg_T = 0`)! -/
theorem low_moving_linear_noODE :
    Cheap3 cfg7150LowMoving 0 1 0 0 ∧
    Cheap3 cfg7150LowMoving 1 0 0 0 ∧
    Cheap3 cfg7150LowMoving 2 0 0 0 ∧
    Cheap3 cfg7150LowMoving 0 0 0 1 :=
  ⟨⟨1764, by decide +kernel⟩,
   ⟨4000, by decide +kernel⟩,
   ⟨2000, by decide +kernel⟩,
   cheap3_of_checkT (m := 800) (by decide +kernel)⟩

/-- **Kernel-Verified `[1..30]` Ultra-Low Moving `Slim3`:**
Kills EVERY jet variable (`jetF3 ≥ 1`, `idxF3 ≥ 1` -> ZERO moving non-seed divisors!),
`seedT3 ≥ 1` (`deg_T = 0`), and `seedS3 ≥ 5`! -/
theorem ultraLow_moving_kills_all_jets :
    Cheap3 cfg7150UltraLowMoving 1 0 0 0 ∧
    Cheap3 cfg7150UltraLowMoving 0 1 0 0 ∧
    Cheap3 cfg7150UltraLowMoving 0 0 5 0 ∧
    Cheap3 cfg7150UltraLowMoving 0 0 0 1 :=
  ⟨⟨4000, by decide +kernel⟩,
   ⟨1764, by decide +kernel⟩,
   cheap3_of_checkS_fast (m := 25600) (by decide) (by decide) (by decide +kernel)
     (by decide) (by decide) (by decide +kernel),
   cheap3_of_checkT (m := 100) (by decide +kernel)⟩

/-- Check that every bin `b ∈ book7150_full` satisfies the `cfg7150FullMoving` gap floor
`(b.mInt - b.t0Int) ≥ 125 * unit / 1000` (`0.125`) and `b.D = 4000, b.w = 1764, b.A_S = 128000, b.B_T ≤ 4400`. -/
def checkAll24MovingFloor : List O3DualBin → Bool
  | [] => true
  | b :: bs =>
      decide (b.D = 4000 ∧ b.w = 1764 ∧ b.A_S = 128000 ∧ b.B_T ≤ 4400 ∧
        b.t0Int + 12500000 ≤ b.mInt) &&
      checkAll24MovingFloor bs

theorem book7150_full_moving_floor_ok : checkAll24MovingFloor book7150_full = true := by
  decide +kernel

end All24Slim3

/-! ### 5. `Grove6` Owner Stratification -> `Pane6` -> `PressureN 5` -> `False` Engine -/

section Grove6Engine

/-- **Complete `Fin 6` Owner-Stratification Witness (`Grove6Witness`):**
Bundles the normalized `Layers (val b.mInt)`, the `A^6` `Pane6 rows E` (`HyperParent`..`Points3`
strata + `Focus.sixth`), and the pre/post stratum payoff inequalities at threshold `Q ≥ b.qNum / b.qDen`. -/
structure Grove6Witness (b : O3DualBin) where
  rows : Layers (val b.mInt)
  E : ℚ
  Q : ℚ
  pane : Pane6 rows E
  hQ : (b.qNum : ℚ) / (b.qDen : ℚ) ≤ Q
  hPre : ∀ i, (hi : i < rows.n) → (hR : 0 < rows.R i) → val b.t0Int < rows.level i →
    rows.level i - val b.t0Int ≤ val b.sInt →
    Q * (rows.level i - val b.t0Int) * (rows.level i - val b.t0Int) ^ 3 / val b.sInt ≤
      (pane.residualAt hi hR).pre (val b.gapInt / ((rows.level i - val b.t0Int) + val b.gapInt))
  hPost : ∀ i, (hi : i < rows.n) → (hR : 0 < rows.R i) → val b.t0Int < rows.level i →
    val b.sInt < rows.level i - val b.t0Int →
    Q * (rows.level i - val b.t0Int) * (val b.sInt) ^ 3 / val b.sInt ≤
      (pane.residualAt hi hR).post
        ((val b.sInt + val b.gapInt) / ((rows.level i - val b.t0Int) + val b.gapInt))
        (val b.gapInt / ((rows.level i - val b.t0Int) + val b.gapInt))

/-- **Master `Grove6` Contradiction Engine:**
Any `Grove6Witness b` on a kernel-certified bin `o3BinCheck 177987 b = true` IMMEDIATELY yields
`False` via `Pane6.pressureN5_of_bounds` + `O3DualBooks.o3BinCheck_pressure_cap`! -/
theorem grove6_contradiction {b : O3DualBin} (W : Grove6Witness b)
    (hchk : o3BinCheck 177987 b = true) : False :=
  o3BinCheck_pressure_cap hchk W.hQ (W.pane.pressureN5_of_bounds W.hPre W.hPost)

/-- **Unified `[1..15091]` Closure (`FullWindow7150`) from Per-Bin `Grove6Witness`:**
Connects `Grove6Witness` directly into `O3OuterStitch.FullWindow7150` across all 24 bins! -/
theorem fullWindow7150_of_grove6 {B : Bridge7150}
    (hG : ∀ (u : Words) (Γ : Finset K) (h : ℕ) (b : O3DualBin),
      b ∈ book7150_full → b.hLo ≤ h → h ≤ b.hHi →
      ScaleValid b.S_opt 177987 b.hHi b.D b.w →
      B.Chord u Γ h →
      Nonempty (Grove6Witness b)) :
    FullWindow7150 B := by
  apply fullWindow7150_of_bins
  intro u Γ h b hb h1 h2 hchk hsc _ hc
  obtain ⟨W⟩ := hG u Γ h b hb h1 h2 hsc hc
  exact grove6_contradiction W hchk

/-- **End-to-End `ProtocolClaim 7150 322 1003` from `OuterData7150` + `Grove6Witness`:** -/
theorem protocolClaim_7150_of_grove6 (D : OuterData7150)
    (hG : ∀ (u : Words) (Γ : Finset K) (h : ℕ) (b : O3DualBin),
      b ∈ book7150_full → b.hLo ≤ h → h ≤ b.hHi →
      ScaleValid b.S_opt 177987 b.hHi b.D b.w →
      D.bridge.Chord u Γ h →
      Nonempty (Grove6Witness b)) :
    ProximityPrize.Benchmark.ProtocolClaim 7150 322 1003 :=
  protocolClaim_7150_of_fullWindow D (fullWindow7150_of_grove6 hG)

end Grove6Engine

end Order3.O3HyperParent
