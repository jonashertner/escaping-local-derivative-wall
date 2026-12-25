/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Range
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Dimension-Generic Residual Log-Concavity, Pressure, Moving, and Sharp Focus Integrals

Generalizes PR #887's `Iris71.Residual3`/`Residual4`, `Layers`, `Pressure`, `Moving`,
and `Atlas71.Multi.Focus.fifth` (`High001.lean`, `High057.lean`) cleanly to arbitrary
dimension `n : ℕ`, with concrete instantiations at:
- `n = 4` (`Order-2` pane in `A^5`)
- `n = 5` (`Order-3` pane in `A^6`, Track A `71.50b..71.90b`)
- `n = 6` (`Order-4` pane in `A^7`, Track B `72.00b`)

Also proves the sharp algebraic telescoping integral bound `(μ - z) * x ≤ 1 / (d + 1)`
for every dimension `d ≥ 1` (zero discretization tables), yielding:
- `Focus.fifth`  (`1/6 ≤ 17/100`, `A^5`)
- `Focus.sixth`  (`1/7 ≤ 145/1000`, `A^6`, Track A Order-3)
- `Focus.seventh` (`1/8 ≤ 126/1000`, `A^7`, Track B Order-4)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace K72Core.ResidualN

open Finset

/-! ### 1. Dimension-Generic `Residual n R` and Log-Concavity Bounds -/

/-- A dimension-`n` log-concave residual sequence `1 = r 0 ≥ r 1 ≥ ... ≥ r n ≥ R`
satisfying the Khovanskii-Teissier / Hodge inequalities `r i * r (i + 2) ≤ r (i + 1) ^ 2`. -/
structure Residual (n : ℕ) (R : ℚ) where
  r : ℕ → ℚ
  r_zero : r 0 = 1
  step : ∀ i, i + 1 ≤ n → r (i + 1) ≤ r i
  rank : R ≤ r n
  hodge : ∀ i, i + 2 ≤ n → r i * r (i + 2) ≤ r (i + 1) ^ 2

namespace Residual

variable {n : ℕ} {R : ℚ}

theorem le_one (P : Residual n R) : ∀ i ≤ n, P.r i ≤ 1 := by
  intro i hi
  induction i with
  | zero => exact P.r_zero.le
  | succ j ih => exact (P.step j hi).trans (ih (by omega))

theorem pos (P : Residual n R) (hR : 0 < R) : ∀ i ≤ n, 0 < P.r i := by
  intro i hi
  have hdown : ∀ k, k ≤ n → 0 < P.r (n - k) := by
    intro k hk
    induction k with
    | zero =>
      rw [Nat.sub_zero]
      exact hR.trans_le P.rank
    | succ m ih =>
      have hm : n - (m + 1) + 1 = n - m := by omega
      have hle : P.r (n - m) ≤ P.r (n - (m + 1)) := by
        rw [← hm]
        exact P.step (n - (m + 1)) (by omega)
      exact (ih (by omega)).trans_le hle
  have := hdown (n - i) (by omega)
  rwa [Nat.sub_sub_self hi] at this

theorem nonneg (P : Residual n R) (hR : 0 < R) {i : ℕ} (hi : i ≤ n) : 0 ≤ P.r i :=
  (P.pos hR i hi).le

/-- Monotone ratio propagation from Hodge log-concavity. -/
theorem step_lt_propagate (P : Residual n R) (hR : 0 < R) {v : ℚ} (_hv : 0 < v)
    {j : ℕ} (_hj : j + 1 ≤ n) (h : P.r (j + 1) < v * P.r j) :
    ∀ k, j ≤ k → k + 1 ≤ n → P.r (k + 1) < v * P.r k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => h
  | succ k hk ih =>
    intro hk'
    have h₁ : 0 < P.r k := P.pos hR k (by omega)
    have h₂ : 0 < P.r (k + 1) := P.pos hR (k + 1) (by omega)
    apply lt_of_mul_lt_mul_left _ h₁.le
    have hh := P.hodge k hk'
    have hip := ih (by omega)
    have hmul := mul_lt_mul_of_pos_right hip h₂
    linarith only [hh, hmul]

/-- Universal root bound: for any `w ≥ 0` with `w ^ n ≤ R`, `w ^ i ≤ P.r i` for all `i ≤ n`. -/
theorem root_bounds (P : Residual n R) (hR : 0 < R) {w : ℚ} (hw : 0 ≤ w) (hwR : w ^ n ≤ R) :
    ∀ i ≤ n, w ^ i ≤ P.r i := by
  intro i hi
  induction i with
  | zero => rw [pow_zero, P.r_zero]
  | succ j ih =>
    by_contra! hc
    have hwpos : 0 < w := by
      rcases hw.eq_or_lt with rfl | hlt
      · rw [zero_pow (Nat.succ_ne_zero j)] at hc
        exact False.elim (hc.not_ge (P.nonneg hR hi))
      · exact hlt
    have hj : w ^ j ≤ P.r j := ih (by omega)
    have hstep0 : P.r (j + 1) < w * P.r j :=
      hc.trans_le (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left hj hw)
    have hprop := P.step_lt_propagate hR hwpos hi hstep0
    have hall : ∀ l, j + 1 ≤ l → l ≤ n → P.r l < w ^ l := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => exact fun _ => hc
      | succ l hl ih2 =>
        intro hn
        rw [pow_succ']
        exact (hprop l (by omega) hn).trans
          (mul_lt_mul_of_pos_left (ih2 (by omega)) hwpos)
    exact (hall n hi le_rfl).not_ge (hwR.trans P.rank)

/-- Shifted residual sequence `s m = r (m + 1) / r 1` of dimension `n - 1`
with lower bound `R / r 1`. -/
def shift (P : Residual n R) (hn : 1 ≤ n) (hR : 0 < R) : Residual (n - 1) (R / P.r 1) where
  r m := P.r (m + 1) / P.r 1
  r_zero := div_self (P.pos hR 1 hn).ne'
  step i hi := div_le_div_of_nonneg_right (P.step (i + 1) (by omega)) (P.pos hR 1 hn).le
  rank := by
    have heq : n - 1 + 1 = n := by omega
    rw [heq]
    exact div_le_div_of_nonneg_right P.rank (P.pos hR 1 hn).le
  hodge i hi := by
    have h1 := P.pos hR 1 hn
    have hh := P.hodge (i + 1) (by omega)
    rw [div_mul_div_comm, div_pow, ← sq, show i + 2 + 1 = i + 1 + 2 by omega]
    exact div_le_div_of_nonneg_right hh (sq_nonneg _)

/-- Exact power form of log-concavity on `r 1, ..., r n`:
for `1 ≤ n` and `m ≤ n - 1`, `r 1 ^ (n - 1 - m) * R ^ m ≤ r (m + 1) ^ (n - 1)`. -/
theorem shifted_pow_le (P : Residual n R) (hn : 2 ≤ n) (hR : 0 < R)
    {m : ℕ} (hm : m ≤ n - 1) :
    P.r 1 ^ (n - 1 - m) * R ^ m ≤ P.r (m + 1) ^ (n - 1) := by
  have h1 := P.pos hR 1 (by omega)
  have hratio_mono : ∀ a b, a ≤ b → b + 1 ≤ n → P.r (b + 1) * P.r a ≤ P.r b * P.r (a + 1) := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_of_eq (mul_comm _ _)
    | succ b hab ih =>
      have hpos_b : 0 < P.r b := P.pos hR b (by omega)
      have hpos_b1 : 0 < P.r (b + 1) := P.pos hR (b + 1) (by omega)
      have hh := P.hodge b (by omega)
      have hprev := ih (by omega)
      apply le_of_mul_le_mul_left _ hpos_b1
      apply le_of_mul_le_mul_left _ hpos_b
      calc
        P.r b * (P.r (b + 1) * (P.r (b + 2) * P.r a))
            = (P.r b * P.r (b + 2)) * (P.r (b + 1) * P.r a) := by ring
        _ ≤ P.r (b + 1) ^ 2 * (P.r b * P.r (a + 1)) :=
            mul_le_mul hh hprev (mul_nonneg hpos_b1.le (P.nonneg hR (by omega))) (sq_nonneg _)
        _ = P.r b * (P.r (b + 1) * (P.r (b + 1) * P.r (a + 1))) := by ring
  -- Telescoping product on the shifted sequence s k = r (k + 1) / r 1:
  -- s k / s (k - 1) is nonincreasing, so (s m / s 0) ^ (n - 1 - m) >= (s (n - 1) / s m) ^ m.
  have hpow_step : ∀ k, k ≤ m → P.r (m + 1) ^ k ≤ P.r 1 ^ k * (P.r (m + 1) / P.r 1) ^ k := by
    intro k _
    rw [← mul_pow, mul_div_cancel₀ _ h1.ne']
  have hstep_le : ∀ a b, 1 ≤ a → a ≤ b → b ≤ n →
      P.r b * P.r (a - 1) ≤ P.r (b - 1) * P.r a := by
    intro a b ha hab hb
    have := hratio_mono (a - 1) (b - 1) (by omega) (by omega)
    rwa [show b - 1 + 1 = b by omega, show a - 1 + 1 = a by omega] at this
  -- Prove by induction on `d` that `(r (a + d) / r a) <= (r (a) / r (a - 1))^d`?
  -- Even cleaner: for any `1 <= k <= l <= n`, `r l / r k <= (r k / r 1)^?`.
  -- Specifically, `r (j + 1) / r j` is nonincreasing in `j`.
  let q : ℕ → ℚ := fun j => P.r (j + 1) / P.r j
  have hq_pos : ∀ j, j + 1 ≤ n → 0 < q j := fun j hj =>
    div_pos (P.pos hR (j + 1) hj) (P.pos hR j (by omega))
  have hq_anti : ∀ a b, a ≤ b → b + 1 ≤ n → q b ≤ q a := by
    intro a b hab hb
    unfold q
    rw [div_le_div_iff₀ (P.pos hR b (by omega)) (P.pos hR a (by omega))]
    rw [mul_comm (P.r (a + 1))]
    exact hratio_mono a b hab hb
  have hprod : ∀ a b, a ≤ b → b ≤ n →
      P.r b / P.r a = ∏ j ∈ Ico a b, q j := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => simp [div_self (P.pos hR a hb).ne']
    | succ b hab ih =>
      rw [Finset.prod_Ico_succ_top hab, ← ih (by omega)]
      unfold q
      field_simp [(P.pos hR a (by omega)).ne', (P.pos hR b (by omega)).ne']
  -- Product over `[1, m + 1)` has `m` factors each `>= q m` (if `m + 1 < n`),
  -- and product over `[m + 1, n)` has `n - 1 - m` factors each `<= q m`.
  rcases hm.eq_or_lt with rfl | hmlt
  · rw [Nat.sub_self, pow_zero, one_mul, show n - 1 + 1 = n by omega]
    exact pow_le_pow_left₀ hR.le P.rank (n - 1)
  have hprod_le : ∀ {s : Finset ℕ} {f g : ℕ → ℚ},
      (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) → ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
    intro s f g hf hfg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
        (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
        ((hf a (Finset.mem_insert_self _ _)).trans (hfg a (Finset.mem_insert_self _ _)))
  have hqm_pos : 0 < q m := hq_pos m (by omega)
  have hleft : q m ^ m ≤ P.r (m + 1) / P.r 1 := by
    rw [hprod 1 (m + 1) (by omega) (by omega)]
    calc
      q m ^ m = ∏ _j ∈ Ico 1 (m + 1), q m := by simp [Nat.card_Ico]
      _ ≤ ∏ j ∈ Ico 1 (m + 1), q j :=
        hprod_le (fun _ _ => hqm_pos.le) (fun j hj =>
          hq_anti j m (by simp only [Finset.mem_Ico] at hj; omega) (by omega))
  have hright : P.r n / P.r (m + 1) ≤ q m ^ (n - 1 - m) := by
    rw [hprod (m + 1) n (by omega) le_rfl]
    calc
      ∏ j ∈ Ico (m + 1) n, q j ≤ ∏ _j ∈ Ico (m + 1) n, q m :=
        hprod_le (fun j hj => (hq_pos j (by simp only [Finset.mem_Ico] at hj; omega)).le)
          (fun j hj => hq_anti m j (by simp only [Finset.mem_Ico] at hj; omega)
            (by simp only [Finset.mem_Ico] at hj; omega))
      _ = q m ^ (n - 1 - m) := by
        rw [Finset.prod_const, Nat.card_Ico, show n - (m + 1) = n - 1 - m by omega]
  have hcomb : (P.r n / P.r (m + 1)) ^ m ≤ (P.r (m + 1) / P.r 1) ^ (n - 1 - m) := by
    calc
      (P.r n / P.r (m + 1)) ^ m ≤ (q m ^ (n - 1 - m)) ^ m :=
        pow_le_pow_left₀ (div_nonneg (P.nonneg hR le_rfl) (P.pos hR (m + 1) (by omega)).le) hright m
      _ = (q m ^ m) ^ (n - 1 - m) := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (P.r (m + 1) / P.r 1) ^ (n - 1 - m) :=
        pow_le_pow_left₀ (pow_nonneg hqm_pos.le m) hleft (n - 1 - m)
  have hR_le : (R / P.r (m + 1)) ^ m ≤ (P.r (m + 1) / P.r 1) ^ (n - 1 - m) :=
    (pow_le_pow_left₀ (div_nonneg hR.le (P.pos hR (m + 1) (by omega)).le)
      (div_le_div_of_nonneg_right P.rank (P.pos hR (m + 1) (by omega)).le) m).trans hcomb
  rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos (P.pos hR (m + 1) (by omega)) m)
    (pow_pos h1 (n - 1 - m))] at hR_le
  have hpow_eq : P.r (m + 1) ^ (n - 1 - m) * P.r (m + 1) ^ m = P.r (m + 1) ^ (n - 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  linarith only [hR_le, hpow_eq]

/-- General `pre` bound for `r (n - 1)`: if `z ^ (n - 1) ≤ ρ ^ (n - 2)` and `0 ≤ ρ < R`,
then `P.r 1 * z ≤ P.r (n - 1)`. Generalizes `Residual4.pre₃` to every `n ≥ 3`. -/
theorem pre_top (P : Residual n R) (hn : 3 ≤ n) {z ρ : ℚ}
    (hρ : 0 ≤ ρ) (hR : ρ < R) (hz : z ^ (n - 1) ≤ ρ ^ (n - 2)) :
    P.r 1 * z ≤ P.r (n - 1) := by
  have hR' := hρ.trans_lt hR
  have h1 := P.pos hR' 1 (by omega)
  have htop := P.pos hR' (n - 1) (by omega)
  have hpow := P.shifted_pow_le (by omega) hR' (m := n - 2) (by omega)
  rw [show n - 1 - (n - 2) = 1 by omega, pow_one, show n - 2 + 1 = n - 1 by omega] at hpow
  apply le_of_pow_le_pow_left₀ (show n - 1 ≠ 0 by omega) htop.le
  calc
    (P.r 1 * z) ^ (n - 1) = P.r 1 ^ (n - 1) * z ^ (n - 1) := mul_pow _ _ _
    _ ≤ P.r 1 ^ (n - 1) * ρ ^ (n - 2) :=
        mul_le_mul_of_nonneg_left hz (pow_nonneg h1.le _)
    _ ≤ P.r 1 * R ^ (n - 2) := by
        have h1pow : P.r 1 ^ (n - 1) ≤ P.r 1 :=
          pow_le_of_le_one h1.le (P.le_one 1 (by omega)) (by omega)
        exact mul_le_mul h1pow (pow_le_pow_left₀ hρ hR.le _) (pow_nonneg hρ _) h1.le
    _ ≤ P.r (n - 1) ^ (n - 1) := hpow

/-- General `pre` bound for `r 2`: if `z ^ (n - 1) ≤ ρ` and `0 ≤ ρ < R`,
then `P.r 1 * z ≤ P.r 2`. Generalizes `Residual4.pre₂` to every `n ≥ 3`. -/
theorem pre_two (P : Residual n R) (hn : 3 ≤ n) {z ρ : ℚ}
    (hρ : 0 ≤ ρ) (hR : ρ < R) (hz : z ^ (n - 1) ≤ ρ) :
    P.r 1 * z ≤ P.r 2 := by
  have hR' := hρ.trans_lt hR
  have h1 := P.pos hR' 1 (by omega)
  have h2 := P.pos hR' 2 (by omega)
  have hpow := P.shifted_pow_le (by omega) hR' (m := 1) (by omega)
  rw [pow_one] at hpow
  apply le_of_pow_le_pow_left₀ (show n - 1 ≠ 0 by omega) h2.le
  calc
    (P.r 1 * z) ^ (n - 1) = P.r 1 ^ (n - 1) * z ^ (n - 1) := mul_pow _ _ _
    _ ≤ P.r 1 ^ (n - 1) * ρ := mul_le_mul_of_nonneg_left hz (pow_nonneg h1.le _)
    _ ≤ P.r 1 ^ (n - 2) * R := by
        have h1pow : P.r 1 ^ (n - 1) ≤ P.r 1 ^ (n - 2) :=
          pow_le_pow_of_le_one h1.le (P.le_one 1 (by omega)) (by omega)
        exact mul_le_mul h1pow hR.le hρ (pow_nonneg h1.le _)
    _ ≤ P.r 2 ^ (n - 1) := by simpa [show n - 1 - 1 = n - 2 by omega] using hpow

/-! ### 2. Dimension-Generic `post`, `pre`, `postUpper`, `preUpper` -/

/-- General `post` expression for dimension `n ≥ 3`:
`(∑ k < n - 1, a^k * (r k - r (k + 1))) + a^(n - 2) * y * (r (n - 1) - r n)`. -/
def post (P : Residual n R) (a y : ℚ) : ℚ :=
  (∑ k ∈ range (n - 1), a ^ k * (P.r k - P.r (k + 1))) +
    a ^ (n - 2) * y * (P.r (n - 1) - P.r n)

/-- General `pre` expression for dimension `n ≥ 3`:
`(r 1 - r (n - 1)) + y * (r (n - 1) - r n)`. -/
def pre (P : Residual n R) (y : ℚ) : ℚ :=
  (P.r 1 - P.r (n - 1)) + y * (P.r (n - 1) - P.r n)

/-- General `postUpper` for dimension `n ≥ 3`:
`(1 - w) * ((∑ k < n - 2, (a * w)^k) + (a * w)^(n - 2) * (1 + y * w))`. -/
def postUpper (n : ℕ) (a y w : ℚ) : ℚ :=
  (1 - w) * ((∑ k ∈ range (n - 2), (a * w) ^ k) + (a * w) ^ (n - 2) * (1 + y * w))

/-- General `preUpper` (independent of `n`): `1 - z + y * (z - ρ)`. -/
def preUpper (y z ρ : ℚ) : ℚ :=
  1 - z + y * (z - ρ)

/-- Summation-by-parts identity for any sequence `f` with `f 0 = 1`. -/
private lemma post_sbp {f : ℕ → ℚ} (hn : 3 ≤ n) (hf0 : f 0 = 1) (a y : ℚ) :
    (∑ k ∈ range (n - 1), a ^ k * (f k - f (k + 1))) + a ^ (n - 2) * y * (f (n - 1) - f n) =
      1 - (∑ k ∈ range (n - 2), (1 - a) * a ^ k * f (k + 1)) -
        a ^ (n - 2) * (1 - y) * f (n - 1) - a ^ (n - 2) * y * f n := by
  have hsum : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ range m, a ^ k * (f k - f (k + 1)) =
        f 0 - (∑ k ∈ range (m - 1), (1 - a) * a ^ k * f (k + 1)) - a ^ (m - 1) * f m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ k =>
        rw [Finset.sum_range_succ, ih (by omega)]
        simp only [Nat.add_sub_cancel]
        rw [Finset.sum_range_succ]
        ring
  have h1 := hsum (n - 1) (by omega)
  rw [hf0, show n - 1 - 1 = n - 2 by omega] at h1
  rw [h1]
  ring

/-- `postUpper n a y w` equals the `post` functional evaluated at the power sequence `k ↦ w^k`. -/
theorem postUpper_eq_pow (hn : 3 ≤ n) (a y w : ℚ) :
    postUpper n a y w =
      (∑ k ∈ range (n - 1), a ^ k * (w ^ k - w ^ (k + 1))) +
        a ^ (n - 2) * y * (w ^ (n - 1) - w ^ n) := by
  unfold postUpper
  have hsplit : ∑ k ∈ range (n - 1), a ^ k * (w ^ k - w ^ (k + 1)) =
      (1 - w) * (∑ k ∈ range (n - 2), (a * w) ^ k + (a * w) ^ (n - 2)) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hcongr : ∑ k ∈ range (n - 2), a ^ k * (w ^ k - w ^ (k + 1)) =
        ∑ k ∈ range (n - 2), (1 - w) * (a * w) ^ k :=
      Finset.sum_congr rfl fun k _ => by rw [mul_pow, pow_succ]; ring
    rw [hcongr, mul_pow, pow_succ]
    ring
  rw [hsplit]
  have hpow1 : w ^ (n - 1) = w ^ (n - 2) * w := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  have hpow2 : w ^ n = w ^ (n - 2) * w * w := by
    conv_lhs => rw [show n = (n - 2) + 1 + 1 by omega]
    rw [pow_succ, pow_succ]
  rw [hpow1, hpow2, mul_pow]
  ring

/-- Universal `post_le` for arbitrary dimension `n ≥ 3`. -/
theorem post_le (P : Residual n R) (hn : 3 ≤ n) {a y w : ℚ}
    (hR : 0 < R) (hw : 0 ≤ w) (hwR : w ^ n ≤ R)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    P.post a y ≤ postUpper n a y w := by
  have hrb := P.root_bounds hR hw hwR
  rw [post, postUpper_eq_pow hn, post_sbp hn P.r_zero, post_sbp hn (pow_zero w)]
  have hsum : ∑ k ∈ range (n - 2), (1 - a) * a ^ k * w ^ (k + 1) ≤
      ∑ k ∈ range (n - 2), (1 - a) * a ^ k * P.r (k + 1) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k + 1 ≤ n := by rw [Finset.mem_range] at hk; omega
    exact mul_le_mul_of_nonneg_left (hrb (k + 1) hk')
      (mul_nonneg (sub_nonneg.mpr ha') (pow_nonneg ha k))
  have ht1 : a ^ (n - 2) * (1 - y) * w ^ (n - 1) ≤ a ^ (n - 2) * (1 - y) * P.r (n - 1) :=
    mul_le_mul_of_nonneg_left (hrb (n - 1) (by omega))
      (mul_nonneg (pow_nonneg ha _) (sub_nonneg.mpr hy'))
  have ht2 : a ^ (n - 2) * y * w ^ n ≤ a ^ (n - 2) * y * P.r n :=
    mul_le_mul_of_nonneg_left (hrb n le_rfl) (mul_nonneg (pow_nonneg ha _) hy)
  linarith only [hsum, ht1, ht2]

/-- Universal `pre_le` for arbitrary dimension `n ≥ 3`. -/
theorem pre_le (P : Residual n R) (hn : 3 ≤ n) {y z ρ : ℚ}
    (hρ : 0 ≤ ρ) (hR : ρ < R) (hz : z ^ (n - 1) ≤ ρ ^ (n - 2))
    (hz' : z ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    P.pre y ≤ preUpper y z ρ := by
  have htop := mul_le_mul_of_nonneg_left (P.pre_top hn hρ hR hz) (sub_nonneg.mpr hy')
  have hbot := mul_le_mul_of_nonneg_left (hR.le.trans P.rank) hy
  have h1 := mul_le_mul_of_nonneg_right (P.le_one 1 (by omega))
    (show 0 ≤ 1 - (1 - y) * z by
      have h := mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hy')
      linarith only [h, hy])
  unfold pre preUpper
  linarith only [h1, htop, hbot]

theorem coarse_post_le (P : Residual n R) (hn : 2 ≤ n) {a w : ℚ}
    (hR : 0 < R) (hw : 0 ≤ w) (hwR : w ^ n ≤ R) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (1 - P.r 1) + a * (P.r 1 - P.r 2) ≤ (1 - w) * (1 + a * w) := by
  have hrb := P.root_bounds hR hw hwR
  have h1 := mul_le_mul_of_nonneg_left (by simpa using hrb 1 (by omega)) (sub_nonneg.mpr ha')
  have h2 := mul_le_mul_of_nonneg_left (hrb 2 hn) ha
  linarith only [h1, h2]

theorem coarse_pre_le (P : Residual n R) (hn : 3 ≤ n) {z ρ : ℚ}
    (hρ : 0 ≤ ρ) (hR : ρ < R) (hz : z ^ (n - 1) ≤ ρ) (hz' : z ≤ 1) :
    P.r 1 - P.r 2 ≤ 1 - z := by
  have h1 := mul_le_mul_of_nonneg_right (P.le_one 1 (by omega)) (sub_nonneg.mpr hz')
  linarith only [h1, P.pre_two hn hρ hR hz]

end Residual

/-! ### 3. Concrete Instantiations `Residual4`, `Residual5` (`Order-3`), `Residual6` (`Order-4`) -/

/-- Explicit Order-2 pane residual (`n = 4`, matching `High001.lean`'s `Residual4`). -/
structure Residual4 (R : ℚ) where
  r₁ : ℚ
  r₂ : ℚ
  r₃ : ℚ
  r₄ : ℚ
  bound : r₁ ≤ 1
  step₂ : r₂ ≤ r₁
  step₃ : r₃ ≤ r₂
  step₄ : r₄ ≤ r₃
  rank₄ : R ≤ r₄
  hodge₁ : r₂ ≤ r₁ ^ 2
  hodge₂ : r₁ * r₃ ≤ r₂ ^ 2
  hodge₃ : r₂ * r₄ ≤ r₃ ^ 2

def Residual4.toResidual {R : ℚ} (P : Residual4 R) : Residual 4 R where
  r | 0 => 1 | 1 => P.r₁ | 2 => P.r₂ | 3 => P.r₃ | _ => P.r₄
  r_zero := rfl
  step i hi := by
    have hi' : i ≤ 3 := by omega
    interval_cases i <;> simp [P.bound, P.step₂, P.step₃, P.step₄]
  rank := P.rank₄
  hodge i hi := by
    have hi' : i ≤ 2 := by omega
    interval_cases i
    · simpa using P.hodge₁
    · exact P.hodge₂
    · exact P.hodge₃

/-- Explicit Order-3 pane residual (`n = 5`, `A^5` pane in `A^6`, Track A `71.50b..71.90b`). -/
structure Residual5 (R : ℚ) extends Residual4 R where
  r₅ : ℚ
  step₅ : r₅ ≤ r₄
  rank₅ : R ≤ r₅
  hodge₄ : r₃ * r₅ ≤ r₄ ^ 2

def Residual5.toResidual {R : ℚ} (P : Residual5 R) : Residual 5 R where
  r | 0 => 1 | 1 => P.r₁ | 2 => P.r₂ | 3 => P.r₃ | 4 => P.r₄ | _ => P.r₅
  r_zero := rfl
  step i hi := by
    have hi' : i ≤ 4 := by omega
    interval_cases i <;> simp [P.bound, P.step₂, P.step₃, P.step₄, P.step₅]
  rank := P.rank₅
  hodge i hi := by
    have hi' : i ≤ 3 := by omega
    interval_cases i
    · simpa using P.hodge₁
    · exact P.hodge₂
    · exact P.hodge₃
    · exact P.hodge₄

/-- Explicit Order-4 pane residual (`n = 6`, `A^6` pane in `A^7`, Track B `72.00b`). -/
structure Residual6 (R : ℚ) extends Residual5 R where
  r₆ : ℚ
  step₆ : r₆ ≤ r₅
  rank₆ : R ≤ r₆
  hodge₅ : r₄ * r₆ ≤ r₅ ^ 2

def Residual6.toResidual {R : ℚ} (P : Residual6 R) : Residual 6 R where
  r | 0 => 1 | 1 => P.r₁ | 2 => P.r₂ | 3 => P.r₃ | 4 => P.r₄ | 5 => P.r₅ | _ => P.r₆
  r_zero := rfl
  step i hi := by
    have hi' : i ≤ 5 := by omega
    interval_cases i <;> simp [P.bound, P.step₂, P.step₃, P.step₄, P.step₅, P.step₆]
  rank := P.rank₆
  hodge i hi := by
    have hi' : i ≤ 4 := by omega
    interval_cases i
    · simpa using P.hodge₁
    · exact P.hodge₂
    · exact P.hodge₃
    · exact P.hodge₄
    · exact P.hodge₅

theorem postUpper_four (a y w : ℚ) :
    Residual.postUpper 4 a y w = (1 - w) * (1 + a * w + (a * w) ^ 2 * (1 + y * w)) := by
  unfold Residual.postUpper
  simp [Finset.sum_range_succ]

theorem postUpper_five (a y w : ℚ) :
    Residual.postUpper 5 a y w =
      (1 - w) * (1 + a * w + (a * w) ^ 2 + (a * w) ^ 3 * (1 + y * w)) := by
  unfold Residual.postUpper
  simp [Finset.sum_range_succ]

theorem postUpper_six (a y w : ℚ) :
    Residual.postUpper 6 a y w =
      (1 - w) * (1 + a * w + (a * w) ^ 2 + (a * w) ^ 3 + (a * w) ^ 4 * (1 + y * w)) := by
  unfold Residual.postUpper
  simp [Finset.sum_range_succ]

theorem Residual5.root_bounds {R w : ℚ} (P : Residual5 R)
    (hR : 0 < R) (hw : 0 ≤ w) (hwR : w ^ 5 ≤ R) :
    w ≤ P.r₁ ∧ w ^ 2 ≤ P.r₂ ∧ w ^ 3 ≤ P.r₃ ∧ w ^ 4 ≤ P.r₄ ∧ w ^ 5 ≤ P.r₅ := by
  have h := P.toResidual.root_bounds hR hw hwR
  exact ⟨by simpa [Residual5.toResidual] using h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide)⟩

theorem Residual6.root_bounds {R w : ℚ} (P : Residual6 R)
    (hR : 0 < R) (hw : 0 ≤ w) (hwR : w ^ 6 ≤ R) :
    w ≤ P.r₁ ∧ w ^ 2 ≤ P.r₂ ∧ w ^ 3 ≤ P.r₃ ∧ w ^ 4 ≤ P.r₄ ∧ w ^ 5 ≤ P.r₅ ∧ w ^ 6 ≤ P.r₆ := by
  have h := P.toResidual.root_bounds hR hw hwR
  exact ⟨by simpa [Residual6.toResidual] using h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide)⟩

/-! ### 4. Generic `Layers`, `PressureN`, and `Q_n` Cap Theorem -/

/-- Normalized layer filtration matching `Iris71.Layers` in `High001.lean`. -/
structure Layers (m : ℚ) where
  n : ℕ
  scale : ℚ
  R : ℕ → ℚ
  pos : 0 < scale
  lower : ∀ i < n, 0 ≤ R i
  upper : ∀ i < n, R i ≤ 1
  total : m * scale ≤ ∑ i ∈ range n, R i

def strip (N j : ℕ) : ℚ := (j : ℚ) / N

lemma strip_nonneg (N j : ℕ) : 0 ≤ strip N j := by unfold strip; positivity

private lemma strips_lower {N : ℕ} (hN : 0 < N) {R : ℚ} (hR : R ≤ 1) :
    (N : ℚ) * R ≤ ∑ j ∈ range N, (if strip N j < R then (1 : ℚ) else 0) := by
  let S := (range N).filter (fun j => strip N j < R)
  have hN' : 0 < (N : ℚ) := by exact_mod_cast hN
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change (N : ℚ) * R ≤ (S.card : ℚ)
  by_contra! h
  have hcard : S.card < N := by
    have h' := h.trans_le (mul_le_of_le_one_right hN'.le hR)
    exact_mod_cast h'
  have hsub : range (S.card + 1) ⊆ S := by
    intro j hj
    have hj' : j ≤ S.card := Nat.le_of_lt_succ (mem_range.mp hj)
    refine mem_filter.mpr ⟨mem_range.mpr (hj'.trans_lt hcard), ?_⟩
    apply (div_lt_iff₀ hN').mpr
    rw [mul_comm R]
    exact lt_of_le_of_lt (by exact_mod_cast hj') h
  simpa using card_le_card hsub

private lemma strip_upper {n : ℕ} {R : ℕ → ℚ} {ρ x scale : ℚ}
    (hscale : 0 < scale) (hx : 0 ≤ x)
    (h : ∀ i < n, ρ < R i → ((i : ℚ) + 1) / scale ≤ x) :
    ∑ i ∈ range n, (if ρ < R i then (1 : ℚ) else 0) ≤ x * scale := by
  let S := (range n).filter (fun i => ρ < R i)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change (S.card : ℚ) ≤ x * scale
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, card_empty, Nat.cast_zero]
    exact mul_nonneg hx hscale.le
  have hsub : S ⊆ range (S.max' hS + 1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' S i hi))
  have hc := card_le_card hsub
  rw [card_range] at hc
  obtain ⟨hi, hr⟩ := mem_filter.mp (S.max'_mem hS)
  apply le_trans _ ((div_le_iff₀ hscale).mp (h _ (mem_range.mp hi) hr))
  exact_mod_cast hc

namespace Layers

variable {m : ℚ} (L : Layers m)

def level (i : ℕ) : ℚ := ((i : ℚ) + 1) / L.scale

def Width (ρ x : ℚ) : Prop :=
  0 ≤ x ∧ ∀ i < L.n, ρ < L.R i → L.level i ≤ x

theorem integrate {N : ℕ} (hN : 0 < N) {x : ℕ → ℚ}
    (h : ∀ j < N, L.Width (strip N j) (x j)) :
    (N : ℚ) * m ≤ ∑ j ∈ range N, x j := by
  apply le_of_mul_le_mul_right _ L.pos
  calc
    (N : ℚ) * m * L.scale = N * (m * L.scale) := by ring
    _ ≤ N * ∑ i ∈ range L.n, L.R i :=
      mul_le_mul_of_nonneg_left L.total (Nat.cast_nonneg N)
    _ = ∑ i ∈ range L.n, (N : ℚ) * L.R i := by rw [mul_sum]
    _ ≤ ∑ i ∈ range L.n, ∑ j ∈ range N,
        (if strip N j < L.R i then (1 : ℚ) else 0) :=
      sum_le_sum fun i hi => strips_lower hN (L.upper i (mem_range.mp hi))
    _ = ∑ j ∈ range N, ∑ i ∈ range L.n,
        (if strip N j < L.R i then (1 : ℚ) else 0) := sum_comm
    _ ≤ ∑ j ∈ range N, x j * L.scale :=
      sum_le_sum fun j hj =>
        strip_upper L.pos (h j (mem_range.mp hj)).1 (h j (mem_range.mp hj)).2
    _ = (∑ j ∈ range N, x j) * L.scale := by rw [sum_mul]

end Layers

/-- Dimension-`n` pressure inequality at a single layer (`n = 4, 5, 6, ...`).
Matches `High001.lean`'s `PressureAt` at `n = 4` (`Q * u * (min u s)^2 / s`),
Order-3 pane at `n = 5` (`Q * u * (min u s)^3 / s`), and Order-4 pane at `n = 6`
(`Q * u * (min u s)^4 / s`). -/
def PressureAtN (n : ℕ) (R u s b Q : ℚ) : Prop :=
  ∃ P : Residual n R,
    Q * u * (min u s) ^ (n - 2) / s ≤
      if u ≤ s then P.pre (b / (u + b)) else P.post ((s + b) / (u + b)) (b / (u + b))

def PressureN (n : ℕ) {m : ℚ} (L : Layers m) (T₀ s b Q : ℚ) : Prop :=
  ∀ i < L.n, 0 < L.R i → T₀ < L.level i →
    PressureAtN n (L.R i) (L.level i - T₀) s b Q

theorem preUpper_mono {z ρ y y' : ℚ} (hz : ρ ≤ z) (hyy : y ≤ y') :
    Residual.preUpper y z ρ ≤ Residual.preUpper y' z ρ :=
  add_le_add_right (mul_le_mul_of_nonneg_right hyy (sub_nonneg.mpr hz)) _

theorem postUpper_mono (n : ℕ) {a a' y y' w : ℚ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (ha : 0 ≤ a) (hy : 0 ≤ y) (haa : a ≤ a') (hyy : y ≤ y') :
    Residual.postUpper n a y w ≤ Residual.postUpper n a' y' w := by
  have h1 : 0 ≤ 1 - w := sub_nonneg.mpr hw'
  unfold Residual.postUpper
  apply mul_le_mul_of_nonneg_left _ h1
  apply add_le_add
  · apply Finset.sum_le_sum
    intro k _
    exact pow_le_pow_left₀ (mul_nonneg ha hw) (mul_le_mul_of_nonneg_right haa hw) k
  · exact mul_le_mul
      (pow_le_pow_left₀ (mul_nonneg ha hw) (mul_le_mul_of_nonneg_right haa hw) (n - 2))
      (add_le_add_right (mul_le_mul_of_nonneg_right hyy hw) 1)
      (by positivity) (pow_nonneg (mul_nonneg (ha.trans haa) hw) _)

/-- Rational verification certificate for a single strip of the dimension-`n` `Q_n` pressure cap. -/
structure PressureCheckN (n : ℕ) (q s b ρ x w z : ℚ) : Prop where
  pos : 0 ≤ x
  root_n : w ^ n ≤ ρ
  root_pre : z ^ (n - 1) ≤ ρ ^ (n - 2)
  lo_w : 0 ≤ w
  hi_w : w ≤ 1
  lo_z : ρ ≤ z
  hi_z : z ≤ 1
  pre : x < s → Residual.preUpper (b / (x + b)) z ρ ≤ q * x ^ (n - 1) / s
  post : Residual.postUpper n ((s + b) / (max x s + b)) (b / (max x s + b)) w ≤
    q * max x s * s ^ (n - 3)

theorem PressureAtN.le {n : ℕ} (hn : 3 ≤ n) {R u s b Q q x w z ρ : ℚ}
    (h : PressureAtN n R u s b Q) (hu : 0 < u) (hs : 0 < s)
    (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q) (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hcheck : PressureCheckN n q s b ρ x w z) : u ≤ x := by
  by_contra! hxu
  obtain ⟨P, hP⟩ := h
  have hR' := hρ.trans_lt hR
  have hub : 0 < u + b := by positivity
  have hy : 0 ≤ b / (u + b) := by positivity
  have hy' : b / (u + b) ≤ 1 := (div_le_one hub).mpr (by linarith)
  by_cases hle : u ≤ s
  · rw [min_eq_left hle, ite_eq_left hle] at hP
    have hxb : 0 < x + b := add_pos_of_nonneg_of_pos hcheck.pos hb
    have hyy : b / (u + b) ≤ b / (x + b) := by gcongr
    have hP' := (hP.trans (P.pre_le hn hρ hR hcheck.root_pre hcheck.hi_z hy hy')).trans
      ((preUpper_mono hcheck.lo_z hyy).trans (hcheck.pre (hxu.trans_le hle)))
    apply hP'.not_gt
    apply (div_lt_div_iff_of_pos_right hs).mpr
    have hpow : x ^ (n - 1) < u ^ (n - 1) :=
      pow_lt_pow_left₀ hxu hcheck.pos (by omega)
    calc
      q * x ^ (n - 1) < q * u ^ (n - 1) := mul_lt_mul_of_pos_left hpow hq
      _ ≤ Q * u ^ (n - 1) := mul_le_mul_of_nonneg_right hQ (pow_nonneg hu.le _)
      _ = Q * u * u ^ (n - 2) := by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
        ring
  · have hsu := lt_of_not_ge hle
    rw [min_eq_right hsu.le, ite_eq_right hle] at hP
    have ha : 0 ≤ (s + b) / (u + b) := by positivity
    have ha' : (s + b) / (u + b) ≤ 1 := (div_le_one hub).mpr (by linarith)
    have hxs := max_lt hxu hsu
    have hmax_pos : 0 < max x s := hs.trans_le (le_max_right x s)
    have haa : (s + b) / (u + b) ≤ (s + b) / (max x s + b) := by gcongr
    have hyy : b / (u + b) ≤ b / (max x s + b) := by gcongr
    have hP' := (hP.trans
      (P.post_le hn hR' hcheck.lo_w (hcheck.root_n.trans hR.le) ha ha' hy hy')).trans
      ((postUpper_mono n hcheck.lo_w hcheck.hi_w ha hy haa hyy).trans hcheck.post)
    apply hP'.not_gt
    have hs_pow : s ^ (n - 2) / s = s ^ (n - 3) := by
      rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, mul_div_cancel_right₀ _ hs.ne']
    calc
      q * max x s * s ^ (n - 3) < q * u * s ^ (n - 3) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hxs hq) (pow_pos hs _)
      _ ≤ Q * u * s ^ (n - 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ hu.le) (pow_nonneg hs.le _)
      _ = Q * u * s ^ (n - 2) / s := by rw [mul_div_assoc, hs_pow]

theorem PressureN.width {n : ℕ} (hn : 3 ≤ n) {m T₀ s b Q q x w z ρ : ℚ} {L : Layers m}
    (h : PressureN n L T₀ s b Q) (hT₀ : 0 ≤ T₀)
    (hs : 0 < s) (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q) (hρ : 0 ≤ ρ)
    (hcheck : PressureCheckN n q s b ρ x w z) : L.Width ρ (T₀ + x) := by
  refine ⟨add_nonneg hT₀ hcheck.pos, fun i hi hR => ?_⟩
  rcases le_or_gt (L.level i) T₀ with hle | hlt
  · exact hle.trans (le_add_of_nonneg_right hcheck.pos)
  have hu := (h i hi (hρ.trans_lt hR) hlt).le hn (sub_pos.mpr hlt) hs hb hq hQ hρ hR hcheck
  linarith only [hu]

/-- Dimension-generic `Q_n` pressure cap theorem (instantiated cleanly at `n = 4, 5, 6`). -/
theorem PressureN.cap {n N : ℕ} (hn : 3 ≤ n) {m T₀ s b Q q : ℚ} {L : Layers m}
    {x w z : ℕ → ℚ} (h : PressureN n L T₀ s b Q)
    (hT₀ : 0 ≤ T₀) (hs : 0 < s) (hb : 0 < b) (hq : 0 < q) (hN : 0 < N)
    (hcheck : ∀ j < N, PressureCheckN n q s b (strip N j) (x j) (w j) (z j))
    (htest : ∑ j ∈ range N, (T₀ + x j) < (N : ℚ) * m) : Q < q := by
  by_contra! hQ
  exact htest.not_ge (L.integrate (x := fun j => T₀ + x j) hN
    fun j hj => h.width hn hT₀ hs hb hq hQ (strip_nonneg N j) (hcheck j hj))

/-! ### 5. Dimension-Generic Weighted AM-GM and `MovingAt` Height Bound -/

/-- Exact rational algebraic inequality `d * k * y^(d-1) ≤ k^d + (d - 1) * y^d`
for every dimension `d ≥ 1` and `k, y ≥ 0`. -/
theorem pow_sub_ge_linear {d : ℕ} (hd : 1 ≤ d) {k y : ℚ} (hk : 0 ≤ k) (hy : 0 ≤ y) :
    (d : ℚ) * (k - y) * y ^ (d - 1) ≤ k ^ d - y ^ d := by
  have hfac : k ^ d - y ^ d = (k - y) * ∑ j ∈ range d, k ^ j * y ^ (d - 1 - j) := by
    have h := geom_sum₂_mul k y d
    have hcongr : ∑ j ∈ range d, k ^ j * y ^ (d - 1 - j) = ∑ j ∈ range d, k ^ j * y ^ (d - 1 - j) := rfl
    linarith [h]
  rw [hfac]
  rcases le_total y k with hyk | hky
  · have hsum : (d : ℚ) * y ^ (d - 1) ≤ ∑ j ∈ range d, k ^ j * y ^ (d - 1 - j) := by
      calc
        (d : ℚ) * y ^ (d - 1) = ∑ _j ∈ range d, y ^ (d - 1) := by simp
        _ ≤ ∑ j ∈ range d, k ^ j * y ^ (d - 1 - j) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j ≤ d - 1 := by rw [Finset.mem_range] at hj; omega
          calc
            y ^ (d - 1) = y ^ j * y ^ (d - 1 - j) := by rw [← pow_add, Nat.add_sub_cancel' hj']
            _ ≤ k ^ j * y ^ (d - 1 - j) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hyk j) (pow_nonneg hy _)
    have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hyk)
    linarith only [hmul]
  · have hsum : ∑ j ∈ range d, k ^ j * y ^ (d - 1 - j) ≤ (d : ℚ) * y ^ (d - 1) := by
      calc
        ∑ j ∈ range d, k ^ j * y ^ (d - 1 - j) ≤ ∑ _j ∈ range d, y ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j ≤ d - 1 := by rw [Finset.mem_range] at hj; omega
          calc
            k ^ j * y ^ (d - 1 - j) ≤ y ^ j * y ^ (d - 1 - j) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk hky j) (pow_nonneg hy _)
            _ = y ^ (d - 1) := by rw [← pow_add, Nat.add_sub_cancel' hj']
        _ = (d : ℚ) * y ^ (d - 1) := by simp
    have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hky)
    linarith only [hmul]

/-- Universal weighted AM-GM over `ℚ` for EVERY dimension `d ≥ 1` (replaces `GoodDim.agm`
for `d = 3, 4, 5, 6, ...` in one uniform proof). -/
theorem agm_general {d : ℕ} (hd : 1 ≤ d) {x y k : ℚ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : k ^ d ≤ x * y ^ (d - 1)) :
    (d : ℚ) * k ≤ x + ((d : ℚ) - 1) * y := by
  rcases le_or_gt k 0 with hk0 | hkpos
  · have hd' : (0 : ℚ) ≤ (d : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      linarith
    have h1 : (d : ℚ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) hk0
    have h2 : 0 ≤ x + ((d : ℚ) - 1) * y := add_nonneg hx (mul_nonneg hd' hy)
    exact h1.trans h2
  rcases hy.eq_or_lt with rfl | hypos
  · rcases eq_or_lt_of_le hd with rfl | hd2
    · simp at hk ⊢; exact hk
    · rw [zero_pow (by omega : d - 1 ≠ 0), mul_zero] at hk
      exact False.elim ((pow_pos hkpos d).not_ge hk)
  have hlin := pow_sub_ge_linear hd hkpos.le hypos.le
  have hpow : y ^ d = y * y ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ']
  apply le_of_mul_le_mul_right _ (pow_pos hypos (d - 1))
  nlinarith only [hlin, hk, hpow]

/-- Dimension-generic `Residual.moving`: works for every `n ≥ 2`. -/
def MovingAt (d : ℕ) (R v z a T : ℚ) : Prop :=
  ∃ t y : ℚ, 0 < t ∧ t ≤ 1 ∧ 0 ≤ y ∧
    R ≤ t * y ^ (d - 1) ∧
    (max 0 (v - z - a * (1 - t))) ^ 2 ≤ T ^ 2 * t * (t - y)

theorem Residual.moving {n : ℕ} {R v z a T : ℚ} (P : Residual n R) (hn : 2 ≤ n) (hR : 0 < R)
    (hcost : (max 0 (v - z - a * (1 - P.r 1))) ^ 2 ≤ T ^ 2 * (P.r 1 ^ 2 - P.r 2)) :
    MovingAt n R v z a T := by
  have ht := P.pos hR 1 (by omega)
  have hy := P.pos hR 2 hn
  have hsh := P.shifted_pow_le hn hR (m := 1) (by omega)
  rw [pow_one] at hsh
  refine ⟨P.r 1, P.r 2 / P.r 1, ht, P.le_one 1 (by omega), div_nonneg hy.le ht.le, ?_, ?_⟩
  · rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos ht (n - 1))]
    have hsplit : P.r 1 ^ (n - 1) = P.r 1 * P.r 1 ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    calc
      R * P.r 1 ^ (n - 1) = P.r 1 * (P.r 1 ^ (n - 2) * R) := by rw [hsplit]; ring
      _ ≤ P.r 1 * P.r 2 ^ (n - 1) :=
        mul_le_mul_of_nonneg_left (by simpa [show n - 1 - 1 = n - 2 by omega] using hsh) ht.le
  · apply hcost.trans_eq
    field_simp [ht.ne']

/-! ### 6. Dimension-Generic `streamN`, `Residual.leak`, and Sharp `Focus` Integral (`1 / (d + 1)`) -/

/-- Dimension-`n` short geometric series `∑_{k=0}^{n-1} s^k`. -/
def shortSeriesN (n : ℕ) (s : ℚ) : ℚ :=
  ∑ k ∈ range n, s ^ k

theorem shortSeriesN_bound (n : ℕ) {x v₀ : ℚ}
    (hx : 0 ≤ x) (_hu : x ≤ 1) (hv : 0 ≤ v₀) (hw : v₀ ≤ 1) :
    (1 - x) * ((1 - v₀) * shortSeriesN n (x * v₀)) ≤ 1 - v₀ := by
  have hp : 0 ≤ shortSeriesN n (x * v₀) :=
    Finset.sum_nonneg fun k _ => pow_nonneg (mul_nonneg hx hv) k
  have h1 : 1 - x ≤ 1 - x * v₀ := sub_le_sub_left (mul_le_of_le_one_right hx hw) 1
  have hgeom : (1 - x * v₀) * shortSeriesN n (x * v₀) = 1 - (x * v₀) ^ n := by
    unfold shortSeriesN
    have h := geom_sum_mul (x * v₀) n
    linarith [h]
  have hle1 : (1 - x) * shortSeriesN n (x * v₀) ≤ 1 := by
    calc
      (1 - x) * shortSeriesN n (x * v₀) ≤ (1 - x * v₀) * shortSeriesN n (x * v₀) :=
        mul_le_mul_of_nonneg_right h1 hp
      _ = 1 - (x * v₀) ^ n := hgeom
      _ ≤ 1 := sub_le_self 1 (pow_nonneg (mul_nonneg hx hv) n)
  calc
    (1 - x) * ((1 - v₀) * shortSeriesN n (x * v₀))
        = (1 - v₀) * ((1 - x) * shortSeriesN n (x * v₀)) := by ring
    _ ≤ (1 - v₀) * 1 := mul_le_mul_of_nonneg_left hle1 (sub_nonneg.mpr hw)
    _ = 1 - v₀ := mul_one _

/-- Dimension-`n` weighted difference stream matching `Atlas71.Multi.stream` in `High029.lean`. -/
def streamN (b : ℕ → ℚ) : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, d => b n * (d 0 - d 1) + streamN b n (fun i => d (i + 1))

/-- Dimension-`n` drop scale `j ↦ x ^ (n - 1 - j)` matching `Atlas71.Multi.dropScale`. -/
def dropScaleN (n : ℕ) (x : ℚ) (j : ℕ) : ℚ := x ^ (n - 1 - j)

/-- Explicit closed form of `streamN (dropScaleN n x) n f = ∑ k < n, x^k * (f k - f (k + 1))`. -/
lemma streamN_dropScaleN_eq (n : ℕ) (x : ℚ) (f : ℕ → ℚ) :
    streamN (dropScaleN n x) n f = ∑ k ∈ range n, x ^ k * (f k - f (k + 1)) := by
  have hgen : ∀ (m s : ℕ) (g : ℕ → ℚ), m + s = n →
      streamN (dropScaleN n x) m g =
        ∑ k ∈ range m, x ^ (s + k) * (g k - g (k + 1)) := by
    intro m
    induction m with
    | zero => intro s g _; simp [streamN]
    | succ m ih =>
      intro s g hms
      rw [streamN, ih (s + 1) (fun i => g (i + 1)) (by omega), Finset.sum_range_succ']
      simp only [dropScaleN, add_zero]
      have hidx : n - 1 - m = s := by omega
      rw [hidx, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [show s + 1 + k = s + (k + 1) by omega]
  simpa using hgen n 0 f (Nat.add_zero n)

/-- Summation by parts for `∑ k < n, x^k * (f k - f (k + 1))`. -/
private lemma drop_stream_sbp {n : ℕ} (hn : 1 ≤ n) (x : ℚ) (f : ℕ → ℚ) :
    ∑ k ∈ range n, x ^ k * (f k - f (k + 1)) =
      f 0 - (∑ k ∈ range (n - 1), (1 - x) * x ^ k * f (k + 1)) - x ^ (n - 1) * f n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ]
      ring

/-- Dimension-generic `Residual.leak` for ANY `n ≥ 1` (generalizes `LayerData.leak` from `n = 5`
to `n = 5, 6, 7, ...`). -/
theorem Residual.leak {n : ℕ} {R x v₀ : ℚ} (P : Residual n R) (hn : 1 ≤ n)
    (hR : 0 < R) (hx : 0 ≤ x) (hu : x ≤ 1) (hv : 0 ≤ v₀) (hw : v₀ ≤ 1) (hr : v₀ ^ n ≤ R) :
    (1 - x) * streamN (dropScaleN n x) n P.r ≤ 1 - v₀ := by
  have hrb := P.root_bounds hR hv hr
  have h0 : 0 ≤ 1 - x := sub_nonneg.mpr hu
  have hpow_stream : streamN (dropScaleN n x) n (fun k => v₀ ^ k) =
      (1 - v₀) * shortSeriesN n (x * v₀) := by
    rw [streamN_dropScaleN_eq, shortSeriesN, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ, mul_pow]
    ring
  have hle : streamN (dropScaleN n x) n P.r ≤ streamN (dropScaleN n x) n (fun k => v₀ ^ k) := by
    rw [streamN_dropScaleN_eq, streamN_dropScaleN_eq, drop_stream_sbp hn, drop_stream_sbp hn,
      P.r_zero, pow_zero]
    have hsum : ∑ k ∈ range (n - 1), (1 - x) * x ^ k * v₀ ^ (k + 1) ≤
        ∑ k ∈ range (n - 1), (1 - x) * x ^ k * P.r (k + 1) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k + 1 ≤ n := by rw [Finset.mem_range] at hk; omega
      exact mul_le_mul_of_nonneg_left (hrb (k + 1) hk')
        (mul_nonneg h0 (pow_nonneg hx k))
    have hlast : x ^ (n - 1) * v₀ ^ n ≤ x ^ (n - 1) * P.r n :=
      mul_le_mul_of_nonneg_left (hrb n le_rfl) (pow_nonneg hx _)
    linarith only [hsum, hlast]
  calc
    (1 - x) * streamN (dropScaleN n x) n P.r
        ≤ (1 - x) * ((1 - v₀) * shortSeriesN n (x * v₀)) :=
          mul_le_mul_of_nonneg_left (hle.trans_eq hpow_stream) h0
    _ ≤ 1 - v₀ := shortSeriesN_bound n hx hu hv hw

/-! ### 7. Sharp Algebraic Telescoping `Focus` Integral (`(μ - z) * x ≤ 1 / (d + 1)`) -/

/-- Pure real algebraic step bound: for `0 ≤ b ≤ a` and `d : ℕ`,
`(d + 1) * (a - b) * b^d ≤ a^(d + 1) - b^(d + 1)`. -/
private lemma real_pow_step_le (d : ℕ) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    ((d : ℝ) + 1) * (a - b) * b ^ d ≤ a ^ (d + 1) - b ^ (d + 1) := by
  have hfac : a ^ (d + 1) - b ^ (d + 1) = (a - b) * ∑ k ∈ range (d + 1), a ^ k * b ^ (d - k) := by
    have h := geom_sum₂_mul a b (d + 1)
    rw [mul_comm] at h
    simpa only [Nat.add_sub_cancel] using h.symm
  rw [hfac]
  have hsum : ((d : ℝ) + 1) * b ^ d ≤ ∑ k ∈ range (d + 1), a ^ k * b ^ (d - k) := by
    calc
      ((d : ℝ) + 1) * b ^ d = ∑ _k ∈ range (d + 1), b ^ d := by
        simp [Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ k ∈ range (d + 1), a ^ k * b ^ (d - k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k ≤ d := by rw [Finset.mem_range] at hk; omega
        calc
          b ^ d = b ^ k * b ^ (d - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
          _ ≤ a ^ k * b ^ (d - k) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hba k) (pow_nonneg hb _)
  have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hba)
  linarith only [hmul]

/-- Sharp dimension-generic `Focus` integral bound: for ANY `d ≥ 1` and any `rows : Layers μ`,
if every layer above `z` satisfies `(rows.level i - z) * x ≤ 1 - v` for all `v ∈ [0, 1]`
with `v ^ d < rows.R i`, then `(μ - z) * x ≤ 1 / (d + 1)`.
Proved by exact real telescoping with zero discretization loss. -/
theorem nth_integral_exact {d : ℕ} (hd : 1 ≤ d) {μ z x : ℚ} {rows : Layers μ}
    (hz : 0 ≤ z) (hx : 0 ≤ x)
    (h : ∀ i < rows.n, z < rows.level i → ∀ v : ℚ, 0 ≤ v → v ≤ 1 → v ^ d < rows.R i →
      (rows.level i - z) * x ≤ 1 - v) :
    (μ - z) * x ≤ 1 / ((d : ℚ) + 1) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [mul_zero]; positivity
  -- Cast the target inequality to `ℝ` and prove it by exact telescoping.
  suffices hR : ((μ : ℝ) - (z : ℝ)) * (x : ℝ) ≤ 1 / ((d : ℝ) + 1) by
    have hR' : (((μ - z) * x : ℚ) : ℝ) ≤ ((1 / ((d : ℚ) + 1) : ℚ) : ℝ) := by
      simpa [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using hR
    exact_mod_cast hR'
  have hsc : (0 : ℝ) < (rows.scale : ℝ) := by exact_mod_cast rows.pos
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxpos
  have hzR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let t : ℕ → ℝ := fun k => max 0 ((k : ℝ) / (rows.scale : ℝ) - (z : ℝ))
  let c : ℕ → ℝ := fun k => min ((k : ℝ) / (rows.scale : ℝ)) (z : ℝ)
  let a : ℕ → ℝ := fun k => max 0 (1 - (x : ℝ) * t k)
  have ha0 : a 0 = 1 := by
    simp only [a, t, Nat.cast_zero, zero_div, zero_sub]
    rw [max_eq_left (neg_nonpos.mpr hzR), mul_zero, sub_zero, max_eq_right (by norm_num)]
  have hc0 : c 0 = 0 := by
    simp only [c, Nat.cast_zero, zero_div]
    exact min_eq_left hzR
  have hc_le_z : ∀ k, c k ≤ (z : ℝ) := fun k => min_le_right _ _
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k => le_max_left _ _
  have ha_le_one : ∀ k, a k ≤ 1 := fun k => by
    apply max_le (by norm_num)
    have ht : 0 ≤ t k := le_max_left _ _
    nlinarith
  have ht_mono : ∀ i, t i ≤ t (i + 1) := fun i => by
    apply max_le_max_left
    have : (i : ℝ) / (rows.scale : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (rows.scale : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hsc.le
    linarith
  have hc_mono : ∀ i, c i ≤ c (i + 1) := fun i => by
    apply min_le_min_right
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hsc.le
  have ha_anti : ∀ i, a (i + 1) ≤ a i := fun i => by
    apply max_le_max_left
    have := mul_le_mul_of_nonneg_left (ht_mono i) hxR.le
    linarith
  have hct_sum : ∀ k, c k + t k = (k : ℝ) / (rows.scale : ℝ) := fun k => by
    simp only [c, t]
    rcases le_total ((k : ℝ) / (rows.scale : ℝ)) (z : ℝ) with hle | hge
    · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle), add_zero]
    · rw [min_eq_right hge, max_eq_right (sub_nonneg.mpr hge)]; ring
  -- Step 1: For every layer `i < rows.n`, `(rows.R i : ℝ) ≤ a (i + 1) ^ d`.
  have hlayer : ∀ i < rows.n, (rows.R i : ℝ) ≤ a (i + 1) ^ d := by
    intro i hi
    rcases le_or_gt (rows.level i) z with hle | hgt
    · have hleR : ((i + 1 : ℕ) : ℝ) / (rows.scale : ℝ) ≤ (z : ℝ) := by
        have : (((i : ℚ) + 1) / rows.scale : ℚ) ≤ z := hle
        exact_mod_cast this
      have ha1 : a (i + 1) = 1 := by
        simp only [a, t]
        rw [max_eq_left (sub_nonpos.mpr hleR), mul_zero, sub_zero, max_eq_right (by norm_num)]
      rw [ha1, one_pow]
      exact_mod_cast rows.upper i hi
    · rcases (rows.lower i hi).eq_or_lt with hR0 | hRpos
      · rw [← hR0, Rat.cast_zero]
        exact pow_nonneg (ha_nonneg _) d
      · by_contra! hlt
        have hRposR : (0 : ℝ) < (rows.R i : ℝ) := by exact_mod_cast hRpos
        have hRle1 : (rows.R i : ℝ) ≤ 1 := by exact_mod_cast rows.upper i hi
        let r : ℝ := (rows.R i : ℝ) ^ ((d : ℝ)⁻¹)
        have hr_pos : 0 < r := Real.rpow_pos_of_pos hRposR _
        have hr_pow : r ^ d = (rows.R i : ℝ) := by
          dsimp only [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hRposR.le,
            inv_mul_cancel₀ (by positivity : (d : ℝ) ≠ 0), Real.rpow_one]
        have hr_le1 : r ≤ 1 := by
          dsimp only [r]
          exact Real.rpow_le_one hRposR.le hRle1 (by positivity)
        have ha_lt_r : a (i + 1) < r := by
          by_contra! hr_le_a
          have hpow := pow_le_pow_left₀ hr_pos.le hr_le_a d
          rw [hr_pow] at hpow
          exact hlt.not_ge hpow
        obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn ha_lt_r
        have hv0 : (0 : ℚ) ≤ v := by
          have : (0 : ℝ) ≤ (v : ℝ) := (ha_nonneg (i + 1)).trans hv1.le
          exact_mod_cast this
        have hv_le1 : v ≤ 1 := by
          have : (v : ℝ) ≤ 1 := hv2.le.trans hr_le1
          exact_mod_cast this
        have hvd : v ^ d < rows.R i := by
          have hvdR : ((v ^ d : ℚ) : ℝ) < (rows.R i : ℝ) := by
            rw [Rat.cast_pow, ← hr_pow]
            exact pow_lt_pow_left₀ hv2 (by exact_mod_cast hv0) (by omega)
          exact_mod_cast hvdR
        have hbound := h i hi hgt v hv0 hv_le1 hvd
        have hboundR : (((i + 1 : ℕ) : ℝ) / (rows.scale : ℝ) - (z : ℝ)) * (x : ℝ) ≤ 1 - (v : ℝ) := by
          have h1 : (((i : ℚ) + 1) / rows.scale - z) * x ≤ 1 - v := hbound
          have h2 : ((((i : ℚ) + 1) / rows.scale - z) * x : ℝ) ≤ (1 - v : ℝ) := by
            exact_mod_cast h1
          simpa [Nat.cast_add, Nat.cast_one] using h2
        have ht_eq : t (i + 1) = ((i + 1 : ℕ) : ℝ) / (rows.scale : ℝ) - (z : ℝ) := by
          apply max_eq_right
          have hgtR : (z : ℝ) < ((i + 1 : ℕ) : ℝ) / (rows.scale : ℝ) := by
            have : z < ((i : ℚ) + 1) / rows.scale := hgt
            exact_mod_cast this
          linarith
        have hv_le_a : (v : ℝ) ≤ a (i + 1) := by
          apply le_trans _ (le_max_right 0 _)
          rw [ht_eq]
          linarith
        exact hv1.not_ge hv_le_a
  -- Step 2: Telescoping upper bound for each term `i`.
  have hstep : ∀ i : ℕ, (1 / (rows.scale : ℝ)) * a (i + 1) ^ d ≤
      (c (i + 1) - c i) + (1 / (((d : ℝ) + 1) * (x : ℝ))) * (a i ^ (d + 1) - a (i + 1) ^ (d + 1)) := by
    intro i
    have hsplit : (1 : ℝ) / (rows.scale : ℝ) = (c (i + 1) - c i) + (t (i + 1) - t i) := by
      have h1 := hct_sum i
      have h2 := hct_sum (i + 1)
      push_cast at h2
      rw [add_div] at h2
      linarith
    rw [hsplit, add_mul]
    have hterm1 : (c (i + 1) - c i) * a (i + 1) ^ d ≤ c (i + 1) - c i := by
      have hpow1 : a (i + 1) ^ d ≤ 1 := pow_le_one₀ (ha_nonneg _) (ha_le_one _)
      have hmul := mul_le_mul_of_nonneg_left hpow1 (sub_nonneg.mpr (hc_mono i))
      linarith only [hmul]
    have hterm2 : (t (i + 1) - t i) * a (i + 1) ^ d ≤
        (1 / (((d : ℝ) + 1) * (x : ℝ))) * (a i ^ (d + 1) - a (i + 1) ^ (d + 1)) := by
      rcases (ha_nonneg (i + 1)).eq_or_lt with ha0' | hapos
      · rw [← ha0', zero_pow (by omega : d ≠ 0), mul_zero]
        have hdiff : 0 ≤ a i ^ (d + 1) - 0 ^ (d + 1) := by
          rw [zero_pow (Nat.succ_ne_zero d), sub_zero]
          exact pow_nonneg (ha_nonneg i) _
        exact mul_nonneg (by positivity) hdiff
      · have h1 : 0 < 1 - (x : ℝ) * t (i + 1) := by
          by_contra! hle
          have : a (i + 1) = 0 := max_eq_left hle
          linarith
        have h2 : 0 < 1 - (x : ℝ) * t i := by
          have := mul_le_mul_of_nonneg_left (ht_mono i) hxR.le
          linarith
        have ha_i1 : a (i + 1) = 1 - (x : ℝ) * t (i + 1) := max_eq_right h1.le
        have ha_i : a i = 1 - (x : ℝ) * t i := max_eq_right h2.le
        have hdiff_eq : a i - a (i + 1) = (x : ℝ) * (t (i + 1) - t i) := by
          rw [ha_i, ha_i1]; ring
        have halg := real_pow_step_le d (ha_nonneg (i + 1)) (ha_anti i)
        rw [hdiff_eq] at halg
        have hden : 0 < ((d : ℝ) + 1) * (x : ℝ) := by positivity
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hden]
        linarith only [halg]
    exact add_le_add hterm1 hterm2
  -- Step 3: Sum over `range rows.n` and telescope.
  have hsum : (1 / (rows.scale : ℝ)) * ∑ i ∈ range rows.n, (rows.R i : ℝ) ≤
      (z : ℝ) + 1 / (((d : ℝ) + 1) * (x : ℝ)) := by
    calc
      (1 / (rows.scale : ℝ)) * ∑ i ∈ range rows.n, (rows.R i : ℝ)
          = ∑ i ∈ range rows.n, (1 / (rows.scale : ℝ)) * (rows.R i : ℝ) := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ range rows.n, (1 / (rows.scale : ℝ)) * a (i + 1) ^ d :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hlayer i (Finset.mem_range.mp hi)) (by positivity)
      _ ≤ ∑ i ∈ range rows.n,
            ((c (i + 1) - c i) +
              (1 / (((d : ℝ) + 1) * (x : ℝ))) * (a i ^ (d + 1) - a (i + 1) ^ (d + 1))) :=
          Finset.sum_le_sum fun i _ => hstep i
      _ = (∑ i ∈ range rows.n, (c (i + 1) - c i)) +
            (1 / (((d : ℝ) + 1) * (x : ℝ))) *
              ∑ i ∈ range rows.n, (a i ^ (d + 1) - a (i + 1) ^ (d + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (c rows.n - c 0) +
            (1 / (((d : ℝ) + 1) * (x : ℝ))) * (a 0 ^ (d + 1) - a rows.n ^ (d + 1)) := by
          rw [Finset.sum_range_sub c rows.n, Finset.sum_range_sub' (fun k => a k ^ (d + 1)) rows.n]
      _ ≤ (z : ℝ) + 1 / (((d : ℝ) + 1) * (x : ℝ)) := by
          rw [hc0, sub_zero, ha0, one_pow]
          have ha_last : 0 ≤ a rows.n ^ (d + 1) := pow_nonneg (ha_nonneg _) _
          have h2 : (1 / (((d : ℝ) + 1) * (x : ℝ))) * (1 - a rows.n ^ (d + 1)) ≤
              1 / (((d : ℝ) + 1) * (x : ℝ)) := by
            have := mul_le_mul_of_nonneg_left (sub_le_self 1 ha_last)
              (by positivity : 0 ≤ 1 / (((d : ℝ) + 1) * (x : ℝ)))
            linarith only [this]
          exact add_le_add (hc_le_z rows.n) h2
  have htot : (μ : ℝ) ≤ (1 / (rows.scale : ℝ)) * ∑ i ∈ range rows.n, (rows.R i : ℝ) := by
    have htotR : (μ : ℝ) * (rows.scale : ℝ) ≤ ∑ i ∈ range rows.n, (rows.R i : ℝ) := by
      have h1 := rows.total
      exact_mod_cast h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hsc]
    exact htotR
  have hmu : (μ : ℝ) - (z : ℝ) ≤ 1 / (((d : ℝ) + 1) * (x : ℝ)) := by linarith only [htot, hsum]
  have hfinal := mul_le_mul_of_nonneg_right hmu hxR.le
  calc
    ((μ : ℝ) - (z : ℝ)) * (x : ℝ) ≤ (1 / (((d : ℝ) + 1) * (x : ℝ))) * (x : ℝ) := hfinal
    _ = 1 / ((d : ℝ) + 1) := by field_simp [hxR.ne']

/-! ### 8. Concrete `Focus` Integral API: `fifth` (`17/100`), `sixth` (`145/1000`), `seventh` (`126/1000`) -/

/-- `Focus` API matching `High057.lean`'s `fifth_integral` (`A^5`: `1/6 ≤ 17/100`). -/
theorem fifth_integral {μ z x : ℚ} {rows : Layers μ} (hz : 0 ≤ z) (hx : 0 ≤ x)
    (h : ∀ i < rows.n, z < rows.level i → ∀ v : ℚ, 0 ≤ v → v ≤ 1 → v ^ 5 < rows.R i →
      (rows.level i - z) * x ≤ 1 - v) :
    (μ - z) * x ≤ 17 / 100 :=
  (nth_integral_exact (d := 5) (by decide) hz hx h).trans (by norm_num)

/-- `Focus.sixth` integral for Order-3 `A^6` (`1/7 ≤ 145/1000`, Track A `71.50b..71.90b`). -/
theorem sixth_integral {μ z x : ℚ} {rows : Layers μ} (hz : 0 ≤ z) (hx : 0 ≤ x)
    (h : ∀ i < rows.n, z < rows.level i → ∀ v : ℚ, 0 ≤ v → v ≤ 1 → v ^ 6 < rows.R i →
      (rows.level i - z) * x ≤ 1 - v) :
    (μ - z) * x ≤ 145 / 1000 :=
  (nth_integral_exact (d := 6) (by decide) hz hx h).trans (by norm_num)

/-- `Focus.seventh` integral for Order-4 `A^7` (`1/8 ≤ 126/1000`, Track B `72.00b`). -/
theorem seventh_integral {μ z x : ℚ} {rows : Layers μ} (hz : 0 ≤ z) (hx : 0 ≤ x)
    (h : ∀ i < rows.n, z < rows.level i → ∀ v : ℚ, 0 ≤ v → v ≤ 1 → v ^ 7 < rows.R i →
      (rows.level i - z) * x ≤ 1 - v) :
    (μ - z) * x ≤ 126 / 1000 :=
  (nth_integral_exact (d := 7) (by decide) hz hx h).trans (by norm_num)

/-- Abstract layer-leakage `Focus` structure for arbitrary ambient dimension `d ≥ 1`,
decoupled from any specific `MvPolynomial` box so both `Order-3` (`d = 6`) and
`Order-4` (`d = 7`) plug directly into `Focus.nth`, `Focus.sixth`, and `Focus.seventh`. -/
structure Focus (d : ℕ) {μ : ℚ} (rows : Layers μ) where
  layer : ∀ i < rows.n, 0 < rows.R i → Residual d (rows.R i)

namespace Focus

/-- Dimension-generic `Focus.nth` total-width bound: given per-site weights `ℓ i ≥ 0`
whose sum at every layer `a = rows.level i > b₀` is bounded by the normalized `d`-dim
drop stream `(a - x₀) * ∑ ℓ i ≤ streamN (dropScaleN d ((b₀ - x₀)/(a - x₀))) d P.r`,
we obtain `(μ - b₀) * ∑ ℓ i ≤ 1 / (d + 1)`. -/
theorem nth {d : ℕ} (hd : 1 ≤ d) {μ b₀ x₀ : ℚ} {rows : Layers μ}
    (F : Focus d rows) {ι : Type*} {U : Finset ι} {ℓ : ι → ℚ}
    (ha : x₀ ≤ b₀) (hb : 0 ≤ b₀) (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hle : ∀ i, (hi : i < rows.n) → b₀ < rows.level i → (hR : 0 < rows.R i) →
      (rows.level i - x₀) * (∑ j ∈ U, ℓ j) ≤
        streamN (dropScaleN d ((b₀ - x₀) / (rows.level i - x₀))) d (F.layer i hi hR).r) :
    (μ - b₀) * (∑ j ∈ U, ℓ j) ≤ 1 / ((d : ℚ) + 1) := by
  apply nth_integral_exact (d := d) hd hb (Finset.sum_nonneg ho)
  intro i hi hgt v hv hw hr
  have hR : 0 < rows.R i := (pow_nonneg hv d).trans_lt hr
  have hpos : 0 < rows.level i - x₀ := sub_pos.mpr (ha.trans_lt hgt)
  set x := (b₀ - x₀) / (rows.level i - x₀) with hx_def
  have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr ha) hpos.le
  have hx1 : x ≤ 1 := (div_le_one hpos).mpr (sub_le_sub hgt.le le_rfl)
  have hfactor : rows.level i - b₀ = (1 - x) * (rows.level i - x₀) := by
    rw [hx_def, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    ring
  rw [hfactor, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hle i hi hgt hR) (sub_nonneg.mpr hx1)).trans
    ((F.layer i hi hR).leak hd hR hx0 hx1 hv hw hr.le)

/-- `Focus.fifth` (`A^5`, `17/100 >= 1/6`). -/
theorem fifth {μ b₀ x₀ : ℚ} {rows : Layers μ}
    (F : Focus 5 rows) {ι : Type*} {U : Finset ι} {ℓ : ι → ℚ}
    (ha : x₀ ≤ b₀) (hb : 0 ≤ b₀) (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hle : ∀ i, (hi : i < rows.n) → b₀ < rows.level i → (hR : 0 < rows.R i) →
      (rows.level i - x₀) * (∑ j ∈ U, ℓ j) ≤
        streamN (dropScaleN 5 ((b₀ - x₀) / (rows.level i - x₀))) 5 (F.layer i hi hR).r) :
    (μ - b₀) * (∑ j ∈ U, ℓ j) ≤ 17 / 100 :=
  (F.nth (by decide) ha hb ho hle).trans (by norm_num)

/-- `Focus.sixth` (`A^6`, Order-3 Track A, `145/1000 >= 1/7`). -/
theorem sixth {μ b₀ x₀ : ℚ} {rows : Layers μ}
    (F : Focus 6 rows) {ι : Type*} {U : Finset ι} {ℓ : ι → ℚ}
    (ha : x₀ ≤ b₀) (hb : 0 ≤ b₀) (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hle : ∀ i, (hi : i < rows.n) → b₀ < rows.level i → (hR : 0 < rows.R i) →
      (rows.level i - x₀) * (∑ j ∈ U, ℓ j) ≤
        streamN (dropScaleN 6 ((b₀ - x₀) / (rows.level i - x₀))) 6 (F.layer i hi hR).r) :
    (μ - b₀) * (∑ j ∈ U, ℓ j) ≤ 145 / 1000 :=
  (F.nth (by decide) ha hb ho hle).trans (by norm_num)

/-- `Focus.seventh` (`A^7`, Order-4 Track B, `126/1000 >= 1/8`). -/
theorem seventh {μ b₀ x₀ : ℚ} {rows : Layers μ}
    (F : Focus 7 rows) {ι : Type*} {U : Finset ι} {ℓ : ι → ℚ}
    (ha : x₀ ≤ b₀) (hb : 0 ≤ b₀) (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hle : ∀ i, (hi : i < rows.n) → b₀ < rows.level i → (hR : 0 < rows.R i) →
      (rows.level i - x₀) * (∑ j ∈ U, ℓ j) ≤
        streamN (dropScaleN 7 ((b₀ - x₀) / (rows.level i - x₀))) 7 (F.layer i hi hR).r) :
    (μ - b₀) * (∑ j ∈ U, ℓ j) ≤ 126 / 1000 :=
  (F.nth (by decide) ha hb ho hle).trans (by norm_num)

end Focus

end K72Core.ResidualN

