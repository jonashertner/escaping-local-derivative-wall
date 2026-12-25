/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ProximityPrize.SubmissionLower.O3DivisorBox
import ProximityPrize.SubmissionLower.High021
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
# Theorem B2-Crack: Codim-2 Symbolic-Power Box Theorem for Order-3 `Fin 6` (`O3B2Crack`)

Proves `Theorem B2-Crack` unconditionally in elementary multivariate polynomial algebra (zero
`FaithfullyFlat`, zero `Zariski-Nagata`, zero `SymbolicPower` imports):

Let `N : Atlas71.Multi.Net Ω (Fin 6)` be an Order-3 `Fin 6` filtration (`U=0, V=1, W=2, Z=3,
S=4, T=5`) satisfying:
- `N.V 0 ≤ boxSpace3 Ω D w A_S B_T`,
- `N.w 4 = C`, `N.w 5 = C` (`0 < C`), `L₀ := N.top P`, `L₀ + (w / 2 + 1) * C ≤ N.T`,
and let `P : Ideal (R6 Ω)` be ANY prime ideal satisfying:
1. `isAxis`: `P ∩ Ω[U, V, W, Z] = ⊥` (`∀ g : MvPolynomial (Fin 4) Ω, g.rename embedJet6 ∈ P → g = 0`),
2. `nonCollapsed`: `P ∩ Ω[U, V, S, T] = ⊥` (`∀ g : MvPolynomial (Fin 4) Ω, g.rename embedBase6 ∈ P → g = 0`),
3. `separable`: `[Frac(R6 Ω ⧸ P) : Frac(Ω[U, V, W, Z])] < p` (`CharP Ω p`, `p.Prime`, `w / 2 + 1 < p`).

Then:
1. For every `1 ≤ j ≤ w / 2 + 1`, `N.V (L₀ + j * C) ⊓ lowWZ3 Ω D w A_S B_T j = ⊥`, so
   `finrank Ω (N.V (L₀ + j * C)) ≤ wzTailCount D w j * ((A_S + 1) * (B_T + 1))`.
2. At `j = w / 2 + 1`, `wzTailCount D w (w / 2 + 1) = 0`, so `N.V (L₀ + (w / 2 + 1) * C) = ⊥`.
3. Summing via `O3DivisorBox.icount` yields the exact normalized mass ceiling
   `μ * rows.scale ≤ L₀ + C * (b2CrackSum3 D w : ℚ) / (jetSlots3 D w : ℚ)` (with `scale` normalized
   by `boxSpace3`, or scaled by the exact TRUE `vol4 = wp^3 * (24*Dp - 11*wp) / 864`), giving:
   - `Box_3(4000, 1764)`: `(864 * b2CrackSum3 4000 1764) / (4004 * vol4TrueNum 4004 1770) < 93 / 1000` (`0.09182`)
   - `Box_3(6000, 2646)`: `(864 * b2CrackSum3 6000 2646) / (6004 * vol4TrueNum 6004 2652) < 93 / 1000` (`0.09192`)
   - `Box_3(4000, 2060)`: `(864 * b2CrackSum3 4000 2060) / (4004 * vol4TrueNum 4004 2066) < 108 / 1000` (`0.10733`)
   killing ALL Order-3 `HyperParent6` (`isAxis = true` 2nd-order Moving ODE prolongations) up to `71.65b`!
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace Order3.O3B2Crack

open Finset MvPolynomial Module
open scoped Classical

open K72Core.ResidualN
open Order3.O3Weigh6 Order3.O3DivisorBox
open Atlas71.Multi (Net)

/-! ### 1. Univariate Separable Derivative Divisibility -/

/-- Over a field `K`, for any polynomial `μ` and any `m : ℕ`,
`derivative^[m] (μ ^ m * q) ≡ m! • (derivative μ) ^ m * q [mod μ]`. -/
private lemma dvd_iterate_derivative_pow_mul {K : Type*} [Field K]
    (μ : Polynomial K) : ∀ (m : ℕ) (q : Polynomial K),
    μ ∣ Polynomial.derivative^[m] (μ ^ m * q) -
      Polynomial.C (m.factorial : K) * (Polynomial.derivative μ) ^ m * q := by
  intro m
  induction m with
  | zero =>
    intro q
    simp
  | succ m ih =>
    intro q
    rw [Function.iterate_succ_apply]
    have hderiv : Polynomial.derivative (μ ^ (m + 1) * q) =
        μ ^ m * (Polynomial.C ((m + 1 : ℕ) : K) * Polynomial.derivative μ * q +
          μ * Polynomial.derivative q) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, show m + 1 - 1 = m by omega]
      simp only [Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
      ring
    rw [hderiv]
    -- Split `derivative^[m]` over `μ^m * A + μ^m * (μ * q')`.
    have hlin : ∀ (n : ℕ) (f g : Polynomial K),
        Polynomial.derivative^[n] (f + g) =
          Polynomial.derivative^[n] f + Polynomial.derivative^[n] g := by
      intro n f g
      induction n with
      | zero => rfl
      | succ n ih' => simp only [Function.iterate_succ_apply', ih', map_add]
    have hmul_add : μ ^ m * (Polynomial.C ((m + 1 : ℕ) : K) * Polynomial.derivative μ * q +
        μ * Polynomial.derivative q) =
        μ ^ m * (Polynomial.C ((m + 1 : ℕ) : K) * Polynomial.derivative μ * q) +
        μ ^ (m + 1) * Polynomial.derivative q := by ring
    rw [hmul_add, hlin]
    -- Second term `derivative^[m] (μ^(m+1) * q')` is divisible by `μ`!
    have hdvd_extra : ∀ (n : ℕ) (r : Polynomial K), μ ∣ Polynomial.derivative^[n] (μ ^ (n + 1) * r) := by
      intro n
      induction n with
      | zero =>
        intro r
        simp
      | succ n ihn =>
        intro r
        rw [Function.iterate_succ_apply]
        have hd : Polynomial.derivative (μ ^ (n + 2) * r) =
            μ ^ (n + 1) * (Polynomial.C ((n + 2 : ℕ) : K) * Polynomial.derivative μ * r +
              μ * Polynomial.derivative r) := by
          rw [Polynomial.derivative_mul, Polynomial.derivative_pow, show n + 2 - 1 = n + 1 by omega]
          simp only [Nat.cast_add, Nat.cast_ofNat, Polynomial.C_add, Polynomial.C_ofNat]
          ring
        rw [hd]
        exact ihn _
    have h1 := ih (Polynomial.C ((m + 1 : ℕ) : K) * Polynomial.derivative μ * q)
    have h2 := hdvd_extra m (Polynomial.derivative q)
    have hrew :
        Polynomial.derivative^[m] (μ ^ m * (Polynomial.C ((m + 1 : ℕ) : K) * Polynomial.derivative μ * q)) +
          Polynomial.derivative^[m] (μ ^ (m + 1) * Polynomial.derivative q) -
          Polynomial.C ((m + 1).factorial : K) * Polynomial.derivative μ ^ (m + 1) * q =
        (Polynomial.derivative^[m] (μ ^ m * (Polynomial.C ((m + 1 : ℕ) : K) * Polynomial.derivative μ * q)) -
          Polynomial.C (m.factorial : K) * Polynomial.derivative μ ^ m *
            (Polynomial.C ((m + 1 : ℕ) : K) * Polynomial.derivative μ * q)) +
          Polynomial.derivative^[m] (μ ^ (m + 1) * Polynomial.derivative q) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [map_mul]
      ring
    rw [hrew]
    exact dvd_add h1 h2

/-- A prime `p` cannot divide `n!` when `n < p`. -/
private lemma not_dvd_factorial_of_lt {p n : ℕ} (hp : Nat.Prime p) (hnp : n < p) :
    ¬ p ∣ n.factorial := by
  induction n with
  | zero =>
    intro h
    rw [Nat.factorial_zero] at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.two_le
    omega
  | succ n ih =>
    intro h
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos n) h1
      omega
    · exact ih (by omega) h2

/-- **Univariate Separable Divisibility Lemma:**
If `μ ∈ K[X]` is separable (`IsCoprime μ (derivative μ)`), `char K = p` prime, `n < p`, and
`μ ∣ derivative^[a] g` for all `a < n`, then `μ ^ n ∣ g`. -/
theorem pow_dvd_of_deriv_dvd {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime)
    {μ g : Polynomial K} (hsep : IsCoprime μ (Polynomial.derivative μ))
    {n : ℕ} (hnp : n < p)
    (hdvd : ∀ a < n, μ ∣ Polynomial.derivative^[a] g) :
    μ ^ n ∣ g := by
  induction n with
  | zero => exact one_dvd g
  | succ n ih =>
    obtain ⟨q, rfl⟩ := ih (by omega) (fun a ha => hdvd a (by omega))
    have h1 : μ ∣ Polynomial.derivative^[n] (μ ^ n * q) := hdvd n (Nat.lt_succ_self n)
    have h2 := dvd_iterate_derivative_pow_mul μ n q
    have h3 : μ ∣ Polynomial.C (n.factorial : K) * (Polynomial.derivative μ) ^ n * q := by
      have hsub := dvd_sub h1 h2
      simpa using hsub
    have hfac_ne : (n.factorial : K) ≠ 0 := by
      intro hz
      exact not_dvd_factorial_of_lt hp (by omega) ((CharP.cast_eq_zero_iff K p _).mp hz)
    have h4 : μ ∣ (Polynomial.derivative μ) ^ n * q := by
      have hinv : Polynomial.C ((n.factorial : K)⁻¹) *
          (Polynomial.C (n.factorial : K) * (Polynomial.derivative μ) ^ n * q) =
          (Polynomial.derivative μ) ^ n * q := by
        rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hfac_ne, map_one, one_mul]
      rw [← hinv]
      exact dvd_mul_of_dvd_right h3 _
    have hq : μ ∣ q := (hsep.pow_right (n := n)).dvd_of_dvd_mul_left h4
    obtain ⟨r, rfl⟩ := hq
    exact ⟨r, by ring⟩

/-! ### 2. Bivariate Polynomial Ideal-Power Lemma via Shear Automorphism -/

private lemma pderiv_pow_self {K : Type*} [CommRing K] {σ : Type*} [DecidableEq σ]
    (i : σ) (n : ℕ) :
    MvPolynomial.pderiv i ((MvPolynomial.X i : MvPolynomial σ K) ^ n) =
      (n : MvPolynomial σ K) * (MvPolynomial.X i) ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X_self, mul_one,
      Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel]
      push_cast
      ring

private lemma pderiv_pow_of_ne {K : Type*} [CommRing K] {σ : Type*} [DecidableEq σ]
    {i j : σ} (h : j ≠ i) (n : ℕ) :
    MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial σ K) ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X_of_ne h,
      zero_mul, mul_zero, add_zero]

/-- Lift a univariate polynomial `f ∈ K[X]` into `K[X₀, X₁]` in variable `0`. -/
private def liftX0 {K : Type*} [CommSemiring K] : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 2))

private lemma liftX0_apply {K : Type*} [CommSemiring K] (f : Polynomial K) :
    liftX0 f = Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) f := rfl

private lemma pderiv_zero_liftX0 {K : Type*} [Field K] (f : Polynomial K) :
    MvPolynomial.pderiv (0 : Fin 2) (liftX0 f) = liftX0 (Polynomial.derivative f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    simp only [liftX0_apply, Polynomial.aeval_monomial, algebraMap_eq,
      Polynomial.derivative_monomial]
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
    cases n with
    | zero => simp
    | succ n =>
      rw [pderiv_pow_self, Nat.add_sub_cancel]
      simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one, map_natCast]
      ring

private lemma pderiv_one_liftX0 {K : Type*} [Field K] (f : Polynomial K) :
    MvPolynomial.pderiv (1 : Fin 2) (liftX0 f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | monomial n c =>
    simp only [liftX0_apply, Polynomial.aeval_monomial, algebraMap_eq]
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      pderiv_pow_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]

/-- Evaluation at `X₁ = 0` mapping `K[X₀, X₁] →ₐ[K] K[X]`. -/
private def evalY0 {K : Type*} [CommSemiring K] : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![Polynomial.X, 0]

private lemma evalY0_liftX0 {K : Type*} [CommSemiring K] (f : Polynomial K) :
    evalY0 (liftX0 f) = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    simp [liftX0_apply, evalY0, Polynomial.C_mul_X_pow_eq_monomial]

private lemma evalY0_X0 {K : Type*} [CommSemiring K] :
    evalY0 (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) = Polynomial.X := by
  simp [evalY0]

private lemma evalY0_X1 {K : Type*} [CommSemiring K] :
    evalY0 (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) = 0 := by
  simp [evalY0]

private lemma evalY0_pderiv_zero {K : Type*} [Field K] (g : MvPolynomial (Fin 2) K) :
    evalY0 (MvPolynomial.pderiv (0 : Fin 2) g) = Polynomial.derivative (evalY0 g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [evalY0]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change evalY0 (MvPolynomial.pderiv 0 (p * MvPolynomial.X 0)) =
        Polynomial.derivative (evalY0 (p * MvPolynomial.X 0))
      simp only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one,
        evalY0_X0, Polynomial.derivative_mul, Polynomial.derivative_X, hp, map_add]
    · change evalY0 (MvPolynomial.pderiv 0 (p * MvPolynomial.X 1)) =
        Polynomial.derivative (evalY0 (p * MvPolynomial.X 1))
      simp only [map_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero,
        evalY0_X1, Polynomial.derivative_zero]

private lemma evalY0_iterate_pderiv_zero {K : Type*} [Field K] (a : ℕ) (g : MvPolynomial (Fin 2) K) :
    evalY0 ((MvPolynomial.pderiv (0 : Fin 2))^[a] g) = Polynomial.derivative^[a] (evalY0 g) := by
  induction a generalizing g with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', evalY0_pderiv_zero, ih]

/-- Extract the `b`-th `X₁`-coefficient of `G ∈ K[X₀, X₁]` as a univariate polynomial in `K[X]`. -/
private def yCoeff {K : Type*} [Field K] (G : MvPolynomial (Fin 2) K) (b : ℕ) : Polynomial K :=
  ∑ m ∈ G.support.filter (fun m => m 1 = b), Polynomial.monomial (m 0) (G.coeff m)

private lemma decompose_y {K : Type*} [Field K] (G : MvPolynomial (Fin 2) K) (j : ℕ) :
    ∃ H : MvPolynomial (Fin 2) K,
      G = (∑ b ∈ Finset.range j, liftX0 (yCoeff G b) * (MvPolynomial.X (1 : Fin 2)) ^ b) +
        (MvPolynomial.X (1 : Fin 2)) ^ j * H := by
  let H : MvPolynomial (Fin 2) K :=
    ∑ m ∈ G.support.filter (fun m => j ≤ m 1),
      MvPolynomial.C (G.coeff m) * (MvPolynomial.X (0 : Fin 2)) ^ (m 0) *
        (MvPolynomial.X (1 : Fin 2)) ^ (m 1 - j)
  refine ⟨H, ?_⟩
  have hG : G = ∑ m ∈ G.support,
      MvPolynomial.C (G.coeff m) * (MvPolynomial.X (0 : Fin 2)) ^ (m 0) *
        (MvPolynomial.X (1 : Fin 2)) ^ (m 1) := by
    conv_lhs => rw [G.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  have hsplit :
      (∑ m ∈ G.support, MvPolynomial.C (G.coeff m) * (MvPolynomial.X (0 : Fin 2)) ^ (m 0) *
          (MvPolynomial.X (1 : Fin 2)) ^ (m 1)) =
      (∑ m ∈ G.support.filter (fun m => m 1 < j),
          MvPolynomial.C (G.coeff m) * (MvPolynomial.X (0 : Fin 2)) ^ (m 0) *
            (MvPolynomial.X (1 : Fin 2)) ^ (m 1)) +
      (∑ m ∈ G.support.filter (fun m => ¬ m 1 < j),
          MvPolynomial.C (G.coeff m) * (MvPolynomial.X (0 : Fin 2)) ^ (m 0) *
            (MvPolynomial.X (1 : Fin 2)) ^ (m 1)) :=
    (Finset.sum_filter_add_sum_filter_not G.support (fun m => m 1 < j) _).symm
  conv_lhs => rw [hG, hsplit]
  congr 1
  · -- Low-degree part `< j` matches `∑ b < j, liftX0 (yCoeff G b) * X₁^b`.
    have hlow :
        (∑ b ∈ Finset.range j, liftX0 (yCoeff G b) * (MvPolynomial.X (1 : Fin 2)) ^ b) =
        ∑ b ∈ Finset.range j, ∑ m ∈ G.support.filter (fun m => m 1 = b),
          MvPolynomial.C (G.coeff m) * (MvPolynomial.X (0 : Fin 2)) ^ (m 0) *
            (MvPolynomial.X (1 : Fin 2)) ^ (m 1) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [yCoeff, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : m 1 = b := (Finset.mem_filter.mp hm).2
      simp only [liftX0_apply, Polynomial.aeval_monomial, algebraMap_eq, hm1]
    rw [hlow, ← Finset.sum_fiberwise_of_maps_to
        (s := G.support.filter (fun m => m 1 < j))
        (g := fun m : Fin 2 →₀ ℕ => m 1) (t := Finset.range j)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      have hbj : b < j := Finset.mem_range.mp hb
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hm, _⟩, rfl⟩; exact ⟨hm, rfl⟩
      · rintro ⟨hm, rfl⟩; exact ⟨⟨hm, hbj⟩, rfl⟩
    · intro m hm
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  · -- High-degree part `≥ j` factors out `X₁^j`.
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ fun m hm => ?_
    · ext m; simp only [Finset.mem_filter, not_lt]
    · have hm1 : j ≤ m 1 := by
        have := (Finset.mem_filter.mp hm).2
        omega
      have hpow : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (m 1) =
          (MvPolynomial.X (1 : Fin 2)) ^ j * (MvPolynomial.X (1 : Fin 2)) ^ (m 1 - j) := by
        rw [← pow_add, Nat.add_sub_of_le hm1]
      rw [hpow]
      ring

private lemma pderiv_one_pow_X1 {K : Type*} [Field K] :
    ∀ (b k : ℕ),
      (MvPolynomial.pderiv (1 : Fin 2))^[b] ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ k) =
        if b ≤ k then
          MvPolynomial.C ((Nat.descFactorial k b : ℕ) : K) * (MvPolynomial.X (1 : Fin 2)) ^ (k - b)
        else 0 := by
  intro b
  induction b with
  | zero =>
    intro k
    simp
  | succ b ih =>
    intro k
    rw [Function.iterate_succ_apply, pderiv_pow_self]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, show ¬ b + 1 ≤ 0 by omega, ↓reduceIte]
      have h0 : ∀ n : ℕ, (MvPolynomial.pderiv (1 : Fin 2))^[n] (0 : MvPolynomial (Fin 2) K) = 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn => simp [Function.iterate_succ_apply', ihn]
      exact h0 b
    | succ k =>
      have hscale : ∀ (n : ℕ) (c : K) (f : MvPolynomial (Fin 2) K),
          (MvPolynomial.pderiv (1 : Fin 2))^[n] (MvPolynomial.C c * f) =
            MvPolynomial.C c * (MvPolynomial.pderiv (1 : Fin 2))^[n] f := by
        intro n c f
        induction n with
        | zero => rfl
        | succ n ihn =>
          rw [Function.iterate_succ_apply', ihn, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
            zero_mul, zero_add, ← Function.iterate_succ_apply' (MvPolynomial.pderiv (1 : Fin 2))]
      have hnat : ((k + 1 : ℕ) : MvPolynomial (Fin 2) K) = MvPolynomial.C ((k + 1 : ℕ) : K) :=
        (map_natCast (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) (k + 1)).symm
      rw [Nat.add_sub_cancel, hnat, hscale, ih k]
      by_cases hbk : b ≤ k
      · have hbk' : b + 1 ≤ k + 1 := by omega
        simp only [hbk, hbk', ↓reduceIte]
        rw [← mul_assoc, ← map_mul, Nat.add_sub_add_right]
        congr 2
        rw [Nat.succ_descFactorial_succ]
        push_cast
        ring
      · have hbk' : ¬ b + 1 ≤ k + 1 := by omega
        simp only [hbk, hbk', ↓reduceIte, mul_zero]

private lemma pderiv_one_mul_liftX0 {K : Type*} [Field K]
    (b : ℕ) (f : Polynomial K) (g : MvPolynomial (Fin 2) K) :
    (MvPolynomial.pderiv (1 : Fin 2))^[b] (liftX0 f * g) =
      liftX0 f * (MvPolynomial.pderiv (1 : Fin 2))^[b] g := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_mul, pderiv_one_liftX0, zero_mul,
      zero_add, ← Function.iterate_succ_apply' (MvPolynomial.pderiv (1 : Fin 2))]

private lemma evalY0_pderiv_one_eq_factorial_yCoeff {K : Type*} [Field K]
    (G : MvPolynomial (Fin 2) K) (b : ℕ) :
    evalY0 ((MvPolynomial.pderiv (1 : Fin 2))^[b] G) =
      Polynomial.C (b.factorial : K) * yCoeff G b := by
  obtain ⟨H, hG⟩ := decompose_y G (b + 1)
  have hlin : ∀ (n : ℕ) (f g : MvPolynomial (Fin 2) K),
      (MvPolynomial.pderiv (1 : Fin 2))^[n] (f + g) =
        (MvPolynomial.pderiv (1 : Fin 2))^[n] f + (MvPolynomial.pderiv (1 : Fin 2))^[n] g := by
    intro n f g
    induction n with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ih]
  have hsum : ∀ (n : ℕ) (s : Finset ℕ) (F : ℕ → MvPolynomial (Fin 2) K),
      (MvPolynomial.pderiv (1 : Fin 2))^[n] (∑ k ∈ s, F k) =
        ∑ k ∈ s, (MvPolynomial.pderiv (1 : Fin 2))^[n] (F k) := by
    intro n s F
    induction n with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ih, map_sum]
  -- Show `evalY0 (pderiv 1 ^[b] (X₁^(b+1) * H)) = 0` by Leibniz induction on `b`.
  have hhigh : ∀ (n : ℕ) (Q : MvPolynomial (Fin 2) K),
      evalY0 ((MvPolynomial.pderiv (1 : Fin 2))^[n] ((MvPolynomial.X (1 : Fin 2)) ^ (n + 1) * Q)) = 0 := by
    intro n
    induction n with
    | zero =>
      intro Q
      simp [evalY0_X1]
    | succ n ih =>
      intro Q
      rw [Function.iterate_succ_apply, MvPolynomial.pderiv_mul, pderiv_pow_self,
        show n + 2 - 1 = n + 1 by omega]
      have hrew :
          ((n + 2 : ℕ) : MvPolynomial (Fin 2) K) * (MvPolynomial.X (1 : Fin 2)) ^ (n + 1) * Q +
            (MvPolynomial.X (1 : Fin 2)) ^ (n + 2) * MvPolynomial.pderiv 1 Q =
          (MvPolynomial.X (1 : Fin 2)) ^ (n + 1) *
            (((n + 2 : ℕ) : MvPolynomial (Fin 2) K) * Q +
              MvPolynomial.X (1 : Fin 2) * MvPolynomial.pderiv 1 Q) := by ring
      rw [hrew]
      exact ih _
  conv_lhs => rw [hG]
  rw [hlin, map_add, hhigh b H, add_zero, hsum, map_sum]
  rw [Finset.sum_eq_single b]
  · rw [pderiv_one_mul_liftX0, pderiv_one_pow_X1]
    simp only [le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
      Nat.descFactorial_self, map_mul, evalY0_liftX0]
    simp only [evalY0, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
    ring
  · intro k hk hne
    have hkb : ¬ b ≤ k := by
      have := Finset.mem_range.mp hk
      omega
    rw [pderiv_one_mul_liftX0, pderiv_one_pow_X1]
    simp only [hkb, ↓reduceIte, mul_zero, map_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self b)))

/-- Shear `K`-algebra equivalence `τ_q : K[X₀, X₁] ≃ₐ[K] K[X₀, X₁]` sending
`X₀ ↦ X₀`, `X₁ ↦ X₁ + q(X₀)`. -/
private def shearEquiv {K : Type*} [Field K] (q : Polynomial K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  let fwd : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1 + liftX0 q]
  let bwd : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1 - liftX0 q]
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [fwd, bwd]
      · change fwd (bwd (MvPolynomial.X 1)) = MvPolynomial.X 1
        have hlift : ∀ r : Polynomial K, fwd (liftX0 r) = liftX0 r := by
          intro r
          induction r using Polynomial.induction_on' with
          | add a b ha hb => simp only [map_add, ha, hb]
          | monomial n c => simp [fwd, liftX0_apply, Polynomial.aeval_monomial]
        have hX1 : fwd (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1 + liftX0 q := by simp [fwd]
        have hbwd1 : bwd (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1 - liftX0 q := by simp [bwd]
        rw [hbwd1, map_sub, hX1, hlift]
        ring)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [fwd, bwd]
      · change bwd (fwd (MvPolynomial.X 1)) = MvPolynomial.X 1
        have hlift : ∀ r : Polynomial K, bwd (liftX0 r) = liftX0 r := by
          intro r
          induction r using Polynomial.induction_on' with
          | add a b ha hb => simp only [map_add, ha, hb]
          | monomial n c => simp [bwd, liftX0_apply, Polynomial.aeval_monomial]
        have hX1 : bwd (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1 - liftX0 q := by simp [bwd]
        have hfwd1 : fwd (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1 + liftX0 q := by simp [fwd]
        rw [hfwd1, map_add, hX1, hlift]
        ring)

private lemma shearEquiv_C {K : Type*} [Field K] (q : Polynomial K) (c : K) :
    shearEquiv q (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]

private lemma shearEquiv_X0 {K : Type*} [Field K] (q : Polynomial K) :
    shearEquiv q (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X 0 := by
  change MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1 + liftX0 q]
    (MvPolynomial.X 0) = MvPolynomial.X 0
  simp

private lemma shearEquiv_X1 {K : Type*} [Field K] (q : Polynomial K) :
    shearEquiv q (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1 + liftX0 q := by
  change MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1 + liftX0 q]
    (MvPolynomial.X 1) = MvPolynomial.X 1 + liftX0 q
  simp

private lemma shearEquiv_symm_X1 {K : Type*} [Field K] (q : Polynomial K) :
    (shearEquiv q).symm (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1 - liftX0 q := by
  change MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1 - liftX0 q]
    (MvPolynomial.X 1) = MvPolynomial.X 1 - liftX0 q
  simp

private lemma shearEquiv_liftX0 {K : Type*} [Field K] (q f : Polynomial K) :
    shearEquiv q (liftX0 f) = liftX0 f := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial n c =>
    simp only [liftX0_apply, Polynomial.aeval_monomial, algebraMap_eq, map_mul, map_pow,
      shearEquiv_C, shearEquiv_X0]

private lemma pderiv_one_shearEquiv {K : Type*} [Field K] (q : Polynomial K)
    (g : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv (1 : Fin 2) (shearEquiv q g) =
      shearEquiv q (MvPolynomial.pderiv (1 : Fin 2) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => rw [shearEquiv_C, MvPolynomial.pderiv_C, map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X p i hp =>
    fin_cases i
    · change MvPolynomial.pderiv 1 (shearEquiv q (p * MvPolynomial.X 0)) =
        shearEquiv q (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0))
      rw [map_mul, MvPolynomial.pderiv_mul, hp, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
        shearEquiv_X0, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        map_zero, mul_zero]
    · change MvPolynomial.pderiv 1 (shearEquiv q (p * MvPolynomial.X 1)) =
        shearEquiv q (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1))
      rw [map_mul, MvPolynomial.pderiv_mul, hp, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
        shearEquiv_X1, map_add, MvPolynomial.pderiv_X_self, pderiv_one_liftX0, add_zero, map_one]

private lemma pderiv_zero_shearEquiv {K : Type*} [Field K] (q : Polynomial K)
    (g : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv (0 : Fin 2) (shearEquiv q g) =
      shearEquiv q (MvPolynomial.pderiv (0 : Fin 2) g +
        liftX0 (Polynomial.derivative q) * MvPolynomial.pderiv (1 : Fin 2) g) := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    rw [shearEquiv_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C,
      mul_zero, add_zero, map_zero]
  | add a b ha hb =>
    simp only [map_add, ha, hb, mul_add]
    ring
  | mul_X p i hp =>
    fin_cases i
    · change MvPolynomial.pderiv 0 (shearEquiv q (p * MvPolynomial.X 0)) =
        shearEquiv q (MvPolynomial.pderiv 0 (p * MvPolynomial.X 0) +
          liftX0 (Polynomial.derivative q) * MvPolynomial.pderiv 1 (p * MvPolynomial.X 0))
      rw [map_mul, MvPolynomial.pderiv_mul, hp, shearEquiv_X0, MvPolynomial.pderiv_X_self, mul_one,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero]
      simp only [map_add, map_mul, shearEquiv_X0]
      ring
    · change MvPolynomial.pderiv 0 (shearEquiv q (p * MvPolynomial.X 1)) =
        shearEquiv q (MvPolynomial.pderiv 0 (p * MvPolynomial.X 1) +
          liftX0 (Polynomial.derivative q) * MvPolynomial.pderiv 1 (p * MvPolynomial.X 1))
      have hd : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1 + liftX0 q) =
          liftX0 (Polynomial.derivative q) := by
        rw [map_add, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add,
          pderiv_zero_liftX0]
      rw [map_mul, MvPolynomial.pderiv_mul, hp, shearEquiv_X1, hd, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one]
      simp only [map_add, map_mul, shearEquiv_X1, shearEquiv_liftX0]
      ring

/-- Closure under `K[X₀, X₁]`-multiplication of the partial-derivative vanishing ideal `I_q`-order. -/
private lemma pderiv_ideal_mul_left {K : Type*} [Field K] (I : Ideal (MvPolynomial (Fin 2) K)) :
    ∀ (k : ℕ) (c h : MvPolynomial (Fin 2) K),
      (∀ a b : ℕ, a + b < k →
        (MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b] h) ∈ I) →
      ∀ a b : ℕ, a + b < k →
        (MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b] (c * h)) ∈ I := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ hlt; omega
  | succ k ih =>
    intro c h hh a b hab
    cases a with
    | zero =>
      cases b with
      | zero =>
        simpa using I.mul_mem_left c (hh 0 0 (by omega))
      | succ b =>
        rw [Function.iterate_zero_apply, Function.iterate_succ_apply, MvPolynomial.pderiv_mul]
        have hlin : ∀ (n : ℕ) (x y : MvPolynomial (Fin 2) K),
            (MvPolynomial.pderiv (1 : Fin 2))^[n] (x + y) =
              (MvPolynomial.pderiv (1 : Fin 2))^[n] x + (MvPolynomial.pderiv (1 : Fin 2))^[n] y := by
          intro n x y
          induction n with
          | zero => rfl
          | succ n ihn => simp [Function.iterate_succ_apply', ihn]
        rw [hlin]
        refine I.add_mem ?_ ?_
        · exact ih (MvPolynomial.pderiv 1 c) h (fun a' b' h' => hh a' b' (by omega)) 0 b (by omega)
        · exact ih c (MvPolynomial.pderiv 1 h)
            (fun a' b' h' => by
              rw [← Function.iterate_succ_apply]
              exact hh a' (b' + 1) (by omega)) 0 b (by omega)
    | succ a =>
      have hcomm : ∀ (m : ℕ) (x : MvPolynomial (Fin 2) K),
          MvPolynomial.pderiv (0 : Fin 2) ((MvPolynomial.pderiv (1 : Fin 2))^[m] x) =
            (MvPolynomial.pderiv (1 : Fin 2))^[m] (MvPolynomial.pderiv (0 : Fin 2) x) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            MvPolynomial.pderiv_comm, ihm]
      rw [Function.iterate_succ_apply, hcomm, MvPolynomial.pderiv_mul]
      have hlin0 : ∀ (n m : ℕ) (x y : MvPolynomial (Fin 2) K),
          (MvPolynomial.pderiv (0 : Fin 2))^[n] ((MvPolynomial.pderiv (1 : Fin 2))^[m] (x + y)) =
            (MvPolynomial.pderiv (0 : Fin 2))^[n] ((MvPolynomial.pderiv (1 : Fin 2))^[m] x) +
            (MvPolynomial.pderiv (0 : Fin 2))^[n] ((MvPolynomial.pderiv (1 : Fin 2))^[m] y) := by
        intro n m x y
        have hm : (MvPolynomial.pderiv (1 : Fin 2))^[m] (x + y) =
            (MvPolynomial.pderiv (1 : Fin 2))^[m] x + (MvPolynomial.pderiv (1 : Fin 2))^[m] y := by
          induction m with
          | zero => rfl
          | succ m ihm => simp [Function.iterate_succ_apply', ihm]
        rw [hm]
        induction n with
        | zero => rfl
        | succ n ihn => simp [Function.iterate_succ_apply', ihn]
      rw [hlin0]
      refine I.add_mem ?_ ?_
      · exact ih (MvPolynomial.pderiv 0 c) h (fun a' b' h' => hh a' b' (by omega)) a b (by omega)
      · exact ih c (MvPolynomial.pderiv 0 h)
          (fun a' b' h' => by
            rw [← hcomm, ← Function.iterate_succ_apply]
            exact hh (a' + 1) b' (by omega)) a b (by omega)

/-- **Bivariate Ideal-Power Theorem:**
In `K[X₀, X₁]` (`char K = p` prime, `j < p`), if `μ ∈ K[X]` is separable and all partial
derivatives of `g` of order `< j` lie in `I_q = Ideal.span {μ(X₀), X₁ - q(X₀)}`, then
`g ∈ I_q ^ j`. -/
theorem mem_span_pair_pow_of_pderiv {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime)
    {μ q : Polynomial K} (hsep : IsCoprime μ (Polynomial.derivative μ))
    {j : ℕ} (hjp : j < p) {g : MvPolynomial (Fin 2) K}
    (hg : ∀ a b : ℕ, a + b < j →
      (MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b] g) ∈
        Ideal.span ({liftX0 μ, MvPolynomial.X 1 - liftX0 q} : Set (MvPolynomial (Fin 2) K))) :
    g ∈ (Ideal.span ({liftX0 μ, MvPolynomial.X 1 - liftX0 q} : Set (MvPolynomial (Fin 2) K))) ^ j := by
  let Iq : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {liftX0 μ, MvPolynomial.X 1 - liftX0 q}
  let I0 : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {liftX0 μ, MvPolynomial.X 1}
  have hmap_Iq : Ideal.map (shearEquiv q).toRingHom Iq = I0 := by
    rw [Ideal.map_span, Set.image_pair]
    have h1 : shearEquiv q (liftX0 μ) = liftX0 μ := shearEquiv_liftX0 q μ
    have h2 : shearEquiv q (MvPolynomial.X 1 - liftX0 q) = MvPolynomial.X 1 := by
      rw [map_sub, shearEquiv_X1, shearEquiv_liftX0]
      ring
    change Ideal.span {shearEquiv q (liftX0 μ), shearEquiv q (MvPolynomial.X 1 - liftX0 q)} = I0
    rw [h1, h2]
  have hmem_I0 : ∀ x ∈ Iq, shearEquiv q x ∈ I0 := by
    intro x hx
    rw [← hmap_Iq]
    exact Ideal.mem_map_of_mem _ hx
  -- Step 1: Transfer partial-derivative vanishing across `shearEquiv q`.
  have hshift : ∀ (k : ℕ) (h : MvPolynomial (Fin 2) K),
      (∀ a b : ℕ, a + b < k →
        (MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b] h) ∈ Iq) →
      ∀ a b : ℕ, a + b < k →
        (MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b] (shearEquiv q h)) ∈ I0 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ hlt; omega
    | succ k ih =>
      intro h hh a b hab
      cases a with
      | zero =>
        cases b with
        | zero => exact hmem_I0 h (hh 0 0 (by omega))
        | succ b =>
          rw [Function.iterate_zero_apply, Function.iterate_succ_apply, pderiv_one_shearEquiv]
          exact ih (MvPolynomial.pderiv 1 h)
            (fun a' b' h' => by
              rw [← Function.iterate_succ_apply]
              exact hh a' (b' + 1) (by omega)) 0 b (by omega)
      | succ a =>
        have hcomm : ∀ (m : ℕ) (x : MvPolynomial (Fin 2) K),
            MvPolynomial.pderiv (0 : Fin 2) ((MvPolynomial.pderiv (1 : Fin 2))^[m] x) =
              (MvPolynomial.pderiv (1 : Fin 2))^[m] (MvPolynomial.pderiv (0 : Fin 2) x) := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro x
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              MvPolynomial.pderiv_comm, ihm]
        rw [Function.iterate_succ_apply, hcomm, pderiv_zero_shearEquiv]
        refine ih (MvPolynomial.pderiv 0 h + liftX0 (Polynomial.derivative q) * MvPolynomial.pderiv 1 h)
          ?_ a b (by omega)
        intro a' b' h'
        have hlin : ∀ (a₁ b₁ : ℕ) (x y : MvPolynomial (Fin 2) K),
            (MvPolynomial.pderiv (0 : Fin 2))^[a₁] ((MvPolynomial.pderiv (1 : Fin 2))^[b₁] (x + y)) =
              (MvPolynomial.pderiv (0 : Fin 2))^[a₁] ((MvPolynomial.pderiv (1 : Fin 2))^[b₁] x) +
              (MvPolynomial.pderiv (0 : Fin 2))^[a₁] ((MvPolynomial.pderiv (1 : Fin 2))^[b₁] y) := by
          intro a₁ b₁ x y
          have hb₁ : (MvPolynomial.pderiv (1 : Fin 2))^[b₁] (x + y) =
              (MvPolynomial.pderiv (1 : Fin 2))^[b₁] x + (MvPolynomial.pderiv (1 : Fin 2))^[b₁] y := by
            induction b₁ with
            | zero => rfl
            | succ b₁ ihb => simp only [Function.iterate_succ_apply', ihb, map_add]
          rw [hb₁]
          induction a₁ with
          | zero => rfl
          | succ a₁ iha => simp only [Function.iterate_succ_apply', iha, map_add]
        rw [hlin]
        refine Iq.add_mem ?_ ?_
        · rw [← hcomm, ← Function.iterate_succ_apply]
          exact hh (a' + 1) b' (by omega)
        · exact pderiv_ideal_mul_left Iq k (liftX0 (Polynomial.derivative q)) (MvPolynomial.pderiv 1 h)
            (fun a'' b'' h'' => by
              rw [← Function.iterate_succ_apply]
              exact hh a'' (b'' + 1) (by omega)) a' b' h'
  -- Step 2: Evaluate `G = shearEquiv q g` at `X₁ = 0` and apply `pow_dvd_of_deriv_dvd`.
  let G := shearEquiv q g
  have hG : ∀ a b : ℕ, a + b < j →
      (MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b] G) ∈ I0 :=
    hshift j g hg
  have hev_I0 : ∀ x ∈ I0, μ ∣ evalY0 x := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy2
      · rw [evalY0_liftX0]
      · rw [Set.mem_singleton_iff.mp hy2, evalY0_X1]
        exact dvd_zero μ
    · rw [map_zero]; exact dvd_zero μ
    · intro u v _ _ hu hv; rw [map_add]; exact dvd_add hu hv
    · intro r u _ hu; rw [smul_eq_mul, map_mul]; exact dvd_mul_of_dvd_right hu _
  obtain ⟨H, hdecomp⟩ := decompose_y G j
  have hG_mem : G ∈ I0 ^ j := by
    rw [hdecomp]
    refine Ideal.add_mem _ ?_ ?_
    · refine Ideal.sum_mem _ fun b hb => ?_
      have hbj : b < j := Finset.mem_range.mp hb
      have hfac_ne : (b.factorial : K) ≠ 0 := by
        intro hz
        exact not_dvd_factorial_of_lt hp (by omega) ((CharP.cast_eq_zero_iff K p _).mp hz)
      have hdvd_y : ∀ a < j - b, μ ∣ Polynomial.derivative^[a] (yCoeff G b) := by
        intro a ha
        have hmem := hG a b (by omega)
        have hdiv := hev_I0 _ hmem
        rw [evalY0_iterate_pderiv_zero, evalY0_pderiv_one_eq_factorial_yCoeff] at hdiv
        have hscale : ∀ (n : ℕ) (f : Polynomial K),
            Polynomial.derivative^[n] (Polynomial.C (b.factorial : K) * f) =
              Polynomial.C (b.factorial : K) * Polynomial.derivative^[n] f := by
          intro n f
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [Function.iterate_succ_apply', ihn, Polynomial.derivative_mul,
              Polynomial.derivative_C, zero_mul, zero_add,
              ← Function.iterate_succ_apply' Polynomial.derivative]
        rw [hscale] at hdiv
        have hinv : Polynomial.C ((b.factorial : K)⁻¹) *
            (Polynomial.C (b.factorial : K) * Polynomial.derivative^[a] (yCoeff G b)) =
            Polynomial.derivative^[a] (yCoeff G b) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hfac_ne, map_one, one_mul]
        rw [← hinv]
        exact dvd_mul_of_dvd_right hdiv _
      obtain ⟨r, hr⟩ := pow_dvd_of_deriv_dvd hp hsep (by omega : j - b < p) hdvd_y
      rw [hr, map_mul, map_pow]
      have hpow_eq : I0 ^ j = I0 ^ (j - b) * I0 ^ b := by
        rw [← pow_add, Nat.sub_add_cancel hbj.le]
      rw [hpow_eq]
      have hμ_mem : liftX0 μ ∈ I0 := Ideal.subset_span (Set.mem_insert _ _)
      have hX1_mem : MvPolynomial.X (1 : Fin 2) ∈ I0 :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have h1 : liftX0 μ ^ (j - b) * liftX0 r ∈ I0 ^ (j - b) :=
        Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hμ_mem (j - b))
      have h2 : (MvPolynomial.X (1 : Fin 2)) ^ b ∈ I0 ^ b := Ideal.pow_mem_pow hX1_mem b
      exact Ideal.mul_mem_mul h1 h2
    · have hX1_mem : MvPolynomial.X (1 : Fin 2) ∈ I0 :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hX1_mem j)
  -- Pull back via `(shearEquiv q).symm`.
  have hback : Ideal.map (shearEquiv q).symm.toRingHom I0 = Iq := by
    rw [← hmap_Iq, Ideal.map_map]
    have hcomp : (shearEquiv q).symm.toRingHom.comp (shearEquiv q).toRingHom = RingHom.id _ := by
      apply RingHom.ext
      intro x
      exact AlgEquiv.symm_apply_apply (shearEquiv q) x
    rw [hcomp, Ideal.map_id]
  have hmem_pow : (shearEquiv q).symm G ∈ Ideal.map (shearEquiv q).symm.toRingHom (I0 ^ j) :=
    Ideal.mem_map_of_mem _ hG_mem
  rw [Ideal.map_pow, hback] at hmem_pow
  simpa [G] using hmem_pow

/-! ### 3. Infinite-Field Linear Primitive Element & Bivariate Separable Kernel Ideal -/

/-- Over an infinite field `K`, if `L / K` is finite separable (`[L : K] < p`) and `α, β : L`,
there exists `c : K` such that `β ∈ K⟮α + c • β⟯` (so `β = q(α + c • β)` for some `q ∈ K[X]`,
and `minpoly K (α + c • β)` is separable). -/
private lemma exists_linear_primitive_pair {K L : Type*} [Field K] [Infinite K] [Field L]
    [Algebra K L] [Algebra.IsSeparable K L] [Module.Finite K L] (α β : L) :
    ∃ (c : K) (q : Polynomial K),
      IsCoprime (minpoly K (α + c • β)) (Polynomial.derivative (minpoly K (α + c • β))) ∧
      β = Polynomial.aeval (α + c • β) q := by
  let E := AlgebraicClosure K
  let ι : L →ₐ[K] E := IsAlgClosed.lift (R := K) (S := L) (M := E)
  let f : Polynomial K := minpoly K α
  let g : Polynomial K := minpoly K β
  have hf_ne : f.map (algebraMap K E) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α))
  have hg_sep : g.Separable := Algebra.IsSeparable.isSeparable K β
  have hgE_sep : (g.map (algebraMap K E)).Separable := hg_sep.map
  have hgE_ne : g.map (algebraMap K E) ≠ 0 := hgE_sep.ne_zero
  -- Finite bad set of `c ∈ K` where `f(α + c*(β - b)) = 0` for some root `b ≠ ι β` of `g`.
  let Bad : Finset E :=
    (f.map (algebraMap K E)).roots.toFinset.biUnion fun a =>
      ((g.map (algebraMap K E)).roots.toFinset.erase (ι β)).image fun b =>
        (a - ι α) / (ι β - b)
  obtain ⟨c, hc⟩ : ∃ c : K, algebraMap K E c ∉ Bad := by
    have hinf : Function.Injective (algebraMap K E) := (algebraMap K E).injective
    let BadK : Finset K := Bad.preimage (algebraMap K E) (fun x _ y _ h => hinf h)
    obtain ⟨c, hcK⟩ := Infinite.exists_notMem_finset BadK
    refine ⟨c, fun hmem => hcK (Finset.mem_preimage.mpr hmem)⟩
  let γ : L := α + c • β
  let μ : Polynomial K := minpoly K γ
  have hμ_sep : IsCoprime μ (Polynomial.derivative μ) := Algebra.IsSeparable.isSeparable K γ
  have hμ_zero : Polynomial.aeval γ μ = 0 := minpoly.aeval K γ
  -- Show `β ∈ IntermediateField.adjoin K {γ}` using `gcd` in `K⟮γ⟯[Y]`.
  let F := IntermediateField.adjoin K ({γ} : Set L)
  have hγF : γ ∈ F := IntermediateField.mem_adjoin_simple_self K γ
  -- Define `h(Y) = f(γ - c * Y) ∈ F[Y]` and `gF(Y) = g.map (K → F) ∈ F[Y]`.
  let φF : K →+* F := algebraMap K F
  let hF : Polynomial F :=
    (f.map φF).comp (Polynomial.C ⟨γ, hγF⟩ - Polynomial.C (φF c) * Polynomial.X)
  let gF : Polynomial F := g.map φF
  let d : Polynomial F := EuclideanDomain.gcd hF gF
  -- Lift `F →ₐ[K] E` via `ι.comp F.val`.
  let ιF : F →+* E := ι.toRingHom.comp F.val.toRingHom
  have hιF_comp : ιF.comp φF = algebraMap K E := by
    ext x
    simp [ιF, φF, ι]
  have hd_dvd_h : d ∣ hF := EuclideanDomain.gcd_dvd_left hF gF
  have hd_dvd_g : d ∣ gF := EuclideanDomain.gcd_dvd_right hF gF
  have hdE_dvd_gE : d.map ιF ∣ g.map (algebraMap K E) := by
    have := Polynomial.map_dvd ιF hd_dvd_g
    simpa [gF, Polynomial.map_map, hιF_comp] using this
  have hdE_ne : d.map ιF ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hdE_dvd_gE
    exact hgE_ne hdE_dvd_gE
  have hdE_sep : (d.map ιF).Separable := hgE_sep.of_dvd hdE_dvd_gE
  -- Show `ι β` is a root of `d.map ιF`.
  have hroot_h : (hF.map ιF).eval (ι β) = 0 := by
    have hmap_h : hF.map ιF =
        (f.map (algebraMap K E)).comp (Polynomial.C (ι γ) - Polynomial.C (algebraMap K E c) * Polynomial.X) := by
      simp only [hF, Polynomial.map_comp, Polynomial.map_map, hιF_comp, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      rw [show ιF ⟨γ, hγF⟩ = ι γ from rfl,
        show ιF (φF c) = algebraMap K E c from RingHom.congr_fun hιF_comp c]
    rw [hmap_h, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X]
    have heq : ι γ - algebraMap K E c * ι β = ι α := by
      simp only [γ, map_add, Algebra.smul_def, map_mul, AlgHom.commutes]
      ring
    rw [heq]
    have h0 : Polynomial.aeval (ι α) f = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h0
    exact h0
  have hroot_g : (gF.map ιF).eval (ι β) = 0 := by
    have hmap_g : gF.map ιF = g.map (algebraMap K E) := by
      simp [gF, Polynomial.map_map, hιF_comp]
    rw [hmap_g]
    have h0 : Polynomial.aeval (ι β) g = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h0
    exact h0
  have hroot_d : (d.map ιF).eval (ι β) = 0 := by
    have huv := EuclideanDomain.gcd_eq_gcd_ab hF gF
    have hmap := congrArg (Polynomial.map ιF) huv
    simp only [Polynomial.map_add, Polynomial.map_mul] at hmap
    have hev := congrArg (Polynomial.eval (ι β)) hmap
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hroot_h, hroot_g, zero_mul, add_zero] at hev
    exact hev
  -- Show `ι β` is the ONLY root of `d.map ιF` in `E`.
  have huniq : ∀ b : E, (d.map ιF).eval b = 0 → b = ι β := by
    intro b hb
    by_contra hne
    have hbg : (g.map (algebraMap K E)).eval b = 0 := by
      obtain ⟨r, hr⟩ := hdE_dvd_gE
      rw [hr, Polynomial.eval_mul, hb, zero_mul]
    have hbh : (hF.map ιF).eval b = 0 := by
      obtain ⟨r, hr⟩ := Polynomial.map_dvd ιF hd_dvd_h
      rw [hr, Polynomial.eval_mul, hb, zero_mul]
    have hmap_h : hF.map ιF =
        (f.map (algebraMap K E)).comp (Polynomial.C (ι γ) - Polynomial.C (algebraMap K E c) * Polynomial.X) := by
      simp only [hF, Polynomial.map_comp, Polynomial.map_map, hιF_comp, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      rw [show ιF ⟨γ, hγF⟩ = ι γ from rfl,
        show ιF (φF c) = algebraMap K E c from RingHom.congr_fun hιF_comp c]
    rw [hmap_h, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X] at hbh
    let a : E := ι γ - algebraMap K E c * b
    have ha_root : a ∈ (f.map (algebraMap K E)).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr hbh)
    have hb_root : b ∈ (g.map (algebraMap K E)).roots.toFinset.erase (ι β) :=
      Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgE_ne).mpr hbg)⟩
    have hc_eq : algebraMap K E c = (a - ι α) / (ι β - b) := by
      have hsub_ne : ι β - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hnum : a - ι α = algebraMap K E c * (ι β - b) := by
        simp only [a, γ, map_add, Algebra.smul_def, map_mul, AlgHom.commutes]
        ring
      rw [hnum, mul_div_cancel_right₀ _ hsub_ne]
    exact hc (Finset.mem_biUnion.mpr ⟨a, ha_root, Finset.mem_image.mpr ⟨b, hb_root, hc_eq.symm⟩⟩)
  -- Since `E` is algebraically closed and `d.map ιF` is separable with unique root `ι β`, `d.natDegree = 1`!
  have hroots_eq : (d.map ιF).roots = {ι β} := by
    have hnodup : (d.map ιF).roots.Nodup := Polynomial.nodup_roots hdE_sep
    have hmem : ι β ∈ (d.map ιF).roots := (Polynomial.mem_roots hdE_ne).mpr hroot_d
    have hsub : ∀ b ∈ (d.map ιF).roots, b ∈ ({ι β} : Multiset E) := by
      intro b hb
      exact Multiset.mem_singleton.mpr (huniq b ((Polynomial.mem_roots hdE_ne).mp hb))
    exact Multiset.ext.mpr fun b => by
      by_cases he : b = ι β
      · subst he
        have hle1 : Multiset.count (ι β) (d.map ιF).roots ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup _
        have hge1 : 1 ≤ Multiset.count (ι β) (d.map ιF).roots := Multiset.one_le_count_iff_mem.mpr hmem
        simp [show Multiset.count (ι β) (d.map ιF).roots = 1 by omega]
      · have h0 : b ∉ (d.map ιF).roots := fun hm => he (huniq b ((Polynomial.mem_roots hdE_ne).mp hm))
        simp [Multiset.count_eq_zero.mpr h0, he]
  have hdegE : (d.map ιF).natDegree = 1 := by
    have hsplit : (d.map ιF).Splits := IsAlgClosed.splits (d.map ιF)
    have hcard := hsplit.natDegree_eq_card_roots
    rw [hroots_eq, Multiset.card_singleton] at hcard
    exact hcard
  have hdeg : d.natDegree = 1 := by
    rwa [Polynomial.natDegree_map_eq_of_injective ιF.injective] at hdegE
  -- Write `d = C d₁ * X + C d₀` with `d₁ ≠ 0`, so `ι β = - ιF (d₀ / d₁) = ι (-(d₀ / d₁ : F))`, hence `β ∈ F`!
  have hd_ne : d ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hdeg
    omega
  have hd1_ne : d.coeff 1 ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hd_ne
  have hd_eq : d = Polynomial.C (d.coeff 1) * Polynomial.X + Polynomial.C (d.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hdeg.le)
  have hβ_eq : β = -(d.coeff 0 / d.coeff 1 : F).1 := by
    apply ι.injective
    have hev : (d.map ιF).eval (ι β) = 0 := hroot_d
    rw [hd_eq, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_X] at hev
    have h1 : ιF (d.coeff 1) ≠ 0 := (map_ne_zero_iff ιF ιF.injective).mpr hd1_ne
    have h2 : ι β = -(ιF (d.coeff 0) / ιF (d.coeff 1)) := by
      field_simp [h1]
      linear_combination hev
    change ι β = ι (-(d.coeff 0 / d.coeff 1 : F).1)
    rw [h2, map_neg]
    congr 1
    exact (map_div₀ ιF (d.coeff 0) (d.coeff 1)).symm
  have hβF : β ∈ F := by
    rw [hβ_eq]
    exact F.neg_mem (d.coeff 0 / d.coeff 1).2
  -- Since `γ` is algebraic over `K`, `F = IntermediateField.adjoin K {γ}` equals `Algebra.adjoin K {γ}`!
  have hβ_adj : β ∈ Algebra.adjoin K ({γ} : Set L) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsIntegral.isIntegral γ).isAlgebraic]
    exact hβF
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hβ_adj
  obtain ⟨q, hq⟩ := hβ_adj
  exact ⟨c, q, hμ_sep, hq.symm⟩

/-- **Bivariate Separable Kernel Power Theorem:**
Let `K` be an infinite field of prime characteristic `p`, `L / K` a finite separable field extension,
and `π : MvPolynomial (Fin 2) K →ₐ[K] L` a `K`-algebra hom whose kernel is `m_P := RingHom.ker π`.
If `j < p` and `g ∈ MvPolynomial (Fin 2) K` satisfies `∀ a + b < j, ∂₀^a ∂₁^b g ∈ m_P`, then
`g ∈ m_P ^ j`. -/
theorem mem_ker_pow_of_pderiv {K L : Type*} [Field K] [Infinite K] [Field L]
    [Algebra K L] [Algebra.IsSeparable K L] [Module.Finite K L]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    (π : MvPolynomial (Fin 2) K →ₐ[K] L)
    {j : ℕ} (hjp : j < p) {g : MvPolynomial (Fin 2) K}
    (hg : ∀ a b : ℕ, a + b < j →
      (MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b] g) ∈
        RingHom.ker π.toRingHom) :
    g ∈ (RingHom.ker π.toRingHom) ^ j := by
  let α : L := π (MvPolynomial.X 0)
  let β : L := π (MvPolynomial.X 1)
  obtain ⟨c, q, hsep, hq⟩ := exists_linear_primitive_pair (K := K) α β
  let μ : Polynomial K := minpoly K (α + c • β)
  have hμ : Polynomial.aeval (α + c • β) μ = 0 := minpoly.aeval K (α + c • β)
  -- Linear shear `σ : K[X₀, X₁] ≃ₐ[K] K[X₀, X₁]` sending `X₀ ↦ X₀ + c * X₁`, `X₁ ↦ X₁`.
  -- Thus `π' := π.comp σ.toAlgHom` maps `X₀ ↦ α + c • β` and `X₁ ↦ β`.
  let σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C c * MvPolynomial.X 1, MvPolynomial.X 1])
      (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c * MvPolynomial.X 1, MvPolynomial.X 1])
      (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
      (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
  let π' : MvPolynomial (Fin 2) K →ₐ[K] L := π.comp σ.toAlgHom
  have hσ_X0 : σ (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 := by
    change MvPolynomial.aeval _ (MvPolynomial.X 0) = _
    simp
  have hσ_X1 : σ (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1 := by
    change MvPolynomial.aeval _ (MvPolynomial.X 1) = _
    simp
  have hσs_C : ∀ r : K, σ.symm (MvPolynomial.C r) = MvPolynomial.C r := fun r => by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
  have hσs_X0 : σ.symm (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1 := by
    change MvPolynomial.aeval _ (MvPolynomial.X 0) = _
    simp
  have hσs_X1 : σ.symm (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1 := by
    change MvPolynomial.aeval _ (MvPolynomial.X 1) = _
    simp
  have hπ'_X0 : π' (MvPolynomial.X 0) = α + c • β := by
    change π (σ (MvPolynomial.X 0)) = α + c • β
    rw [hσ_X0, map_add, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def]
  have hπ'_X1 : π' (MvPolynomial.X 1) = β := by
    change π (σ (MvPolynomial.X 1)) = β
    rw [hσ_X1]
  have hπ'_lift : ∀ f : Polynomial K, π' (liftX0 f) = Polynomial.aeval (α + c • β) f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n r =>
      simp [liftX0_apply, Polynomial.aeval_monomial, hπ'_X0, Algebra.smul_def]
  let Iq : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {liftX0 μ, MvPolynomial.X 1 - liftX0 q}
  -- Show `RingHom.ker π'.toRingHom = Iq` (`μ` is `minpoly K (α + c • β)`!).
  have hker_eq : RingHom.ker π'.toRingHom = Iq := by
    apply le_antisymm
    · intro h hh
      -- Write `h = liftX0 (yCoeff (shearEquiv q h) 0) + (X₁ - q(X₀)) * Q`.
      obtain ⟨Q, hQ⟩ := decompose_y (shearEquiv q h) 1
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one] at hQ
      have hrep : h = liftX0 (yCoeff (shearEquiv q h) 0) +
          (MvPolynomial.X 1 - liftX0 q) * (shearEquiv q).symm Q := by
        have h1 := congrArg (shearEquiv q).symm hQ
        simp only [AlgEquiv.symm_apply_apply, map_add, map_mul] at h1
        have hlift_s : (shearEquiv q).symm (liftX0 (yCoeff (shearEquiv q h) 0)) =
            liftX0 (yCoeff (shearEquiv q h) 0) := by
          have := shearEquiv_liftX0 q (yCoeff (shearEquiv q h) 0)
          exact (AlgEquiv.symm_apply_eq _).mpr this.symm
        rw [hlift_s, shearEquiv_symm_X1] at h1
        exact h1
      have h0 : π' h = 0 := hh
      rw [hrep, map_add, map_mul, hπ'_lift, map_sub, hπ'_X1, hπ'_lift, ← hq, sub_self,
        zero_mul, add_zero] at h0
      -- Since `μ = minpoly K (α + c • β)` and `aeval (α + c • β) (yCoeff ...) = 0`, `μ ∣ yCoeff ...`!
      have hdvd : μ ∣ yCoeff (shearEquiv q h) 0 := minpoly.dvd K (α + c • β) h0
      obtain ⟨r, hr⟩ := hdvd
      rw [hrep, hr, map_mul]
      exact Iq.add_mem
        (Iq.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Iq.mul_mem_right _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rw [Ideal.span_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx2
      · change π' (liftX0 μ) = 0
        rw [hπ'_lift, hμ]
      · rw [Set.mem_singleton_iff.mp hx2]
        change π' (MvPolynomial.X 1 - liftX0 q) = 0
        rw [map_sub, hπ'_X1, hπ'_lift, ← hq, sub_self]
  -- Chain rule for `σ.symm` (`X₀ ↦ X₀ - c * X₁`, `X₁ ↦ X₁`):
  have hp0_σ : ∀ h : MvPolynomial (Fin 2) K,
      MvPolynomial.pderiv (0 : Fin 2) (σ.symm h) = σ.symm (MvPolynomial.pderiv (0 : Fin 2) h) := by
    intro h
    induction h using MvPolynomial.induction_on with
    | C r => rw [hσs_C, MvPolynomial.pderiv_C, map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha =>
      fin_cases i
      · change MvPolynomial.pderiv 0 (σ.symm (a * MvPolynomial.X 0)) =
          σ.symm (MvPolynomial.pderiv 0 (a * MvPolynomial.X 0))
        rw [map_mul, MvPolynomial.pderiv_mul, ha, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
          hσs_X0, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C,
          zero_mul, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero,
          sub_zero, map_one]
      · change MvPolynomial.pderiv 0 (σ.symm (a * MvPolynomial.X 1)) =
          σ.symm (MvPolynomial.pderiv 0 (a * MvPolynomial.X 1))
        rw [map_mul, MvPolynomial.pderiv_mul, ha, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
          hσs_X1, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero, mul_zero]
  have hp1_σ : ∀ h : MvPolynomial (Fin 2) K,
      MvPolynomial.pderiv (1 : Fin 2) (σ.symm h) =
        σ.symm (MvPolynomial.pderiv (1 : Fin 2) h - MvPolynomial.C c * MvPolynomial.pderiv (0 : Fin 2) h) := by
    intro h
    induction h using MvPolynomial.induction_on with
    | C r =>
      rw [hσs_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C,
        mul_zero, sub_zero, map_zero]
    | add a b ha hb =>
      simp only [map_add, map_sub, map_mul, ha, hb]
      ring
    | mul_X a i ha =>
      fin_cases i
      · change MvPolynomial.pderiv 1 (σ.symm (a * MvPolynomial.X 0)) =
          σ.symm (MvPolynomial.pderiv 1 (a * MvPolynomial.X 0) -
            MvPolynomial.C c * MvPolynomial.pderiv 0 (a * MvPolynomial.X 0))
        have hd : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1) =
            -MvPolynomial.C c := by
          rw [map_sub, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
            MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
            MvPolynomial.pderiv_X_self, mul_one, zero_add, zero_sub]
        rw [map_mul, MvPolynomial.pderiv_mul, ha, hσs_X0, hd,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one]
        simp only [map_sub, map_add, map_mul, hσs_X0, hσs_C]
        ring
      · change MvPolynomial.pderiv 1 (σ.symm (a * MvPolynomial.X 1)) =
          σ.symm (MvPolynomial.pderiv 1 (a * MvPolynomial.X 1) -
            MvPolynomial.C c * MvPolynomial.pderiv 0 (a * MvPolynomial.X 1))
        rw [map_mul, MvPolynomial.pderiv_mul, ha, hσs_X1, MvPolynomial.pderiv_X_self, mul_one,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero]
        simp only [map_sub, map_add, map_mul, hσs_X1, hσs_C]
        ring
  -- Transfer partial-derivative vanishing across `σ.symm` to `ker π' = Iq`.
  have hmem_Iq : ∀ x ∈ RingHom.ker π.toRingHom, σ.symm x ∈ Iq := by
    intro x hx
    rw [← hker_eq]
    change π (σ (σ.symm x)) = 0
    simpa using hx
  have hpull : ∀ (k : ℕ) (h : MvPolynomial (Fin 2) K),
      (∀ a b : ℕ, a + b < k →
        (MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b] h) ∈
          RingHom.ker π.toRingHom) →
      ∀ a b : ℕ, a + b < k →
        (MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b] (σ.symm h)) ∈ Iq := by
    intro k
    induction k with
    | zero => intro _ _ _ _ hlt; omega
    | succ k ih =>
      intro h hh a b hab
      cases a with
      | zero =>
        cases b with
        | zero => exact hmem_Iq h (hh 0 0 (by omega))
        | succ b =>
          rw [Function.iterate_zero_apply, Function.iterate_succ_apply, hp1_σ]
          refine ih (MvPolynomial.pderiv 1 h - MvPolynomial.C c * MvPolynomial.pderiv 0 h) ?_ 0 b (by omega)
          intro a' b' h'
          have hsub : ∀ (a₁ b₁ : ℕ) (x y : MvPolynomial (Fin 2) K),
              (MvPolynomial.pderiv (0 : Fin 2))^[a₁] ((MvPolynomial.pderiv (1 : Fin 2))^[b₁] (x - y)) =
                (MvPolynomial.pderiv (0 : Fin 2))^[a₁] ((MvPolynomial.pderiv (1 : Fin 2))^[b₁] x) -
                (MvPolynomial.pderiv (0 : Fin 2))^[a₁] ((MvPolynomial.pderiv (1 : Fin 2))^[b₁] y) := by
            intro a₁ b₁ x y
            have hb₁ : (MvPolynomial.pderiv (1 : Fin 2))^[b₁] (x - y) =
                (MvPolynomial.pderiv (1 : Fin 2))^[b₁] x - (MvPolynomial.pderiv (1 : Fin 2))^[b₁] y := by
              induction b₁ with
              | zero => rfl
              | succ b₁ ihb => simp only [Function.iterate_succ_apply', ihb, map_sub]
            rw [hb₁]
            induction a₁ with
            | zero => rfl
            | succ a₁ iha => simp only [Function.iterate_succ_apply', iha, map_sub]
          rw [hsub]
          refine (RingHom.ker π.toRingHom).sub_mem ?_ ?_
          · rw [← Function.iterate_succ_apply]
            exact hh a' (b' + 1) (by omega)
          · have hcomm : ∀ (m : ℕ) (x : MvPolynomial (Fin 2) K),
                MvPolynomial.pderiv (0 : Fin 2) ((MvPolynomial.pderiv (1 : Fin 2))^[m] x) =
                  (MvPolynomial.pderiv (1 : Fin 2))^[m] (MvPolynomial.pderiv (0 : Fin 2) x) := by
              intro m
              induction m with
              | zero => intro _; rfl
              | succ m ihm =>
                intro x
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  MvPolynomial.pderiv_comm, ihm]
            exact pderiv_ideal_mul_left (RingHom.ker π.toRingHom) k (MvPolynomial.C c)
              (MvPolynomial.pderiv 0 h) (fun a'' b'' h'' => by
                rw [← hcomm, ← Function.iterate_succ_apply]
                exact hh (a'' + 1) b'' (by omega)) a' b' h'
      | succ a =>
        have hcomm : ∀ (m : ℕ) (x : MvPolynomial (Fin 2) K),
            MvPolynomial.pderiv (0 : Fin 2) ((MvPolynomial.pderiv (1 : Fin 2))^[m] x) =
              (MvPolynomial.pderiv (1 : Fin 2))^[m] (MvPolynomial.pderiv (0 : Fin 2) x) := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro x
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              MvPolynomial.pderiv_comm, ihm]
        rw [Function.iterate_succ_apply, hcomm, hp0_σ]
        exact ih (MvPolynomial.pderiv 0 h) (fun a' b' h' => by
          rw [← hcomm, ← Function.iterate_succ_apply]
          exact hh (a' + 1) b' (by omega)) a b (by omega)
  have hmem_pow : σ.symm g ∈ Iq ^ j :=
    mem_span_pair_pow_of_pderiv hp hsep hjp (hpull j g hg)
  rw [← hker_eq] at hmem_pow
  -- Map back by `σ`: `σ (ker π') = ker π`.
  have hmap_ker : Ideal.map σ.toRingHom (RingHom.ker π'.toRingHom) ≤ RingHom.ker π.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact hx
  have hpush := Ideal.mem_map_of_mem σ.toRingHom hmem_pow
  rw [Ideal.map_pow] at hpush
  have hle_pow : (Ideal.map σ.toRingHom (RingHom.ker π'.toRingHom)) ^ j ≤ (RingHom.ker π.toRingHom) ^ j :=
    Ideal.pow_right_mono hmap_ker j
  have hfinal := hle_pow hpush
  simpa using hfinal

/-- Any finite field extension of degree strictly below a prime characteristic `p` is separable. -/
theorem isSeparable_of_finrank_lt_charP {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p : ℕ} [CharP K p] (_hp : Nat.Prime p) [Module.Finite K L]
    (hfin : Module.finrank K L < p) : Algebra.IsSeparable K L := by
  constructor
  intro x
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hdeg_le : (minpoly K x).natDegree ≤ Module.finrank K L := by
    have h1 := IntermediateField.adjoin.finrank hint
    have h2 : Module.finrank K (IntermediateField.adjoin K ({x} : Set L)) ≤ Module.finrank K L :=
      LinearMap.finrank_le_finrank_of_injective
        (f := (IntermediateField.adjoin K ({x} : Set L)).val.toLinearMap) Subtype.val_injective
    omega
  have hdeg_lt : (minpoly K x).natDegree < p := lt_of_le_of_lt hdeg_le hfin
  have hirr : Irreducible (minpoly K x) := minpoly.irreducible hint
  have hpos : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hint
  -- Since `0 < deg (minpoly K x) < p`, its derivative is nonzero, hence coprime to irreducible `minpoly K x`.
  have hderiv_ne : Polynomial.derivative (minpoly K x) ≠ 0 := by
    intro h0
    have hlc : (minpoly K x).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (minpoly.ne_zero hint)
    have hc : (Polynomial.derivative (minpoly K x)).coeff ((minpoly K x).natDegree - 1) = 0 := by
      rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos] at hc
    have hcast_ne : (((minpoly K x).natDegree : ℕ) : K) ≠ 0 := by
      intro hz
      have hd : p ∣ (minpoly K x).natDegree := (CharP.cast_eq_zero_iff K p _).mp hz
      have hle := Nat.le_of_dvd hpos hd
      omega
    have hcast_eq : ((((minpoly K x).natDegree - 1 : ℕ) : K) + 1) = (((minpoly K x).natDegree : ℕ) : K) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos]
    rw [← Polynomial.leadingCoeff, hcast_eq] at hc
    exact mul_ne_zero hlc hcast_ne hc
  have hnot_dvd : ¬ minpoly K x ∣ Polynomial.derivative (minpoly K x) := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
    have hlt := Polynomial.natDegree_derivative_lt hpos.ne'
    omega
  exact (hirr.coprime_iff_not_dvd.mpr hnot_dvd)

/-! ### 4. Order-3 `Fin 6` Symbolic-Power Box Injection (`N.V(L₀ + j*C) ⊓ lowWZ3 = ⊥`) -/

private lemma mem_jetBoxSet_iff {D w : ℕ} {x : ℕ × ℕ × ℕ × ℕ} :
    x ∈ jetBoxSet D w ↔
      x.1 + x.2.1 + x.2.2.1 + x.2.2.2 ≤ D ∧ x.2.1 + 2 * x.2.2.1 + 3 * x.2.2.2 ≤ w := by
  simp only [jetBoxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Jet-coordinate inclusion `Fin 4 → Fin 6` sending `(0, 1, 2, 3) ↦ (U, V, W, Z)`. -/
def embedJet6 : Fin 4 → Fin 6 := Fin.castAdd 2

/-- Base-coordinate inclusion `Fin 4 → Fin 6` sending `(0, 1, 2, 3) ↦ (U, V, S, T)`. -/
def embedBase6 : Fin 4 → Fin 6 := ![0, 1, 4, 5]

/-- Subspace of `boxSpace3 Ω D w A_S B_T` spanned by monomials with `e_W + e_Z < j`. -/
def lowWZ3 (Ω : Type*) [Field Ω] (D w A_S B_T j : ℕ) : Submodule Ω (R6 Ω) where
  carrier := {f | f ∈ boxSpace3 Ω D w A_S B_T ∧ ∀ m ∈ f.support, m 2 + m 3 < j}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' {f g} hf hg :=
    ⟨Submodule.add_mem _ hf.1 hg.1, fun m hm =>
      (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hf.2 m) (hg.2 m)⟩
  smul_mem' c f hf :=
    ⟨Submodule.smul_mem _ c hf.1, fun m hm => hf.2 m (MvPolynomial.support_smul hm)⟩

/-- Monomial finset for `lowWZ3`: elements of `boxMonomials3 D w A_S B_T` with `m 2 + m 3 < j`. -/
def lowWZ3Monomials (D w A_S B_T j : ℕ) : Finset (Fin 6 →₀ ℕ) :=
  (boxMonomials3 D w A_S B_T).filter fun m => m 2 + m 3 < j

/-- Number of `(a, b, c, d) ∈ jetBoxSet D w` with `c + d ≥ j`. -/
def wzTailCount (D w j : ℕ) : ℕ :=
  ((jetBoxSet D w).filter fun x => j ≤ x.2.2.1 + x.2.2.2).card

/-- Exact linear equivalence `lowWZ3 Ω D w A_S B_T j ≃ₗ[Ω] (lowWZ3Monomials D w A_S B_T j → Ω)`. -/
noncomputable def lowWZ3Equiv (Ω : Type*) [Field Ω] (D w A_S B_T j : ℕ) :
    lowWZ3 Ω D w A_S B_T j ≃ₗ[Ω] (lowWZ3Monomials D w A_S B_T j → Ω) where
  toFun f m := f.1.coeff m.1
  map_add' a b := by ext m; simp [AddMonoidAlgebra.coeff_add]
  map_smul' c _ := by ext m; exact MvPolynomial.coeff_smul m.1 c _
  invFun v :=
    ⟨∑ m ∈ (lowWZ3Monomials D w A_S B_T j).attach, MvPolynomial.monomial m.1 (v m), by
      have hsupp_in : ∀ m ∈ (∑ k ∈ (lowWZ3Monomials D w A_S B_T j).attach,
          MvPolynomial.monomial k.1 (v k)).support, m ∈ lowWZ3Monomials D w A_S B_T j := by
        intro m hm
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
        have heq : m = k.1 := by
          rw [MvPolynomial.mem_support_iff] at hk
          by_contra hne
          exact hk (by simp [MvPolynomial.coeff_monomial, Ne.symm hne])
        exact heq ▸ k.2
      exact ⟨fun m hm => (Finset.mem_filter.mp (hsupp_in m hm)).1,
        fun m hm => (Finset.mem_filter.mp (hsupp_in m hm)).2⟩⟩
  left_inv f := by
    ext m
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ lowWZ3Monomials D w A_S B_T j
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro k _ hne
        have : k.1 ≠ m := fun e => hne (Subtype.ext e)
        simp [this]
      · intro h; exact False.elim (h (Finset.mem_attach _ _))
    · rw [Finset.sum_eq_zero]
      · symm
        by_contra hne
        have hms : m ∈ f.1.support := MvPolynomial.mem_support_iff.mpr hne
        exact hm (Finset.mem_filter.mpr ⟨f.2.1 m hms, f.2.2 m hms⟩)
      · intro k _
        have : k.1 ≠ m := fun e => hm (e ▸ k.2)
        simp [this]
  right_inv v := by
    ext ⟨m, hm⟩
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro k _ hne
      have : k.1 ≠ m := fun e => hne (Subtype.ext e)
      simp [this]
    · intro h; exact False.elim (h (Finset.mem_attach _ _))

theorem finrank_lowWZ3 (Ω : Type*) [Field Ω] (D w A_S B_T j : ℕ) :
    Module.finrank Ω (lowWZ3 Ω D w A_S B_T j) = (lowWZ3Monomials D w A_S B_T j).card := by
  rw [(lowWZ3Equiv Ω D w A_S B_T j).finrank_eq, Module.finrank_pi, Fintype.card_coe]

theorem card_boxMonomials3_sub_lowWZ3 (D w A_S B_T j : ℕ) :
    (boxMonomials3 D w A_S B_T).card - (lowWZ3Monomials D w A_S B_T j).card =
      wzTailCount D w j * ((A_S + 1) * (B_T + 1)) := by
  have hpart : (boxMonomials3 D w A_S B_T).card =
      (lowWZ3Monomials D w A_S B_T j).card +
      ((boxMonomials3 D w A_S B_T).filter fun m => j ≤ m 2 + m 3).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := boxMonomials3 D w A_S B_T) (p := fun m => m 2 + m 3 < j)
    simpa [lowWZ3Monomials, not_lt] using h.symm
  have htail : ((boxMonomials3 D w A_S B_T).filter fun m => j ≤ m 2 + m 3).card =
      wzTailCount D w j * ((A_S + 1) * (B_T + 1)) := by
    -- Biject `((jetBoxSet D w).filter (j ≤ c+d)) ×ˢ (range (A_S+1) ×ˢ range (B_T+1))` onto the filtered box!
    let S := ((jetBoxSet D w).filter fun x => j ≤ x.2.2.1 + x.2.2.2) ×ˢ
      (Finset.range (A_S + 1) ×ˢ Finset.range (B_T + 1))
    let f : ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) → (Fin 6 →₀ ℕ) := fun x =>
      Finsupp.equivFunOnFinite.symm ![x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2.1, x.2.2]
    have himg : S.image f = (boxMonomials3 D w A_S B_T).filter fun m => j ≤ m 2 + m 3 := by
      ext m
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range, S, f]
      constructor
      · rintro ⟨⟨⟨a, b, c, d⟩, ⟨s, t⟩⟩, ⟨⟨hjet, hcd⟩, hs, ht⟩, rfl⟩
        dsimp only at hcd hs ht
        have hbox : Finsupp.equivFunOnFinite.symm ![a, b, c, d, s, t] ∈ boxMonomials3 D w A_S B_T := by
          rw [mem_boxMonomials3_iff]
          have hmem := mem_jetBoxSet_iff.mp hjet
          dsimp only at hmem
          simp only [jetF3, idxF3, seedS3, seedT3, uIdx, vIdx, wIdx, zIdx, sIdx, tIdx,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.equivFunOnFinite_symm_apply_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          omega
        refine ⟨hbox, ?_⟩
        simpa [Finsupp.equivFunOnFinite_symm_apply_apply] using hcd
      · intro ⟨hbox, hcd⟩
        rw [mem_boxMonomials3_iff] at hbox
        simp only [jetF3, idxF3, seedS3, seedT3, uIdx, vIdx, wIdx, zIdx, sIdx, tIdx,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hbox
        refine ⟨⟨(m 0, m 1, m 2, m 3), (m 4, m 5)⟩, ⟨⟨?_, hcd⟩, ?_, ?_⟩, ?_⟩
        · rw [mem_jetBoxSet_iff]
          dsimp only
          exact ⟨hbox.1, hbox.2.1⟩
        · dsimp only; omega
        · dsimp only; omega
        · ext i
          fin_cases i <;> simp [Finsupp.equivFunOnFinite_symm_apply_apply]
    have hinj : Function.Injective f := by
      intro x y hxy
      have h0 := congrArg (fun m : Fin 6 →₀ ℕ => m 0) hxy
      have h1 := congrArg (fun m : Fin 6 →₀ ℕ => m 1) hxy
      have h2 := congrArg (fun m : Fin 6 →₀ ℕ => m 2) hxy
      have h3 := congrArg (fun m : Fin 6 →₀ ℕ => m 3) hxy
      have h4 := congrArg (fun m : Fin 6 →₀ ℕ => m 4) hxy
      have h5 := congrArg (fun m : Fin 6 →₀ ℕ => m 5) hxy
      simp only [f, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
      rcases x with ⟨⟨a1, b1, c1, d1⟩, ⟨s1, t1⟩⟩
      rcases y with ⟨⟨a2, b2, c2, d2⟩, ⟨s2, t2⟩⟩
      dsimp only at h0 h1 h2 h3 h4 h5
      subst h0 h1 h2 h3 h4 h5
      rfl
    rw [← himg, Finset.card_image_of_injective _ hinj]
    simp [S, wzTailCount]
  omega

/-- Canonical ring inclusion `R6 Ω →ₐ[Ω] MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 4) Ω))`
viewing `(U, V, W, Z)` as scalars in `K_jet = Frac(Ω[U, V, W, Z])` and `(S, T)` as `(X₀, X₁)`. -/
private def toJetPoly6 (Ω : Type*) [Field Ω] :
    R6 Ω →ₐ[Ω] MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 4) Ω)) :=
  let ι : MvPolynomial (Fin 4) Ω →+* FractionRing (MvPolynomial (Fin 4) Ω) :=
    algebraMap (MvPolynomial (Fin 4) Ω) (FractionRing (MvPolynomial (Fin 4) Ω))
  MvPolynomial.aeval ![MvPolynomial.C (ι (MvPolynomial.X 0)),
    MvPolynomial.C (ι (MvPolynomial.X 1)),
    MvPolynomial.C (ι (MvPolynomial.X 2)),
    MvPolynomial.C (ι (MvPolynomial.X 3)),
    MvPolynomial.X 0, MvPolynomial.X 1]

private lemma toJetPoly6_rename_jet {Ω : Type*} [Field Ω] (d : MvPolynomial (Fin 4) Ω) :
    toJetPoly6 Ω (MvPolynomial.rename embedJet6 d) =
      MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) Ω) (FractionRing (MvPolynomial (Fin 4) Ω)) d) := by
  induction d using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.rename_C, toJetPoly6, MvPolynomial.aeval_C]
    rw [IsScalarTower.algebraMap_apply Ω (FractionRing (MvPolynomial (Fin 4) Ω))
        (MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 4) Ω))),
      IsScalarTower.algebraMap_apply Ω (MvPolynomial (Fin 4) Ω)
        (FractionRing (MvPolynomial (Fin 4) Ω)),
      MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    simp only [map_mul, ha]
    congr 1
    fin_cases i <;> simp [toJetPoly6, embedJet6]

private lemma toJetPoly6_pderiv_S {Ω : Type*} [Field Ω] (f : R6 Ω) :
    toJetPoly6 Ω (MvPolynomial.pderiv (4 : Fin 6) f) =
      MvPolynomial.pderiv (0 : Fin 2) (toJetPoly6 Ω f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ha, map_mul, MvPolynomial.pderiv_mul]
    fin_cases i <;> simp [toJetPoly6]

private lemma toJetPoly6_pderiv_T {Ω : Type*} [Field Ω] (f : R6 Ω) :
    toJetPoly6 Ω (MvPolynomial.pderiv (5 : Fin 6) f) =
      MvPolynomial.pderiv (1 : Fin 2) (toJetPoly6 Ω f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ha, map_mul, MvPolynomial.pderiv_mul]
    fin_cases i <;> simp [toJetPoly6]

private lemma toJetPoly6_injective (Ω : Type*) [Field Ω] :
    Function.Injective (toJetPoly6 Ω) := by
  -- Express `toJetPoly6` via `.coeff` on `(S, T)` degree `(m 4, m 5)`.
  let ι : MvPolynomial (Fin 4) Ω →+* FractionRing (MvPolynomial (Fin 4) Ω) :=
    algebraMap (MvPolynomial (Fin 4) Ω) (FractionRing (MvPolynomial (Fin 4) Ω))
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
  -- For any `f : R6 Ω` and `β : Fin 2 →₀ ℕ`, `(toJetPoly6 Ω f).coeff β = ι (slice4 f β)`.
  let slice4 (f : R6 Ω) (β : Fin 2 →₀ ℕ) : MvPolynomial (Fin 4) Ω :=
    ∑ m ∈ f.support.filter (fun m => m 4 = β 0 ∧ m 5 = β 1),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]) (f.coeff m)
  have hcoeff : ∀ (f : R6 Ω) (β : Fin 2 →₀ ℕ),
      (toJetPoly6 Ω f).coeff β = ι (slice4 f β) := by
    intro f β
    conv_lhs => rw [f.as_sum]
    simp only [map_sum, MvPolynomial.coeff_sum, slice4]
    have hterm : ∀ m : Fin 6 →₀ ℕ,
        (toJetPoly6 Ω (MvPolynomial.monomial m (f.coeff m))).coeff β =
          if m 4 = β 0 ∧ m 5 = β 1 then
            ι (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]) (f.coeff m))
          else 0 := by
      intro m
      rw [MvPolynomial.monomial_eq, map_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_six]
      simp only [toJetPoly6, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_pow]
      have hCeq : algebraMap Ω (MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 4) Ω))) (f.coeff m) =
          MvPolynomial.C (ι (MvPolynomial.C (f.coeff m))) := by
        rw [IsScalarTower.algebraMap_apply Ω (FractionRing (MvPolynomial (Fin 4) Ω))
            (MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 4) Ω))),
          IsScalarTower.algebraMap_apply Ω (MvPolynomial (Fin 4) Ω)
            (FractionRing (MvPolynomial (Fin 4) Ω)),
          MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
      have hCprod :
          algebraMap Ω (MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 4) Ω))) (f.coeff m) *
            (MvPolynomial.C (ι (MvPolynomial.X 0)) ^ (m 0) *
              MvPolynomial.C (ι (MvPolynomial.X 1)) ^ (m 1) *
              MvPolynomial.C (ι (MvPolynomial.X 2)) ^ (m 2) *
              MvPolynomial.C (ι (MvPolynomial.X 3)) ^ (m 3) *
              MvPolynomial.X 0 ^ (m 4) *
              MvPolynomial.X 1 ^ (m 5)) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 4, m 5])
            (ι (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]) (f.coeff m))) := by
        rw [hCeq]
        conv_rhs =>
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow]
        ring
      change (algebraMap Ω (MvPolynomial (Fin 2) (FractionRing (MvPolynomial (Fin 4) Ω))) (f.coeff m) *
          (MvPolynomial.C (ι (MvPolynomial.X 0)) ^ (m 0) *
            MvPolynomial.C (ι (MvPolynomial.X 1)) ^ (m 1) *
            MvPolynomial.C (ι (MvPolynomial.X 2)) ^ (m 2) *
            MvPolynomial.C (ι (MvPolynomial.X 3)) ^ (m 3) *
            MvPolynomial.X 0 ^ (m 4) *
            MvPolynomial.X 1 ^ (m 5))).coeff β = _
      rw [hCprod, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.equivFunOnFinite.symm ![m 4, m 5] = β ↔ m 4 = β 0 ∧ m 5 = β 1 := by
        constructor
        · intro h
          exact ⟨by simpa using congrArg (fun v : Fin 2 →₀ ℕ => v 0) h,
            by simpa using congrArg (fun v : Fin 2 →₀ ℕ => v 1) h⟩
        · intro ⟨h4, h5⟩
          ext i
          fin_cases i <;> simp [Finsupp.equivFunOnFinite_symm_apply_apply, h4, h5]
      simp only [hiff]
    simp_rw [hterm]
    rw [Finset.sum_filter]
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext m
  let β : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 4, m 5]
  have h0 : ι (slice4 f β) = 0 := by
    rw [← hcoeff f β, hf]
    rfl
  have hslice0 : slice4 f β = 0 := hι_inj (h0.trans (map_zero ι).symm)
  let α : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
  have hc0 : (slice4 f β).coeff α = 0 := by rw [hslice0]; rfl
  simp only [slice4, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc0
  by_cases hms : m ∈ f.support
  · have hmem : m ∈ f.support.filter (fun n => n 4 = β 0 ∧ n 5 = β 1) :=
      Finset.mem_filter.mpr ⟨hms, by simp [β, Finsupp.equivFunOnFinite_symm_apply_apply]⟩
    rw [Finset.sum_eq_single m] at hc0
    · simpa [α] using hc0
    · intro n hn hne
      have h45 := (Finset.mem_filter.mp hn).2
      have hne_α : Finsupp.equivFunOnFinite.symm ![n 0, n 1, n 2, n 3] ≠ α := by
        intro heq
        apply hne
        ext i
        fin_cases i
        · simpa [α] using congrArg (fun v : Fin 4 →₀ ℕ => v 0) heq
        · simpa [α] using congrArg (fun v : Fin 4 →₀ ℕ => v 1) heq
        · simpa [α] using congrArg (fun v : Fin 4 →₀ ℕ => v 2) heq
        · simpa [α] using congrArg (fun v : Fin 4 →₀ ℕ => v 3) heq
        · simpa [β] using h45.1
        · simpa [β] using h45.2
      simp only [hne_α, ↓reduceIte]
    · intro hnot; exact False.elim (hnot hmem)
  · exact MvPolynomial.notMem_support_iff.mp hms

/-- **Theorem B2-Crack (Core Vanishing Lemma on `Fin 6`):**
If `P : Ideal (R6 Ω)` is prime with `isAxis`, `nonCollapsed`, `[Frac(R6 Ω ⧸ P) : Frac(Ω[U,V,W,Z])] < p`,
and `f ∈ R6 Ω` satisfies `∀ a + b < j, ∂_S^a ∂_T^b f ∈ P` (`j < p`) AND `∀ m ∈ f.support, m 2 + m 3 < j`,
then `f = 0`! -/
theorem eq_zero_of_pderiv_ST_mem_prime {Ω : Type*} [Field Ω] {p : ℕ} [CharP Ω p] (hp : Nat.Prime p)
    {P : Ideal (R6 Ω)} [hP : P.IsPrime]
    (hAxis : ∀ g : MvPolynomial (Fin 4) Ω, MvPolynomial.rename embedJet6 g ∈ P → g = 0)
    (hNonCol : ∀ g : MvPolynomial (Fin 4) Ω, MvPolynomial.rename embedBase6 g ∈ P → g = 0)
    (hSepDeg :
      let Kjet := FractionRing (MvPolynomial (Fin 4) Ω)
      let L := FractionRing (R6 Ω ⧸ P)
      let πP : R6 Ω →+* L := (algebraMap (R6 Ω ⧸ P) L).comp (Ideal.Quotient.mk P)
      let ιJet : Kjet →+* L := IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 4) Ω))
        (g := πP.comp (MvPolynomial.rename embedJet6).toRingHom)
        (fun y => by
          rw [isUnit_iff_ne_zero]
          intro hz
          have hmem : MvPolynomial.rename embedJet6 y.1 ∈ P := by
            have hq : Ideal.Quotient.mk P (MvPolynomial.rename embedJet6 y.1) = 0 :=
              (IsFractionRing.injective (R6 Ω ⧸ P) L) (by simpa [πP] using hz)
            exact Ideal.Quotient.eq_zero_iff_mem.mp hq
          exact nonZeroDivisors.ne_zero y.2 (hAxis y.1 hmem))
      letI : Algebra Kjet L := ιJet.toAlgebra
      Module.Finite Kjet L ∧ Module.finrank Kjet L < p)
    {j : ℕ} (hjp : j < p) {f : R6 Ω}
    (hf_deriv : ∀ a b : ℕ, a + b < j →
      (MvPolynomial.pderiv (4 : Fin 6))^[a] ((MvPolynomial.pderiv (5 : Fin 6))^[b] f) ∈ P)
    (hf_deg : ∀ m ∈ f.support, m 2 + m 3 < j) :
    f = 0 := by
  let Kjet := FractionRing (MvPolynomial (Fin 4) Ω)
  let L := FractionRing (R6 Ω ⧸ P)
  let πP : R6 Ω →+* L := (algebraMap (R6 Ω ⧸ P) L).comp (Ideal.Quotient.mk P)
  have hker_πP : ∀ r : R6 Ω, πP r = 0 ↔ r ∈ P := by
    intro r
    constructor
    · intro hz
      have hq : Ideal.Quotient.mk P r = 0 :=
        (IsFractionRing.injective (R6 Ω ⧸ P) L) (by simpa [πP] using hz)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq
    · intro hr
      simp [πP, Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  let ιJet : Kjet →+* L := IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 4) Ω))
    (g := πP.comp (MvPolynomial.rename embedJet6).toRingHom)
    (fun y => by
      rw [isUnit_iff_ne_zero]
      intro hz
      exact nonZeroDivisors.ne_zero y.2 (hAxis y.1 ((hker_πP _).mp hz)))
  let _ : Algebra Kjet L := ιJet.toAlgebra
  have hfinKL : Module.Finite Kjet L := hSepDeg.1
  have hltKL : Module.finrank Kjet L < p := hSepDeg.2
  -- Establish `CharP Kjet p`, `Infinite Kjet`, and `Algebra.IsSeparable Kjet L`.
  have hΩ_Kjet_inj : Function.Injective
      ((algebraMap (MvPolynomial (Fin 4) Ω) Kjet).comp (MvPolynomial.C : Ω →+* MvPolynomial (Fin 4) Ω)) :=
    (IsFractionRing.injective (MvPolynomial (Fin 4) Ω) Kjet).comp (MvPolynomial.C_injective (Fin 4) Ω)
  have hcharKjet : CharP Kjet p := charP_of_injective_ringHom hΩ_Kjet_inj p
  have hinfKjet : Infinite Kjet := by
    refine Infinite.of_injective
      (fun n : ℕ => algebraMap (MvPolynomial (Fin 4) Ω) Kjet ((MvPolynomial.X (0 : Fin 4)) ^ n)) ?_
    intro m n hmn
    have hpoly : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) Ω) ^ m =
        (MvPolynomial.X (0 : Fin 4)) ^ n :=
      (IsFractionRing.injective (MvPolynomial (Fin 4) Ω) Kjet) hmn
    have hd := congrArg (MvPolynomial.totalDegree) hpoly
    simpa [MvPolynomial.totalDegree_X_pow] using hd
  have hsepKL : Algebra.IsSeparable Kjet L := isSeparable_of_finrank_lt_charP hp hltKL
  -- Step 1: Map `f` into `Kjet[S, T]` and apply `mem_ker_pow_of_pderiv`.
  let πJet : MvPolynomial (Fin 2) Kjet →ₐ[Kjet] L := MvPolynomial.aeval ![πP (MvPolynomial.X 4), πP (MvPolynomial.X 5)]
  have hπJet_comp : ∀ r : R6 Ω, πJet (toJetPoly6 Ω r) = πP r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      have hc : toJetPoly6 Ω (MvPolynomial.C c) =
          MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (MvPolynomial.C c)) := by
        simp only [toJetPoly6, MvPolynomial.aeval_C]
        rw [IsScalarTower.algebraMap_apply Ω Kjet (MvPolynomial (Fin 2) Kjet),
          IsScalarTower.algebraMap_apply Ω (MvPolynomial (Fin 4) Ω) Kjet,
          MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
      rw [hc]
      simp only [πJet, MvPolynomial.aeval_C]
      change ιJet (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (MvPolynomial.C c)) = πP (MvPolynomial.C c)
      rw [IsLocalization.lift_eq]
      simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha =>
      simp only [map_mul, ha]
      congr 1
      fin_cases i
      · change πJet (toJetPoly6 Ω (MvPolynomial.X 0)) = πP (MvPolynomial.X 0)
        have h0 : toJetPoly6 Ω (MvPolynomial.X 0) =
            MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (MvPolynomial.X 0)) := by
          simp only [toJetPoly6, MvPolynomial.aeval_X, Matrix.cons_val_zero]; rfl
        rw [h0]; simp only [πJet, MvPolynomial.aeval_C]
        change ιJet (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (MvPolynomial.X 0)) = _
        rw [IsLocalization.lift_eq]; simp [embedJet6]
      · change πJet (toJetPoly6 Ω (MvPolynomial.X 1)) = πP (MvPolynomial.X 1)
        have h1 : toJetPoly6 Ω (MvPolynomial.X 1) =
            MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (MvPolynomial.X 1)) := by
          simp only [toJetPoly6, MvPolynomial.aeval_X, Matrix.cons_val_one]; rfl
        rw [h1]; simp only [πJet, MvPolynomial.aeval_C]
        change ιJet (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (MvPolynomial.X 1)) = _
        rw [IsLocalization.lift_eq]; simp [embedJet6]
      · change πJet (toJetPoly6 Ω (MvPolynomial.X 2)) = πP (MvPolynomial.X 2)
        have h2 : toJetPoly6 Ω (MvPolynomial.X 2) =
            MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (MvPolynomial.X 2)) := by
          simp only [toJetPoly6, MvPolynomial.aeval_X, Matrix.cons_val]; rfl
        rw [h2]; simp only [πJet, MvPolynomial.aeval_C]
        change ιJet (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (MvPolynomial.X 2)) = _
        rw [IsLocalization.lift_eq]; simp [embedJet6]
      · change πJet (toJetPoly6 Ω (MvPolynomial.X 3)) = πP (MvPolynomial.X 3)
        have h3 : toJetPoly6 Ω (MvPolynomial.X 3) =
            MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (MvPolynomial.X 3)) := by
          simp only [toJetPoly6, MvPolynomial.aeval_X, Matrix.cons_val]; rfl
        rw [h3]; simp only [πJet, MvPolynomial.aeval_C]
        change ιJet (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (MvPolynomial.X 3)) = _
        rw [IsLocalization.lift_eq]; simp [embedJet6]
      · simp [toJetPoly6, πJet]
      · simp [toJetPoly6, πJet]
  have hf_jet_deriv : ∀ a b : ℕ, a + b < j →
      (MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b] (toJetPoly6 Ω f)) ∈
        RingHom.ker πJet.toRingHom := by
    intro a b hab
    have hiter : ∀ (a b : ℕ) (r : R6 Ω),
        (MvPolynomial.pderiv (0 : Fin 2))^[a] ((MvPolynomial.pderiv (1 : Fin 2))^[b] (toJetPoly6 Ω r)) =
          toJetPoly6 Ω ((MvPolynomial.pderiv (4 : Fin 6))^[a] ((MvPolynomial.pderiv (5 : Fin 6))^[b] r)) := by
      intro a b r
      have hb : (MvPolynomial.pderiv (1 : Fin 2))^[b] (toJetPoly6 Ω r) =
          toJetPoly6 Ω ((MvPolynomial.pderiv (5 : Fin 6))^[b] r) := by
        induction b with
        | zero => rfl
        | succ b ihb =>
          rw [Function.iterate_succ_apply', ihb, ← toJetPoly6_pderiv_T,
            ← Function.iterate_succ_apply' (MvPolynomial.pderiv (5 : Fin 6))]
      rw [hb]
      induction a with
      | zero => rfl
      | succ a iha =>
        rw [Function.iterate_succ_apply', iha, ← toJetPoly6_pderiv_S,
          ← Function.iterate_succ_apply' (MvPolynomial.pderiv (4 : Fin 6))]
    rw [hiter]
    change πJet (toJetPoly6 Ω _) = 0
    rw [hπJet_comp, hker_πP]
    exact hf_deriv a b hab
  have hf_pow : toJetPoly6 Ω f ∈ (RingHom.ker πJet.toRingHom) ^ j :=
    mem_ker_pow_of_pderiv hp πJet hjp hf_jet_deriv
  -- Step 2: Clear denominators in `Ω[U, V, W, Z]` to obtain `d ≠ 0` with `rename embedJet6 d * f ∈ P ^ j`.
  have hclear_one : ∀ h : MvPolynomial (Fin 2) Kjet,
      ∃ (s : MvPolynomial (Fin 4) Ω) (r : R6 Ω),
        s ≠ 0 ∧ MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) Ω) Kjet s) * h = toJetPoly6 Ω r := by
    intro h
    -- Clear the denominator of each coefficient in `h.support`.
    let denom (m : Fin 2 →₀ ℕ) : MvPolynomial (Fin 4) Ω :=
      (IsLocalization.sec (nonZeroDivisors (MvPolynomial (Fin 4) Ω)) (h.coeff m)).2.1
    let numer (m : Fin 2 →₀ ℕ) : MvPolynomial (Fin 4) Ω :=
      (IsLocalization.sec (nonZeroDivisors (MvPolynomial (Fin 4) Ω)) (h.coeff m)).1
    have hdenom_ne : ∀ m, denom m ≠ 0 := fun m =>
      nonZeroDivisors.ne_zero (IsLocalization.sec (nonZeroDivisors (MvPolynomial (Fin 4) Ω)) (h.coeff m)).2.2
    let s : MvPolynomial (Fin 4) Ω := ∏ m ∈ h.support, denom m
    have hs_ne : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hdenom_ne m
    let r : R6 Ω := ∑ m ∈ h.support,
      MvPolynomial.rename embedJet6 ((∏ k ∈ h.support.erase m, denom k) * numer m) *
        (MvPolynomial.X 4) ^ (m 0) * (MvPolynomial.X 5) ^ (m 1)
    refine ⟨s, r, hs_ne, ?_⟩
    conv_lhs => rw [h.as_sum]
    rw [Finset.mul_sum]
    simp only [r, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hsec : algebraMap (MvPolynomial (Fin 4) Ω) Kjet (denom m) * h.coeff m =
        algebraMap (MvPolynomial (Fin 4) Ω) Kjet (numer m) := by
      have hspec := IsLocalization.sec_spec (M := nonZeroDivisors (MvPolynomial (Fin 4) Ω)) (h.coeff m)
      dsimp only [denom, numer]
      rw [mul_comm]
      exact hspec
    have hs_split : s = (∏ k ∈ h.support.erase m, denom k) * denom m := by
      rw [mul_comm]
      exact (Finset.mul_prod_erase h.support denom hm).symm
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    rw [map_mul, map_mul, toJetPoly6_rename_jet, map_mul, map_pow, map_pow]
    have hX4 : toJetPoly6 Ω (MvPolynomial.X 4) = MvPolynomial.X 0 := by simp [toJetPoly6]
    have hX5 : toJetPoly6 Ω (MvPolynomial.X 5) = MvPolynomial.X 1 := by simp [toJetPoly6]
    rw [hX4, hX5, hs_split, map_mul, map_mul, map_mul]
    have hCmul : MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (denom m)) *
        MvPolynomial.C (σ := Fin 2) (h.coeff m) =
        MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (numer m)) := by
      rw [← map_mul, hsec]
    calc MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (∏ k ∈ h.support.erase m, denom k)) *
          MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (denom m)) *
          (MvPolynomial.C (σ := Fin 2) (h.coeff m) * (MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1)))
        = MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (∏ k ∈ h.support.erase m, denom k)) *
          (MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (denom m)) *
            MvPolynomial.C (σ := Fin 2) (h.coeff m)) *
          (MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1)) := by ring
      _ = MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (∏ k ∈ h.support.erase m, denom k)) *
          MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (numer m)) *
          (MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1)) := by rw [hCmul]
      _ = MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (∏ k ∈ h.support.erase m, denom k)) *
          MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet (numer m)) *
          MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) := by ring
  have hclear_ker : ∀ h ∈ RingHom.ker πJet.toRingHom,
      ∃ (s : MvPolynomial (Fin 4) Ω) (p₀ : R6 Ω),
        s ≠ 0 ∧ p₀ ∈ P ∧
          MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) Ω) Kjet s) * h = toJetPoly6 Ω p₀ := by
    intro h hh
    obtain ⟨s, p₀, hs, heq⟩ := hclear_one h
    refine ⟨s, p₀, hs, ?_, heq⟩
    rw [← hker_πP, ← hπJet_comp, ← heq, map_mul]
    have h0 : πJet h = 0 := hh
    rw [h0, mul_zero]
  -- Induct on `k` to clear denominators for any element of `(ker πJet) ^ k`.
  have hclear_pow : ∀ (k : ℕ) (h : MvPolynomial (Fin 2) Kjet),
      h ∈ (RingHom.ker πJet.toRingHom) ^ k →
      ∃ (d : MvPolynomial (Fin 4) Ω) (r : R6 Ω),
        d ≠ 0 ∧ r ∈ P ^ k ∧
          MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) Ω) Kjet d) * h = toJetPoly6 Ω r := by
    intro k
    induction k with
    | zero =>
      intro h _
      obtain ⟨s, r, hs, heq⟩ := hclear_one h
      exact ⟨s, r, hs, by simp, heq⟩
    | succ k ih =>
      intro h hh
      rw [pow_succ] at hh
      refine Submodule.mul_induction_on hh ?_ ?_
      · intro a ha b hb
        obtain ⟨d₁, r₁, hd₁, hr₁, heq₁⟩ := ih a ha
        obtain ⟨d₂, r₂, hd₂, hr₂, heq₂⟩ := hclear_ker b hb
        refine ⟨d₁ * d₂, r₁ * r₂, mul_ne_zero hd₁ hd₂, ?_, ?_⟩
        · rw [pow_succ]
          exact Ideal.mul_mem_mul hr₁ hr₂
        · rw [map_mul, map_mul, map_mul]
          calc MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet d₁) *
                MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet d₂) * (a * b)
              = (MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet d₁) * a) *
                (MvPolynomial.C (σ := Fin 2) (algebraMap (MvPolynomial (Fin 4) Ω) Kjet d₂) * b) := by ring
            _ = toJetPoly6 Ω r₁ * toJetPoly6 Ω r₂ := by rw [heq₁, heq₂]
      · intro x y ⟨d₁, r₁, hd₁, hr₁, heq₁⟩ ⟨d₂, r₂, hd₂, hr₂, heq₂⟩
        refine ⟨d₁ * d₂, MvPolynomial.rename embedJet6 d₂ * r₁ + MvPolynomial.rename embedJet6 d₁ * r₂,
          mul_ne_zero hd₁ hd₂, Ideal.add_mem _ (Ideal.mul_mem_left _ _ hr₁) (Ideal.mul_mem_left _ _ hr₂), ?_⟩
        rw [map_mul, map_mul, map_add, map_mul, map_mul, toJetPoly6_rename_jet, toJetPoly6_rename_jet,
          ← heq₁, ← heq₂]
        ring
  obtain ⟨d, r, hd_ne, hr_pow, heq_dr⟩ := hclear_pow j (toJetPoly6 Ω f) hf_pow
  have hdf_mem : MvPolynomial.rename embedJet6 d * f ∈ P ^ j := by
    have heq_f : MvPolynomial.rename embedJet6 d * f = r := by
      apply toJetPoly6_injective Ω
      rw [map_mul, toJetPoly6_rename_jet, heq_dr]
    exact heq_f ▸ hr_pow
  have hd_notP : MvPolynomial.rename embedJet6 d ∉ P := fun hmem => hd_ne (hAxis d hmem)
  -- Step 3: `(W, Z)` shift ring hom `evWZ : R6 Ω →+* MvPolynomial (Fin 2) L`.
  let evWZ : R6 Ω →+* MvPolynomial (Fin 2) L :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (πP.comp MvPolynomial.C))
      ![MvPolynomial.C (πP (MvPolynomial.X 0)),
        MvPolynomial.C (πP (MvPolynomial.X 1)),
        MvPolynomial.C (πP (MvPolynomial.X 2)) + MvPolynomial.X 0,
        MvPolynomial.C (πP (MvPolynomial.X 3)) + MvPolynomial.X 1,
        MvPolynomial.C (πP (MvPolynomial.X 4)),
        MvPolynomial.C (πP (MvPolynomial.X 5))]
  -- Constant term of `evWZ g` is `πP g`.
  have hconst_evWZ : ∀ g : R6 Ω, (evWZ g).coeff 0 = πP g := by
    intro g
    have hzero : MvPolynomial.eval (0 : Fin 2 → L) (evWZ g) = πP g := by
      induction g using MvPolynomial.induction_on with
      | C c => simp [evWZ]
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a i ha =>
        simp only [map_mul, ha]
        congr 1
        fin_cases i <;> simp [evWZ]
    rw [← hzero, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  -- Every `g ∈ P ^ k` has all monomials in `evWZ g` of total degree `≥ k`.
  have hdeg_ge : ∀ (k : ℕ) (g : R6 Ω), g ∈ P ^ k →
      ∀ ν ∈ (evWZ g).support, k ≤ ν 0 + ν 1 := by
    intro k
    induction k with
    | zero => intro _ _ _ _; omega
    | succ k ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro a ha b hb ν hν
        rw [map_mul] at hν
        obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν)
        have hα_ge : k ≤ α 0 + α 1 := ih a ha α hα
        have hβ_ne : β ≠ 0 := by
          intro hz
          subst hz
          have h0 := MvPolynomial.mem_support_iff.mp hβ
          rw [hconst_evWZ b, (hker_πP b).mpr hb] at h0
          exact h0 rfl
        have hβ_pos : 1 ≤ β 0 + β 1 := by
          by_contra hlt
          apply hβ_ne
          ext i
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Finsupp.coe_zero, Pi.zero_apply] <;> omega
        simp only [Finsupp.add_apply]
        omega
      · intro x y hx hy ν hν
        rw [map_add] at hν
        exact (Finset.mem_union.mp (MvPolynomial.support_add hν)).elim (hx ν) (hy ν)
  -- Since `∀ m ∈ f.support, m 2 + m 3 < j`, every monomial of `evWZ f` has `ν 0 + ν 1 < j`.
  have hdeg_lt : ∀ ν ∈ (evWZ f).support, ν 0 + ν 1 < j := by
    have hmon : ∀ (m : Fin 6 →₀ ℕ) (c : Ω),
        ∀ ν ∈ (evWZ (MvPolynomial.monomial m c)).support, ν 0 + ν 1 ≤ m 2 + m 3 := by
      intro m c
      rw [MvPolynomial.monomial_eq, map_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_six]
      -- Bound degree of product of 7 factors: C(c), C(x0), C(x1), (C(x2)+X0)^(m2), (C(x3)+X1)^(m3), C(x4), C(x5).
      have hC_deg : ∀ (x : L) (ν : Fin 2 →₀ ℕ),
          ν ∈ (MvPolynomial.C x : MvPolynomial (Fin 2) L).support → ν 0 + ν 1 ≤ 0 := by
        intro x ν hν
        have hν0 : ν = 0 := by
          by_contra hne
          exact MvPolynomial.mem_support_iff.mp hν (by simp [MvPolynomial.coeff_C, Ne.symm hne])
        simp [hν0]
      have hmul_deg : ∀ (A B : MvPolynomial (Fin 2) L) (a b : ℕ),
          (∀ ν ∈ A.support, ν 0 + ν 1 ≤ a) → (∀ ν ∈ B.support, ν 0 + ν 1 ≤ b) →
          ∀ ν ∈ (A * B).support, ν 0 + ν 1 ≤ a + b := by
        intro A B a b hA hB ν hν
        obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν)
        have := hA α hα
        have := hB β hβ
        simp only [Finsupp.add_apply]; omega
      have hpow_deg : ∀ (A : MvPolynomial (Fin 2) L) (a n : ℕ),
          (∀ ν ∈ A.support, ν 0 + ν 1 ≤ a) →
          ∀ ν ∈ (A ^ n).support, ν 0 + ν 1 ≤ n * a := by
        intro A a n hA
        induction n with
        | zero =>
          intro ν hν
          have : (A ^ 0 : MvPolynomial (Fin 2) L) = MvPolynomial.C 1 := by simp
          rw [this] at hν
          simpa using hC_deg 1 ν hν
        | succ n ihn =>
          rw [pow_succ, Nat.succ_mul]
          exact hmul_deg _ _ _ _ ihn hA
      have hlin0 : ∀ (x : L) (ν : Fin 2 →₀ ℕ),
          ν ∈ (MvPolynomial.C x + MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L).support →
          ν 0 + ν 1 ≤ 1 := by
        intro x ν hν
        rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h1 | h2
        · exact (hC_deg x ν h1).trans (by omega)
        · have : ν = Finsupp.single 0 1 := by
            by_contra hne
            exact MvPolynomial.mem_support_iff.mp h2 (by simp [MvPolynomial.coeff_X, Ne.symm hne])
          simp [this]
      have hlin1 : ∀ (x : L) (ν : Fin 2 →₀ ℕ),
          ν ∈ (MvPolynomial.C x + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L).support →
          ν 0 + ν 1 ≤ 1 := by
        intro x ν hν
        rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h1 | h2
        · exact (hC_deg x ν h1).trans (by omega)
        · have : ν = Finsupp.single 1 1 := by
            by_contra hne
            exact MvPolynomial.mem_support_iff.mp h2 (by simp [MvPolynomial.coeff_X, Ne.symm hne])
          simp [this]
      simp only [evWZ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_pow]
      have h0 := hpow_deg _ 0 (m 0) (hC_deg (πP (MvPolynomial.X 0)))
      have h1 := hpow_deg _ 0 (m 1) (hC_deg (πP (MvPolynomial.X 1)))
      have h2 := hpow_deg _ 1 (m 2) (hlin0 (πP (MvPolynomial.X 2)))
      have h3 := hpow_deg _ 1 (m 3) (hlin1 (πP (MvPolynomial.X 3)))
      have h4 := hpow_deg _ 0 (m 4) (hC_deg (πP (MvPolynomial.X 4)))
      have h5 := hpow_deg _ 0 (m 5) (hC_deg (πP (MvPolynomial.X 5)))
      intro ν hν
      have hbound := hmul_deg _ _ 0 ((((0 + 0) + m 2 * 1) + m 3 * 1) + 0 + 0)
        (hC_deg (πP (MvPolynomial.C c)))
        (hmul_deg _ _ _ _
          (hmul_deg _ _ _ _
            (hmul_deg _ _ _ _
              (hmul_deg _ _ _ _
                (hmul_deg _ _ _ _ (by simpa using h0) (by simpa using h1))
                h2)
              h3)
            (by simpa using h4))
          (by simpa using h5)) ν hν
      omega
    intro ν hν
    rw [f.as_sum, map_sum] at hν
    obtain ⟨m, hm, hνm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hν)
    exact lt_of_le_of_lt (hmon m (f.coeff m) ν hνm) (hf_deg m hm)
  -- Step 4: Minimum-degree argument forces `evWZ f = 0`.
  have hev_zero : evWZ f = 0 := by
    by_contra hne
    have hsupp_ne : (evWZ f).support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    obtain ⟨ν₀, hν₀, hmin⟩ := Finset.exists_min_image (evWZ f).support (fun ν => ν 0 + ν 1) hsupp_ne
    have hlt_j : ν₀ 0 + ν₀ 1 < j := hdeg_lt ν₀ hν₀
    let A := evWZ (MvPolynomial.rename embedJet6 d)
    let B := evWZ f
    have hAB_mem : (A * B).coeff ν₀ = 0 := by
      by_contra hnz
      have hsupp : ν₀ ∈ (evWZ (MvPolynomial.rename embedJet6 d * f)).support := by
        rw [map_mul]
        exact MvPolynomial.mem_support_iff.mpr hnz
      have hge := hdeg_ge j _ hdf_mem ν₀ hsupp
      omega
    rw [MvPolynomial.coeff_mul] at hAB_mem
    have hsingle : ∑ x ∈ Finset.antidiagonal ν₀, A.coeff x.1 * B.coeff x.2 =
        A.coeff 0 * B.coeff ν₀ := by
      rw [Finset.sum_eq_single (0, ν₀)]
      · intro x hx hne_x
        have hx_sum : x.1 + x.2 = ν₀ := Finset.mem_antidiagonal.mp hx
        by_cases hx2 : x.2 ∈ B.support
        · exfalso
          have hge := hmin x.2 hx2
          have h0 : x.1 0 + x.2 0 = ν₀ 0 := congrArg (fun v : Fin 2 →₀ ℕ => v 0) hx_sum
          have h1 : x.1 1 + x.2 1 = ν₀ 1 := congrArg (fun v : Fin 2 →₀ ℕ => v 1) hx_sum
          have hx1_0 : x.1 = 0 := by
            ext i
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Finsupp.coe_zero, Pi.zero_apply] <;> omega
          have hx2_eq : x.2 = ν₀ := by rw [← hx_sum, hx1_0, zero_add]
          exact hne_x (Prod.ext hx1_0 hx2_eq)
        · rw [MvPolynomial.notMem_support_iff.mp hx2, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_antidiagonal.mpr (zero_add ν₀)))
    rw [hsingle] at hAB_mem
    have hA0_ne : A.coeff 0 ≠ 0 := by
      rw [hconst_evWZ]
      intro hz
      exact hd_notP ((hker_πP _).mp hz)
    have hB0_ne : B.coeff ν₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hν₀
    exact mul_ne_zero hA0_ne hB0_ne hAB_mem
  -- Step 5: Unshift `evWZ f = 0` and use `hNonCol` (`P ∩ Ω[U, V, S, T] = ⊥`) to prove `f = 0`!
  let unshift : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
    MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C (πP (MvPolynomial.X 2)),
      MvPolynomial.X 1 - MvPolynomial.C (πP (MvPolynomial.X 3))]
  have hunshift_eq : unshift (evWZ f) = 0 := by rw [hev_zero, map_zero]
  -- Group `f` by `(m 2, m 3)` (`W, Z` exponents) into coefficients `baseSlice f β ∈ Ω[U, V, S, T]`.
  let baseSlice (β : Fin 2 →₀ ℕ) : MvPolynomial (Fin 4) Ω :=
    ∑ m ∈ f.support.filter (fun m => m 2 = β 0 ∧ m 3 = β 1),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 4, m 5]) (f.coeff m)
  have hcomp_base : ∀ g : MvPolynomial (Fin 4) Ω,
      unshift (evWZ (MvPolynomial.rename embedBase6 g)) = MvPolynomial.C (πP (MvPolynomial.rename embedBase6 g)) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => simp [evWZ, unshift]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha =>
      simp only [map_mul, ha]
      congr 1
      fin_cases i <;> simp [embedBase6, evWZ, unshift]
  have hcoeff_unshift : ∀ β : Fin 2 →₀ ℕ,
      (unshift (evWZ f)).coeff β = πP (MvPolynomial.rename embedBase6 (baseSlice β)) := by
    intro β
    conv_lhs => rw [f.as_sum]
    simp only [map_sum, MvPolynomial.coeff_sum, baseSlice]
    have hterm : ∀ m : Fin 6 →₀ ℕ,
        (unshift (evWZ (MvPolynomial.monomial m (f.coeff m)))).coeff β =
          if m 2 = β 0 ∧ m 3 = β 1 then
            πP (MvPolynomial.rename embedBase6
              (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 4, m 5]) (f.coeff m)))
          else 0 := by
      intro m
      have hdecomp : MvPolynomial.monomial m (f.coeff m) =
          MvPolynomial.rename embedBase6
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 4, m 5]) (f.coeff m)) *
            (MvPolynomial.X 2) ^ (m 2) * (MvPolynomial.X 3) ^ (m 3) := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_six, Fin.prod_univ_four]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow, MvPolynomial.rename_C,
          MvPolynomial.rename_X, embedBase6]
        ring
      rw [hdecomp, map_mul, map_mul, map_mul, map_mul, hcomp_base, map_pow, map_pow, map_pow, map_pow]
      have hX2 : unshift (evWZ (MvPolynomial.X 2)) = MvPolynomial.X 0 := by simp [evWZ, unshift]
      have hX3 : unshift (evWZ (MvPolynomial.X 3)) = MvPolynomial.X 1 := by simp [evWZ, unshift]
      rw [hX2, hX3]
      have hmon :
          MvPolynomial.C (πP (MvPolynomial.rename embedBase6
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 4, m 5]) (f.coeff m)))) *
            MvPolynomial.X 0 ^ (m 2) * MvPolynomial.X 1 ^ (m 3) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 2, m 3])
            (πP (MvPolynomial.rename embedBase6
              (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 4, m 5]) (f.coeff m)))) := by
        conv_rhs =>
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hmon, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.equivFunOnFinite.symm ![m 2, m 3] = β ↔ m 2 = β 0 ∧ m 3 = β 1 := by
        constructor
        · intro h
          exact ⟨by simpa using congrArg (fun v : Fin 2 →₀ ℕ => v 0) h,
            by simpa using congrArg (fun v : Fin 2 →₀ ℕ => v 1) h⟩
        · intro ⟨h2, h3⟩
          ext i
          fin_cases i <;> simp [Finsupp.equivFunOnFinite_symm_apply_apply, h2, h3]
      simp only [hiff]
    simp_rw [hterm]
    rw [Finset.sum_filter]
  -- Conclude `f.coeff m = 0` for every `m`!
  ext m
  let β : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 2, m 3]
  have h0 : πP (MvPolynomial.rename embedBase6 (baseSlice β)) = 0 := by
    rw [← hcoeff_unshift β, hunshift_eq]
    rfl
  have hbase0 : baseSlice β = 0 := hNonCol (baseSlice β) ((hker_πP _).mp h0)
  let α : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 4, m 5]
  have hc0 : (baseSlice β).coeff α = 0 := by rw [hbase0]; rfl
  simp only [baseSlice, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc0
  by_cases hms : m ∈ f.support
  · have hmem : m ∈ f.support.filter (fun n => n 2 = β 0 ∧ n 3 = β 1) :=
      Finset.mem_filter.mpr ⟨hms, by simp [β, Finsupp.equivFunOnFinite_symm_apply_apply]⟩
    rw [Finset.sum_eq_single m] at hc0
    · simpa [α] using hc0
    · intro n hn hne
      have h23 := (Finset.mem_filter.mp hn).2
      have hne_α : Finsupp.equivFunOnFinite.symm ![n 0, n 1, n 4, n 5] ≠ α := by
        intro heq
        apply hne
        ext i
        fin_cases i
        · simpa [α] using congrArg (fun v : Fin 4 →₀ ℕ => v 0) heq
        · simpa [α] using congrArg (fun v : Fin 4 →₀ ℕ => v 1) heq
        · simpa [β] using h23.1
        · simpa [β] using h23.2
        · simpa [α] using congrArg (fun v : Fin 4 →₀ ℕ => v 2) heq
        · simpa [α] using congrArg (fun v : Fin 4 →₀ ℕ => v 3) heq
      simp only [hne_α, ↓reduceIte]
    · intro hnot; exact False.elim (hnot hmem)
  · exact MvPolynomial.notMem_support_iff.mp hms

/-! ### 5. `Net.derive` -> `finrank` Bound -> `O3DivisorBox.icount` & Exact TRUE-`vol4` Thresholds -/

/-- Applying `Net.derive` iteratively in `S` (`4`) and `T` (`5`) on `f ∈ N.V (L₀ + j * C)`. -/
private lemma net_pderiv_ST_mem_prime {Ω : Type} [Field Ω]
    (N : Net Ω (Fin 6)) {P : Ideal (R6 Ω)} {C j : ℕ}
    (hC : 0 < C) (hw4 : N.w 4 = C) (hw5 : N.w 5 = C)
    (hT : N.top P + j * C ≤ N.T) {f : R6 Ω} (hf : f ∈ N.V (N.top P + j * C)) :
    ∀ a b : ℕ, a + b < j →
      (MvPolynomial.pderiv (4 : Fin 6))^[a] ((MvPolynomial.pderiv (5 : Fin 6))^[b] f) ∈ P := by
  have hstep : ∀ (a b : ℕ), a + b < j →
      (MvPolynomial.pderiv (4 : Fin 6))^[a] ((MvPolynomial.pderiv (5 : Fin 6))^[b] f) ∈
        N.V (N.top P + (j - (a + b)) * C) := by
    intro a b hab
    have hb : ∀ (b : ℕ), b < j →
        (MvPolynomial.pderiv (5 : Fin 6))^[b] f ∈ N.V (N.top P + (j - b) * C) := by
      intro b
      induction b with
      | zero => intro _; simpa using hf
      | succ b ihb =>
        intro hb_lt
        rw [Function.iterate_succ_apply']
        have hprev := ihb (by omega)
        have hd := N.derive _ _ hprev 5
        rw [hw5] at hd
        have heq : N.top P + (j - b) * C - C = N.top P + (j - (b + 1)) * C := by
          have : (j - b) * C = (j - (b + 1)) * C + C := by
            rw [← Nat.succ_mul]
            congr 1; omega
          omega
        rwa [heq] at hd
    induction a with
    | zero => simpa using hb b (by omega)
    | succ a iha =>
      rw [Function.iterate_succ_apply']
      have hprev := iha (by omega)
      have hd := N.derive _ _ hprev 4
      rw [hw4] at hd
      have heq : N.top P + (j - (a + b)) * C - C = N.top P + (j - (a + 1 + b)) * C := by
        have : (j - (a + b)) * C = (j - (a + 1 + b)) * C + C := by
          rw [← Nat.succ_mul]
          congr 1; omega
        omega
      rwa [heq] at hd
  intro a b hab
  have hmem := hstep a b hab
  have hle_T : N.top P + (j - (a + b)) * C ≤ N.T :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right C (Nat.sub_le j _)) _).trans hT
  have hgt : N.top P < N.top P + (j - (a + b)) * C := by
    have : 1 ≤ j - (a + b) := by omega
    have : C ≤ (j - (a + b)) * C := by simpa using Nat.mul_le_mul_right C this
    omega
  exact N.vanish hle_T hgt hmem

/-- **Theorem B2-Crack (`finrank` Bound on `N.V (L₀ + j * C)`):**
For every `1 ≤ j ≤ w / 2 + 1` (`j < p`),
`finrank Ω (N.V (N.top P + j * C)) ≤ wzTailCount D w j * ((A_S + 1) * (B_T + 1))`. -/
theorem finrank_net_le_wzTailCount {Ω : Type} [Field Ω] {p : ℕ} [CharP Ω p] (hp : Nat.Prime p)
    (N : Net Ω (Fin 6)) {D w A_S B_T C j : ℕ}
    (hV0 : N.V 0 ≤ boxSpace3 Ω D w A_S B_T)
    (hC : 0 < C) (hw4 : N.w 4 = C) (hw5 : N.w 5 = C)
    {P : Ideal (R6 Ω)} [hP : P.IsPrime]
    (hAxis : ∀ g : MvPolynomial (Fin 4) Ω, MvPolynomial.rename embedJet6 g ∈ P → g = 0)
    (hNonCol : ∀ g : MvPolynomial (Fin 4) Ω, MvPolynomial.rename embedBase6 g ∈ P → g = 0)
    (hSepDeg :
      let Kjet := FractionRing (MvPolynomial (Fin 4) Ω)
      let L := FractionRing (R6 Ω ⧸ P)
      let πP : R6 Ω →+* L := (algebraMap (R6 Ω ⧸ P) L).comp (Ideal.Quotient.mk P)
      let ιJet : Kjet →+* L := IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 4) Ω))
        (g := πP.comp (MvPolynomial.rename embedJet6).toRingHom)
        (fun y => by
          rw [isUnit_iff_ne_zero]
          intro hz
          have hmem : MvPolynomial.rename embedJet6 y.1 ∈ P := by
            have hq : Ideal.Quotient.mk P (MvPolynomial.rename embedJet6 y.1) = 0 :=
              (IsFractionRing.injective (R6 Ω ⧸ P) L) (by simpa [πP] using hz)
            exact Ideal.Quotient.eq_zero_iff_mem.mp hq
          exact nonZeroDivisors.ne_zero y.2 (hAxis y.1 hmem))
      letI : Algebra Kjet L := ιJet.toAlgebra
      Module.Finite Kjet L ∧ Module.finrank Kjet L < p)
    (hT : N.top P + j * C ≤ N.T) (hjp : j < p) :
    Module.finrank Ω (N.V (N.top P + j * C)) ≤ wzTailCount D w j * ((A_S + 1) * (B_T + 1)) := by
  let U := N.V (N.top P + j * C)
  let W := lowWZ3 Ω D w A_S B_T j
  let B := boxSpace3 Ω D w A_S B_T
  have hU_le_B : U ≤ B := (N.nested (Nat.zero_le _)).trans hV0
  have hW_le_B : W ≤ B := fun _ hf => hf.1
  have hfinB : Module.Finite Ω B := Module.Finite.equiv (boxSpace3Equiv Ω D w A_S B_T).symm
  have hfinU : Module.Finite Ω U := Module.Finite.of_injective (Submodule.inclusion hU_le_B)
    (Submodule.inclusion_injective _)
  have hfinW : Module.Finite Ω W := Module.Finite.of_injective (Submodule.inclusion hW_le_B)
    (Submodule.inclusion_injective _)
  have hdisj : U ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro f ⟨hfU, hfW⟩
    rw [Submodule.mem_bot]
    exact eq_zero_of_pderiv_ST_mem_prime hp hAxis hNonCol hSepDeg hjp
      (net_pderiv_ST_mem_prime N hC hw4 hw5 hT hfU) hfW.2
  have hsup_le : U ⊔ W ≤ B := sup_le hU_le_B hW_le_B
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hdisj, finrank_bot, add_zero] at hsum
  have hle_B : Module.finrank Ω ↥(U ⊔ W) ≤ Module.finrank Ω B := Submodule.finrank_mono hsup_le
  rw [hsum] at hle_B
  dsimp only [U, W, B] at hle_B
  rw [finrank_lowWZ3, finrank_boxSpace3] at hle_B
  have hsub := card_boxMonomials3_sub_lowWZ3 D w A_S B_T j
  omega

/-- At `j = w / 2 + 1`, `wzTailCount D w (w / 2 + 1) = 0` (since `2 * (c + d) ≤ 2 * c + 3 * d ≤ w`). -/
theorem wzTailCount_zero_of_gt_half (D w : ℕ) : wzTailCount D w (w / 2 + 1) = 0 := by
  unfold wzTailCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨a, b, c, d⟩ hmem
  have hbox := mem_jetBoxSet_iff.mp hmem
  dsimp only at hbox ⊢
  omega

/-- Closed-form sum `b2CrackSum3 D w = jetSlots3 D w + ∑_{k=1}^{w/2} jetSlots3 (D-k) (w-2k) +
∑_{k=1}^{w/3} jetSlots3 (D-k) (w-3k)` computable in milliseconds for `decide +kernel`. -/
def b2CrackSum3 (D w : ℕ) : ℕ :=
  jetSlots3 D w +
  (∑ k ∈ Finset.Icc 1 (w / 2), jetSlots3 (D - k) (w - 2 * k)) +
  (∑ k ∈ Finset.Icc 1 (w / 3), jetSlots3 (D - k) (w - 3 * k))

/-- Exact combinatorial identity: `∑ j ∈ range (w / 2 + 1), wzTailCount D w j ≤ b2CrackSum3 D w`
(in fact exact equality whenever `w ≤ D`). -/
theorem sum_wzTailCount_le_b2CrackSum3 {D w : ℕ} (hw : w ≤ D) :
    (∑ j ∈ Finset.range (w / 2 + 1), wzTailCount D w j) ≤ b2CrackSum3 D w := by
  -- Swap sum over `j ∈ range (w/2 + 1)` and `x ∈ jetBoxSet D w`.
  have hswap :
      (∑ j ∈ Finset.range (w / 2 + 1), wzTailCount D w j) =
      ∑ x ∈ jetBoxSet D w, (1 + x.2.2.1 + x.2.2.2) := by
    simp only [wzTailCount, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ hx => ?_
    have hbox := mem_jetBoxSet_iff.mp hx
    dsimp only at hbox ⊢
    have hcd_le : c + d ≤ w / 2 := by omega
    have hfilt : (Finset.range (w / 2 + 1)).filter (fun j => j ≤ c + d) = Finset.range (c + d + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.card_filter, hfilt, Finset.card_range]
    omega
  rw [hswap]
  have hsplit : (∑ x ∈ jetBoxSet D w, (1 + x.2.2.1 + x.2.2.2)) =
      (jetBoxSet D w).card + (∑ x ∈ jetBoxSet D w, x.2.2.1) + (∑ x ∈ jetBoxSet D w, x.2.2.2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsplit, card_jetBoxSet_eq_jetSlots3 hw, b2CrackSum3]
  -- Bound `∑ x, x.c` by `∑ k ∈ Icc 1 (w/2), jetSlots3 (D - k) (w - 2*k)`.
  have hsum_c : (∑ x ∈ jetBoxSet D w, x.2.2.1) ≤
      ∑ k ∈ Finset.Icc 1 (w / 2), jetSlots3 (D - k) (w - 2 * k) := by
    have h1 : (∑ x ∈ jetBoxSet D w, x.2.2.1) =
        ∑ k ∈ Finset.Icc 1 (w / 2), ((jetBoxSet D w).filter fun x => k ≤ x.2.2.1).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ hx => ?_
      have hbox := mem_jetBoxSet_iff.mp hx
      dsimp only at hbox ⊢
      have hc_le : c ≤ w / 2 := by omega
      have hfilt : (Finset.Icc 1 (w / 2)).filter (fun k => k ≤ c) = Finset.Icc 1 c := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.card_filter, hfilt, Nat.card_Icc]
      omega
    rw [h1]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_le : k ≤ w / 2 := (Finset.mem_Icc.mp hk).2
    have hmap : ((jetBoxSet D w).filter fun x => k ≤ x.2.2.1).card ≤ (jetBoxSet (D - k) (w - 2 * k)).card := by
      let f : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun x => (x.1, x.2.1, x.2.2.1 - k, x.2.2.2)
      have hinj : Set.InjOn f ((jetBoxSet D w).filter fun x => k ≤ x.2.2.1 : Set _) := by
        rintro ⟨a1, b1, c1, d1⟩ h1 ⟨a2, b2, c2, d2⟩ h2 heq
        have hc1 : k ≤ c1 := (Finset.mem_filter.mp h1).2
        have hc2 : k ≤ c2 := (Finset.mem_filter.mp h2).2
        dsimp [f] at heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, hc, rfl⟩ := heq
        have hc_eq : c1 = c2 := by omega
        subst hc_eq
        rfl
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨⟨a, b, c, d⟩, hmem, rfl⟩ := Finset.mem_image.mp hy
      have hbox := mem_jetBoxSet_iff.mp (Finset.mem_filter.mp hmem).1
      have hck : k ≤ c := (Finset.mem_filter.mp hmem).2
      rw [mem_jetBoxSet_iff]
      dsimp only [f] at hbox ⊢
      exact ⟨by omega, by omega⟩
    exact hmap.trans (le_of_eq (card_jetBoxSet_eq_jetSlots3 (by omega)))
  -- Bound `∑ x, x.d` by `∑ k ∈ Icc 1 (w/3), jetSlots3 (D - k) (w - 3*k)`.
  have hsum_d : (∑ x ∈ jetBoxSet D w, x.2.2.2) ≤
      ∑ k ∈ Finset.Icc 1 (w / 3), jetSlots3 (D - k) (w - 3 * k) := by
    have h1 : (∑ x ∈ jetBoxSet D w, x.2.2.2) =
        ∑ k ∈ Finset.Icc 1 (w / 3), ((jetBoxSet D w).filter fun x => k ≤ x.2.2.2).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ hx => ?_
      have hbox := mem_jetBoxSet_iff.mp hx
      dsimp only at hbox ⊢
      have hd_le : d ≤ w / 3 := by omega
      have hfilt : (Finset.Icc 1 (w / 3)).filter (fun k => k ≤ d) = Finset.Icc 1 d := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.card_filter, hfilt, Nat.card_Icc]
      omega
    rw [h1]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_le : k ≤ w / 3 := (Finset.mem_Icc.mp hk).2
    have hmap : ((jetBoxSet D w).filter fun x => k ≤ x.2.2.2).card ≤ (jetBoxSet (D - k) (w - 3 * k)).card := by
      let f : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2 - k)
      have hinj : Set.InjOn f ((jetBoxSet D w).filter fun x => k ≤ x.2.2.2 : Set _) := by
        rintro ⟨a1, b1, c1, d1⟩ h1 ⟨a2, b2, c2, d2⟩ h2 heq
        have hd1 : k ≤ d1 := (Finset.mem_filter.mp h1).2
        have hd2 : k ≤ d2 := (Finset.mem_filter.mp h2).2
        dsimp [f] at heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl, hd⟩ := heq
        have hd_eq : d1 = d2 := by omega
        subst hd_eq
        rfl
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨⟨a, b, c, d⟩, hmem, rfl⟩ := Finset.mem_image.mp hy
      have hbox := mem_jetBoxSet_iff.mp (Finset.mem_filter.mp hmem).1
      have hdk : k ≤ d := (Finset.mem_filter.mp hmem).2
      rw [mem_jetBoxSet_iff]
      dsimp only [f] at hbox ⊢
      exact ⟨by omega, by omega⟩
    exact hmap.trans (le_of_eq (card_jetBoxSet_eq_jetSlots3 (by omega)))
  omega

/-- **Master Theorem B2-Crack (`Layers` Mass Ceiling via `O3DivisorBox.icount`):**
Given `rows : Layers μ` whose layer density `rows.R i` is bounded by
`finrank Ω (N.V i) / (denom * ((A_S + 1) * (B_T + 1)))` (where `denom` is either `jetSlots3 D w`
or the exact TRUE `vol4` padded denominator `vol4_num / 864`), ANY prime `P` satisfying `isAxis`,
`nonCollapsed`, and `[Frac(R6 Ω ⧸ P) : Frac(Ω[U,V,W,Z])] < p` obeys:
`μ * rows.scale ≤ N.top P + C * (b2CrackSum3 D w : ℚ) / denom`! -/
theorem b2Crack_layers_bound {Ω : Type} [Field Ω] {p : ℕ} [CharP Ω p] (hp : Nat.Prime p)
    (N : Net Ω (Fin 6)) {D w A_S B_T C : ℕ} {μ denom : ℚ}
    (rows : Layers μ) (hw : w ≤ D) (hdenom : 0 < denom)
    (hV0 : N.V 0 ≤ boxSpace3 Ω D w A_S B_T)
    (hC : 0 < C) (hw4 : N.w 4 = C) (hw5 : N.w 5 = C)
    (hlayer : ∀ i < rows.n,
      rows.R i ≤ (Module.finrank Ω (N.V i) : ℚ) / (denom * (((A_S + 1) * (B_T + 1) : ℕ) : ℚ)))
    {P : Ideal (R6 Ω)} [hP : P.IsPrime]
    (hAxis : ∀ g : MvPolynomial (Fin 4) Ω, MvPolynomial.rename embedJet6 g ∈ P → g = 0)
    (hNonCol : ∀ g : MvPolynomial (Fin 4) Ω, MvPolynomial.rename embedBase6 g ∈ P → g = 0)
    (hSepDeg :
      let Kjet := FractionRing (MvPolynomial (Fin 4) Ω)
      let L := FractionRing (R6 Ω ⧸ P)
      let πP : R6 Ω →+* L := (algebraMap (R6 Ω ⧸ P) L).comp (Ideal.Quotient.mk P)
      let ιJet : Kjet →+* L := IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 4) Ω))
        (g := πP.comp (MvPolynomial.rename embedJet6).toRingHom)
        (fun y => by
          rw [isUnit_iff_ne_zero]
          intro hz
          have hmem : MvPolynomial.rename embedJet6 y.1 ∈ P := by
            have hq : Ideal.Quotient.mk P (MvPolynomial.rename embedJet6 y.1) = 0 :=
              (IsFractionRing.injective (R6 Ω ⧸ P) L) (by simpa [πP] using hz)
            exact Ideal.Quotient.eq_zero_iff_mem.mp hq
          exact nonZeroDivisors.ne_zero y.2 (hAxis y.1 hmem))
      letI : Algebra Kjet L := ιJet.toAlgebra
      Module.Finite Kjet L ∧ Module.finrank Kjet L < p)
    (hT : N.top P + (w / 2 + 1) * C ≤ N.T) (hwp : w / 2 + 1 < p) :
    μ * rows.scale ≤ (N.top P : ℚ) + (C : ℚ) * ((b2CrackSum3 D w : ℚ) / denom) := by
  let m : ℕ := w / 2 + 1
  let cap : ℕ → ℚ := fun j => (wzTailCount D w j : ℚ) / denom
  have hAB_pos : (0 : ℚ) < (((A_S + 1) * (B_T + 1) : ℕ) : ℚ) := by positivity
  have hfin_box : Module.Finite Ω (boxSpace3 Ω D w A_S B_T) :=
    Module.Finite.equiv (boxSpace3Equiv Ω D w A_S B_T).symm
  have hmono_rank : ∀ {i k : ℕ}, k ≤ i → Module.finrank Ω (N.V i) ≤ Module.finrank Ω (N.V k) := by
    intro i k hki
    have hle_B : N.V k ≤ boxSpace3 Ω D w A_S B_T := (N.nested (Nat.zero_le k)).trans hV0
    have : Module.Finite Ω (N.V k) :=
      Module.Finite.of_injective (Submodule.inclusion hle_B) (Submodule.inclusion_injective _)
    exact Submodule.finrank_mono (N.nested hki)
  have hic := O3DivisorBox.icount rows m (N.top P) C cap
    (fun j => div_nonneg (Nat.cast_nonneg _) hdenom.le)
    (fun i hi hge => by
      have h1 := hlayer i hi
      have h2 : Module.finrank Ω (N.V i) ≤ Module.finrank Ω (N.V (N.top P + m * C)) :=
        hmono_rank hge
      have h3 := finrank_net_le_wzTailCount hp N hV0 hC hw4 hw5 hAxis hNonCol hSepDeg hT hwp
      rw [wzTailCount_zero_of_gt_half, zero_mul] at h3
      have h0 : Module.finrank Ω (N.V i) = 0 := Nat.eq_zero_of_le_zero (h2.trans h3)
      rw [h0, Nat.cast_zero, zero_div] at h1
      exact h1)
    (fun j hj i hi hge => by
      have h1 := hlayer i hi
      have h2 : Module.finrank Ω (N.V i) ≤ Module.finrank Ω (N.V (N.top P + j * C)) :=
        hmono_rank hge
      have hTj : N.top P + j * C ≤ N.T :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right C hj.le) _).trans hT
      have h3 := finrank_net_le_wzTailCount hp N hV0 hC hw4 hw5 hAxis hNonCol hSepDeg hTj (by omega)
      have hcast : (Module.finrank Ω (N.V i) : ℚ) ≤
          (wzTailCount D w j : ℚ) * (((A_S + 1) * (B_T + 1) : ℕ) : ℚ) := by
        exact_mod_cast h2.trans h3
      calc rows.R i
          ≤ (Module.finrank Ω (N.V i) : ℚ) / (denom * (((A_S + 1) * (B_T + 1) : ℕ) : ℚ)) := h1
        _ ≤ ((wzTailCount D w j : ℚ) * (((A_S + 1) * (B_T + 1) : ℕ) : ℚ)) /
              (denom * (((A_S + 1) * (B_T + 1) : ℕ) : ℚ)) :=
            div_le_div_of_nonneg_right hcast (mul_pos hdenom hAB_pos).le
        _ = (wzTailCount D w j : ℚ) / denom := mul_div_mul_right _ _ hAB_pos.ne')
  have hsum_cap : (∑ j ∈ Finset.range m, cap j) ≤ (b2CrackSum3 D w : ℚ) / denom := by
    simp only [cap, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hdenom.le
    exact_mod_cast sum_wzTailCount_le_b2CrackSum3 hw
  exact hic.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_cap (Nat.cast_nonneg C)))

/-! ### 6. Exact TRUE-`vol4` Numerical Thresholds (`decide +kernel`) for `Box_3(4000, 1764)` & `Box_3(6000, 2646)` -/

/-- Exact TRUE `vol4` numerator `wp ^ 3 * (24 * Dp - 11 * wp)` (`vol4 = vol4Num / 864`),
matching `O3DualBooks.vol4_4004_1770_num` and `prep_order3_7150_7190.py:282` bit-for-bit! -/
def vol4TrueNum (Dp wp : ℕ) : ℕ := wp ^ 3 * (24 * Dp - 11 * wp)

/-- Exact `Box_3(4000, 1764)` B2-Crack threshold check using TRUE `vol4` (`Dp = 4004, wp = 1770`):
`(864 * b2CrackSum3 4000 1764) / (4004 * vol4TrueNum 4004 1770) < 93 / 1000` (`≈ 0.09214 < 0.093`)! -/
theorem b2Crack_thresh_box3_4000 :
    864 * b2CrackSum3 4000 1764 * 1000 < 93 * (4004 * vol4TrueNum 4004 1770) := by
  decide +kernel

/-- Exact `Box_3(6000, 2646)` B2-Crack threshold check using TRUE `vol4` (`Dp = 6004, wp = 2652`):
`(864 * b2CrackSum3 6000 2646) / (6004 * vol4TrueNum 6004 2652) < 93 / 1000` (`≈ 0.09192 < 0.093`)! -/
theorem b2Crack_thresh_box3_6000 :
    864 * b2CrackSum3 6000 2646 * 1000 < 93 * (6004 * vol4TrueNum 6004 2652) := by
  decide +kernel

/-- Exact `Box_3(4000, 2060)` B2-Crack threshold check using TRUE `vol4` (`Dp = 4004, wp = 2066`):
`(864 * b2CrackSum3 4000 2060) / (4004 * vol4TrueNum 4004 2066) < 108 / 1000` (`≈ 0.10733 < 0.108`)! -/
theorem b2Crack_thresh_box3_4000_2060 :
    864 * b2CrackSum3 4000 2060 * 1000 < 108 * (4004 * vol4TrueNum 4004 2066) := by
  decide +kernel

end Order3.O3B2Crack

