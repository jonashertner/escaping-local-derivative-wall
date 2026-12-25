/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ProximityPrize.SubmissionLower.K72ResidualN
import ProximityPrize.SubmissionLower.K72SimpleUB
import ProximityPrize.SubmissionLower.K72PluckerN
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic

/-!
# Order-3 `Fin 6` Ambient Weights, Stratum Ladder, `Weigh6`, `ScaleEq6`, and `Pane6`

Lifts PR #887's `High006` (`Parent`, `Surface`, `Line`, mixed degrees), `High031` (`Weigh.two`,
`Weigh.one`, `Net`, `NormalFloor`), and `High032` (`ScaleEq`, `Pane`, `multiplier`) cleanly from
`Fin 5` (Order-2 in `A^5`) to `Fin 6` (Order-3 in `A^6`, coordinates `U, V, W, Z, S, T`):

1. **Ambient `Fin 6` Coordinates and Additive Exponent Weights (`wt`):**
   - `uIdx = 0`, `vIdx = 1`, `wIdx = 2`, `zIdx = 3`, `sIdx = 4`, `tIdx = 5`.
   - `jetPlaces6 = {0, 1, 2, 3}` (`card = 4`), `seedPlaces6 = {4, 5}` (`card = 2`).
   - Exact exponent functionals `jetF3`, `idxF3`, `seedS3`, `seedT3` and domain-exact `wt_mul`
     and `wt_pow` (`wt φ (f ^ n) = n * wt φ f`) over any integral domain `Ω`.
2. **`Weigh6` Normal Products & Full `Fin 6` Stratum Ladder (`dim 5 -> dim 0`):**
   - `normalProduct6 w S = ∏ i ∈ univ \ S, w i`.
   - `Weigh6.two`: for `S ⊆ jetPlaces6` of cardinality `d ≤ 4`, `normalProduct6 = C^2 * G^(4 - d)`.
   - `Weigh6.one`: for `OneLight6` (`S.card = 4`, `(S ∩ seedPlaces6).card = 1`),
     `normalProduct6 = G * C`.
   - Full stratum ladder (`HyperParent` dim 4, `Parent3` dim 3, `Surface3` dim 2, `Line3` dim 1,
     `Points3` dim 0) with mixed degrees `(degG, degI, degJ)` and `NormalFloor6` bounds.
3. **`ScaleEq6` & `Pane6` (`A^5` Pane Inside `A^6`):**
   - `ScaleEq6 G C E` (`0 < C`, `0 < E`, `G = E * C`), `normal2_6 axis G C`, `multiplier6 axis E`,
     and `ScaleEq6.mass : multiplier6 axis E * normal2_6 axis G C = E * C^2`.
   - `Pane6` connecting `HyperParent` (`dim 4`), `Parent3` (`dim 3`), `Surface3` (`dim 2`),
     `Line3` (`dim 1`), and `Points3` (`dim 0`) directly to `K72Core.ResidualN.Residual5`
     and `K72Core.ResidualN.Focus.sixth` (`145/1000 ≥ 1/7`).
4. **Direct Bridges to `K72Core.PluckerN.two_order3` and `K72Core.SimpleUB`:**
   - `ScaleEq6.of_two_order3`: `ScaleEq6 (jetWeight 3 A h) (poleWeight 3 h) (weightRatio 3 A h)`.
   - `Order3BoxParam.localEval_rank_le`: wires directly to
     `K72Core.SimpleUB.localEval_finrank_le_simpleUB F 3 D w S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Order3.O3Weigh6

open Finset MvPolynomial
open K72Core.ResidualN K72Core.SimpleUB K72Core.PluckerN

/-! ### 1. `Fin 6` Coordinate System (`U, V, W, Z, S, T`) and Additive Monomial Weights -/

/-- Ambient polynomial ring `Ω[U, V, W, Z, S, T]` for Order-3 `L_v` in `A^6`. -/
abbrev R6 (Ω : Type*) [CommSemiring Ω] := MvPolynomial (Fin 6) Ω

/-- Coordinate indices for `(U, V, W, Z, S, T) : Fin 6`. -/
abbrev uIdx : Fin 6 := 0
abbrev vIdx : Fin 6 := 1
abbrev wIdx : Fin 6 := 2
abbrev zIdx : Fin 6 := 3
abbrev sIdx : Fin 6 := 4
abbrev tIdx : Fin 6 := 5

/-- The 4 jet coordinates `{U, V, W, Z} = (univ.erase S).erase T` in `Fin 6`. -/
def jetPlaces6 : Finset (Fin 6) := (Finset.univ.erase sIdx).erase tIdx

/-- The 2 seed/pole coordinates `{S, T}` in `Fin 6`. -/
def seedPlaces6 : Finset (Fin 6) := {sIdx, tIdx}

theorem jetPlaces6_eq : jetPlaces6 = {uIdx, vIdx, wIdx, zIdx} := by
  decide

theorem card_jetPlaces6 : jetPlaces6.card = 4 := by
  decide

theorem card_seedPlaces6 : seedPlaces6.card = 2 := by
  decide

theorem disjoint_jet_seed6 : Disjoint jetPlaces6 seedPlaces6 := by
  decide

theorem jet_union_seed6 : jetPlaces6 ∪ seedPlaces6 = Finset.univ := by
  decide

theorem sdiff_jetPlaces6 : Finset.univ \ jetPlaces6 = seedPlaces6 := by
  decide

theorem sdiff_seedPlaces6 : Finset.univ \ seedPlaces6 = jetPlaces6 := by
  decide

theorem mem_jetPlaces6_iff (i : Fin 6) : i ∈ jetPlaces6 ↔ i.val < 4 := by
  fin_cases i <;> decide

theorem mem_seedPlaces6_iff (i : Fin 6) : i ∈ seedPlaces6 ↔ 4 ≤ i.val := by
  fin_cases i <;> decide

/-- Total jet degree functional `jetF3(m) = m U + m V + m W + m Z`. -/
def jetF3 : (Fin 6 →₀ ℕ) →+ ℕ where
  toFun m := m uIdx + m vIdx + m wIdx + m zIdx
  map_zero' := by simp
  map_add' m n := by simp; omega

@[simp] theorem jetF3_apply (m : Fin 6 →₀ ℕ) :
    jetF3 m = m uIdx + m vIdx + m wIdx + m zIdx := rfl

/-- Order-3 jet index (derivative weight) functional `idxF3(m) = m V + 2 m W + 3 m Z`. -/
def idxF3 : (Fin 6 →₀ ℕ) →+ ℕ where
  toFun m := m vIdx + 2 * m wIdx + 3 * m zIdx
  map_zero' := by simp
  map_add' m n := by simp; omega

@[simp] theorem idxF3_apply (m : Fin 6 →₀ ℕ) :
    idxF3 m = m vIdx + 2 * m wIdx + 3 * m zIdx := rfl

/-- Seed coordinate `S` degree functional `seedS3(m) = m S`. -/
def seedS3 : (Fin 6 →₀ ℕ) →+ ℕ where
  toFun m := m sIdx
  map_zero' := by simp
  map_add' m n := by simp

@[simp] theorem seedS3_apply (m : Fin 6 →₀ ℕ) : seedS3 m = m sIdx := rfl

/-- Seed coordinate `T` degree functional `seedT3(m) = m T`. -/
def seedT3 : (Fin 6 →₀ ℕ) →+ ℕ where
  toFun m := m tIdx
  map_zero' := by simp
  map_add' m n := by simp

@[simp] theorem seedT3_apply (m : Fin 6 →₀ ℕ) : seedT3 m = m tIdx := rfl

/-- Unified seed-coordinate functional `seedF3 k` (`0 ↦ S`, `1 ↦ T`). -/
def seedF3 (k : Fin 2) : (Fin 6 →₀ ℕ) →+ ℕ :=
  if k = 0 then seedS3 else seedT3

/-- Generalized weighted degree `wt φ f = sup_{m ∈ supp f} φ(m)`. -/
def wt {Ω : Type*} [CommSemiring Ω] (φ : (Fin 6 →₀ ℕ) →+ ℕ) (f : R6 Ω) : ℕ :=
  f.support.sup φ

theorem wt_zero {Ω : Type*} [CommSemiring Ω] (φ : (Fin 6 →₀ ℕ) →+ ℕ) :
    wt φ (0 : R6 Ω) = 0 := by
  simp [wt]

theorem wt_le_iff {Ω : Type*} [CommSemiring Ω] (φ : (Fin 6 →₀ ℕ) →+ ℕ) {f : R6 Ω} {d : ℕ} :
    wt φ f ≤ d ↔ ∀ m ∈ f.support, φ m ≤ d := by
  unfold wt
  exact Finset.sup_le_iff

theorem le_wt_of_mem_support {Ω : Type*} [CommSemiring Ω] (φ : (Fin 6 →₀ ℕ) →+ ℕ)
    {f : R6 Ω} {m : Fin 6 →₀ ℕ} (hm : m ∈ f.support) :
    φ m ≤ wt φ f :=
  Finset.le_sup (f := φ) hm

theorem wt_add_le {Ω : Type*} [CommSemiring Ω] (φ : (Fin 6 →₀ ℕ) →+ ℕ) (f g : R6 Ω) :
    wt φ (f + g) ≤ max (wt φ f) (wt φ g) := by
  rw [wt_le_iff]
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hf | hg
  · exact (le_wt_of_mem_support φ hf).trans (le_max_left _ _)
  · exact (le_wt_of_mem_support φ hg).trans (le_max_right _ _)

theorem wt_mul_le {Ω : Type*} [CommSemiring Ω] (φ : (Fin 6 →₀ ℕ) →+ ℕ) (f g : R6 Ω) :
    wt φ (f * g) ≤ wt φ f + wt φ g := by
  rw [wt_le_iff]
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
  rw [map_add]
  exact Nat.add_le_add (le_wt_of_mem_support φ ha) (le_wt_of_mem_support φ hb)

/-! #### Lexicographic tie-breaking for domain-exact `wt_mul` and `wt_pow` -/

/-- Strict additive total order on `Fin 6 →₀ ℕ` refining `φ` via lexicographic tie-breaking. -/
private def monKey (φ : (Fin 6 →₀ ℕ) →+ ℕ) (m : Fin 6 →₀ ℕ) :
    ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (φ m, toLex (m 0, toLex (m 1, toLex (m 2, toLex (m 3, toLex (m 4, m 5))))))

private theorem monKey_injective (φ : (Fin 6 →₀ ℕ) →+ ℕ) :
    Function.Injective (monKey φ) := by
  intro a b h
  have h1 : a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 ∧ a 5 = b 5 := by
    simp only [monKey, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at h
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  ext i
  fin_cases i
  · exact h1.1
  · exact h1.2.1
  · exact h1.2.2.1
  · exact h1.2.2.2.1
  · exact h1.2.2.2.2.1
  · exact h1.2.2.2.2.2

private theorem monKey_add_lt_add_left (φ : (Fin 6 →₀ ℕ) →+ ℕ)
    {a b c : Fin 6 →₀ ℕ} (h : monKey φ a < monKey φ b) :
    monKey φ (c + a) < monKey φ (c + b) := by
  simp only [monKey, Prod.Lex.lt_iff, ofLex_toLex, map_add, Finsupp.coe_add, Pi.add_apply] at h ⊢
  rcases h with h0 | ⟨e0, h1 | ⟨e1, h2 | ⟨e2, h3 | ⟨e3, h4 | ⟨e4, h5 | ⟨e5, h6⟩⟩⟩⟩⟩⟩
  · left; omega
  · right; refine ⟨by omega, Or.inl (by omega)⟩
  · right; refine ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
  · right; refine ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩⟩
  · right; refine ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩⟩⟩
  · right; refine ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩⟩⟩⟩
  · right; refine ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩⟩⟩⟩⟩

private theorem monKey_add_lt_add {φ : (Fin 6 →₀ ℕ) →+ ℕ}
    {a b c d : Fin 6 →₀ ℕ} (h1 : monKey φ a ≤ monKey φ b) (h2 : monKey φ c ≤ monKey φ d)
    (hne : a ≠ b ∨ c ≠ d) :
    monKey φ (a + c) < monKey φ (b + d) := by
  rcases eq_or_lt_of_le h1 with e1 | lt1
  · have hab : a = b := monKey_injective φ e1
    have hcd : c ≠ d := hne.resolve_left (not_not.mpr hab)
    have lt2 : monKey φ c < monKey φ d := lt_of_le_of_ne h2 (fun e => hcd (monKey_injective φ e))
    rw [hab]
    exact monKey_add_lt_add_left φ lt2
  · rcases eq_or_lt_of_le h2 with e2 | lt2
    · have hcd : c = d := monKey_injective φ e2
      rw [hcd, add_comm a d, add_comm b d]
      exact monKey_add_lt_add_left φ lt1
    · have ha : monKey φ (a + c) < monKey φ (a + d) := monKey_add_lt_add_left φ lt2
      have hb : monKey φ (a + d) < monKey φ (b + d) := by
        rw [add_comm a d, add_comm b d]
        exact monKey_add_lt_add_left φ lt1
      exact ha.trans hb

private theorem monKey_fst_le {φ : (Fin 6 →₀ ℕ) →+ ℕ} {a b : Fin 6 →₀ ℕ}
    (h : monKey φ a ≤ monKey φ b) : φ a ≤ φ b := by
  rcases eq_or_lt_of_le h with e | lt
  · rw [monKey_injective φ e]
  · simp only [monKey, Prod.Lex.lt_iff, ofLex_toLex] at lt
    rcases lt with hlt | ⟨heq, _⟩ <;> omega

/-- Exact additivity `wt φ (f * g) = wt φ f + wt φ g` for nonzero `f, g` over a domain. -/
theorem wt_mul {Ω : Type*} [CommRing Ω] [IsDomain Ω] (φ : (Fin 6 →₀ ℕ) →+ ℕ)
    {f g : R6 Ω} (hf : f ≠ 0) (hg : g ≠ 0) :
    wt φ (f * g) = wt φ f + wt φ g := by
  apply le_antisymm (wt_mul_le φ f g)
  have hf_ne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  have hg_ne : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg
  obtain ⟨m₁, hm₁, hmax₁⟩ := Finset.exists_max_image f.support (monKey φ) hf_ne
  obtain ⟨m₂, hm₂, hmax₂⟩ := Finset.exists_max_image g.support (monKey φ) hg_ne
  have hwt₁ : wt φ f = φ m₁ := by
    apply le_antisymm
    · rw [wt_le_iff]
      intro m hm
      exact monKey_fst_le (hmax₁ m hm)
    · exact le_wt_of_mem_support φ hm₁
  have hwt₂ : wt φ g = φ m₂ := by
    apply le_antisymm
    · rw [wt_le_iff]
      intro m hm
      exact monKey_fst_le (hmax₂ m hm)
    · exact le_wt_of_mem_support φ hm₂
  have hcoeff : (f * g).coeff (m₁ + m₂) = f.coeff m₁ * g.coeff m₂ := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (m₁, m₂)]
    · intro p hp hne
      have hsum : p.1 + p.2 = m₁ + m₂ := Finset.mem_antidiagonal.mp hp
      by_cases h1 : p.1 ∈ f.support
      · by_cases h2 : p.2 ∈ g.support
        · have hne' : p.1 ≠ m₁ ∨ p.2 ≠ m₂ := by
            by_contra! hall
            exact hne (Prod.ext hall.1 hall.2)
          have hlt := monKey_add_lt_add (hmax₁ p.1 h1) (hmax₂ p.2 h2) hne'
          rw [hsum] at hlt
          exact False.elim (lt_irrefl _ hlt)
        · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  have hmem : m₁ + m₂ ∈ (f * g).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₁) (MvPolynomial.mem_support_iff.mp hm₂)
  rw [hwt₁, hwt₂, ← map_add]
  exact le_wt_of_mem_support φ hmem

/-- Exact power scaling `wt φ (f ^ n) = n * wt φ f` for nonzero `f` over a domain. -/
theorem wt_pow {Ω : Type*} [CommRing Ω] [IsDomain Ω] (φ : (Fin 6 →₀ ℕ) →+ ℕ)
    {f : R6 Ω} (hf : f ≠ 0) (n : ℕ) :
    wt φ (f ^ n) = n * wt φ f := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul]
    apply Nat.eq_zero_of_le_zero
    rw [wt_le_iff]
    intro m hm
    have h1 : m = 0 := by
      rw [MvPolynomial.mem_support_iff] at hm
      by_contra hne
      exact hm (by simp [MvPolynomial.coeff_one, Ne.symm hne])
    rw [h1, map_zero]
  | succ k ih =>
    rw [pow_succ, wt_mul φ (pow_ne_zero k hf) hf, ih]
    ring

/-- Monotonicity of `wt` under divisibility in a domain. -/
theorem wt_le_of_dvd {Ω : Type*} [CommRing Ω] [IsDomain Ω] (φ : (Fin 6 →₀ ℕ) →+ ℕ)
    {f g : R6 Ω} (hg : g ≠ 0) (hdvd : f ∣ g) :
    wt φ f ≤ wt φ g := by
  obtain ⟨q, rfl⟩ := hdvd
  have hf : f ≠ 0 := left_ne_zero_of_mul hg
  have hq : q ≠ 0 := right_ne_zero_of_mul hg
  rw [wt_mul φ hf hq]
  omega

/-- Coordinate degree `degreeOf i f` equals `wt (fun m => m i) f`. -/
def coordF6 (i : Fin 6) : (Fin 6 →₀ ℕ) →+ ℕ where
  toFun m := m i
  map_zero' := by simp
  map_add' m n := by simp

@[simp] theorem coordF6_apply (i : Fin 6) (m : Fin 6 →₀ ℕ) : coordF6 i m = m i := rfl

theorem degreeOf_eq_wt {Ω : Type*} [CommSemiring Ω] (i : Fin 6) (f : R6 Ω) :
    MvPolynomial.degreeOf i f = wt (coordF6 i) f := by
  rw [MvPolynomial.degreeOf_eq_sup, wt]
  rfl

theorem degreeOf_le_wt_jet {Ω : Type*} [CommSemiring Ω] {i : Fin 6} (hi : i ∈ jetPlaces6)
    (f : R6 Ω) : MvPolynomial.degreeOf i f ≤ wt jetF3 f := by
  rw [degreeOf_eq_wt, wt_le_iff]
  intro m hm
  have hle := le_wt_of_mem_support jetF3 hm
  rw [jetF3_apply] at hle
  rw [coordF6_apply]
  rw [mem_jetPlaces6_iff] at hi
  fin_cases i <;> simp_all [uIdx, vIdx, wIdx, zIdx] <;> omega

theorem weighted_idx_bound {Ω : Type*} [CommSemiring Ω] (f : R6 Ω) :
    MvPolynomial.degreeOf vIdx f ≤ wt idxF3 f ∧
    2 * MvPolynomial.degreeOf wIdx f ≤ wt idxF3 f ∧
    3 * MvPolynomial.degreeOf zIdx f ≤ wt idxF3 f := by
  refine ⟨?_, ?_, ?_⟩
  · rw [degreeOf_eq_wt, wt_le_iff]
    intro m hm
    have hle := le_wt_of_mem_support idxF3 hm
    rw [idxF3_apply] at hle
    rw [coordF6_apply]
    omega
  · rw [degreeOf_eq_wt]
    have h1 : wt (coordF6 wIdx) f ≤ wt idxF3 f / 2 := by
      rw [wt_le_iff]
      intro m hm
      have hle := le_wt_of_mem_support idxF3 hm
      rw [idxF3_apply] at hle
      rw [coordF6_apply]
      omega
    omega
  · rw [degreeOf_eq_wt]
    have h1 : wt (coordF6 zIdx) f ≤ wt idxF3 f / 3 := by
      rw [wt_le_iff]
      intro m hm
      have hle := le_wt_of_mem_support idxF3 hm
      rw [idxF3_apply] at hle
      rw [coordF6_apply]
      omega
    omega

/-! ### 2. Weights, `normalProduct6`, `OneLight6`, `TwoLight6`, and `Weigh6` -/

/-- Two-scale weight assignment on `Fin 6`: jet coordinates `{0,1,2,3}` carry weight `G`,
seed/pole coordinates `{4,5}` carry weight `C`. -/
def weightOf6 (G C : ℕ) : Fin 6 → ℕ :=
  fun i => if i ∈ jetPlaces6 then G else C

theorem weightOf6_jet (G C : ℕ) {i : Fin 6} (hi : i ∈ jetPlaces6) :
    weightOf6 G C i = G := by
  simp [weightOf6, hi]

theorem weightOf6_seed (G C : ℕ) {i : Fin 6} (hi : i ∈ seedPlaces6) :
    weightOf6 G C i = C := by
  have hnot : i ∉ jetPlaces6 := Finset.disjoint_right.mp disjoint_jet_seed6 hi
  simp [weightOf6, hnot]

/-- Normal weight product across the transverse coordinates `univ \ S`. -/
def normalProduct6 (w : Fin 6 → ℕ) (S : Finset (Fin 6)) : ℕ :=
  ∏ i ∈ Finset.univ \ S, w i

theorem normalProduct6_jetPlaces6 (G C : ℕ) :
    normalProduct6 (weightOf6 G C) jetPlaces6 = C * C := by
  unfold normalProduct6
  rw [sdiff_jetPlaces6]
  have h : seedPlaces6 = ({sIdx, tIdx} : Finset (Fin 6)) := rfl
  rw [h, Finset.prod_pair (by decide)]
  simp [weightOf6_seed G C (show sIdx ∈ seedPlaces6 by decide),
        weightOf6_seed G C (show tIdx ∈ seedPlaces6 by decide)]

/-- `TwoLight6 S`: a coordinate projection `S ⊆ jetPlaces6` (so BOTH light seed coordinates
`S, T` lie in the normal complement `univ \ S`). -/
def TwoLight6 (S : Finset (Fin 6)) : Prop := S ⊆ jetPlaces6

/-- `OneLight6 S`: a 4-dimensional coordinate projection (`S.card = 4`) containing 3 jet
coordinates and 1 seed coordinate (so its normal complement `univ \ S` has 1 jet + 1 seed). -/
def OneLight6 (S : Finset (Fin 6)) : Prop :=
  S.card = 4 ∧ (S ∩ seedPlaces6).card = 1

/-- **Lifted `High031.Weigh.two` for `Fin 6`:**
For any `TwoLight6` projection `S ⊆ jetPlaces6` of cardinality `d ≤ 4`, the normal weight
product is exact: `normalProduct6 (weightOf6 G C) S = C ^ 2 * G ^ (4 - d)`. -/
theorem normalProduct6_twoLight (G C : ℕ) {S : Finset (Fin 6)} (hS : TwoLight6 S) :
    normalProduct6 (weightOf6 G C) S = C ^ 2 * G ^ (4 - S.card) := by
  unfold normalProduct6
  have hsplit : Finset.univ \ S = seedPlaces6 ∪ (jetPlaces6 \ S) := by
    ext i
    simp only [mem_sdiff, mem_univ, true_and, mem_union]
    by_cases hj : i ∈ jetPlaces6
    · have hns : i ∉ seedPlaces6 := Finset.disjoint_left.mp disjoint_jet_seed6 hj
      simp [hj, hns]
    · have hs : i ∈ seedPlaces6 := by
        have hu : i ∈ jetPlaces6 ∪ seedPlaces6 := by rw [jet_union_seed6]; exact mem_univ i
        exact (mem_union.mp hu).resolve_left hj
      have hni : i ∉ S := fun hi => hj (hS hi)
      simp [hs, hj, hni]
  have hdisj : Disjoint seedPlaces6 (jetPlaces6 \ S) :=
    disjoint_jet_seed6.symm.mono_right sdiff_subset
  rw [hsplit, Finset.prod_union hdisj]
  have h1 : ∏ i ∈ seedPlaces6, weightOf6 G C i = C ^ 2 := by
    have h : seedPlaces6 = ({sIdx, tIdx} : Finset (Fin 6)) := rfl
    rw [h, Finset.prod_pair (by decide),
        weightOf6_seed G C (show sIdx ∈ seedPlaces6 by decide),
        weightOf6_seed G C (show tIdx ∈ seedPlaces6 by decide), sq]
  have h2 : ∏ i ∈ jetPlaces6 \ S, weightOf6 G C i = G ^ (4 - S.card) := by
    calc
      ∏ i ∈ jetPlaces6 \ S, weightOf6 G C i
          = ∏ _i ∈ jetPlaces6 \ S, G :=
            Finset.prod_congr rfl fun i hi => weightOf6_jet G C (mem_sdiff.mp hi).1
      _ = G ^ (jetPlaces6 \ S).card := Finset.prod_const G
      _ = G ^ (4 - S.card) := by
            rw [Finset.card_sdiff_of_subset hS, card_jetPlaces6]
  rw [h1, h2]

/-- **Lifted `High031.Weigh.one` for `Fin 6`:**
For any `OneLight6` 4-dimensional projection `S` (`S.card = 4`, `(S ∩ seedPlaces6).card = 1`),
the normal weight product is exact: `normalProduct6 (weightOf6 G C) S = G * C`. -/
theorem normalProduct6_oneLight (G C : ℕ) {S : Finset (Fin 6)} (hS : OneLight6 S) :
    normalProduct6 (weightOf6 G C) S = G * C := by
  unfold normalProduct6
  have hsplit : Finset.univ \ S = (jetPlaces6 \ S) ∪ (seedPlaces6 \ S) := by
    ext i
    simp only [mem_sdiff, mem_univ, true_and, mem_union]
    have hu : i ∈ jetPlaces6 ∨ i ∈ seedPlaces6 := by
      rw [← mem_union, jet_union_seed6]; exact mem_univ i
    tauto
  have hdisj : Disjoint (jetPlaces6 \ S) (seedPlaces6 \ S) :=
    disjoint_jet_seed6.mono sdiff_subset sdiff_subset
  have hcard_union : (S ∩ jetPlaces6).card + (S ∩ seedPlaces6).card = S.card := by
    rw [← Finset.card_union_of_disjoint (disjoint_jet_seed6.mono inter_subset_right inter_subset_right)]
    congr 1
    ext i
    simp only [mem_union, mem_inter]
    have hu : i ∈ jetPlaces6 ∨ i ∈ seedPlaces6 := by
      rw [← mem_union, jet_union_seed6]; exact mem_univ i
    tauto
  have hcard_sj : (S ∩ jetPlaces6).card = 3 := by
    have hS1 := hS.1
    have hS2 := hS.2
    omega
  have hcard_jdiff : (jetPlaces6 \ S).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_inter jetPlaces6 S
    rw [card_jetPlaces6, Finset.inter_comm, hcard_sj] at h1
    omega
  have hcard_sdiff : (seedPlaces6 \ S).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_inter seedPlaces6 S
    rw [card_seedPlaces6, Finset.inter_comm, hS.2] at h1
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have h1 : ∏ i ∈ jetPlaces6 \ S, weightOf6 G C i = G := by
    calc
      ∏ i ∈ jetPlaces6 \ S, weightOf6 G C i
          = ∏ _i ∈ jetPlaces6 \ S, G :=
            Finset.prod_congr rfl fun i hi => weightOf6_jet G C (mem_sdiff.mp hi).1
      _ = G ^ (jetPlaces6 \ S).card := Finset.prod_const G
      _ = G := by rw [hcard_jdiff, pow_one]
  have h2 : ∏ i ∈ seedPlaces6 \ S, weightOf6 G C i = C := by
    calc
      ∏ i ∈ seedPlaces6 \ S, weightOf6 G C i
          = ∏ _i ∈ seedPlaces6 \ S, C :=
            Finset.prod_congr rfl fun i hi => weightOf6_seed G C (mem_sdiff.mp hi).1
      _ = C ^ (seedPlaces6 \ S).card := Finset.prod_const C
      _ = C := by rw [hcard_sdiff, pow_one]
  rw [h1, h2]

/-- Normal product for a codimension-1 (`dim 5`) divisor in `Fin 6`:
`moving = true` (eliminates a seed coordinate) gives weight `C`;
`moving = false` (eliminates a jet coordinate, i.e. static) gives weight `G`. -/
def normal1_6 (moving : Bool) (G C : ℕ) : ℕ :=
  if moving then C else G

/-- Normal product for a codimension-2 (`dim 4`, `HyperParent`) stratum in `Fin 6`:
`axis = true` (`TwoLight6`, `S = jetPlaces6`) gives `C * C`;
`axis = false` (`OneLight6`, 3 jet + 1 seed) gives `G * C`. -/
def normal2_6 (axis : Bool) (G C : ℕ) : ℕ :=
  if axis then C * C else G * C

/-- Exact stratum normal weight across the entire Order-3 `Fin 6` codimension ladder (`dim 0..5`):
- `dim 5` (`Divisor6`): `C` (moving) / `G` (static)
- `dim 4` (`HyperParent`): `C^2` (`TwoLight6`) / `G * C` (`OneLight6`)
- `dim 3` (`Parent3`): `C^2 * G`
- `dim 2` (`Surface3`): `C^2 * G^2`
- `dim 1` (`Line3`): `C^2 * G^3`
- `dim 0` (`Points3`): `C^2 * G^4` -/
def stratumWeight6 (G C : ℕ) : Fin 5 → ℕ
  | ⟨4, _⟩ => C ^ 2
  | ⟨3, _⟩ => C ^ 2 * G
  | ⟨2, _⟩ => C ^ 2 * G ^ 2
  | ⟨1, _⟩ => C ^ 2 * G ^ 3
  | ⟨0, _⟩ => C ^ 2 * G ^ 4

theorem normalProduct6_stratum (G C : ℕ) {S : Finset (Fin 6)} (hS : TwoLight6 S) :
    normalProduct6 (weightOf6 G C) S =
      match S.card with
      | 4 => C ^ 2
      | 3 => C ^ 2 * G
      | 2 => C ^ 2 * G ^ 2
      | 1 => C ^ 2 * G ^ 3
      | _ => C ^ 2 * G ^ 4 := by
  rw [normalProduct6_twoLight G C hS]
  have hle : S.card ≤ 4 := (Finset.card_le_card hS).trans_eq card_jetPlaces6
  interval_cases h : S.card <;> simp

/-- `Net6 Ω`: filtered `Fin 6` polynomial net lifting PR #887's `Net Ω (Fin 5)` (`High031.lean`). -/
structure Net6 (Ω : Type*) [Field Ω] where
  T : ℕ
  V : ℕ → Submodule Ω (R6 Ω)
  mono : ∀ {i j}, i ≤ j → V j ≤ V i
  w : Fin 6 → ℕ

/-- `Weigh6`: two-scale weight specification `w = weightOf6 G C` on a `Net6` (`High031.Weigh`). -/
structure Weigh6 {Ω : Type*} [Field Ω] (N : Net6 Ω) (G C : ℕ) : Prop where
  posC : 0 < C
  leGC : C ≤ G
  weights : N.w = weightOf6 G C

namespace Weigh6

variable {Ω : Type*} [Field Ω] {N : Net6 Ω} {G C : ℕ}

theorem posG (h : Weigh6 N G C) : 0 < G := lt_of_lt_of_le h.posC h.leGC

theorem two (h : Weigh6 N G C) {S : Finset (Fin 6)} (hS : TwoLight6 S) :
    normalProduct6 N.w S = C ^ 2 * G ^ (4 - S.card) := by
  rw [h.weights]
  exact normalProduct6_twoLight G C hS

theorem one (h : Weigh6 N G C) {S : Finset (Fin 6)} (hS : OneLight6 S) :
    normalProduct6 N.w S = G * C := by
  rw [h.weights]
  exact normalProduct6_oneLight G C hS

theorem hyperParent (h : Weigh6 N G C) {axis : Bool} {S : Finset (Fin 6)}
    (hS : if axis then S = jetPlaces6 else OneLight6 S) :
    normalProduct6 N.w S = normal2_6 axis G C := by
  cases axis with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hS
    simp only [normal2_6, Bool.false_eq_true, ↓reduceIte]
    exact h.one hS
  | true =>
    simp only [↓reduceIte] at hS
    subst hS
    simp only [normal2_6, ↓reduceIte, h.weights]
    exact normalProduct6_jetPlaces6 G C

theorem parent3 (h : Weigh6 N G C) {S : Finset (Fin 6)} (hS : TwoLight6 S) (hc : S.card = 3) :
    normalProduct6 N.w S = C ^ 2 * G := by
  rw [h.two hS, hc]
  simp

theorem surface3 (h : Weigh6 N G C) {S : Finset (Fin 6)} (hS : TwoLight6 S) (hc : S.card = 2) :
    normalProduct6 N.w S = C ^ 2 * G ^ 2 := by
  rw [h.two hS, hc]

theorem line3 (h : Weigh6 N G C) {S : Finset (Fin 6)} (hS : TwoLight6 S) (hc : S.card = 1) :
    normalProduct6 N.w S = C ^ 2 * G ^ 3 := by
  rw [h.two hS, hc]

theorem points3 (h : Weigh6 N G C) :
    normalProduct6 N.w ∅ = C ^ 2 * G ^ 4 := by
  rw [h.two (Finset.empty_subset _)]
  simp

theorem two_mono_ge (h : Weigh6 N G C) {S : Finset (Fin 6)} (hS : TwoLight6 S)
    {d : ℕ} (hd : S.card ≤ d) (hd4 : d ≤ 4) :
    C ^ 2 * G ^ (4 - d) ≤ normalProduct6 N.w S := by
  rw [h.two hS]
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right h.posG (by omega)

end Weigh6

/-! ### 3. Full `Fin 6` Stratum Records (`HyperParent`, `Parent3`, `Surface3`, `Line3`, `Points3`) -/

/-- Dimension-4 `HyperParent` stratum in `A^6` (codimension 2, lifting `High006.Parent` up one
dimension), carrying its `axis : Bool` (`TwoLight6` vs `OneLight6`), age `age`, and mixed degrees
`(degG, degI, degJ)` matching Track C1 Section 1.1. -/
structure HyperParent6 where
  axis : Bool
  age : ℕ
  degG : ℕ
  degI : ℕ
  degJ : ℕ
  degG_pos : 0 < degG

/-- Dimension-3 `Parent3` stratum in `A^6` (codimension 3, normal weight `C^2 * G`). -/
structure Parent3 where
  age : ℕ
  degG : ℕ
  degI : ℕ
  degJ : ℕ
  degG_pos : 0 < degG

/-- Dimension-2 `Surface3` stratum in `A^6` (codimension 4, normal weight `C^2 * G^2`). -/
structure Surface3 where
  age : ℕ
  deg : ℕ
  deg_pos : 0 < deg

/-- Dimension-1 `Line3` (curve) stratum in `A^6` (codimension 5, normal weight `C^2 * G^3`). -/
structure Line3 where
  age : ℕ
  deg : ℕ
  deg_pos : 0 < deg

/-- Dimension-0 `Points3` stratum in `A^6` (codimension 6, normal weight `C^2 * G^4`). -/
structure Points3 where
  age : ℕ
  card : ℕ

/-! ### 4. `ScaleEq6` and `Pane6` (Lifted `High032` + `Residual5` + `Focus.sixth`) -/

/-- Exact ratio witness `G = E * C` with `0 < C` and `0 < E` (lifting `High032.ScaleEq`). -/
structure ScaleEq6 (G C : ℕ) (E : ℚ) : Prop where
  posC : 0 < C
  posE : 0 < E
  eq : (G : ℚ) = E * (C : ℚ)

/-- Axis normalization multiplier matching `High032.multiplier`:
`E` on `TwoLight6` (`axis = true`, `normal2 = C^2`), `1` on `OneLight6` (`axis = false`, `G*C`). -/
def multiplier6 (axis : Bool) (E : ℚ) : ℚ :=
  if axis then E else 1

namespace ScaleEq6

variable {G C : ℕ} {E : ℚ}

theorem posG (h : ScaleEq6 G C E) : 0 < G := by
  have hC : (0 : ℚ) < C := by exact_mod_cast h.posC
  have hG : (0 : ℚ) < G := by rw [h.eq]; exact mul_pos h.posE hC
  exact_mod_cast hG

theorem mult_pos (h : ScaleEq6 G C E) (axis : Bool) : 0 < multiplier6 axis E := by
  cases axis <;> simp [multiplier6, h.posE]

/-- Fundamental `ScaleEq6` mass identity (`High032.ScaleEq.mass` lifted to `Fin 6`):
`multiplier6 axis E * normal2_6 axis G C = E * C^2`. -/
theorem mass (h : ScaleEq6 G C E) (axis : Bool) :
    multiplier6 axis E * (normal2_6 axis G C : ℚ) = E * (C : ℚ) ^ 2 := by
  cases axis with
  | true =>
    simp only [multiplier6, normal2_6, ↓reduceIte, Nat.cast_mul]
    ring
  | false =>
    simp only [multiplier6, normal2_6, Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_mul, h.eq]
    ring

/-- Normalized `Fin 6` stratum weight ratios `normalProduct / (C^2 * E^(4 - d)) = C^2` form:
every `TwoLight6` stratum of dimension `d ≤ 4` satisfies
`(normalProduct6 (weightOf6 G C) S : ℚ) = E ^ (4 - d) * C ^ (6 - d)`. -/
theorem twoLight_rat (h : ScaleEq6 G C E) {S : Finset (Fin 6)} (hS : TwoLight6 S) :
    (normalProduct6 (weightOf6 G C) S : ℚ) = E ^ (4 - S.card) * (C : ℚ) ^ (6 - S.card) := by
  have hle : S.card ≤ 4 := (Finset.card_le_card hS).trans_eq card_jetPlaces6
  rw [normalProduct6_twoLight G C hS]
  push_cast
  rw [h.eq, mul_pow]
  have hexp : 2 + (4 - S.card) = 6 - S.card := by omega
  calc
    (C : ℚ) ^ 2 * (E ^ (4 - S.card) * (C : ℚ) ^ (4 - S.card))
        = E ^ (4 - S.card) * ((C : ℚ) ^ 2 * (C : ℚ) ^ (4 - S.card)) := by ring
    _ = E ^ (4 - S.card) * (C : ℚ) ^ (2 + (4 - S.card)) := by rw [pow_add]
    _ = E ^ (4 - S.card) * (C : ℚ) ^ (6 - S.card) := by rw [hexp]

theorem parent3_rat (h : ScaleEq6 G C E) :
    ((C ^ 2 * G : ℕ) : ℚ) = E * (C : ℚ) ^ 3 := by
  push_cast; rw [h.eq]; ring

theorem surface3_rat (h : ScaleEq6 G C E) :
    ((C ^ 2 * G ^ 2 : ℕ) : ℚ) = E ^ 2 * (C : ℚ) ^ 4 := by
  push_cast; rw [h.eq]; ring

theorem line3_rat (h : ScaleEq6 G C E) :
    ((C ^ 2 * G ^ 3 : ℕ) : ℚ) = E ^ 3 * (C : ℚ) ^ 5 := by
  push_cast; rw [h.eq]; ring

theorem points3_rat (h : ScaleEq6 G C E) :
    ((C ^ 2 * G ^ 4 : ℕ) : ℚ) = E ^ 4 * (C : ℚ) ^ 6 := by
  push_cast; rw [h.eq]; ring

/-- Direct bridge to `K72Core.PluckerN.two_order3`:
for every height `h > 0` and agreement `A ≥ kBase = 131071`, the exact Order-3 2-pole weights
`G = jetWeight 3 A h = A - 131071 + 3 + h` and `C = poleWeight 3 h = 4 * h` satisfy
`ScaleEq6 G C (weightRatio 3 A h)`. -/
theorem of_two_order3 {A h : ℕ} (hh : 0 < h) :
    ScaleEq6 (jetWeight 3 A h) (poleWeight 3 h) (weightRatio 3 A h) where
  posC := by unfold poleWeight; omega
  posE := by
    unfold weightRatio jetWeight poleWeight
    have h1 : (0 : ℚ) < ((A - kBase + 3 + h : ℕ) : ℚ) := by exact_mod_cast (show 0 < A - kBase + 3 + h by omega)
    have h2 : (0 : ℚ) < (((3 + 1) * h : ℕ) : ℚ) := by exact_mod_cast (show 0 < (3 + 1) * h by omega)
    exact div_pos h1 h2
  eq := by
    unfold weightRatio
    have hC : (poleWeight 3 h : ℚ) ≠ 0 := by
      unfold poleWeight
      exact_mod_cast (show (3 + 1) * h ≠ 0 by omega)
    exact (div_mul_cancel₀ _ hC).symm

/-- Scaling invariance: multiplying both `G` and `C` by a common step `b₀ > 0` preserves `ScaleEq6`. -/
theorem scale_mul (h : ScaleEq6 G C E) {b₀ : ℕ} (hb : 0 < b₀) :
    ScaleEq6 (G * b₀) (C * b₀) E where
  posC := Nat.mul_pos h.posC hb
  posE := h.posE
  eq := by
    push_cast
    rw [h.eq]
    ring

end ScaleEq6

/-- `Pane6`: an `A^5` pane inside `A^6` (`Order-3`), carrying its `Residual5` residual filtration
sequence across every layer `i < rows.n`, plus its ambient `Focus 6` for `Points3` (`dim 0`).
Lifts `High032.Pane` from `Residual4`/`Focus.fifth` (`A^5`) to `Residual5`/`Focus.sixth` (`A^6`). -/
structure Pane6 {μ : ℚ} (rows : Layers μ) (E : ℚ) where
  res5 : ∀ i < rows.n, 0 < rows.R i → Residual5 (rows.R i)
  focus6 : Focus 6 rows
  posE : 0 < E

namespace Pane6

variable {μ E : ℚ} {rows : Layers μ}

/-- Extract the generic `Residual 5` at layer `i` from a `Pane6`. -/
def residualAt (P : Pane6 rows E) {i : ℕ} (hi : i < rows.n) (hR : 0 < rows.R i) :
    Residual 5 (rows.R i) :=
  (P.res5 i hi hR).toResidual

/-- Layer-wise `Residual5` post decomposition at `P.res5 i hi hR`:
`post = (1 - r₁) + a*(r₁ - r₂) + a^2*(r₂ - r₃) + a^3*(r₃ - r₄) + a^3*y*(r₄ - r₅)`,
matching the exact 5 strata of `Pane6`:
- `1 - r₁`: `Divisor6` (`dim 5` on ambient / `dim 4` on pane)
- `a * (r₁ - r₂)`: `HyperParent` (`dim 4` / `dim 3` on pane)
- `a^2 * (r₂ - r₃)`: `Parent3` (`dim 3` / `dim 2` on pane)
- `a^3 * (r₃ - r₄)`: `Surface3` (`dim 2` / `dim 1` on pane)
- `a^3 * y * (r₄ - r₅)`: `Line3` (`dim 1` / `dim 0` on pane) -/
theorem post_decomp (P : Pane6 rows E) {i : ℕ} (hi : i < rows.n) (hR : 0 < rows.R i) (a y : ℚ) :
    (P.residualAt hi hR).post a y =
      (1 - (P.res5 i hi hR).r₁)
      + a * ((P.res5 i hi hR).r₁ - (P.res5 i hi hR).r₂)
      + a ^ 2 * ((P.res5 i hi hR).r₂ - (P.res5 i hi hR).r₃)
      + a ^ 3 * ((P.res5 i hi hR).r₃ - (P.res5 i hi hR).r₄)
      + a ^ 3 * y * ((P.res5 i hi hR).r₄ - (P.res5 i hi hR).r₅) := by
  unfold residualAt Residual.post Residual5.toResidual
  simp [Finset.sum_range_succ]

/-- Nonnegativity of each stratum drop `r_k - r_{k+1}` along a `Pane6` layer. -/
theorem stratum_drops_nonneg (P : Pane6 rows E) {i : ℕ} (hi : i < rows.n) (hR : 0 < rows.R i) :
    0 ≤ 1 - (P.res5 i hi hR).r₁ ∧
    0 ≤ (P.res5 i hi hR).r₁ - (P.res5 i hi hR).r₂ ∧
    0 ≤ (P.res5 i hi hR).r₂ - (P.res5 i hi hR).r₃ ∧
    0 ≤ (P.res5 i hi hR).r₃ - (P.res5 i hi hR).r₄ ∧
    0 ≤ (P.res5 i hi hR).r₄ - (P.res5 i hi hR).r₅ := by
  let R5 := P.res5 i hi hR
  exact ⟨sub_nonneg.mpr R5.bound, sub_nonneg.mpr R5.step₂, sub_nonneg.mpr R5.step₃,
    sub_nonneg.mpr R5.step₄, sub_nonneg.mpr R5.step₅⟩

/-- Individual stratum upper bounds from `Pane6.post_decomp`:
given nonnegative `(a, y)` and a total `Residual5` post budget `B`, each stratum
(`HyperParent`, `Parent3`, `Surface3`, `Line3`) is individually bounded by `postUpper 5 a y w`! -/
theorem weight_hyperParent (P : Pane6 rows E) {i : ℕ} (hi : i < rows.n) (hR : 0 < rows.R i)
    {a y w : ℚ} (hw : 0 ≤ w) (hwR : w ^ 5 ≤ rows.R i)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    a * ((P.res5 i hi hR).r₁ - (P.res5 i hi hR).r₂) ≤ Residual.postUpper 5 a y w := by
  have hd := P.stratum_drops_nonneg hi hR
  have hpost := (P.residualAt hi hR).post_le (by decide) hR hw hwR ha ha' hy hy'
  rw [P.post_decomp hi hR a y] at hpost
  have h0 : 0 ≤ 1 - (P.res5 i hi hR).r₁ := hd.1
  have h2 : 0 ≤ a ^ 2 * ((P.res5 i hi hR).r₂ - (P.res5 i hi hR).r₃) := mul_nonneg (sq_nonneg a) hd.2.2.1
  have h3 : 0 ≤ a ^ 3 * ((P.res5 i hi hR).r₃ - (P.res5 i hi hR).r₄) := mul_nonneg (pow_nonneg ha 3) hd.2.2.2.1
  have h4 : 0 ≤ a ^ 3 * y * ((P.res5 i hi hR).r₄ - (P.res5 i hi hR).r₅) :=
    mul_nonneg (mul_nonneg (pow_nonneg ha 3) hy) hd.2.2.2.2
  linarith only [hpost, h0, h2, h3, h4]

theorem weight_parent3 (P : Pane6 rows E) {i : ℕ} (hi : i < rows.n) (hR : 0 < rows.R i)
    {a y w : ℚ} (hw : 0 ≤ w) (hwR : w ^ 5 ≤ rows.R i)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    a ^ 2 * ((P.res5 i hi hR).r₂ - (P.res5 i hi hR).r₃) ≤ Residual.postUpper 5 a y w := by
  have hd := P.stratum_drops_nonneg hi hR
  have hpost := (P.residualAt hi hR).post_le (by decide) hR hw hwR ha ha' hy hy'
  rw [P.post_decomp hi hR a y] at hpost
  have h0 : 0 ≤ 1 - (P.res5 i hi hR).r₁ := hd.1
  have h1 : 0 ≤ a * ((P.res5 i hi hR).r₁ - (P.res5 i hi hR).r₂) := mul_nonneg ha hd.2.1
  have h3 : 0 ≤ a ^ 3 * ((P.res5 i hi hR).r₃ - (P.res5 i hi hR).r₄) := mul_nonneg (pow_nonneg ha 3) hd.2.2.2.1
  have h4 : 0 ≤ a ^ 3 * y * ((P.res5 i hi hR).r₄ - (P.res5 i hi hR).r₅) :=
    mul_nonneg (mul_nonneg (pow_nonneg ha 3) hy) hd.2.2.2.2
  linarith only [hpost, h0, h1, h3, h4]

theorem weight_surface3 (P : Pane6 rows E) {i : ℕ} (hi : i < rows.n) (hR : 0 < rows.R i)
    {a y w : ℚ} (hw : 0 ≤ w) (hwR : w ^ 5 ≤ rows.R i)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    a ^ 3 * ((P.res5 i hi hR).r₃ - (P.res5 i hi hR).r₄) ≤ Residual.postUpper 5 a y w := by
  have hd := P.stratum_drops_nonneg hi hR
  have hpost := (P.residualAt hi hR).post_le (by decide) hR hw hwR ha ha' hy hy'
  rw [P.post_decomp hi hR a y] at hpost
  have h0 : 0 ≤ 1 - (P.res5 i hi hR).r₁ := hd.1
  have h1 : 0 ≤ a * ((P.res5 i hi hR).r₁ - (P.res5 i hi hR).r₂) := mul_nonneg ha hd.2.1
  have h2 : 0 ≤ a ^ 2 * ((P.res5 i hi hR).r₂ - (P.res5 i hi hR).r₃) := mul_nonneg (sq_nonneg a) hd.2.2.1
  have h4 : 0 ≤ a ^ 3 * y * ((P.res5 i hi hR).r₄ - (P.res5 i hi hR).r₅) :=
    mul_nonneg (mul_nonneg (pow_nonneg ha 3) hy) hd.2.2.2.2
  linarith only [hpost, h0, h1, h2, h4]

theorem weight_line3 (P : Pane6 rows E) {i : ℕ} (hi : i < rows.n) (hR : 0 < rows.R i)
    {a y w : ℚ} (hw : 0 ≤ w) (hwR : w ^ 5 ≤ rows.R i)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    a ^ 3 * y * ((P.res5 i hi hR).r₄ - (P.res5 i hi hR).r₅) ≤ Residual.postUpper 5 a y w := by
  have hd := P.stratum_drops_nonneg hi hR
  have hpost := (P.residualAt hi hR).post_le (by decide) hR hw hwR ha ha' hy hy'
  rw [P.post_decomp hi hR a y] at hpost
  have h0 : 0 ≤ 1 - (P.res5 i hi hR).r₁ := hd.1
  have h1 : 0 ≤ a * ((P.res5 i hi hR).r₁ - (P.res5 i hi hR).r₂) := mul_nonneg ha hd.2.1
  have h2 : 0 ≤ a ^ 2 * ((P.res5 i hi hR).r₂ - (P.res5 i hi hR).r₃) := mul_nonneg (sq_nonneg a) hd.2.2.1
  have h3 : 0 ≤ a ^ 3 * ((P.res5 i hi hR).r₃ - (P.res5 i hi hR).r₄) := mul_nonneg (pow_nonneg ha 3) hd.2.2.2.1
  linarith only [hpost, h0, h1, h2, h3]

/-- **Direct `Focus.sixth` (`A^6`) bound on `Points3` (`dim 0`)**:
wires `Pane6.focus6` directly to `K72Core.ResidualN.Focus.sixth` (`145/1000 ≥ 1/7`). -/
theorem points3_focus (P : Pane6 rows E) {b₀ x₀ : ℚ} {ι : Type*} {U : Finset ι} {ℓ : ι → ℚ}
    (ha : x₀ ≤ b₀) (hb : 0 ≤ b₀) (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hle : ∀ i, (hi : i < rows.n) → b₀ < rows.level i → (hR : 0 < rows.R i) →
      (rows.level i - x₀) * (∑ j ∈ U, ℓ j) ≤
        streamN (dropScaleN 6 ((b₀ - x₀) / (rows.level i - x₀))) 6 (P.focus6.layer i hi hR).r) :
    (μ - b₀) * (∑ j ∈ U, ℓ j) ≤ 145 / 1000 :=
  P.focus6.sixth ha hb ho hle

/-- Exact `1 / 7` focus bound on `Points3` (`dim 0`, `A^6`), sharper than `145/1000`. -/
theorem points3_focus_exact (P : Pane6 rows E) {b₀ x₀ : ℚ} {ι : Type*} {U : Finset ι} {ℓ : ι → ℚ}
    (ha : x₀ ≤ b₀) (hb : 0 ≤ b₀) (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hle : ∀ i, (hi : i < rows.n) → b₀ < rows.level i → (hR : 0 < rows.R i) →
      (rows.level i - x₀) * (∑ j ∈ U, ℓ j) ≤
        streamN (dropScaleN 6 ((b₀ - x₀) / (rows.level i - x₀))) 6 (P.focus6.layer i hi hR).r) :
    (μ - b₀) * (∑ j ∈ U, ℓ j) ≤ 1 / 7 :=
  (P.focus6.nth (by decide) ha hb ho hle).trans_eq (by norm_num)

/-- Layer-wise `PressureAtN 5` assembly from a `Pane6`: if the total `HyperParent..Line3`
payoff is at most `P.pre` before `s` and at most `P.post` after `s`, then `PressureN 5` holds. -/
theorem pressureN5_of_bounds (P : Pane6 rows E) {T₀ s b Q : ℚ}
    (hpre : ∀ i, (hi : i < rows.n) → (hR : 0 < rows.R i) → T₀ < rows.level i →
      rows.level i - T₀ ≤ s →
      Q * (rows.level i - T₀) * (rows.level i - T₀) ^ 3 / s ≤
        (P.residualAt hi hR).pre (b / ((rows.level i - T₀) + b)))
    (hpost : ∀ i, (hi : i < rows.n) → (hR : 0 < rows.R i) → T₀ < rows.level i →
      s < rows.level i - T₀ →
      Q * (rows.level i - T₀) * s ^ 3 / s ≤
        (P.residualAt hi hR).post ((s + b) / ((rows.level i - T₀) + b))
          (b / ((rows.level i - T₀) + b))) :
    PressureN 5 rows T₀ s b Q := by
  intro i hi hR hT
  refine ⟨P.residualAt hi hR, ?_⟩
  by_cases hle : rows.level i - T₀ ≤ s
  · rw [min_eq_left hle, ite_eq_left hle]
    exact hpre i hi hR hT hle
  · have hlt := lt_of_not_ge hle
    rw [min_eq_right hlt.le, ite_eq_right hle]
    exact hpost i hi hR hT hlt

end Pane6

/-! ### 5. Order-3 Box Parameters Wired to `SimpleUB` and `PluckerN.two_order3` -/

/-- Parameter bundle for an Order-3 2-pole box `Box_3(D, w, S, A_S, B_T)` in `A^6`. -/
structure Order3BoxParam where
  D : ℕ
  w : ℕ
  S : ℕ
  A_S : ℕ
  B_T : ℕ
  deriving DecidableEq, Repr

namespace Order3BoxParam

/-- Exact Order-3 local evaluation rank bound via `K72Core.SimpleUB.localEval_finrank_le_simpleUB`. -/
theorem localEval_rank_le (F : Type*) [Field F] (B : Order3BoxParam) :
    Module.finrank F (LinearMap.range (localEval F 3 B.D B.w B.S)) ≤ simpleUB 3 B.D B.w B.S :=
  localEval_finrank_le_simpleUB F 3 B.D B.w B.S

/-- Exact Order-3 Plucker `g = 0` identity via `K72Core.PluckerN.pluckerUR_eq_degSum`. -/
theorem plucker_identity (B : Order3BoxParam) {L : ℕ} (hL : B.D + B.w ≤ L) :
    pluckerUR 3 B.D B.w L = boxDegSum 3 B.D B.w :=
  pluckerUR_eq_degSum 3 B.D B.w L hL

/-- Exact Order-3 2-pole contact order bound wired to `K72Core.PluckerN.two_order3`
(`C = 4 * h`, `G = (A - kBase + 3) + h`). -/
theorem two_pole_order3 {L : Type*} [Field L] [Infinite L] {ι : Type*} [DecidableEq ι]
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
  two_order3 hinj hB₀ hB₁ hdeg₀ hdeg₁ hcop hnode₀ hnode₁ hQ hk hW hphys hdeg
    hits hcard hhits hpole₀ hpole₁ hsize hbase hcost

end Order3BoxParam

end Order3.O3Weigh6
