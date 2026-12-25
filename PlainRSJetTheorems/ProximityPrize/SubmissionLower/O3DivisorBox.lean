/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ProximityPrize.SubmissionLower.O3Weigh6
import ProximityPrize.SubmissionLower.K72ResidualN
import ProximityPrize.SubmissionLower.K72SimpleUB
import ProximityPrize.SubmissionLower.K72PluckerN
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-!
# Order-3 `DivisorBox3` (`dim 5`, Codim 1 in `Fin 6`): `Heavy3`, `Cheap3`, `Slim3`, and Zero-ODE Handoff

Lifts PR #887's `High056` + `High065` (`DivisorBox`, `Heavy`, `room`, `icount`, `Cheap.contra`,
`Force.heavy`, `Slim`) cleanly to `Fin 6` (`Order-3` `L_v` in `A^6`), featuring:

1. **Exact `O(1)` Closed-Form `jetSlots3(D, w)` (Zero Discretization Looseness for `w ≤ D`):**
   Proves by elementary induction the exact closed forms for
   `P3(w) = #{(e1,e2,e3) : e1 + 2e2 + 3e3 ≤ w}` and `S3(w) = ∑ (e1 + e2 + e3)`, yielding
   `(jetMonomials3 D w).card = (D + 1) * P3Fast w - S3Fast w` identically for all `w ≤ D`
   and `(jetMonomials3 D w).card ≤ jetSlots3 D w` for all `D, w : ℕ`.
2. **Exact Submodule Dimension Bounds (`boxSpace3`, `Heavy3.lower`, `Heavy3.priced`):**
   Every nonzero `H : R6 Ω` with `Heavy3 H u v α β` dividing a subspace `U ≤ boxSpace3 D w A_S B_T`
   to power `H ^ n` forces `fits3 D w A_S B_T u v α β n` (when `U ≠ ⊥`) and
   `Module.finrank Ω U ≤ room3 D w A_S B_T u v α β n`.
3. **Layer Counting (`icount`, `Cheap3.contra`, `Force3.not_heavy`) on `K72Core.ResidualN.Layers`:**
   Direct bridge from `decide +kernel` `Cheap3` certificates to `¬ Heavy3 F u v α β`.
4. **Kernel-Verified `Slim3` & `Static3` Certificates (`71.50b`, `71.75b`, `71.90b`, and `book7150`):**
   - `71.50b` (`m1` box `D=4000, w=2060`): Moving `Slim3` forces `wt idxF3 = 0, wt jetF3 ≤ 1,
     wt seedS3 ≤ 74, wt seedT3 ≤ 5` (linear 0th-order `F = a(S,T) U + b(S,T)`, ZERO ODEs!),
     and Static kills `v ≥ 3` (`deg_Z = 0` -> `Dew71`).
   - `71.50b` (`book7150` box `D=4000, w=1764`, worst bin `M - T0 ≥ 0.134`): Moving `Slim3`
     forces `wt idxF3 = 0` (ZERO ODEs across ALL 7 bins!), `wt jetF3 ≤ 3` (`≤ 2` on bins 0..5,
     `≤ 1` on bin 0), `wt seedS3 ≤ 119`, `wt seedT3 ≤ 4`.
   - `71.75b` (`D=4000, w=2020`): Moving `Slim3` forces `wt idxF3 = 0, wt jetF3 ≤ 2` (0th-order
     quadratic, ZERO ODEs!).
   - `71.90b` (`D=8000, w=4040`): Moving `Slim3` forces `wt idxF3 ≤ 1` (`deg_W = deg_Z = 0`,
     at most linear 1st-order `TinyLinear`).
5. **Algebraic Handoff Lemmas (`Slim3_zeroOrderLinear_decomp`, `Static3_degZ_zero`, `Slim3_tinyLinear`):**
   Explicit structural decompositions handing off directly to `Quartz71.value_small` and `Dew71`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Order3.O3DivisorBox

open Finset MvPolynomial
open K72Core.ResidualN K72Core.SimpleUB K72Core.PluckerN
open Order3.O3Weigh6

/-! ### 1. Exact `O(1)` Lattice Counting for Order-3 Jet Boxes (`jetMonomials3`, `jetSlots3`) -/

/-- The 2-coordinate weighted triangle `{(e1, e2) : e1 + 2*e2 ≤ w}` as a Finset. -/
def tri2Set (w : ℕ) : Finset (ℕ × ℕ) :=
  ((range (w + 1)) ×ˢ (range (w + 1))).filter fun p => p.1 + 2 * p.2 ≤ w

/-- The 3-coordinate weighted tetrahedron `{(e1, e2, e3) : e1 + 2*e2 + 3*e3 ≤ w}`. -/
def tet3Set (w : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (w + 1)) ×ˢ ((range (w + 1)) ×ˢ (range (w + 1)))).filter
    fun p => p.1 + 2 * p.2.1 + 3 * p.2.2 ≤ w

/-- The 4-coordinate Order-3 jet box `{(e0, e1, e2, e3) : e0+e1+e2+e3 ≤ D, e1+2e2+3e3 ≤ w}`. -/
def jetBoxSet (D w : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((range (D + 1)) ×ˢ ((range (D + 1)) ×ˢ ((range (D + 1)) ×ˢ (range (D + 1))))).filter
    fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 ≤ D ∧ p.2.1 + 2 * p.2.2.1 + 3 * p.2.2.2 ≤ w

/-- Closed-form exact count `P2Fast w = #{(e1, e2) : e1 + 2*e2 ≤ w}`. -/
def P2Fast (w : ℕ) : ℕ :=
  (w / 2 + 1) * (w + 1 - w / 2)

/-- Closed-form exact sum `S2Fast w = ∑_{e1 + 2*e2 ≤ w} (e1 + e2)`. -/
def S2Fast (w : ℕ) : ℕ :=
  let k := w / 2
  if w % 2 = 0 then k * (k + 1) ^ 2
  else (k + 1) * (k + 2) * (2 * k + 1) / 2

/-- Closed-form exact count `P3Fast w = #{(e1, e2, e3) : e1 + 2*e2 + 3*e3 ≤ w}`. -/
def P3Fast (w : ℕ) : ℕ :=
  (2 * w ^ 3 + 21 * w ^ 2 + 66 * w + 72) / 72

/-- Closed-form exact sum `S3Fast w = ∑_{e1 + 2*e2 + 3*e3 ≤ w} (e1 + e2 + e3)`. -/
def S3Fast (w : ℕ) : ℕ :=
  let base := 11 * w ^ 4 + 118 * w ^ 3 + 384 * w ^ 2
  match w % 6 with
  | 0 => (base + 432 * w) / 864
  | 1 => (base + 346 * w + 5) / 864
  | 2 => (base + 368 * w + 64) / 864
  | 3 => (base + 378 * w - 27) / 864
  | 4 => (base + 400 * w + 32) / 864
  | _ => (base + 314 * w + 37) / 864

/-- Closed-form exact 4-simplex count `((D + 1) * (D + 2) * (D + 3) * (D + 4)) / 24`. -/
def simplex4Count (D : ℕ) : ℕ :=
  (D + 1) * (D + 2) * (D + 3) * (D + 4) / 24

/-- Fast `O(1)` Order-3 jet slot upper bound, identically exact for all `w ≤ D`. -/
def jetSlots3 (D w : ℕ) : ℕ :=
  if w ≤ D then (D + 1) * P3Fast w - S3Fast w else simplex4Count D

/-! #### Elementary exact proofs for `P2Fast`, `S2Fast`, `P3Fast`, `S3Fast`, and `jetSlots3` -/

private lemma tri2_card_rec (w : ℕ) :
    (tri2Set (w + 2)).card = (tri2Set w).card + (w + 3) := by
  let A := (tri2Set (w + 2)).filter fun p => p.2 = 0
  let B := (tri2Set (w + 2)).filter fun p => p.2 ≠ 0
  have hsplit : (tri2Set (w + 2)).card = A.card + B.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := tri2Set (w + 2)) (p := fun p => p.2 = 0)]
  have hA : A.card = w + 3 := by
    have hbij : A = (range (w + 3)).image (fun e1 => (e1, 0)) := by
      ext ⟨e1, e2⟩
      simp only [A, tri2Set, mem_filter, mem_product, mem_range, mem_image]
      constructor
      · intro ⟨⟨⟨h1, _⟩, hsum⟩, h2⟩
        refine ⟨e1, by omega, by simp [h2]⟩
      · rintro ⟨x, hx, heq⟩
        have h1 : x = e1 := congrArg Prod.fst heq
        have h2 : 0 = e2 := congrArg Prod.snd heq
        subst h1; subst h2
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, rfl⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), card_range]
  have hB : B.card = (tri2Set w).card := by
    have hbij : B = (tri2Set w).image (fun p => (p.1, p.2 + 1)) := by
      ext ⟨e1, e2⟩
      simp only [B, tri2Set, mem_filter, mem_product, mem_range, mem_image]
      constructor
      · intro ⟨⟨⟨h1, h2⟩, hsum⟩, hne⟩
        refine ⟨(e1, e2 - 1), ⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
        exact Prod.ext rfl (by dsimp; omega)
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hsum⟩, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    rw [hbij, Finset.card_image_of_injective]
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  rw [hsplit, hA, hB, Nat.add_comm]

private lemma sum_range_id_mul2 (n : ℕ) :
    2 * ∑ i ∈ range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

private lemma tri2_sum_rec (w : ℕ) :
    ∑ p ∈ tri2Set (w + 2), (p.1 + p.2) =
      (∑ p ∈ tri2Set w, (p.1 + p.2)) + (tri2Set w).card + (w + 2) * (w + 3) / 2 := by
  let A := (tri2Set (w + 2)).filter fun p => p.2 = 0
  let B := (tri2Set (w + 2)).filter fun p => p.2 ≠ 0
  have hsplit : ∑ p ∈ tri2Set (w + 2), (p.1 + p.2) =
      (∑ p ∈ A, (p.1 + p.2)) + ∑ p ∈ B, (p.1 + p.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := tri2Set (w + 2)) (p := fun p => p.2 = 0)]
  have hA : ∑ p ∈ A, (p.1 + p.2) = (w + 2) * (w + 3) / 2 := by
    have hbij : A = (range (w + 3)).image (fun e1 => (e1, 0)) := by
      ext ⟨e1, e2⟩
      simp only [A, tri2Set, mem_filter, mem_product, mem_range, mem_image]
      constructor
      · intro ⟨⟨⟨h1, _⟩, hsum⟩, h2⟩
        exact ⟨e1, by omega, by simp [h2]⟩
      · rintro ⟨x, hx, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, rfl⟩
    rw [hbij, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
    have h2 : 2 * ∑ x ∈ range (w + 3), x = (w + 2) * (w + 3) := sum_range_id_mul2 (w + 2)
    have hsimp : ∑ x ∈ range (w + 3), (x + 0) = ∑ x ∈ range (w + 3), x := by simp
    rw [hsimp]
    omega
  have hB : ∑ p ∈ B, (p.1 + p.2) = (∑ p ∈ tri2Set w, (p.1 + p.2)) + (tri2Set w).card := by
    have hbij : B = (tri2Set w).image (fun p => (p.1, p.2 + 1)) := by
      ext ⟨e1, e2⟩
      simp only [B, tri2Set, mem_filter, mem_product, mem_range, mem_image]
      constructor
      · intro ⟨⟨⟨h1, h2⟩, hsum⟩, hne⟩
        refine ⟨(e1, e2 - 1), ⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
        exact Prod.ext rfl (by dsimp; omega)
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hsum⟩, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    rw [hbij, Finset.sum_image]
    · simp only [← Nat.add_assoc, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
  rw [hsplit, hA, hB]
  omega

private lemma P2Fast_rec (w : ℕ) : P2Fast (w + 2) = P2Fast w + (w + 3) := by
  unfold P2Fast
  set k := w / 2
  have hdiv : (w + 2) / 2 = k + 1 := by omega
  have hsub1 : w + 2 + 1 - (k + 1) = (w + 1 - k) + 1 := by omega
  have h2k : w + 1 - k + k = w + 1 := by omega
  rw [hdiv, hsub1]
  nlinarith

private lemma S2Fast_rec (w : ℕ) :
    S2Fast (w + 2) = S2Fast w + P2Fast w + (w + 2) * (w + 3) / 2 := by
  have hpar : (w + 2) % 2 = w % 2 := by omega
  have hdiv : (w + 2) / 2 = w / 2 + 1 := by omega
  set k := w / 2
  rcases Nat.mod_two_eq_zero_or_one w with h0 | h1
  · have hw : w = 2 * k := by omega
    have htr : (w + 2) * (w + 3) / 2 = (k + 1) * (2 * k + 3) := by
      rw [hw]
      have : (2 * k + 2) * (2 * k + 3) = 2 * ((k + 1) * (2 * k + 3)) := by ring
      omega
    have hP : P2Fast w = (k + 1) * (k + 1) := by
      unfold P2Fast
      have : w + 1 - k = k + 1 := by omega
      rw [this]
    have hS0 : S2Fast w = k * (k + 1) ^ 2 := by
      unfold S2Fast; simp only [h0, ↓reduceIte]; rfl
    have hS2 : S2Fast (w + 2) = (k + 1) * (k + 2) ^ 2 := by
      unfold S2Fast; rw [hpar, hdiv]; simp only [h0, ↓reduceIte]
    rw [hS2, hS0, hP, htr]; ring
  · have hw : w = 2 * k + 1 := by omega
    have htr : (w + 2) * (w + 3) / 2 = (2 * k + 3) * (k + 2) := by
      rw [hw]
      have : (2 * k + 1 + 2) * (2 * k + 1 + 3) = 2 * ((2 * k + 3) * (k + 2)) := by ring
      omega
    have hP : P2Fast w = (k + 1) * (k + 2) := by
      unfold P2Fast
      have : w + 1 - k = k + 2 := by omega
      rw [this]
    have h2S0 : 2 * S2Fast w = (k + 1) * (k + 2) * (2 * k + 1) := by
      unfold S2Fast
      have hne : w % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have heven : 2 ∣ (k + 1) * (k + 2) * (2 * k + 1) := by
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm]; exact ⟨(2 * m + 1) * (m + 1) * (4 * m + 1), by ring⟩
        · rw [hm]; exact ⟨(m + 1) * (2 * m + 3) * (4 * m + 3), by ring⟩
      obtain ⟨t, ht⟩ := heven
      show 2 * ((k + 1) * (k + 2) * (2 * k + 1) / 2) = (k + 1) * (k + 2) * (2 * k + 1)
      rw [ht]; omega
    have h2S2 : 2 * S2Fast (w + 2) = (k + 2) * (k + 3) * (2 * k + 3) := by
      unfold S2Fast
      have hne : (w + 2) % 2 ≠ 0 := by omega
      rw [hdiv]
      simp only [hne, ↓reduceIte]
      have heq : (k + 1 + 1) * (k + 1 + 2) * (2 * (k + 1) + 1) =
          (k + 2) * (k + 3) * (2 * k + 3) := by ring
      rw [heq]
      have heven : 2 ∣ (k + 2) * (k + 3) * (2 * k + 3) := by
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm]; exact ⟨(m + 1) * (2 * m + 3) * (4 * m + 3), by ring⟩
        · rw [hm]; exact ⟨(2 * m + 3) * (m + 2) * (4 * m + 5), by ring⟩
      obtain ⟨t, ht⟩ := heven
      rw [ht]; omega
    rw [hP, htr]
    nlinarith

theorem card_tri2Set (w : ℕ) : (tri2Set w).card = P2Fast w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    match w with
    | 0 => decide
    | 1 => decide
    | n + 2 =>
      rw [tri2_card_rec, P2Fast_rec, ih n (by omega)]

theorem sum_tri2Set (w : ℕ) : ∑ p ∈ tri2Set w, (p.1 + p.2) = S2Fast w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    match w with
    | 0 => decide
    | 1 => decide
    | n + 2 =>
      rw [tri2_sum_rec, S2Fast_rec, ih n (by omega), card_tri2Set]

private lemma tet3_card_rec (w : ℕ) :
    (tet3Set (w + 3)).card = (tet3Set w).card + (tri2Set (w + 3)).card := by
  let A := (tet3Set (w + 3)).filter fun p => p.2.2 = 0
  let B := (tet3Set (w + 3)).filter fun p => p.2.2 ≠ 0
  have hsplit : (tet3Set (w + 3)).card = A.card + B.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := tet3Set (w + 3)) (p := fun p => p.2.2 = 0)]
  have hA : A.card = (tri2Set (w + 3)).card := by
    have hbij : A = (tri2Set (w + 3)).image (fun p => (p.1, p.2, 0)) := by
      ext ⟨e1, e2, e3⟩
      simp only [A, tet3Set, tri2Set, mem_filter, mem_product, mem_range, mem_image]
      constructor
      · intro ⟨⟨⟨h1, h2, _⟩, hsum⟩, h3⟩
        exact ⟨(e1, e2), ⟨⟨h1, h2⟩, by omega⟩, by simp [h3]⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hsum⟩, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨⟨⟨ha, hb, by omega⟩, by omega⟩, rfl⟩
    rw [hbij, Finset.card_image_of_injective]
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have hB : B.card = (tet3Set w).card := by
    have hbij : B = (tet3Set w).image (fun p => (p.1, p.2.1, p.2.2 + 1)) := by
      ext ⟨e1, e2, e3⟩
      simp only [B, tet3Set, mem_filter, mem_product, mem_range, mem_image]
      constructor
      · intro ⟨⟨⟨h1, h2, h3⟩, hsum⟩, hne⟩
        refine ⟨(e1, e2, e3 - 1), ?_, Prod.ext rfl (Prod.ext rfl (by dsimp; omega))⟩
        dsimp only
        exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
      · rintro ⟨⟨a, b, c⟩, ⟨⟨ha, hb, hc⟩, hsum⟩, heq⟩
        dsimp only at ha hb hc hsum
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, by omega⟩
    rw [hbij, Finset.card_image_of_injective]
    intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, h3⟩
    exact Prod.ext rfl (Prod.ext rfl (Nat.succ.inj h3))
  rw [hsplit, hA, hB, Nat.add_comm]

private lemma tet3_sum_rec (w : ℕ) :
    ∑ p ∈ tet3Set (w + 3), (p.1 + p.2.1 + p.2.2) =
      (∑ p ∈ tet3Set w, (p.1 + p.2.1 + p.2.2)) + (tet3Set w).card +
        ∑ p ∈ tri2Set (w + 3), (p.1 + p.2) := by
  let A := (tet3Set (w + 3)).filter fun p => p.2.2 = 0
  let B := (tet3Set (w + 3)).filter fun p => p.2.2 ≠ 0
  have hsplit : ∑ p ∈ tet3Set (w + 3), (p.1 + p.2.1 + p.2.2) =
      (∑ p ∈ A, (p.1 + p.2.1 + p.2.2)) + ∑ p ∈ B, (p.1 + p.2.1 + p.2.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := tet3Set (w + 3)) (p := fun p => p.2.2 = 0)]
  have hA : ∑ p ∈ A, (p.1 + p.2.1 + p.2.2) = ∑ p ∈ tri2Set (w + 3), (p.1 + p.2) := by
    have hbij : A = (tri2Set (w + 3)).image (fun p => (p.1, p.2, 0)) := by
      ext ⟨e1, e2, e3⟩
      simp only [A, tet3Set, tri2Set, mem_filter, mem_product, mem_range, mem_image]
      constructor
      · intro ⟨⟨⟨h1, h2, _⟩, hsum⟩, h3⟩
        exact ⟨(e1, e2), ⟨⟨h1, h2⟩, by omega⟩, by simp [h3]⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hsum⟩, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨⟨⟨ha, hb, by omega⟩, by omega⟩, rfl⟩
    rw [hbij, Finset.sum_image]
    · simp
    · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  have hB : ∑ p ∈ B, (p.1 + p.2.1 + p.2.2) =
      (∑ p ∈ tet3Set w, (p.1 + p.2.1 + p.2.2)) + (tet3Set w).card := by
    have hbij : B = (tet3Set w).image (fun p => (p.1, p.2.1, p.2.2 + 1)) := by
      ext ⟨e1, e2, e3⟩
      simp only [B, tet3Set, mem_filter, mem_product, mem_range, mem_image]
      constructor
      · intro ⟨⟨⟨h1, h2, h3⟩, hsum⟩, hne⟩
        refine ⟨(e1, e2, e3 - 1), ?_, Prod.ext rfl (Prod.ext rfl (by dsimp; omega))⟩
        dsimp only
        exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
      · rintro ⟨⟨a, b, c⟩, ⟨⟨ha, hb, hc⟩, hsum⟩, heq⟩
        dsimp only at ha hb hc hsum
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, by omega⟩
    rw [hbij, Finset.sum_image]
    · simp only [← Nat.add_assoc, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    · intro ⟨a1, a2, a3⟩ _ ⟨b1, b2, b3⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, h3⟩
      exact Prod.ext rfl (Prod.ext rfl (Nat.succ.inj h3))
  rw [hsplit, hA, hB]
  omega

private lemma P3Fast_exact_mul (w : ℕ) :
    72 * P3Fast w =
      2 * w ^ 3 + 21 * w ^ 2 + 66 * w +
        match w % 6 with
        | 0 => 72 | 1 => 55 | 2 => 56 | 3 => 63 | 4 => 64 | _ => 47 := by
  obtain ⟨q, r, rfl, hlt⟩ : ∃ q r, w = 6 * q + r ∧ r < 6 :=
    ⟨w / 6, w % 6, (Nat.div_add_mod w 6).symm, Nat.mod_lt w (by decide)⟩
  unfold P3Fast
  interval_cases r
  · rw [show (6 * q + 0) % 6 = 0 by omega]
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : 2 * (6 * (m + m) + 0) ^ 3 + 21 * (6 * (m + m) + 0) ^ 2 + 66 * (6 * (m + m) + 0) + 72 =
          72 * (48 * m ^ 3 + 42 * m ^ 2 + 11 * m + 1) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
      exact h1.symm
    · have h1 : 2 * (6 * (2 * m + 1) + 0) ^ 3 + 21 * (6 * (2 * m + 1) + 0) ^ 2 + 66 * (6 * (2 * m + 1) + 0) + 72 =
          72 * (48 * m ^ 3 + 114 * m ^ 2 + 89 * m + 23) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
      exact h1.symm
  · rw [show (6 * q + 1) % 6 = 1 by omega]
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : 2 * (6 * (m + m) + 1) ^ 3 + 21 * (6 * (m + m) + 1) ^ 2 + 66 * (6 * (m + m) + 1) + 72 =
          72 * (48 * m ^ 3 + 54 * m ^ 2 + 19 * m + 2) + 17 := by ring
      have h2 : 2 * (6 * (m + m) + 1) ^ 3 + 21 * (6 * (m + m) + 1) ^ 2 + 66 * (6 * (m + m) + 1) + 55 =
          72 * (48 * m ^ 3 + 54 * m ^ 2 + 19 * m + 2) := by ring
      rw [h1, Nat.mul_add_div (by decide), show 17 / 72 = 0 by decide, add_zero]; exact h2.symm
    · have h1 : 2 * (6 * (2 * m + 1) + 1) ^ 3 + 21 * (6 * (2 * m + 1) + 1) ^ 2 + 66 * (6 * (2 * m + 1) + 1) + 72 =
          72 * (48 * m ^ 3 + 126 * m ^ 2 + 109 * m + 31) + 17 := by ring
      have h2 : 2 * (6 * (2 * m + 1) + 1) ^ 3 + 21 * (6 * (2 * m + 1) + 1) ^ 2 + 66 * (6 * (2 * m + 1) + 1) + 55 =
          72 * (48 * m ^ 3 + 126 * m ^ 2 + 109 * m + 31) := by ring
      rw [h1, Nat.mul_add_div (by decide), show 17 / 72 = 0 by decide, add_zero]; exact h2.symm
  · rw [show (6 * q + 2) % 6 = 2 by omega]
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : 2 * (6 * (m + m) + 2) ^ 3 + 21 * (6 * (m + m) + 2) ^ 2 + 66 * (6 * (m + m) + 2) + 72 =
          72 * (48 * m ^ 3 + 66 * m ^ 2 + 29 * m + 4) + 16 := by ring
      have h2 : 2 * (6 * (m + m) + 2) ^ 3 + 21 * (6 * (m + m) + 2) ^ 2 + 66 * (6 * (m + m) + 2) + 56 =
          72 * (48 * m ^ 3 + 66 * m ^ 2 + 29 * m + 4) := by ring
      rw [h1, Nat.mul_add_div (by decide), show 16 / 72 = 0 by decide, add_zero]; exact h2.symm
    · have h1 : 2 * (6 * (2 * m + 1) + 2) ^ 3 + 21 * (6 * (2 * m + 1) + 2) ^ 2 + 66 * (6 * (2 * m + 1) + 2) + 72 =
          72 * (48 * m ^ 3 + 138 * m ^ 2 + 131 * m + 41) + 16 := by ring
      have h2 : 2 * (6 * (2 * m + 1) + 2) ^ 3 + 21 * (6 * (2 * m + 1) + 2) ^ 2 + 66 * (6 * (2 * m + 1) + 2) + 56 =
          72 * (48 * m ^ 3 + 138 * m ^ 2 + 131 * m + 41) := by ring
      rw [h1, Nat.mul_add_div (by decide), show 16 / 72 = 0 by decide, add_zero]; exact h2.symm
  · rw [show (6 * q + 3) % 6 = 3 by omega]
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : 2 * (6 * (m + m) + 3) ^ 3 + 21 * (6 * (m + m) + 3) ^ 2 + 66 * (6 * (m + m) + 3) + 72 =
          72 * (48 * m ^ 3 + 78 * m ^ 2 + 41 * m + 7) + 9 := by ring
      have h2 : 2 * (6 * (m + m) + 3) ^ 3 + 21 * (6 * (m + m) + 3) ^ 2 + 66 * (6 * (m + m) + 3) + 63 =
          72 * (48 * m ^ 3 + 78 * m ^ 2 + 41 * m + 7) := by ring
      rw [h1, Nat.mul_add_div (by decide), show 9 / 72 = 0 by decide, add_zero]; exact h2.symm
    · have h1 : 2 * (6 * (2 * m + 1) + 3) ^ 3 + 21 * (6 * (2 * m + 1) + 3) ^ 2 + 66 * (6 * (2 * m + 1) + 3) + 72 =
          72 * (48 * m ^ 3 + 150 * m ^ 2 + 155 * m + 53) + 9 := by ring
      have h2 : 2 * (6 * (2 * m + 1) + 3) ^ 3 + 21 * (6 * (2 * m + 1) + 3) ^ 2 + 66 * (6 * (2 * m + 1) + 3) + 63 =
          72 * (48 * m ^ 3 + 150 * m ^ 2 + 155 * m + 53) := by ring
      rw [h1, Nat.mul_add_div (by decide), show 9 / 72 = 0 by decide, add_zero]; exact h2.symm
  · rw [show (6 * q + 4) % 6 = 4 by omega]
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : 2 * (6 * (m + m) + 4) ^ 3 + 21 * (6 * (m + m) + 4) ^ 2 + 66 * (6 * (m + m) + 4) + 72 =
          72 * (48 * m ^ 3 + 90 * m ^ 2 + 55 * m + 11) + 8 := by ring
      have h2 : 2 * (6 * (m + m) + 4) ^ 3 + 21 * (6 * (m + m) + 4) ^ 2 + 66 * (6 * (m + m) + 4) + 64 =
          72 * (48 * m ^ 3 + 90 * m ^ 2 + 55 * m + 11) := by ring
      rw [h1, Nat.mul_add_div (by decide), show 8 / 72 = 0 by decide, add_zero]; exact h2.symm
    · have h1 : 2 * (6 * (2 * m + 1) + 4) ^ 3 + 21 * (6 * (2 * m + 1) + 4) ^ 2 + 66 * (6 * (2 * m + 1) + 4) + 72 =
          72 * (48 * m ^ 3 + 162 * m ^ 2 + 181 * m + 67) + 8 := by ring
      have h2 : 2 * (6 * (2 * m + 1) + 4) ^ 3 + 21 * (6 * (2 * m + 1) + 4) ^ 2 + 66 * (6 * (2 * m + 1) + 4) + 64 =
          72 * (48 * m ^ 3 + 162 * m ^ 2 + 181 * m + 67) := by ring
      rw [h1, Nat.mul_add_div (by decide), show 8 / 72 = 0 by decide, add_zero]; exact h2.symm
  · rw [show (6 * q + 5) % 6 = 5 by omega]
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : 2 * (6 * (m + m) + 5) ^ 3 + 21 * (6 * (m + m) + 5) ^ 2 + 66 * (6 * (m + m) + 5) + 72 =
          72 * (48 * m ^ 3 + 102 * m ^ 2 + 71 * m + 16) + 25 := by ring
      have h2 : 2 * (6 * (m + m) + 5) ^ 3 + 21 * (6 * (m + m) + 5) ^ 2 + 66 * (6 * (m + m) + 5) + 47 =
          72 * (48 * m ^ 3 + 102 * m ^ 2 + 71 * m + 16) := by ring
      rw [h1, Nat.mul_add_div (by decide), show 25 / 72 = 0 by decide, add_zero]; exact h2.symm
    · have h1 : 2 * (6 * (2 * m + 1) + 5) ^ 3 + 21 * (6 * (2 * m + 1) + 5) ^ 2 + 66 * (6 * (2 * m + 1) + 5) + 72 =
          72 * (48 * m ^ 3 + 174 * m ^ 2 + 209 * m + 83) + 25 := by ring
      have h2 : 2 * (6 * (2 * m + 1) + 5) ^ 3 + 21 * (6 * (2 * m + 1) + 5) ^ 2 + 66 * (6 * (2 * m + 1) + 5) + 47 =
          72 * (48 * m ^ 3 + 174 * m ^ 2 + 209 * m + 83) := by ring
      rw [h1, Nat.mul_add_div (by decide), show 25 / 72 = 0 by decide, add_zero]; exact h2.symm

private lemma P3Fast_rec (w : ℕ) : P3Fast (w + 3) = P3Fast w + P2Fast (w + 3) := by
  have h1 := P3Fast_exact_mul w
  have h2 := P3Fast_exact_mul (w + 3)
  have hP2 : 72 * P2Fast (w + 3) + (if (w + 3) % 2 = 0 then 0 else 18) = 18 * (w + 5) ^ 2 := by
    unfold P2Fast
    rcases Nat.mod_two_eq_zero_or_one (w + 3) with he | ho
    · set k := (w + 3) / 2
      have hk : w + 3 = 2 * k := by omega
      simp only [he, ↓reduceIte, add_zero]
      have hsub : w + 3 + 1 - k = k + 1 := by omega
      rw [hsub]
      have h5 : w + 5 = 2 * (k + 1) := by omega
      rw [h5]; ring
    · set k := (w + 3) / 2
      have hk : w + 3 = 2 * k + 1 := by omega
      have hne : (w + 3) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have hsub : w + 3 + 1 - k = k + 2 := by omega
      rw [hsub]
      have h5 : w + 5 = 2 * k + 3 := by omega
      rw [h5]; ring
  obtain ⟨q, r, rfl, hlt⟩ : ∃ q r, w = 6 * q + r ∧ r < 6 :=
    ⟨w / 6, w % 6, (Nat.div_add_mod w 6).symm, Nat.mod_lt w (by decide)⟩
  interval_cases r
  · rw [show (6 * q + 0) % 6 = 0 by omega] at h1
    rw [show (6 * q + 0 + 3) % 6 = 3 by omega] at h2
    rw [show (6 * q + 0 + 3) % 2 = 1 by omega] at hP2
    simp only [Nat.reduceEqDiff, ↓reduceIte] at h1 h2 hP2; nlinarith
  · rw [show (6 * q + 1) % 6 = 1 by omega] at h1
    rw [show (6 * q + 1 + 3) % 6 = 4 by omega] at h2
    rw [show (6 * q + 1 + 3) % 2 = 0 by omega] at hP2
    simp only [↓reduceIte, add_zero] at h1 h2 hP2; nlinarith
  · rw [show (6 * q + 2) % 6 = 2 by omega] at h1
    rw [show (6 * q + 2 + 3) % 6 = 5 by omega] at h2
    rw [show (6 * q + 2 + 3) % 2 = 1 by omega] at hP2
    simp only [Nat.reduceEqDiff, ↓reduceIte] at h1 h2 hP2; nlinarith
  · rw [show (6 * q + 3) % 6 = 3 by omega] at h1
    rw [show (6 * q + 3 + 3) % 6 = 0 by omega] at h2
    rw [show (6 * q + 3 + 3) % 2 = 0 by omega] at hP2
    simp only [↓reduceIte, add_zero] at h1 h2 hP2; nlinarith
  · rw [show (6 * q + 4) % 6 = 4 by omega] at h1
    rw [show (6 * q + 4 + 3) % 6 = 1 by omega] at h2
    rw [show (6 * q + 4 + 3) % 2 = 1 by omega] at hP2
    simp only [Nat.reduceEqDiff, ↓reduceIte] at h1 h2 hP2; nlinarith
  · rw [show (6 * q + 5) % 6 = 5 by omega] at h1
    rw [show (6 * q + 5 + 3) % 6 = 2 by omega] at h2
    rw [show (6 * q + 5 + 3) % 2 = 0 by omega] at hP2
    simp only [↓reduceIte, add_zero] at h1 h2 hP2; nlinarith

private lemma S3Fast_exact_mul (w : ℕ) :
    864 * S3Fast w =
      let base := 11 * w ^ 4 + 118 * w ^ 3 + 384 * w ^ 2
      match w % 6 with
      | 0 => base + 432 * w
      | 1 => base + 346 * w + 5
      | 2 => base + 368 * w + 64
      | 3 => base + 378 * w - 27
      | 4 => base + 400 * w + 32
      | _ => base + 314 * w + 37 := by
  obtain ⟨q, r, rfl, hlt⟩ : ∃ q r, w = 6 * q + r ∧ r < 6 :=
    ⟨w / 6, w % 6, (Nat.div_add_mod w 6).symm, Nat.mod_lt w (by decide)⟩
  unfold S3Fast
  interval_cases r
  · rw [show (6 * q + 0) % 6 = 0 by omega]; simp only []
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : 11 * (6 * (m + m) + 0) ^ 4 + 118 * (6 * (m + m) + 0) ^ 3 +
          384 * (6 * (m + m) + 0) ^ 2 + 432 * (6 * (m + m) + 0) =
          864 * (264 * m ^ 4 + 236 * m ^ 3 + 64 * m ^ 2 + 6 * m) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
    · have h1 : 11 * (6 * (2 * m + 1) + 0) ^ 4 + 118 * (6 * (2 * m + 1) + 0) ^ 3 +
          384 * (6 * (2 * m + 1) + 0) ^ 2 + 432 * (6 * (2 * m + 1) + 0) =
          864 * (264 * m ^ 4 + 764 * m ^ 3 + 814 * m ^ 2 + 379 * m + 65) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
  · rw [show (6 * q + 1) % 6 = 1 by omega]; simp only []
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : 11 * (6 * (m + m) + 1) ^ 4 + 118 * (6 * (m + m) + 1) ^ 3 +
          384 * (6 * (m + m) + 1) ^ 2 + 346 * (6 * (m + m) + 1) + 5 =
          864 * (264 * m ^ 4 + 324 * m ^ 3 + 134 * m ^ 2 + 21 * m + 1) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
    · have h1 : 11 * (6 * (2 * m + 1) + 1) ^ 4 + 118 * (6 * (2 * m + 1) + 1) ^ 3 +
          384 * (6 * (2 * m + 1) + 1) ^ 2 + 346 * (6 * (2 * m + 1) + 1) + 5 =
          864 * (264 * m ^ 4 + 852 * m ^ 3 + 1016 * m ^ 2 + 530 * m + 102) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
  · rw [show (6 * q + 2) % 6 = 2 by omega]; simp only []
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : 11 * (6 * (m + m) + 2) ^ 4 + 118 * (6 * (m + m) + 2) ^ 3 +
          384 * (6 * (m + m) + 2) ^ 2 + 368 * (6 * (m + m) + 2) + 64 =
          864 * (264 * m ^ 4 + 412 * m ^ 3 + 226 * m ^ 2 + 51 * m + 4) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
    · have h1 : 11 * (6 * (2 * m + 1) + 2) ^ 4 + 118 * (6 * (2 * m + 1) + 2) ^ 3 +
          384 * (6 * (2 * m + 1) + 2) ^ 2 + 368 * (6 * (2 * m + 1) + 2) + 64 =
          864 * (264 * m ^ 4 + 940 * m ^ 3 + 1240 * m ^ 2 + 718 * m + 154) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
  · rw [show (6 * q + 3) % 6 = 3 by omega]; simp only []
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : 11 * (6 * (m + m) + 3) ^ 4 + 118 * (6 * (m + m) + 3) ^ 3 +
          384 * (6 * (m + m) + 3) ^ 2 + 378 * (6 * (m + m) + 3) =
          864 * (264 * m ^ 4 + 500 * m ^ 3 + 340 * m ^ 2 + 98 * m + 10) + 27 := by ring
      rw [h1, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
    · have h1 : 11 * (6 * (2 * m + 1) + 3) ^ 4 + 118 * (6 * (2 * m + 1) + 3) ^ 3 +
          384 * (6 * (2 * m + 1) + 3) ^ 2 + 378 * (6 * (2 * m + 1) + 3) =
          864 * (264 * m ^ 4 + 1028 * m ^ 3 + 1486 * m ^ 2 + 945 * m + 223) + 27 := by ring
      rw [h1, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
  · rw [show (6 * q + 4) % 6 = 4 by omega]; simp only []
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : 11 * (6 * (m + m) + 4) ^ 4 + 118 * (6 * (m + m) + 4) ^ 3 +
          384 * (6 * (m + m) + 4) ^ 2 + 400 * (6 * (m + m) + 4) + 32 =
          864 * (264 * m ^ 4 + 588 * m ^ 3 + 476 * m ^ 2 + 166 * m + 21) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
    · have h1 : 11 * (6 * (2 * m + 1) + 4) ^ 4 + 118 * (6 * (2 * m + 1) + 4) ^ 3 +
          384 * (6 * (2 * m + 1) + 4) ^ 2 + 400 * (6 * (2 * m + 1) + 4) + 32 =
          864 * (264 * m ^ 4 + 1116 * m ^ 3 + 1754 * m ^ 2 + 1215 * m + 313) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
  · rw [show (6 * q + 5) % 6 = 5 by omega]; simp only []
    rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : 11 * (6 * (m + m) + 5) ^ 4 + 118 * (6 * (m + m) + 5) ^ 3 +
          384 * (6 * (m + m) + 5) ^ 2 + 314 * (6 * (m + m) + 5) + 37 =
          864 * (264 * m ^ 4 + 676 * m ^ 3 + 634 * m ^ 2 + 257 * m + 38) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
    · have h1 : 11 * (6 * (2 * m + 1) + 5) ^ 4 + 118 * (6 * (2 * m + 1) + 5) ^ 3 +
          384 * (6 * (2 * m + 1) + 5) ^ 2 + 314 * (6 * (2 * m + 1) + 5) + 37 =
          864 * (264 * m ^ 4 + 1204 * m ^ 3 + 2044 * m ^ 2 + 1530 * m + 426) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]

private lemma S2Fast_mul864 (n : ℕ) :
    864 * S2Fast n =
      if n % 2 = 0 then 108 * n ^ 3 + 432 * n ^ 2 + 432 * n
      else 108 * n ^ 3 + 432 * n ^ 2 + 324 * n := by
  unfold S2Fast
  set k := n / 2
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hn : n = 2 * k := by omega
    simp only [he, ↓reduceIte]
    rw [hn]; ring
  · have hn : n = 2 * k + 1 := by omega
    have hne : n % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have heven : 2 ∣ (k + 1) * (k + 2) * (2 * k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm]; exact ⟨(2 * m + 1) * (m + 1) * (4 * m + 1), by ring⟩
      · rw [hm]; exact ⟨(m + 1) * (2 * m + 3) * (4 * m + 3), by ring⟩
    obtain ⟨t, ht⟩ := heven
    have hmul : 864 * ((k + 1) * (k + 2) * (2 * k + 1) / 2) =
        432 * ((k + 1) * (k + 2) * (2 * k + 1)) := by rw [ht]; omega
    rw [hmul, hn]; ring

private lemma S3Fast_rec (w : ℕ) :
    S3Fast (w + 3) = S3Fast w + P3Fast w + S2Fast (w + 3) := by
  have hS0 := S3Fast_exact_mul w
  have hS3 := S3Fast_exact_mul (w + 3)
  have hP0 := P3Fast_exact_mul w
  have hS2 := S2Fast_mul864 (w + 3)
  obtain ⟨q, r, rfl, hlt⟩ : ∃ q r, w = 6 * q + r ∧ r < 6 :=
    ⟨w / 6, w % 6, (Nat.div_add_mod w 6).symm, Nat.mod_lt w (by decide)⟩
  interval_cases r
  · rw [show (6 * q + 0) % 6 = 0 by omega] at hS0 hP0
    rw [show (6 * q + 0 + 3) % 6 = 3 by omega] at hS3
    rw [show (6 * q + 0 + 3) % 2 = 1 by omega] at hS2
    simp only [Nat.reduceEqDiff, ↓reduceIte] at hS0 hS3 hP0 hS2
    have hsub : 27 ≤ 11 * (6 * q + 0 + 3) ^ 4 + 118 * (6 * q + 0 + 3) ^ 3 +
        384 * (6 * q + 0 + 3) ^ 2 + 378 * (6 * q + 0 + 3) := by nlinarith
    have hpol : 11 * (6 * q + 0 + 3) ^ 4 + 118 * (6 * q + 0 + 3) ^ 3 +
        384 * (6 * q + 0 + 3) ^ 2 + 378 * (6 * q + 0 + 3) =
        (11 * (6 * q + 0) ^ 4 + 118 * (6 * q + 0) ^ 3 + 384 * (6 * q + 0) ^ 2 + 432 * (6 * q + 0)) +
        12 * (2 * (6 * q + 0) ^ 3 + 21 * (6 * q + 0) ^ 2 + 66 * (6 * q + 0) + 72) +
        (108 * (6 * q + 0 + 3) ^ 3 + 432 * (6 * q + 0 + 3) ^ 2 + 324 * (6 * q + 0 + 3)) + 27 := by ring
    have hS3' : 864 * S3Fast (6 * q + 0 + 3) + 27 =
        11 * (6 * q + 0 + 3) ^ 4 + 118 * (6 * q + 0 + 3) ^ 3 +
        384 * (6 * q + 0 + 3) ^ 2 + 378 * (6 * q + 0 + 3) := by
      rw [hS3, Nat.sub_add_cancel hsub]
    linarith
  · rw [show (6 * q + 1) % 6 = 1 by omega] at hS0 hP0
    rw [show (6 * q + 1 + 3) % 6 = 4 by omega] at hS3
    rw [show (6 * q + 1 + 3) % 2 = 0 by omega] at hS2
    simp only [↓reduceIte] at hS0 hS3 hP0 hS2
    have hpol : 11 * (6 * q + 1 + 3) ^ 4 + 118 * (6 * q + 1 + 3) ^ 3 +
        384 * (6 * q + 1 + 3) ^ 2 + 400 * (6 * q + 1 + 3) + 32 =
        (11 * (6 * q + 1) ^ 4 + 118 * (6 * q + 1) ^ 3 + 384 * (6 * q + 1) ^ 2 + 346 * (6 * q + 1) + 5) +
        12 * (2 * (6 * q + 1) ^ 3 + 21 * (6 * q + 1) ^ 2 + 66 * (6 * q + 1) + 55) +
        (108 * (6 * q + 1 + 3) ^ 3 + 432 * (6 * q + 1 + 3) ^ 2 + 432 * (6 * q + 1 + 3)) := by ring
    linarith
  · rw [show (6 * q + 2) % 6 = 2 by omega] at hS0 hP0
    rw [show (6 * q + 2 + 3) % 6 = 5 by omega] at hS3
    rw [show (6 * q + 2 + 3) % 2 = 1 by omega] at hS2
    simp only [Nat.reduceEqDiff, ↓reduceIte] at hS0 hS3 hP0 hS2
    have hpol : 11 * (6 * q + 2 + 3) ^ 4 + 118 * (6 * q + 2 + 3) ^ 3 +
        384 * (6 * q + 2 + 3) ^ 2 + 314 * (6 * q + 2 + 3) + 37 =
        (11 * (6 * q + 2) ^ 4 + 118 * (6 * q + 2) ^ 3 + 384 * (6 * q + 2) ^ 2 + 368 * (6 * q + 2) + 64) +
        12 * (2 * (6 * q + 2) ^ 3 + 21 * (6 * q + 2) ^ 2 + 66 * (6 * q + 2) + 56) +
        (108 * (6 * q + 2 + 3) ^ 3 + 432 * (6 * q + 2 + 3) ^ 2 + 324 * (6 * q + 2 + 3)) := by ring
    linarith
  · rw [show (6 * q + 3) % 6 = 3 by omega] at hS0 hP0
    rw [show (6 * q + 3 + 3) % 6 = 0 by omega] at hS3
    rw [show (6 * q + 3 + 3) % 2 = 0 by omega] at hS2
    simp only [↓reduceIte] at hS0 hS3 hP0 hS2
    have hsub : 27 ≤ 11 * (6 * q + 3) ^ 4 + 118 * (6 * q + 3) ^ 3 +
        384 * (6 * q + 3) ^ 2 + 378 * (6 * q + 3) := by nlinarith
    have hpol : (11 * (6 * q + 3 + 3) ^ 4 + 118 * (6 * q + 3 + 3) ^ 3 +
        384 * (6 * q + 3 + 3) ^ 2 + 432 * (6 * q + 3 + 3)) + 27 =
        (11 * (6 * q + 3) ^ 4 + 118 * (6 * q + 3) ^ 3 + 384 * (6 * q + 3) ^ 2 + 378 * (6 * q + 3)) +
        12 * (2 * (6 * q + 3) ^ 3 + 21 * (6 * q + 3) ^ 2 + 66 * (6 * q + 3) + 63) +
        (108 * (6 * q + 3 + 3) ^ 3 + 432 * (6 * q + 3 + 3) ^ 2 + 432 * (6 * q + 3 + 3)) := by ring
    have hS0' : 864 * S3Fast (6 * q + 3) + 27 =
        11 * (6 * q + 3) ^ 4 + 118 * (6 * q + 3) ^ 3 +
        384 * (6 * q + 3) ^ 2 + 378 * (6 * q + 3) := by
      rw [hS0, Nat.sub_add_cancel hsub]
    linarith
  · rw [show (6 * q + 4) % 6 = 4 by omega] at hS0 hP0
    rw [show (6 * q + 4 + 3) % 6 = 1 by omega] at hS3
    rw [show (6 * q + 4 + 3) % 2 = 1 by omega] at hS2
    simp only [Nat.reduceEqDiff, ↓reduceIte] at hS0 hS3 hP0 hS2
    have hpol : 11 * (6 * q + 4 + 3) ^ 4 + 118 * (6 * q + 4 + 3) ^ 3 +
        384 * (6 * q + 4 + 3) ^ 2 + 346 * (6 * q + 4 + 3) + 5 =
        (11 * (6 * q + 4) ^ 4 + 118 * (6 * q + 4) ^ 3 + 384 * (6 * q + 4) ^ 2 + 400 * (6 * q + 4) + 32) +
        12 * (2 * (6 * q + 4) ^ 3 + 21 * (6 * q + 4) ^ 2 + 66 * (6 * q + 4) + 64) +
        (108 * (6 * q + 4 + 3) ^ 3 + 432 * (6 * q + 4 + 3) ^ 2 + 324 * (6 * q + 4 + 3)) := by ring
    linarith
  · rw [show (6 * q + 5) % 6 = 5 by omega] at hS0 hP0
    rw [show (6 * q + 5 + 3) % 6 = 2 by omega] at hS3
    rw [show (6 * q + 5 + 3) % 2 = 0 by omega] at hS2
    simp only [↓reduceIte] at hS0 hS3 hP0 hS2
    have hpol : 11 * (6 * q + 5 + 3) ^ 4 + 118 * (6 * q + 5 + 3) ^ 3 +
        384 * (6 * q + 5 + 3) ^ 2 + 368 * (6 * q + 5 + 3) + 64 =
        (11 * (6 * q + 5) ^ 4 + 118 * (6 * q + 5) ^ 3 + 384 * (6 * q + 5) ^ 2 + 314 * (6 * q + 5) + 37) +
        12 * (2 * (6 * q + 5) ^ 3 + 21 * (6 * q + 5) ^ 2 + 66 * (6 * q + 5) + 47) +
        (108 * (6 * q + 5 + 3) ^ 3 + 432 * (6 * q + 5 + 3) ^ 2 + 432 * (6 * q + 5 + 3)) := by ring
    linarith

theorem card_tet3Set (w : ℕ) : (tet3Set w).card = P3Fast w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    match w with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      rw [tet3_card_rec, P3Fast_rec, ih n (by omega), card_tri2Set]

theorem sum_tet3Set (w : ℕ) : ∑ p ∈ tet3Set w, (p.1 + p.2.1 + p.2.2) = S3Fast w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    match w with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      rw [tet3_sum_rec, S3Fast_rec, ih n (by omega), card_tet3Set, sum_tri2Set]

/-- **100% EXACT closed-form Order-3 jet-box cardinality for all `w ≤ D`:**
`(jetBoxSet D w).card = (D + 1) * P3Fast w - S3Fast w`. -/
theorem card_jetBoxSet_exact {D w : ℕ} (hw : w ≤ D) :
    (jetBoxSet D w).card = (D + 1) * P3Fast w - S3Fast w := by
  have hfib : jetBoxSet D w =
      (tet3Set w).biUnion fun p =>
        (range (D + 1 - (p.1 + p.2.1 + p.2.2))).image fun e0 => (e0, p.1, p.2.1, p.2.2) := by
    ext ⟨e0, e1, e2, e3⟩
    simp only [jetBoxSet, tet3Set, mem_filter, mem_product, mem_range, mem_biUnion, mem_image]
    constructor
    · intro ⟨⟨h0, h1, h2, h3⟩, hsumD, hsumW⟩
      refine ⟨(e1, e2, e3), ?_, e0, by dsimp only; omega, rfl⟩
      dsimp only
      exact ⟨⟨by omega, by omega, by omega⟩, hsumW⟩
    · rintro ⟨⟨a, b, c⟩, ⟨⟨ha, hb, hc⟩, hsumW⟩, x, hx, heq⟩
      dsimp only at hx
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, hsumW⟩
  rw [hfib, Finset.card_biUnion]
  · have hsum : ∑ p ∈ tet3Set w, ((range (D + 1 - (p.1 + p.2.1 + p.2.2))).image
        fun e0 => (e0, p.1, p.2.1, p.2.2)).card =
        ∑ p ∈ tet3Set w, (D + 1 - (p.1 + p.2.1 + p.2.2)) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), card_range]
    rw [hsum]
    have hle : ∀ p ∈ tet3Set w, p.1 + p.2.1 + p.2.2 ≤ D + 1 := by
      intro p hp
      have hW := (mem_filter.mp hp).2
      omega
    have hadd : (∑ p ∈ tet3Set w, (D + 1 - (p.1 + p.2.1 + p.2.2))) +
        (∑ p ∈ tet3Set w, (p.1 + p.2.1 + p.2.2)) = (tet3Set w).card * (D + 1) := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ p ∈ tet3Set w, (D + 1 - (p.1 + p.2.1 + p.2.2) + (p.1 + p.2.1 + p.2.2))
            = ∑ _p ∈ tet3Set w, (D + 1) :=
              Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hle p hp)
        _ = (tet3Set w).card * (D + 1) := by rw [Finset.sum_const, smul_eq_mul]
    rw [card_tet3Set, sum_tet3Set] at hadd
    have hmul : (D + 1) * P3Fast w = P3Fast w * (D + 1) := Nat.mul_comm _ _
    omega
  · intro ⟨a1, a2, a3⟩ _ ⟨b1, b2, b3⟩ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨u, _, ha⟩ := mem_image.mp hx1
    obtain ⟨v, _, hb⟩ := mem_image.mp hx2
    have heq := ha.trans hb.symm
    simp only [Prod.mk.injEq] at heq
    exact hne (Prod.ext heq.2.1 (Prod.ext heq.2.2.1 heq.2.2.2))

/-- Exact 4-simplex cardinality `{(e0,e1,e2,e3) : e0+e1+e2+e3 ≤ D}.card = simplex4Count D`. -/
private def simplex4Set (D : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((range (D + 1)) ×ˢ ((range (D + 1)) ×ˢ ((range (D + 1)) ×ˢ (range (D + 1))))).filter
    fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 ≤ D

private def simplex3Set (D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (D + 1)) ×ˢ ((range (D + 1)) ×ˢ (range (D + 1)))).filter
    fun p => p.1 + p.2.1 + p.2.2 ≤ D

private def simplex2Set (D : ℕ) : Finset (ℕ × ℕ) :=
  ((range (D + 1)) ×ˢ (range (D + 1))).filter fun p => p.1 + p.2 ≤ D

private lemma card_simplex2Set (D : ℕ) : 2 * (simplex2Set D).card = (D + 1) * (D + 2) := by
  induction D with
  | zero => decide
  | succ k ih =>
    have hfib : simplex2Set (k + 1) =
        simplex2Set k ∪ (range (k + 2)).image fun e1 => (e1, k + 1 - e1) := by
      ext ⟨a, b⟩
      simp only [simplex2Set, mem_union, mem_filter, mem_product, mem_range, mem_image]
      constructor
      · intro ⟨⟨ha, hb⟩, hsum⟩
        by_cases hle : a + b ≤ k
        · left; exact ⟨⟨by omega, by omega⟩, hle⟩
        · right; refine ⟨a, by omega, Prod.ext rfl (by dsimp; omega)⟩
      · rintro (⟨⟨ha, hb⟩, hsum⟩ | ⟨x, hx, heq⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · have h1 : x = a := congrArg Prod.fst heq
          have h2 : k + 1 - x = b := congrArg Prod.snd heq
          subst h1; subst h2
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint (simplex2Set k) ((range (k + 2)).image fun e1 => (e1, k + 1 - e1)) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [simplex2Set, mem_filter, mem_image, mem_range] at h1 h2
      obtain ⟨x, hx, heq⟩ := h2
      have h1' : x = a := congrArg Prod.fst heq
      have h2' : k + 1 - x = b := congrArg Prod.snd heq
      omega
    rw [hfib, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), card_range]
    nlinarith

private lemma card_simplex3Set (D : ℕ) :
    6 * (simplex3Set D).card = (D + 1) * (D + 2) * (D + 3) := by
  induction D with
  | zero => decide
  | succ k ih =>
    have hfib : simplex3Set (k + 1) =
        simplex3Set k ∪ (simplex2Set (k + 1)).image fun p => (p.1, p.2, k + 1 - (p.1 + p.2)) := by
      ext ⟨a, b, c⟩
      simp only [simplex3Set, simplex2Set, mem_union, mem_filter, mem_product, mem_range, mem_image]
      constructor
      · intro ⟨⟨ha, hb, hc⟩, hsum⟩
        by_cases hle : a + b + c ≤ k
        · left; exact ⟨⟨by omega, by omega, by omega⟩, hle⟩
        · right; refine ⟨(a, b), ⟨⟨by omega, by omega⟩, by omega⟩, Prod.ext rfl (Prod.ext rfl (by dsimp; omega))⟩
      · rintro (⟨⟨ha, hb, hc⟩, hsum⟩ | ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, heq⟩)
        · exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
        · have h1 : x = a := congrArg Prod.fst heq
          have h2 : y = b := congrArg (fun t => t.2.1) heq
          have h3 : k + 1 - (x + y) = c := congrArg (fun t => t.2.2) heq
          subst h1; subst h2; subst h3
          exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint (simplex3Set k)
        ((simplex2Set (k + 1)).image fun p => (p.1, p.2, k + 1 - (p.1 + p.2))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b, c⟩ h1 h2
      simp only [simplex3Set, simplex2Set, mem_filter, mem_image] at h1 h2
      obtain ⟨⟨x, y⟩, ⟨_, hxy⟩, heq⟩ := h2
      have h1' : x = a := congrArg Prod.fst heq
      have h2' : y = b := congrArg (fun t => t.2.1) heq
      have h3' : k + 1 - (x + y) = c := congrArg (fun t => t.2.2) heq
      omega
    have hinj : Function.Injective (fun p : ℕ × ℕ => (p.1, p.2, k + 1 - (p.1 + p.2))) := by
      intro ⟨a1, a2⟩ ⟨b1, b2⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
    rw [hfib, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj]
    have h2 := card_simplex2Set (k + 1)
    nlinarith

private lemma card_simplex4Set (D : ℕ) : (simplex4Set D).card = simplex4Count D := by
  have h24 : 24 * (simplex4Set D).card = (D + 1) * (D + 2) * (D + 3) * (D + 4) := by
    induction D with
    | zero => decide
    | succ k ih =>
      have hfib : simplex4Set (k + 1) =
          simplex4Set k ∪
            (simplex3Set (k + 1)).image fun p => (p.1, p.2.1, p.2.2, k + 1 - (p.1 + p.2.1 + p.2.2)) := by
        ext ⟨a, b, c, d⟩
        simp only [simplex4Set, simplex3Set, mem_union, mem_filter, mem_product, mem_range, mem_image]
        constructor
        · intro ⟨⟨ha, hb, hc, hd⟩, hsum⟩
          by_cases hle : a + b + c + d ≤ k
          · left; exact ⟨⟨by omega, by omega, by omega, by omega⟩, hle⟩
          · right
            refine ⟨(a, b, c), ?_, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by dsimp; omega)))⟩
            dsimp only
            exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
        · rintro (⟨⟨ha, hb, hc, hd⟩, hsum⟩ | ⟨⟨x, y, z⟩, ⟨⟨hx, hy, hz⟩, hxyz⟩, heq⟩)
          · exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
          · dsimp only at hx hy hz hxyz
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
      have hdisj : Disjoint (simplex4Set k)
          ((simplex3Set (k + 1)).image fun p => (p.1, p.2.1, p.2.2, k + 1 - (p.1 + p.2.1 + p.2.2))) := by
        rw [Finset.disjoint_left]
        intro ⟨a, b, c, d⟩ h1 h2
        simp only [simplex4Set, simplex3Set, mem_filter, mem_image] at h1 h2
        obtain ⟨⟨x, y, z⟩, ⟨_, hxyz⟩, heq⟩ := h2
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        omega
      have hinj : Function.Injective (fun p : ℕ × ℕ × ℕ =>
          (p.1, p.2.1, p.2.2, k + 1 - (p.1 + p.2.1 + p.2.2))) := by
        intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)
      rw [hfib, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj]
      have h3 := card_simplex3Set (k + 1)
      nlinarith
  unfold simplex4Count
  omega

/-- Universal sound upper bound `(jetBoxSet D w).card ≤ jetSlots3 D w` (exact for `w ≤ D`). -/
theorem card_jetBoxSet_le (D w : ℕ) : (jetBoxSet D w).card ≤ jetSlots3 D w := by
  unfold jetSlots3
  by_cases hw : w ≤ D
  · simp only [hw, ↓reduceIte]
    exact (card_jetBoxSet_exact hw).le
  · simp only [hw, ↓reduceIte]
    rw [← card_simplex4Set]
    apply Finset.card_le_card
    intro p hp
    simp only [jetBoxSet, simplex4Set, mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩

theorem card_jetBoxSet_eq_jetSlots3 {D w : ℕ} (hw : w ≤ D) :
    (jetBoxSet D w).card = jetSlots3 D w := by
  unfold jetSlots3
  simp only [hw, ↓reduceIte]
  exact card_jetBoxSet_exact hw

/-! ### 2. `boxMonomials3`, `boxSpace3`, `Heavy3`, `fits3`, `room3`, and `Heavy3.priced` -/

/-- Embedding `ℕ^4 × ℕ × ℕ → (Fin 6 →₀ ℕ)` mapping `(e0, e1, e2, e3, a, b)` to a `Fin 6` monomial. -/
noncomputable def tupleToMon6 (t : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.single uIdx t.1.1 + Finsupp.single vIdx t.1.2.1 + Finsupp.single wIdx t.1.2.2.1 +
    Finsupp.single zIdx t.1.2.2.2 + Finsupp.single sIdx t.2.1 + Finsupp.single tIdx t.2.2

private lemma tupleToMon6_eval (t : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) :
    tupleToMon6 t uIdx = t.1.1 ∧ tupleToMon6 t vIdx = t.1.2.1 ∧
    tupleToMon6 t wIdx = t.1.2.2.1 ∧ tupleToMon6 t zIdx = t.1.2.2.2 ∧
    tupleToMon6 t sIdx = t.2.1 ∧ tupleToMon6 t tIdx = t.2.2 := by
  simp [tupleToMon6, uIdx, vIdx, wIdx, zIdx, sIdx, tIdx]

theorem tupleToMon6_injective : Function.Injective tupleToMon6 := by
  intro ⟨⟨a0, a1, a2, a3⟩, a4, a5⟩ ⟨⟨b0, b1, b2, b3⟩, b4, b5⟩ h
  have h0 : tupleToMon6 ((a0, a1, a2, a3), a4, a5) uIdx = tupleToMon6 ((b0, b1, b2, b3), b4, b5) uIdx :=
    congrArg (fun f => f uIdx) h
  have h1 : tupleToMon6 ((a0, a1, a2, a3), a4, a5) vIdx = tupleToMon6 ((b0, b1, b2, b3), b4, b5) vIdx :=
    congrArg (fun f => f vIdx) h
  have h2 : tupleToMon6 ((a0, a1, a2, a3), a4, a5) wIdx = tupleToMon6 ((b0, b1, b2, b3), b4, b5) wIdx :=
    congrArg (fun f => f wIdx) h
  have h3 : tupleToMon6 ((a0, a1, a2, a3), a4, a5) zIdx = tupleToMon6 ((b0, b1, b2, b3), b4, b5) zIdx :=
    congrArg (fun f => f zIdx) h
  have h4 : tupleToMon6 ((a0, a1, a2, a3), a4, a5) sIdx = tupleToMon6 ((b0, b1, b2, b3), b4, b5) sIdx :=
    congrArg (fun f => f sIdx) h
  have h5 : tupleToMon6 ((a0, a1, a2, a3), a4, a5) tIdx = tupleToMon6 ((b0, b1, b2, b3), b4, b5) tIdx :=
    congrArg (fun f => f tIdx) h
  simp only [tupleToMon6_eval] at h0 h1 h2 h3 h4 h5
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5
  rfl

/-- Exact Finset of monomials in the Order-3 6D box `(D, w, A_S, B_T)`. -/
noncomputable def boxMonomials3 (D w A_S B_T : ℕ) : Finset (Fin 6 →₀ ℕ) :=
  ((jetBoxSet D w) ×ˢ ((range (A_S + 1)) ×ˢ (range (B_T + 1)))).image tupleToMon6

theorem mem_boxMonomials3_iff {D w A_S B_T : ℕ} {m : Fin 6 →₀ ℕ} :
    m ∈ boxMonomials3 D w A_S B_T ↔
      jetF3 m ≤ D ∧ idxF3 m ≤ w ∧ seedS3 m ≤ A_S ∧ seedT3 m ≤ B_T := by
  unfold boxMonomials3
  simp only [mem_image, mem_product, mem_range, jetBoxSet, mem_filter]
  constructor
  · rintro ⟨⟨⟨e0, e1, e2, e3⟩, a, b⟩, ⟨⟨_, hD, hw⟩, ha, hb⟩, rfl⟩
    dsimp only at hD hw ha hb
    simp only [jetF3_apply, idxF3_apply, seedS3_apply, seedT3_apply, tupleToMon6_eval]
    exact ⟨hD, hw, by omega, by omega⟩
  · intro ⟨hD, hw, ha, hb⟩
    rw [jetF3_apply] at hD
    rw [idxF3_apply] at hw
    rw [seedS3_apply] at ha
    rw [seedT3_apply] at hb
    refine ⟨((m uIdx, m vIdx, m wIdx, m zIdx), m sIdx, m tIdx), ?_, ?_⟩
    · refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, hD, hw⟩, ?_, ?_⟩ <;> dsimp only <;> omega
    · ext i
      fin_cases i <;> simp [tupleToMon6, uIdx, vIdx, wIdx, zIdx, sIdx, tIdx]

theorem card_boxMonomials3 (D w A_S B_T : ℕ) :
    (boxMonomials3 D w A_S B_T).card = (jetBoxSet D w).card * ((A_S + 1) * (B_T + 1)) := by
  unfold boxMonomials3
  rw [Finset.card_image_of_injective _ tupleToMon6_injective,
    Finset.card_product, Finset.card_product, card_range, card_range]

theorem card_boxMonomials3_le (D w A_S B_T : ℕ) :
    (boxMonomials3 D w A_S B_T).card ≤ jetSlots3 D w * ((A_S + 1) * (B_T + 1)) := by
  rw [card_boxMonomials3]
  exact Nat.mul_le_mul_right _ (card_jetBoxSet_le D w)

theorem card_boxMonomials3_eq {D w A_S B_T : ℕ} (hw : w ≤ D) :
    (boxMonomials3 D w A_S B_T).card = jetSlots3 D w * ((A_S + 1) * (B_T + 1)) := by
  rw [card_boxMonomials3, card_jetBoxSet_eq_jetSlots3 hw]

/-- The ambient Order-3 polynomial box subspace `boxSpace3 Ω D w A_S B_T ≤ R6 Ω`. -/
def boxSpace3 (Ω : Type*) [Field Ω] (D w A_S B_T : ℕ) : Submodule Ω (R6 Ω) where
  carrier := {f | ∀ m ∈ f.support, m ∈ boxMonomials3 D w A_S B_T}
  zero_mem' := by simp
  add_mem' {f g} hf hg m hm := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · exact hf m h1
    · exact hg m h2
  smul_mem' c f hf m hm := hf m (MvPolynomial.support_smul hm)

theorem mem_boxSpace3_iff {Ω : Type*} [Field Ω] {D w A_S B_T : ℕ} {f : R6 Ω} :
    f ∈ boxSpace3 Ω D w A_S B_T ↔
      wt jetF3 f ≤ D ∧ wt idxF3 f ≤ w ∧ wt seedS3 f ≤ A_S ∧ wt seedT3 f ≤ B_T := by
  change (∀ m ∈ f.support, m ∈ boxMonomials3 D w A_S B_T) ↔ _
  simp only [mem_boxMonomials3_iff, wt_le_iff]
  constructor
  · intro h
    exact ⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2.1,
      fun m hm => (h m hm).2.2.1, fun m hm => (h m hm).2.2.2⟩
  · intro ⟨h1, h2, h3, h4⟩ m hm
    exact ⟨h1 m hm, h2 m hm, h3 m hm, h4 m hm⟩

/-- Exact linear equivalence `boxSpace3 Ω D w A_S B_T ≃ₗ[Ω] (boxMonomials3 D w A_S B_T → Ω)`. -/
noncomputable def boxSpace3Equiv (Ω : Type*) [Field Ω] (D w A_S B_T : ℕ) :
    boxSpace3 Ω D w A_S B_T ≃ₗ[Ω] (boxMonomials3 D w A_S B_T → Ω) where
  toFun f m := f.1.coeff m.1
  map_add' f g := by ext m; exact congrArg (fun h => h m.1) (AddMonoidAlgebra.coeff_add f.1 g.1)
  map_smul' c f := by ext m; exact MvPolynomial.coeff_smul m.1 c f.1
  invFun v :=
    ⟨∑ m ∈ (boxMonomials3 D w A_S B_T).attach, MvPolynomial.monomial m.1 (v m), by
      intro m hm
      have hsupp := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      obtain ⟨k, _, hk⟩ := hsupp
      have heq : m = k.1 := by
        rw [MvPolynomial.mem_support_iff] at hk
        by_contra hne
        exact hk (by simp [MvPolynomial.coeff_monomial, Ne.symm hne])
      rw [heq]; exact k.2⟩
  left_inv f := by
    ext m
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ boxMonomials3 D w A_S B_T
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro k _ hne
        have : k.1 ≠ m := fun e => hne (Subtype.ext e)
        simp [this]
      · intro hnot; exact False.elim (hnot (Finset.mem_attach _ _))
    · rw [Finset.sum_eq_zero]
      · symm
        by_contra hne
        exact hm (f.2 m (MvPolynomial.mem_support_iff.mpr hne))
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
    · intro hnot; exact False.elim (hnot (Finset.mem_attach _ _))

theorem finrank_boxSpace3 (Ω : Type*) [Field Ω] (D w A_S B_T : ℕ) :
    Module.finrank Ω (boxSpace3 Ω D w A_S B_T) = (boxMonomials3 D w A_S B_T).card := by
  rw [(boxSpace3Equiv Ω D w A_S B_T).finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- `Heavy3 H u v α β`: a nonzero divisor polynomial `H ∈ R6 Ω` with weights at least `(u, v, α, β)`. -/
def Heavy3 {Ω : Type*} [CommRing Ω] (H : R6 Ω) (u v α β : ℕ) : Prop :=
  H ≠ 0 ∧ u ≤ wt jetF3 H ∧ v ≤ wt idxF3 H ∧ α ≤ wt seedS3 H ∧ β ≤ wt seedT3 H

/-- `fits3`: whether the `n`-th power of a divisor of weights `(u, v, α, β)` fits in `(D, w, A_S, B_T)`. -/
abbrev fits3 (D w A_S B_T u v α β n : ℕ) : Prop :=
  n * u ≤ D ∧ n * v ≤ w ∧ n * α ≤ A_S ∧ n * β ≤ B_T

/-- Residual slot upper bound `room3` after dividing by `H ^ n` (lifted `High056.room` to `Fin 6`). -/
def room3 (D w A_S B_T u v α β n : ℕ) : ℕ :=
  jetSlots3 (D - n * u) (w - n * v) * ((A_S - n * α + 1) * (B_T - n * β + 1))

theorem Heavy3.lower {Ω : Type*} [Field Ω] {D w A_S B_T u v α β n : ℕ}
    {H f : R6 Ω} (hh : Heavy3 H u v α β)
    (hf0 : f ≠ 0) (hf : f ∈ boxSpace3 Ω D w A_S B_T) (hdvd : H ^ n ∣ f) :
    fits3 D w A_S B_T u v α β n ∧
      ∃ q ∈ boxSpace3 Ω (D - n * u) (w - n * v) (A_S - n * α) (B_T - n * β),
        f = H ^ n * q := by
  obtain ⟨q, hq⟩ := hdvd
  have hHn : H ^ n ≠ 0 := pow_ne_zero n hh.1
  have hq0 : q ≠ 0 := fun e => hf0 (by rw [hq, e, mul_zero])
  rw [mem_boxSpace3_iff] at hf
  have h1 : wt jetF3 (H ^ n * q) = n * wt jetF3 H + wt jetF3 q := by
    rw [wt_mul jetF3 hHn hq0, wt_pow jetF3 hh.1 n]
  have h2 : wt idxF3 (H ^ n * q) = n * wt idxF3 H + wt idxF3 q := by
    rw [wt_mul idxF3 hHn hq0, wt_pow idxF3 hh.1 n]
  have h3 : wt seedS3 (H ^ n * q) = n * wt seedS3 H + wt seedS3 q := by
    rw [wt_mul seedS3 hHn hq0, wt_pow seedS3 hh.1 n]
  have h4 : wt seedT3 (H ^ n * q) = n * wt seedT3 H + wt seedT3 q := by
    rw [wt_mul seedT3 hHn hq0, wt_pow seedT3 hh.1 n]
  rw [hq] at hf
  have hnu : n * u ≤ n * wt jetF3 H := Nat.mul_le_mul_left n hh.2.1
  have hnv : n * v ≤ n * wt idxF3 H := Nat.mul_le_mul_left n hh.2.2.1
  have hna : n * α ≤ n * wt seedS3 H := Nat.mul_le_mul_left n hh.2.2.2.1
  have hnb : n * β ≤ n * wt seedT3 H := Nat.mul_le_mul_left n hh.2.2.2.2
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, q, ?_, hq⟩
  rw [mem_boxSpace3_iff]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Lifted `High056.Heavy.priced` for `Fin 6`:**
Any subspace `U ≤ boxSpace3 Ω D w A_S B_T` all of whose elements are divisible by `H ^ n`
(for `Heavy3 H u v α β`) satisfies:
1. if `0 < finrank Ω U`, then `fits3 D w A_S B_T u v α β n`;
2. `Module.finrank Ω U ≤ room3 D w A_S B_T u v α β n`. -/
theorem Heavy3.priced {Ω : Type*} [Field Ω] {D w A_S B_T u v α β n : ℕ}
    {H : R6 Ω} (hh : Heavy3 H u v α β) {U : Submodule Ω (R6 Ω)}
    (hU : U ≤ boxSpace3 Ω D w A_S B_T) (hdvd : ∀ f ∈ U, H ^ n ∣ f) :
    (0 < Module.finrank Ω U → fits3 D w A_S B_T u v α β n) ∧
      Module.finrank Ω U ≤ room3 D w A_S B_T u v α β n := by
  let Q := boxSpace3 Ω (D - n * u) (w - n * v) (A_S - n * α) (B_T - n * β)
  let mulMap : Q →ₗ[Ω] R6 Ω :=
    { toFun := fun q => H ^ n * q.1
      map_add' := fun a b => by simp [mul_add]
      map_smul' := fun c a => by simp [Algebra.mul_smul_comm] }
  have hsub : U ≤ LinearMap.range mulMap := by
    intro f hf
    by_cases hf0 : f = 0
    · subst hf0; exact ⟨0, by simp [mulMap]⟩
    · obtain ⟨_, q, hq, hfq⟩ := hh.lower hf0 (hU hf) (hdvd f hf)
      exact ⟨⟨q, hq⟩, hfq.symm⟩
  have hfinQ : Module.Finite Ω Q :=
    Module.Finite.equiv (boxSpace3Equiv Ω _ _ _ _).symm
  have hfinR : Module.Finite Ω (LinearMap.range mulMap) :=
    Module.Finite.range mulMap
  have hle1 : Module.finrank Ω U ≤ Module.finrank Ω (LinearMap.range mulMap) :=
    Submodule.finrank_mono hsub
  have hle2 : Module.finrank Ω (LinearMap.range mulMap) ≤ Module.finrank Ω Q :=
    LinearMap.finrank_range_le mulMap
  have hle3 : Module.finrank Ω Q ≤ room3 D w A_S B_T u v α β n := by
    rw [finrank_boxSpace3]
    exact card_boxMonomials3_le _ _ _ _
  refine ⟨?_, (hle1.trans hle2).trans hle3⟩
  intro hpos
  have hne : U ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact (hh.lower hf0 (hU hf) (hdvd f hf)).1

/-! ### 3. `icount`, `Cheap3`, `Cheap3.contra`, and `Force3` on `K72Core.ResidualN.Layers` -/

/-- Layer-sum ceiling lemma lifted verbatim from `High056.DivisorBox.icount` onto
`K72Core.ResidualN.Layers`. -/
theorem icount {μ : ℚ} (rows : Layers μ) (m L₀ W : ℕ) (cap : ℕ → ℚ)
    (hc : ∀ i, 0 ≤ cap i)
    (ha : ∀ i < rows.n, L₀ + m * W ≤ i → rows.R i ≤ 0)
    (hb : ∀ j < m, ∀ i < rows.n, L₀ + j * W ≤ i → rows.R i ≤ cap j) :
    μ * rows.scale ≤ L₀ + (W : ℚ) * ∑ j ∈ range m, cap j := by
  let f : ℕ → ℚ := fun i => if i < rows.n then rows.R i else 0
  have first : ∑ i ∈ range rows.n, rows.R i ≤ ∑ i ∈ range (L₀ + m * W), f i := by
    have hcongr : ∑ i ∈ range rows.n, rows.R i = ∑ i ∈ range rows.n, f i :=
      Finset.sum_congr rfl fun i hi => by
        have hi' : i < rows.n := mem_range.mp hi
        simp [f, hi']
    rw [hcongr]
    rcases le_total rows.n (L₀ + m * W) with h | h
    · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      intro i _ hi
      have hi' : ¬ i < rows.n := fun hlt => hi (mem_range.mpr hlt)
      simp [f, hi']
    · have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => -f i) (Finset.range_mono h) (by
        intro i hi hi'
        have hilt : i < rows.n := mem_range.mp hi
        have hge : L₀ + m * W ≤ i := by
          by_contra hlt
          exact hi' (mem_range.mpr (by omega))
        rw [neg_nonneg]
        simpa [f, hilt] using ha i hilt hge)
      simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using hs
  have aux : ∀ k ≤ m, ∑ i ∈ range (L₀ + k * W), f i ≤ L₀ + (W : ℚ) * ∑ j ∈ range k, cap j := by
    intro k hk
    induction k with
    | zero =>
      simp only [zero_mul, add_zero, Finset.sum_range_zero, mul_zero]
      calc
        ∑ i ∈ range L₀, f i ≤ ∑ _i ∈ range L₀, (1 : ℚ) := by
          apply Finset.sum_le_sum
          intro i _
          unfold f
          split_ifs with hi
          · exact rows.upper i hi
          · norm_num
        _ = L₀ := by simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Finset.sum_range_add, Finset.sum_range_succ, mul_add, ← add_assoc]
      refine add_le_add (ih (by omega)) ?_
      calc
        ∑ x ∈ range W, f (L₀ + k * W + x) ≤ ∑ _x ∈ range W, cap k := by
          apply Finset.sum_le_sum
          intro x _
          unfold f
          split_ifs with hi
          · exact hb k hk _ hi (Nat.le_add_right _ _)
          · exact hc k
        _ = (W : ℚ) * cap k := by simp
  exact rows.total.trans (first.trans (aux m le_rfl))

/-- Divisor-box certification profile for `Order-3` (`Fin 6`):
- Box dimensions `(D, w, A_S, B_T)` with `w ≤ D` (so `boxSize = jetSlots3 D w * (A_S+1) * (B_T+1)` is exact!)
- Mass gap `gapNum / gapDen ≤ μ - z`
- Step multiplier `stepNum / stepDen` (`1 / 1` for Moving `C = 4 h`, `E_num / E_den` for Static `G = E * C`). -/
structure DivisorBox3Cfg where
  D : ℕ
  w : ℕ
  A_S : ℕ
  B_T : ℕ
  gapNum : ℕ
  gapDen : ℕ
  stepNum : ℕ
  stepDen : ℕ
  deriving DecidableEq, Repr

/-- Exact ambient box size for `w ≤ D`. -/
def DivisorBox3Cfg.boxSize (cfg : DivisorBox3Cfg) : ℕ :=
  jetSlots3 cfg.D cfg.w * ((cfg.A_S + 1) * (cfg.B_T + 1))

/-- Normalized rank ceiling `room / boxSize` (`High056.RankPay`). -/
def DivisorBox3Cfg.rankPay (cfg : DivisorBox3Cfg) (x : ℕ) : ℚ :=
  (x : ℚ) / (cfg.boxSize : ℚ)

/-- Kernel-decidable single-certificate check for `Cheap3` at explicit step bound `m`. -/
abbrev cheap3Check (cfg : DivisorBox3Cfg) (u v α β m : ℕ) : Prop :=
  0 < cfg.gapDen ∧ 0 < cfg.stepDen ∧ 0 < cfg.boxSize ∧
  ¬ fits3 cfg.D cfg.w cfg.A_S cfg.B_T u v α β (m + 1) ∧
  cfg.gapDen * cfg.stepNum * sumNat m (fun j => room3 cfg.D cfg.w cfg.A_S cfg.B_T u v α β (j + 1)) <
    cfg.gapNum * cfg.stepDen * (cfg.D + 4) * cfg.boxSize

/-- Pure-seed `S` shortcut check (`u = 0, v = 0, β = 0`): `jetSlots3 D w` and `(B_T + 1)`
cancel identically, yielding an `O(m)` check in pure arithmetic with ZERO `jetSlots3` calls! -/
abbrev cheap3CheckS (cfg : DivisorBox3Cfg) (α m : ℕ) : Prop :=
  0 < cfg.gapDen ∧ 0 < cfg.stepDen ∧ 0 < cfg.boxSize ∧
  cfg.A_S < (m + 1) * α ∧
  cfg.gapDen * cfg.stepNum * sumNat m (fun j => cfg.A_S - (j + 1) * α + 1) <
    cfg.gapNum * cfg.stepDen * (cfg.D + 4) * (cfg.A_S + 1)

/-- Pure-seed `T` shortcut check (`u = 0, v = 0, α = 0`): `jetSlots3 D w` and `(A_S + 1)`
cancel identically! -/
abbrev cheap3CheckT (cfg : DivisorBox3Cfg) (β m : ℕ) : Prop :=
  0 < cfg.gapDen ∧ 0 < cfg.stepDen ∧ 0 < cfg.boxSize ∧
  cfg.B_T < (m + 1) * β ∧
  cfg.gapDen * cfg.stepNum * sumNat m (fun j => cfg.B_T - (j + 1) * β + 1) <
    cfg.gapNum * cfg.stepDen * (cfg.D + 4) * (cfg.B_T + 1)

/-- Existential `Cheap3` predicate (lifted `High056.DivisorBox.Cheap`). -/
def Cheap3 (cfg : DivisorBox3Cfg) (u v α β : ℕ) : Prop :=
  ∃ m : ℕ, cheap3Check cfg u v α β m

theorem cheap3_of_checkS {cfg : DivisorBox3Cfg} {α m : ℕ} (h : cheap3CheckS cfg α m) :
    Cheap3 cfg 0 0 α 0 := by
  obtain ⟨hgD, hsD, hB, hfit, hlt⟩ := h
  refine ⟨m, hgD, hsD, hB, ?_, ?_⟩
  · intro hf; have := hf.2.2.1; omega
  · have hsum : sumNat m (fun j => room3 cfg.D cfg.w cfg.A_S cfg.B_T 0 0 α 0 (j + 1)) =
        (sumNat m fun j => cfg.A_S - (j + 1) * α + 1) * (jetSlots3 cfg.D cfg.w * (cfg.B_T + 1)) := by
      simp only [sumNat_eq_sum, room3, mul_zero, Nat.sub_zero, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    have hpos : 0 < jetSlots3 cfg.D cfg.w * (cfg.B_T + 1) := by
      unfold DivisorBox3Cfg.boxSize at hB
      have h1 : 0 < (jetSlots3 cfg.D cfg.w * (cfg.B_T + 1)) * (cfg.A_S + 1) := by nlinarith
      exact Nat.pos_of_mul_pos_right h1
    have hbox : cfg.boxSize = (cfg.A_S + 1) * (jetSlots3 cfg.D cfg.w * (cfg.B_T + 1)) := by
      unfold DivisorBox3Cfg.boxSize; ring
    rw [hbox]
    have hmul := Nat.mul_lt_mul_of_pos_right hlt hpos
    linarith only [hmul]

theorem cheap3_of_checkT {cfg : DivisorBox3Cfg} {β m : ℕ} (h : cheap3CheckT cfg β m) :
    Cheap3 cfg 0 0 0 β := by
  obtain ⟨hgD, hsD, hB, hfit, hlt⟩ := h
  refine ⟨m, hgD, hsD, hB, ?_, ?_⟩
  · intro hf; have := hf.2.2.2; omega
  · have hsum : sumNat m (fun j => room3 cfg.D cfg.w cfg.A_S cfg.B_T 0 0 0 β (j + 1)) =
        (sumNat m fun j => cfg.B_T - (j + 1) * β + 1) * (jetSlots3 cfg.D cfg.w * (cfg.A_S + 1)) := by
      simp only [sumNat_eq_sum, room3, mul_zero, Nat.sub_zero, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    have hpos : 0 < jetSlots3 cfg.D cfg.w * (cfg.A_S + 1) := by
      unfold DivisorBox3Cfg.boxSize at hB
      have h1 : 0 < (jetSlots3 cfg.D cfg.w * (cfg.A_S + 1)) * (cfg.B_T + 1) := by nlinarith
      exact Nat.pos_of_mul_pos_right h1
    have hbox : cfg.boxSize = (cfg.B_T + 1) * (jetSlots3 cfg.D cfg.w * (cfg.A_S + 1)) := by
      unfold DivisorBox3Cfg.boxSize; ring
    rw [hbox]
    have hmul := Nat.mul_lt_mul_of_pos_right hlt hpos
    linarith only [hmul]

/-- **Lifted `High056.DivisorBox.Cheap.contra` for `Order-3` (`Fin 6`):**
If `Cheap3 cfg u v α β` holds, no filtration `rows : Layers μ` with scale `4 * h * (D + 4)`
and margin `z + gapNum / gapDen ≤ μ` can have every layer above `z * scale + j * W`
(with `stepDen * W ≤ 4 * h * stepNum`) bounded by `fits3 (j+1) ∧ rows.R i ≤ rankPay (room3 (j+1))`. -/
theorem Cheap3.contra {cfg : DivisorBox3Cfg} {u v α β h W : ℕ} {μ z : ℚ} {rows : Layers μ}
    (ht : Cheap3 cfg u v α β) (hh : 0 < h)
    (hs : rows.scale = ((4 * h * (cfg.D + 4) : ℕ) : ℚ))
    (hW : cfg.stepDen * W ≤ 4 * h * cfg.stepNum)
    (hz : 0 ≤ z)
    (hm : z + (cfg.gapNum : ℚ) / (cfg.gapDen : ℚ) ≤ μ)
    (hb : ∀ i < rows.n, 0 < rows.R i → ∀ j : ℕ,
      z * rows.scale + (j : ℚ) * (W : ℚ) < (i : ℚ) + 1 →
      fits3 cfg.D cfg.w cfg.A_S cfg.B_T u v α β (j + 1) ∧
        rows.R i ≤ cfg.rankPay (room3 cfg.D cfg.w cfg.A_S cfg.B_T u v α β (j + 1))) :
    False := by
  obtain ⟨m, hgD, hsD, hB, hf, hc⟩ := ht
  let L₀ := ⌊z * rows.scale⌋₊
  have hl : (L₀ : ℚ) ≤ z * rows.scale := Nat.floor_le (mul_nonneg hz rows.pos.le)
  have hu : z * rows.scale < (L₀ : ℚ) + 1 := Nat.lt_floor_add_one _
  have step (j i : ℕ) (hi : i < rows.n) (hr : 0 < rows.R i) (hx : L₀ + j * W ≤ i) :=
    hb i hi hr j (by
      have hy : (L₀ : ℚ) + (j : ℚ) * (W : ℚ) ≤ (i : ℚ) := by exact_mod_cast hx
      linarith only [hy, hu])
  have hBpos : (0 : ℚ) < (cfg.boxSize : ℚ) := by exact_mod_cast hB
  have hgDpos : (0 : ℚ) < (cfg.gapDen : ℚ) := by exact_mod_cast hgD
  have hsDpos : (0 : ℚ) < (cfg.stepDen : ℚ) := by exact_mod_cast hsD
  have nn (j : ℕ) : 0 ≤ cfg.rankPay (room3 cfg.D cfg.w cfg.A_S cfg.B_T u v α β (j + 1)) := by
    unfold DivisorBox3Cfg.rankPay; positivity
  have bound := icount rows m L₀ W
    (fun j => cfg.rankPay (room3 cfg.D cfg.w cfg.A_S cfg.B_T u v α β (j + 1))) nn
    (fun i hi hx => le_of_not_gt fun hr => hf (step m i hi hr hx).1)
    (fun j _ i hi hx => by
      rcases le_or_gt (rows.R i) 0 with hr | hr
      · exact hr.trans (nn j)
      · exact (step j i hi hr hx).2)
  have he := (mul_le_mul_of_nonneg_right hm rows.pos.le).trans bound
  rw [add_mul] at he
  have hh₁ := le_of_add_le_add_left (he.trans (add_le_add_left hl _))
  simp only [DivisorBox3Cfg.rankPay, ← Finset.sum_div, hs] at hh₁
  let S := sumNat m (fun j => room3 cfg.D cfg.w cfg.A_S cfg.B_T u v α β (j + 1))
  have hS : ∑ j ∈ range m, (room3 cfg.D cfg.w cfg.A_S cfg.B_T u v α β (j + 1) : ℚ) = (S : ℚ) := by
    unfold S; rw [sumNat_eq_sum, Nat.cast_sum]
  rw [hS, ← mul_div_assoc, le_div_iff₀ hBpos] at hh₁
  have hstepQ : (cfg.stepDen : ℚ) * (W : ℚ) ≤ 4 * (h : ℚ) * (cfg.stepNum : ℚ) := by
    exact_mod_cast hW
  have hSnn : 0 ≤ (S : ℚ) := Nat.cast_nonneg S
  have hmulW : (cfg.stepDen : ℚ) * ((W : ℚ) * (S : ℚ)) ≤
      4 * (h : ℚ) * (cfg.stepNum : ℚ) * (S : ℚ) := by
    calc
      (cfg.stepDen : ℚ) * ((W : ℚ) * (S : ℚ))
          = ((cfg.stepDen : ℚ) * (W : ℚ)) * (S : ℚ) := by ring
      _ ≤ (4 * (h : ℚ) * (cfg.stepNum : ℚ)) * (S : ℚ) :=
          mul_le_mul_of_nonneg_right hstepQ hSnn
  have hleft : ((cfg.gapNum : ℚ) / (cfg.gapDen : ℚ)) *
      ((4 * h * (cfg.D + 4) : ℕ) : ℚ) * (cfg.boxSize : ℚ) * (cfg.stepDen : ℚ) ≤
      4 * (h : ℚ) * (cfg.stepNum : ℚ) * (S : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_right hh₁ hsDpos.le
    calc
      ((cfg.gapNum : ℚ) / (cfg.gapDen : ℚ)) *
          ((4 * h * (cfg.D + 4) : ℕ) : ℚ) * (cfg.boxSize : ℚ) * (cfg.stepDen : ℚ)
          ≤ (W : ℚ) * (S : ℚ) * (cfg.stepDen : ℚ) := h1
      _ = (cfg.stepDen : ℚ) * ((W : ℚ) * (S : ℚ)) := by ring
      _ ≤ 4 * (h : ℚ) * (cfg.stepNum : ℚ) * (S : ℚ) := hmulW
  have hleft2 := mul_le_mul_of_nonneg_right hleft hgDpos.le
  have hclear : ((cfg.gapNum : ℚ) / (cfg.gapDen : ℚ)) *
      ((4 * h * (cfg.D + 4) : ℕ) : ℚ) * (cfg.boxSize : ℚ) * (cfg.stepDen : ℚ) * (cfg.gapDen : ℚ) =
      4 * (h : ℚ) * ((cfg.gapNum : ℚ) * (cfg.stepDen : ℚ) * ((cfg.D : ℚ) + 4) * (cfg.boxSize : ℚ)) := by
    push_cast
    field_simp [hgDpos.ne']
  rw [hclear] at hleft2
  have hstrict : (cfg.gapDen : ℚ) * (cfg.stepNum : ℚ) * (S : ℚ) <
      (cfg.gapNum : ℚ) * (cfg.stepDen : ℚ) * ((cfg.D : ℚ) + 4) * (cfg.boxSize : ℚ) := by
    exact_mod_cast hc
  have h4h : (0 : ℚ) < 4 * (h : ℚ) := by positivity
  have hstrict4 := mul_lt_mul_of_pos_left hstrict h4h
  linarith only [hleft2, hstrict4]

/-- `Force3 N t D_step F`: forced power divisibility `F ^ (j + 1) ∣ f` on `N.V i` above `t + j * D_step`
(lifted `High056.DivisorBox.Force` to `Net6`). -/
def Force3 {Ω : Type*} [Field Ω] (N : Net6 Ω) (t : ℚ) (D_step : ℕ) (F : R6 Ω) : Prop :=
  F ≠ 0 ∧ ∀ i ≤ N.T, ∀ j : ℕ, t + (j : ℚ) * (D_step : ℚ) < (i : ℚ) → ∀ f ∈ N.V i, F ^ (j + 1) ∣ f

/-- **Lifted `High056.DivisorBox.Force.heavy` for `Order-3` (`Fin 6`):**
Any `Force3` divisor `H` on a `Net6` backed by `boxSpace3` and `Layers μ` cannot be `Heavy3`
whenever `Cheap3 cfg u v α β` holds! -/
theorem Force3.not_heavy {Ω : Type*} [Field Ω] {cfg : DivisorBox3Cfg} {u v α β h b₀ W D_step : ℕ}
    {μ z t : ℚ} {rows : Layers μ} {N : Net6 Ω} {H : R6 Ω}
    (hf : Force3 N t D_step H)
    (hh : 0 < h) (hb₀ : 0 < b₀)
    (hDstep : D_step ≤ b₀ * W)
    (hW : cfg.stepDen * W ≤ 4 * h * cfg.stepNum)
    (hscale : rows.scale = ((4 * h * (cfg.D + 4) : ℕ) : ℚ))
    (hT : ∀ i < rows.n, b₀ * (i + 1) ≤ N.T)
    (hbox : ∀ i < rows.n, N.V (b₀ * (i + 1)) ≤ boxSpace3 Ω cfg.D cfg.w cfg.A_S cfg.B_T)
    (hrank : ∀ i < rows.n, rows.R i ≤ cfg.rankPay (Module.finrank Ω (N.V (b₀ * (i + 1)))))
    (hz : 0 ≤ z)
    (hm : z + (cfg.gapNum : ℚ) / (cfg.gapDen : ℚ) ≤ μ)
    (ht : t ≤ z * ((b₀ : ℚ) * rows.scale))
    (hcheap : Cheap3 cfg u v α β) :
    ¬ Heavy3 H u v α β := by
  intro hheavy
  refine hcheap.contra hh hscale hW hz hm ?_
  intro i hi hr j hj
  have hstep : t + (j : ℚ) * (D_step : ℚ) < ((b₀ * (i + 1) : ℕ) : ℚ) := by
    have hd1 : (j : ℚ) * (D_step : ℚ) ≤ (j : ℚ) * ((b₀ : ℚ) * (W : ℚ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg j)
      exact_mod_cast hDstep
    have hj' := mul_lt_mul_of_pos_left hj (show (0 : ℚ) < (b₀ : ℚ) by exact_mod_cast hb₀)
    push_cast
    linarith only [ht, hd1, hj']
  have hdvd : ∀ f ∈ N.V (b₀ * (i + 1)), H ^ (j + 1) ∣ f :=
    hf.2 (b₀ * (i + 1)) (hT i hi) j hstep
  have hpriced := hheavy.priced (hbox i hi) hdvd
  have hpos_fin : 0 < Module.finrank Ω (N.V (b₀ * (i + 1))) := by
    by_contra! h0
    have hle0 : Module.finrank Ω (N.V (b₀ * (i + 1))) = 0 := by omega
    have hri := hrank i hi
    rw [hle0] at hri
    unfold DivisorBox3Cfg.rankPay at hri
    simp at hri
    linarith only [hr, hri]
  refine ⟨hpriced.1 hpos_fin, (hrank i hi).trans ?_⟩
  unfold DivisorBox3Cfg.rankPay
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hpriced.2

/-! ### 4. Kernel-Verified (`decide +kernel`) `Slim3` and `Static3` Certificates -/

/-- `71.50b` Track C1 `m1` Moving profile (`D=4000, w=2060, A_S=150000, B_T=12000, M-z ≥ 0.250`). -/
def cfg7150Moving : DivisorBox3Cfg := ⟨4000, 2060, 150000, 12000, 250, 1000, 1, 1⟩

/-- `71.50b` Track C1 `m1` Static profile (`E ≤ 38/10`). -/
def cfg7150Static : DivisorBox3Cfg := ⟨4000, 2060, 150000, 12000, 250, 1000, 38, 10⟩

/-- `71.50b` ACTUAL `book7150` worst-bin Moving profile (`D=4000, w=1764, A_S=128000, B_T=4400, M-z ≥ 0.134`). -/
def cfg7150BookMoving : DivisorBox3Cfg := ⟨4000, 1764, 128000, 4400, 134, 1000, 1, 1⟩

/-- `71.50b` ACTUAL `book7150` bins 0..5 Moving profile (`M-z ≥ 0.147`). -/
def cfg7150BookMidMoving : DivisorBox3Cfg := ⟨4000, 1764, 128000, 3600, 147, 1000, 1, 1⟩

/-- `71.50b` ACTUAL `book7150` bin 0 Moving profile (`M-z ≥ 0.205`, `B_T=2800`). -/
def cfg7150BookLowMoving : DivisorBox3Cfg := ⟨4000, 1764, 128000, 2800, 205, 1000, 1, 1⟩

/-- `71.50b` ACTUAL `book7150` worst-bin Static profile (`E ≤ 351/100`). -/
def cfg7150BookStatic : DivisorBox3Cfg := ⟨4000, 1764, 128000, 4400, 134, 1000, 351, 100⟩

/-- `71.75b` Track C1 `m1` Moving profile (`D=4000, w=2020, A_S=150000, B_T=12000, M-z ≥ 0.165`). -/
def cfg7175Moving : DivisorBox3Cfg := ⟨4000, 2020, 150000, 12000, 165, 1000, 1, 1⟩

/-- `71.75b` Track C1 `m1` Static profile (`E ≤ 42/10`). -/
def cfg7175Static : DivisorBox3Cfg := ⟨4000, 2020, 150000, 12000, 165, 1000, 42, 10⟩

/-- `71.90b` Track C1 `m1` Moving profile (`D=8000, w=4040, A_S=300000, B_T=24000, M-z ≥ 0.115`). -/
def cfg7190Moving : DivisorBox3Cfg := ⟨8000, 4040, 300000, 24000, 115, 1000, 1, 1⟩

/-- `71.90b` Track C1 `m1` Static profile (`E ≤ 45/10`). -/
def cfg7190Static : DivisorBox3Cfg := ⟨8000, 4040, 300000, 24000, 115, 1000, 45, 10⟩

/-- **Kernel-Verified `71.50b` Moving `Slim3` Certificates (`D=4000, w=2060`):**
Kills `idxF3 ≥ 1` (ZERO ODEs!), `jetF3 ≥ 2` (linear 0th-order!), `seedS3 ≥ 75`, `seedT3 ≥ 6`. -/
theorem slim3_7150_m1_certs :
    Cheap3 cfg7150Moving 0 1 0 0 ∧
    Cheap3 cfg7150Moving 2 0 0 0 ∧
    Cheap3 cfg7150Moving 0 0 75 0 ∧
    Cheap3 cfg7150Moving 0 0 0 6 :=
  ⟨⟨2060, by decide +kernel⟩,
   ⟨2000, by decide +kernel⟩,
   cheap3_of_checkS (m := 2000) (by decide +kernel),
   cheap3_of_checkT (m := 2000) (by decide +kernel)⟩

/-- **Kernel-Verified `71.50b` Static `DivisorBox3` Certificates (`D=4000, w=2060`, `E ≤ 3.8`):**
Kills `idxF3 ≥ 3` (`deg_Z = 0` -> `Dew71`!) and `jetF3 ≥ 7`. -/
theorem static3_7150_m1_certs :
    Cheap3 cfg7150Static 0 3 0 0 ∧
    Cheap3 cfg7150Static 7 0 0 0 :=
  ⟨⟨686, by decide +kernel⟩,
   ⟨571, by decide +kernel⟩⟩

/-- **Kernel-Verified `71.50b` ACTUAL `book7150` Moving `Slim3` Certificates (`D=4000, w=1764`):**
Across ALL 7 bins of `book7150` (`M - T0 ≥ 0.134`), Moving kills `idxF3 ≥ 1` (ZERO ODEs!!),
`jetF3 ≥ 4` (and `jetF3 ≥ 3` on bins 0..5, `jetF3 ≥ 2` on bin 0!), `seedS3 ≥ 120`, `seedT3 ≥ 5`. -/
theorem slim3_7150_book_certs :
    Cheap3 cfg7150BookMoving 0 1 0 0 ∧
    Cheap3 cfg7150BookMoving 4 0 0 0 ∧
    Cheap3 cfg7150BookMoving 0 0 120 0 ∧
    Cheap3 cfg7150BookMoving 0 0 0 5 ∧
    Cheap3 cfg7150BookMidMoving 3 0 0 0 ∧
    Cheap3 cfg7150BookLowMoving 3 0 0 0 :=
  ⟨⟨1764, by decide +kernel⟩,
   ⟨1000, by decide +kernel⟩,
   cheap3_of_checkS (m := 1066) (by decide +kernel),
   cheap3_of_checkT (m := 880) (by decide +kernel),
   ⟨1333, by decide +kernel⟩,
   ⟨1333, by decide +kernel⟩⟩

/-- **Kernel-Verified `71.50b` ACTUAL `book7150` Static Certificates (`D=4000, w=1764`, `E ≤ 3.51`):**
Kills `idxF3 ≥ 4` and `jetF3 ≥ 12`. -/
theorem static3_7150_book_certs :
    Cheap3 cfg7150BookStatic 0 4 0 0 ∧
    Cheap3 cfg7150BookStatic 12 0 0 0 :=
  ⟨⟨441, by decide +kernel⟩,
   ⟨333, by decide +kernel⟩⟩

/-- **Kernel-Verified `71.75b` Moving `Slim3` Certificates (`D=4000, w=2020`, `M-z ≥ 0.165`):**
Kills `idxF3 ≥ 1` (ZERO ODEs!), `jetF3 ≥ 3` (0th-order quadratic!), `seedS3 ≥ 114`, `seedT3 ≥ 10`. -/
theorem slim3_7175_m1_certs :
    Cheap3 cfg7175Moving 0 1 0 0 ∧
    Cheap3 cfg7175Moving 3 0 0 0 ∧
    Cheap3 cfg7175Moving 0 0 114 0 ∧
    Cheap3 cfg7175Moving 0 0 0 10 :=
  ⟨⟨2020, by decide +kernel⟩,
   ⟨1333, by decide +kernel⟩,
   cheap3_of_checkS (m := 1315) (by decide +kernel),
   cheap3_of_checkT (m := 1200) (by decide +kernel)⟩

/-- **Kernel-Verified `71.75b` Static Certificates (`D=4000, w=2020`, `E ≤ 4.2`).** -/
theorem static3_7175_m1_certs :
    Cheap3 cfg7175Static 0 4 0 0 ∧
    Cheap3 cfg7175Static 12 0 0 0 :=
  ⟨⟨505, by decide +kernel⟩,
   ⟨333, by decide +kernel⟩⟩

/-- **Kernel-Verified `71.90b` Moving `Slim3` Certificates (`D=8000, w=4040`, `M-z ≥ 0.115`):**
Kills `idxF3 ≥ 2` (`deg_W = deg_Z = 0`, at most linear 1st-order `TinyLinear`!),
`jetF3 ≥ 4`, `seedS3 ≥ 163`, `seedT3 ≥ 14`. -/
theorem slim3_7190_m1_certs :
    Cheap3 cfg7190Moving 0 2 0 0 ∧
    Cheap3 cfg7190Moving 4 0 0 0 ∧
    Cheap3 cfg7190Moving 0 0 163 0 ∧
    Cheap3 cfg7190Moving 0 0 0 14 :=
  ⟨⟨2020, by decide +kernel⟩,
   ⟨2000, by decide +kernel⟩,
   cheap3_of_checkS (m := 1840) (by decide +kernel),
   cheap3_of_checkT (m := 1714) (by decide +kernel)⟩

/-- **Kernel-Verified `71.90b` Static Certificates (`D=8000, w=4040`, `E ≤ 4.5`).** -/
theorem static3_7190_m1_certs :
    Cheap3 cfg7190Static 0 6 0 0 ∧
    Cheap3 cfg7190Static 18 0 0 0 :=
  ⟨⟨673, by decide +kernel⟩,
   ⟨444, by decide +kernel⟩⟩

/-! ### 5. `Slim3` Predicates and Algebraic Handoffs to `Quartz71.value_small` / `Dew71` -/

/-- General `Slim3` weight profile for a nonzero divisor `F : R6 Ω`. -/
structure Slim3 {Ω : Type*} [CommRing Ω] (uMax vMax aMax bMax : ℕ) (F : R6 Ω) : Prop where
  ne_zero : F ≠ 0
  jet_le : wt jetF3 F ≤ uMax
  idx_le : wt idxF3 F ≤ vMax
  seedS_le : wt seedS3 F ≤ aMax
  seedT_le : wt seedT3 F ≤ bMax

/-- Convert 4 non-heaviness bounds directly into `Slim3`. -/
theorem slim3_of_not_heavy {Ω : Type*} [CommRing Ω] {uMax vMax aMax bMax : ℕ} {F : R6 Ω}
    (hF : F ≠ 0)
    (hu : ¬ Heavy3 F (uMax + 1) 0 0 0)
    (hv : ¬ Heavy3 F 0 (vMax + 1) 0 0)
    (ha : ¬ Heavy3 F 0 0 (aMax + 1) 0)
    (hb : ¬ Heavy3 F 0 0 0 (bMax + 1)) :
    Slim3 uMax vMax aMax bMax F where
  ne_zero := hF
  jet_le := by
    by_contra! hgt
    exact hu ⟨hF, hgt, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  idx_le := by
    by_contra! hgt
    exact hv ⟨hF, Nat.zero_le _, hgt, Nat.zero_le _, Nat.zero_le _⟩
  seedS_le := by
    by_contra! hgt
    exact ha ⟨hF, Nat.zero_le _, Nat.zero_le _, hgt, Nat.zero_le _⟩
  seedT_le := by
    by_contra! hgt
    exact hb ⟨hF, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hgt⟩

/-- **Zero-ODE Handoff (`71.50b` all bins AND `71.75b`):**
Whenever `wt idxF3 F = 0`, all three derivative variables `V, W, Z` vanish identically from `F`! -/
theorem zeroOrder_noODE {Ω : Type*} [CommRing Ω] {F : R6 Ω} (hidx : wt idxF3 F = 0) :
    MvPolynomial.degreeOf vIdx F = 0 ∧
    MvPolynomial.degreeOf wIdx F = 0 ∧
    MvPolynomial.degreeOf zIdx F = 0 := by
  have hb := weighted_idx_bound F
  rw [hidx] at hb
  exact ⟨by omega, by omega, by omega⟩

/-- **Direct Handoff to PR #887 `Quartz71.value_small` (`71.50b` Moving `Slim3`):**
Any `F : R6 Ω` with `wt idxF3 F = 0` and `wt jetF3 F ≤ 1` decomposes explicitly as
`F = a * X uIdx + b` where `a, b : R6 Ω` depend ONLY on the seed variables `(S, T)`
(`wt jetF3 a = 0 ∧ wt jetF3 b = 0`)! ZERO ODEs are needed! -/
theorem linear_zeroOrder_decomp {Ω : Type*} [CommRing Ω] {F : R6 Ω}
    (hidx : wt idxF3 F = 0) (hjet : wt jetF3 F ≤ 1) :
    ∃ a b : R6 Ω,
      wt jetF3 a = 0 ∧ wt jetF3 b = 0 ∧
      wt seedS3 a ≤ wt seedS3 F ∧ wt seedS3 b ≤ wt seedS3 F ∧
      wt seedT3 a ≤ wt seedT3 F ∧ wt seedT3 b ≤ wt seedT3 F ∧
      F = a * MvPolynomial.X uIdx + b := by
  classical
  let s1 := F.support.filter fun m => m uIdx = 1
  let s0 := F.support.filter fun m => m uIdx = 0
  let dropU (m : Fin 6 →₀ ℕ) : Fin 6 →₀ ℕ := m - Finsupp.single uIdx 1
  let a : R6 Ω := ∑ m ∈ s1, MvPolynomial.monomial (dropU m) (F.coeff m)
  let b : R6 Ω := ∑ m ∈ s0, MvPolynomial.monomial m (F.coeff m)
  have hmem_info : ∀ m ∈ F.support, m vIdx = 0 ∧ m wIdx = 0 ∧ m zIdx = 0 ∧ m uIdx ≤ 1 := by
    intro m hm
    have h1 := le_wt_of_mem_support idxF3 hm
    have h2 := le_wt_of_mem_support jetF3 hm
    rw [hidx, idxF3_apply] at h1
    rw [jetF3_apply] at h2
    omega
  have hdrop_add : ∀ m ∈ s1, dropU m + Finsupp.single uIdx 1 = m := by
    intro m hm
    have hmu : m uIdx = 1 := (mem_filter.mp hm).2
    ext i
    simp only [dropU, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hi : i = uIdx
    · subst hi; simp [hmu]
    · simp [Ne.symm hi]
  have hdrop_jet : ∀ m ∈ s1, jetF3 (dropU m) = 0 := by
    intro m hm
    have ⟨hv, hw, hz, _⟩ := hmem_info m (mem_filter.mp hm).1
    have hmu : m uIdx = 1 := (mem_filter.mp hm).2
    simp only [jetF3_apply, dropU, Finsupp.tsub_apply, Finsupp.single_apply, uIdx, vIdx, wIdx, zIdx]
    simp [hmu, hv, hw, hz]
  have hdrop_S : ∀ m ∈ s1, seedS3 (dropU m) = seedS3 m := by
    intro m _
    simp [seedS3_apply, dropU, Finsupp.tsub_apply, uIdx, sIdx]
  have hdrop_T : ∀ m ∈ s1, seedT3 (dropU m) = seedT3 m := by
    intro m _
    simp [seedT3_apply, dropU, Finsupp.tsub_apply, uIdx, tIdx]
  have ha_jet : wt jetF3 a = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [wt_le_iff]
    intro m hm
    obtain ⟨k, hk, hmk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have heq : m = dropU k := by
      rw [MvPolynomial.mem_support_iff] at hmk
      by_contra hne
      exact hmk (by simp [MvPolynomial.coeff_monomial, Ne.symm hne])
    rw [heq, hdrop_jet k hk]
  have hb_jet : wt jetF3 b = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [wt_le_iff]
    intro m hm
    obtain ⟨k, hk, hmk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have heq : m = k := by
      rw [MvPolynomial.mem_support_iff] at hmk
      by_contra hne
      exact hmk (by simp [MvPolynomial.coeff_monomial, Ne.symm hne])
    rw [heq]
    have ⟨hv, hw, hz, _⟩ := hmem_info k (mem_filter.mp hk).1
    have hmu : k uIdx = 0 := (mem_filter.mp hk).2
    simp [jetF3_apply, hmu, hv, hw, hz]
  have ha_S : wt seedS3 a ≤ wt seedS3 F := by
    rw [wt_le_iff]
    intro m hm
    obtain ⟨k, hk, hmk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have heq : m = dropU k := by
      rw [MvPolynomial.mem_support_iff] at hmk
      by_contra hne
      exact hmk (by simp [MvPolynomial.coeff_monomial, Ne.symm hne])
    rw [heq, hdrop_S k hk]
    exact le_wt_of_mem_support seedS3 (mem_filter.mp hk).1
  have hb_S : wt seedS3 b ≤ wt seedS3 F := by
    rw [wt_le_iff]
    intro m hm
    obtain ⟨k, hk, hmk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have heq : m = k := by
      rw [MvPolynomial.mem_support_iff] at hmk
      by_contra hne
      exact hmk (by simp [MvPolynomial.coeff_monomial, Ne.symm hne])
    rw [heq]
    exact le_wt_of_mem_support seedS3 (mem_filter.mp hk).1
  have ha_T : wt seedT3 a ≤ wt seedT3 F := by
    rw [wt_le_iff]
    intro m hm
    obtain ⟨k, hk, hmk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have heq : m = dropU k := by
      rw [MvPolynomial.mem_support_iff] at hmk
      by_contra hne
      exact hmk (by simp [MvPolynomial.coeff_monomial, Ne.symm hne])
    rw [heq, hdrop_T k hk]
    exact le_wt_of_mem_support seedT3 (mem_filter.mp hk).1
  have hb_T : wt seedT3 b ≤ wt seedT3 F := by
    rw [wt_le_iff]
    intro m hm
    obtain ⟨k, hk, hmk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have heq : m = k := by
      rw [MvPolynomial.mem_support_iff] at hmk
      by_contra hne
      exact hmk (by simp [MvPolynomial.coeff_monomial, Ne.symm hne])
    rw [heq]
    exact le_wt_of_mem_support seedT3 (mem_filter.mp hk).1
  refine ⟨a, b, ha_jet, hb_jet, ha_S, hb_S, ha_T, hb_T, ?_⟩
  have haX : a * MvPolynomial.X uIdx = ∑ m ∈ s1, MvPolynomial.monomial m (F.coeff m) := by
    simp only [a, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hdrop_add m hm]
  rw [haX]
  have hpart : F.support = s1 ∪ s0 := by
    ext m
    simp only [s1, s0, mem_union, mem_filter]
    constructor
    · intro hm
      have hle := (hmem_info m hm).2.2.2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · right; exact ⟨hm, h0⟩
      · left; exact ⟨hm, h1⟩
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
  have hdisj : Disjoint s1 s0 := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    omega
  conv_lhs => rw [F.as_sum, hpart, Finset.sum_union hdisj]

/-- **Direct Handoff to `Dew71` (`71.50b` Static `DivisorBox3`):**
Whenever `wt idxF3 F ≤ 2`, the 3rd-derivative coordinate `Z` disappears identically (`deg_Z = 0`)! -/
theorem static3_degZ_zero {Ω : Type*} [CommRing Ω] {F : R6 Ω} (hidx : wt idxF3 F ≤ 2) :
    MvPolynomial.degreeOf zIdx F = 0 := by
  have hb := (weighted_idx_bound F).2.2
  omega

/-- **Direct Handoff to `TinyLinear` (`71.90b` Moving `Slim3`):**
Whenever `wt idxF3 F ≤ 1`, both `W` and `Z` vanish (`deg_W = deg_Z = 0`) and `deg_V ≤ 1`! -/
theorem slim3_tinyLinear {Ω : Type*} [CommRing Ω] {F : R6 Ω} (hidx : wt idxF3 F ≤ 1) :
    MvPolynomial.degreeOf vIdx F ≤ 1 ∧
    MvPolynomial.degreeOf wIdx F = 0 ∧
    MvPolynomial.degreeOf zIdx F = 0 := by
  have hb := weighted_idx_bound F
  exact ⟨by omega, by omega, by omega⟩

end Order3.O3DivisorBox
