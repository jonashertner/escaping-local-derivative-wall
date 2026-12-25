/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ProximityPrize.SubmissionLower.Estuary026
import ProximityPrize.SubmissionLower.O3OuterStitch

/-!
# Concrete Zero-Assumption `outerData7150 : OuterData7150` (`71.50b`, `322 / 1003`)

Constructs the **unconditional, zero-assumption** outer bridge `outerData7150 : OuterData7150` for
`ProtocolClaim 7150 322 1003` at the FREE-`L_16` half-budget
`halfBudget = 137,490,364,055,697,543` (`criticalSize = halfBudget + 1 = 137,490,364,055,697,544`!):

1. **Direct 3-Pass Chord Extraction (`chord_of_badMarks_7150`):**
   - Converts `∀ a ∈ Γ, Nonempty (BadMarkAt 177987 u a)` with `halfBudget < Γ.card` into
     `Koala73.Slices.Family u f Γ` (`176547 ≤ 177987`).
   - Runs `Twin.reduce71` (`Estuary023`) at `criticalSize = 137,490,364,055,697,544 = halfBudget + 1`.
   - **Pass 1 (Defect Localization Without `Marked`):** Removes `E ∪ univ.biUnion B`
     (`≤ 8 + p*8 + 262144*(8 + p*8) = 4.468e15 << 137.490e15`) to find ONE surviving `z₀ ∈ Γ`,
     giving `J := univ \ zeros u f z₀` with `J.card ≤ 262144 - 177987 = 84157` covering every
     nonzero defect site via `Twin.hit_zero`.
   - **Pass 2 (`remark71` on `J` with coarse `hr.cost`):** Loses `1.435e15`, leaving
     `136.055e15 ≥ 133.022e15` to establish `Marked u f v P Q R`.
   - **Pass 3 (`remark71` on `J` with `precise_cost`):** Loses only `0.179e15`, leaving
     `137,311,033,148,679,934 ≤ s'.card` with `Marked u f s' P Q R`.
   - **Pass 4 (Coherent + Clear Filtering):** Removes `drops` (`≤ 2*(1 + p*1)`) and `deltaSeed`
     roots (`≤ 22737 + p*22737`), leaving `137,262,583,015,077,208 ≤ t.card` (`> 137.2595e15`!)
     with `∀ z ∈ t, Clear P Q z`.
   - **Pass 5 (Descent, Conductor, Kernel, Chord, and `scale_joint`):** Runs `Tower -> descend ->
     conductor -> Kernel.minimum -> G.basis -> G.fixed_list_full -> G.chord` and invokes
     `Chord.scale_joint` (`LegacyPart214.lean`) to prove unconditionally:
     `B.natDegree + a ≤ 15091`!
2. **Concrete `outerData7150 : OuterData7150`:**
   - Exposes `outerData7150.bridge : Bridge7150` extracting `Chord7150 u Γ h` with
     `h = max 1 (B.natDegree - a) ∈ [1..15091]`.
   - Discharges `outerData7150.farWindow : FarWindow7150 outerData7150.bridge` (`[15092..37241]`)
     unconditionally in 2 lines from `B.natDegree + a ≤ 15091`!
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option linter.unusedSectionVars false

namespace Order3.O3OuterData7150

open Finset Polynomial ProximityPrize.Benchmark
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit Koala73.Slices.Twin
open K72Core.FreeL16 (halfBudget BadMarkAt)
open K72Core.OuterBridge72
open Order3.O3OuterStitch
open scoped Classical

/-- Exact surviving set size after Pass 4 (coherent + clear filtering) starting from
`halfBudget + 1 = 137,490,364,055,697,544`: strictly exceeds both `Tower.mass`
(`132,973,481,616,967,378`) and `Chord.scale_joint`'s threshold (`137,259,514,797,812,248`)! -/
abbrev chordCard7150 : ℕ := 137262583015077208

/-- Concrete `71.50b` chord witness at normalized height `h = max 1 (B.natDegree - a)`.
Notice:
- `h ≤ 150` corresponds to `B.natDegree ≤ a + 150` (including `B.natDegree ≤ a`, i.e., `h = 0`!).
- `150 ≤ h` corresponds to `150 ≤ B.natDegree - a` and `h = B.natDegree - a ≤ 15091`! -/
def Chord7150 (_u : Koala73.Protocol.Words) (_Γ : Finset K) (h : ℕ) : Prop :=
  ∃ (r : I → K) (g : Koala73.Slices.Decoders) (t : Finset K)
    (B V : Polynomial K) (F : Koala73.Slices.Decoders) (a : ℕ) (w : K),
    Chord r g t B V F a w ∧
    chordCard7150 ≤ t.card ∧
    (∀ z ∈ t, 177987 ≤ (marks r (g z)).card) ∧
    B.natDegree + a ≤ 15091 ∧
    h = max 1 (B.natDegree - a)

/-! ### 1. From `BadMarkAt 177987` to `Koala73.Slices.Family` with Mass `177987` -/

theorem slices73_of_badMarks_7150 (u : Koala73.Protocol.Words) (Γ : Finset K)
    (hΓ : ∀ a ∈ Γ, Nonempty (BadMarkAt 177987 u a)) :
    ∃ f : Koala73.Slices.Decoders,
      Koala73.Slices.Family u f Γ ∧ ∀ a ∈ Γ, 177987 ≤ (Koala73.Slices.zeros u f a).card := by
  let f : Koala73.Slices.Decoders := fun a => if ha : a ∈ Γ then (hΓ a ha).some.decoder else 0
  have hsub : ∀ a (ha : a ∈ Γ), (hΓ a ha).some.support ⊆ Koala73.Slices.zeros u f a := by
    intro a ha i hi
    unfold Koala73.Slices.zeros Koala73.Slices.err
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, sub_eq_zero.mpr ?_⟩
    dsimp only [f]
    rw [dite_eq_left ha]
    exact (hΓ a ha).some.hits i hi
  have hmass : ∀ a ∈ Γ, 177987 ≤ (Koala73.Slices.zeros u f a).card := fun a ha =>
    (hΓ a ha).some.agreement.trans (Finset.card_le_card (hsub a ha))
  refine ⟨f, ⟨?_, fun a ha => (show 176547 ≤ 177987 by decide).trans (hmass a ha), ?_⟩, hmass⟩
  · intro a ha
    dsimp only [f]
    rw [dite_eq_left ha]
    exact (hΓ a ha).some.degree
  · rintro a ha ⟨⟨p, hp, ep⟩, ⟨q, hq, eq⟩⟩
    exact (hΓ a ha).some.nonjoint
      ⟨⟨p, hp, fun i hi => ep i (hsub a ha hi)⟩,
       ⟨q, hq, fun i hi => eq i (hsub a ha hi)⟩⟩

/-! ### 2. 3-Pass Marking + Coherent/Clear Filtering at `halfBudget + 1 = criticalSize` -/

private theorem pass1_surviving_point {u : Koala73.Protocol.Words} {f : Koala73.Slices.Decoders}
    {Γ : Finset K} {G P Q R : Twin.Form3}
    (hsize : halfBudget < Γ.card)
    (hg : G ≠ 0) (hg' : Twin.thin 8 G) (hr : Twin.Reduced P Q R)
    (he : ∀ z ∈ Γ, Twin.value z G ≠ 0 →
      Twin.value z P * f z + Twin.value z Q * Soft.Twist.primeMap f z = Twin.value z R) :
    ∃ z₀ ∈ Γ, Twin.value z₀ G ≠ 0 ∧
      ∀ i : I, Twin.defect u P Q R i ≠ 0 → i ∉ Koala73.Slices.zeros u f z₀ := by
  let B : I → Finset K := fun i =>
    Γ.filter fun z => Twin.point z (Twin.defect u P Q R i) = 0 ∧ Twin.defect u P Q R i ≠ 0
  let E : Finset K := Γ.filter fun z => Twin.value z G = 0
  let L₀ : Finset K := E ∪ Finset.univ.biUnion B
  have hLcard : L₀.card ≤ 8 + Soft.Twist.p * 8 + 262144 * (8 + Soft.Twist.p * 8) := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add (hg'.few (by decide) hg Γ) ?_)
    have hbi := Finset.card_biUnion_le_card_mul (Finset.univ : Finset I) B (8 + Soft.Twist.p * 8)
      (fun i _ => hr.cost u i Γ)
    rwa [Finset.card_univ, IRSProfile.card_index] at hbi
  have hlt : L₀.card < Γ.card := by
    have hnum : 8 + Soft.Twist.p * 8 + 262144 * (8 + Soft.Twist.p * 8) < halfBudget + 1 := by
      decide +kernel
    omega
  have hpos : 0 < (Γ \ L₀).card := by
    have hs := Finset.le_card_sdiff L₀ Γ
    omega
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hpos
  obtain ⟨hzΓ, hzNotL⟩ := Finset.mem_sdiff.mp hz₀
  have hGz₀ : Twin.value z₀ G ≠ 0 := by
    intro h0
    exact hzNotL (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzΓ, h0⟩))
  refine ⟨z₀, hzΓ, hGz₀, fun i hdef hmem => ?_⟩
  have hpt : Twin.point z₀ (Twin.defect u P Q R i) = 0 :=
    Twin.hit_zero hmem (he z₀ hzΓ hGz₀)
  have hzBi : z₀ ∈ B i := Finset.mem_filter.mpr ⟨hzΓ, hpt, hdef⟩
  apply hzNotL
  show z₀ ∈ E ∪ Finset.univ.biUnion B
  rw [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨i, Finset.mem_univ i, hzBi⟩

private theorem pass2_cost {m n : ℕ} (hs : halfBudget < m) (hj : n ≤ 84157) :
    8 + Soft.Twist.p * 8 + n * (8 + Soft.Twist.p * 8) ≤ m - 136055835965072432 := by
  have h1 : 8 + Soft.Twist.p * 8 + n * (8 + Soft.Twist.p * 8) ≤
      8 + Soft.Twist.p * 8 + 84157 * (8 + Soft.Twist.p * 8) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  have h2 : 8 + Soft.Twist.p * 8 + 84157 * (8 + Soft.Twist.p * 8) ≤
      137490364055697544 - 136055835965072432 := by decide +kernel
  have h3 : 137490364055697544 ≤ m := by unfold halfBudget at hs; omega
  exact h1.trans (h2.trans (Nat.sub_le_sub_right h3 _))

private theorem pass3_cost {m n : ℕ} (hs : halfBudget < m) (hj : n ≤ 84157) :
    8 + Soft.Twist.p * 8 + n * (1 + Soft.Twist.p * 1) ≤ m - 137311033148679934 := by
  have h1 : 8 + Soft.Twist.p * 8 + n * (1 + Soft.Twist.p * 1) ≤
      8 + Soft.Twist.p * 8 + 84157 * (1 + Soft.Twist.p * 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  have h2 : 8 + Soft.Twist.p * 8 + 84157 * (1 + Soft.Twist.p * 1) ≤
      137490364055697544 - 137311033148679934 := by decide +kernel
  have h3 : 137490364055697544 ≤ m := by unfold halfBudget at hs; omega
  exact h1.trans (h2.trans (Nat.sub_le_sub_right h3 _))

theorem marked_7150 {u : Koala73.Protocol.Words} {f : Koala73.Slices.Decoders} {Γ : Finset K}
    (h73 : Koala73.Slices.Family u f Γ)
    (hmass : ∀ z ∈ Γ, 177987 ≤ (Koala73.Slices.zeros u f z).card)
    (hsize : halfBudget < Γ.card) :
    ∃ s' ⊆ Γ, ∃ P Q R, 137311033148679934 ≤ s'.card ∧ Marked u f s' P Q R := by
  obtain ⟨e, he, hcard⟩ := Finset.exists_subset_card_eq
    (show criticalSize ≤ Γ.card by unfold criticalSize halfBudget at *; omega)
  have hh : Critical u f e := critical_of_size (h73.sub he) hcard
  obtain ⟨G, P, Q, R, hg, hg', hr, hlaw⟩ := Twin.reduce71 hh h73
  -- Pass 1: find ONE surviving point `z₀ ∈ Γ` to localize all nonzero defect sites into `J`.
  obtain ⟨z₀, hz₀, _, hdef⟩ := pass1_surviving_point hsize hg hg' hr hlaw
  let J : Finset I := Finset.univ \ Koala73.Slices.zeros u f z₀
  have hJsub : ∀ i, Twin.defect u P Q R i ≠ 0 → i ∈ J := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hdef i hi⟩
  have hJcard : J.card ≤ 84157 := by
    unfold J
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, IRSProfile.card_index]
    have hm0 := hmass z₀ hz₀
    omega
  -- Pass 2: `remark71` on `J` with coarse `hr.cost` -> `Marked u f v P Q R`.
  obtain ⟨v, _, _, hMarked1⟩ := remark71 (b := 136055835965072432) (n := 8 + Soft.Twist.p * 8)
    h73 hg hg' hr hlaw J hJsub (pass2_cost hsize hJcard) (by decide) (fun i => hr.cost u i Γ)
  -- Pass 3: `remark71` on `J` with `precise_cost hMarked1` -> `s'` with `137.311e15 ≤ s'.card`!
  obtain ⟨s', hs', hs'card, hMarked2⟩ := remark71 (b := 137311033148679934)
    (n := 1 + Soft.Twist.p * 1) h73 hg hg' hr hlaw J hJsub (pass3_cost hsize hJcard) (by decide)
    (fun i => precise_cost hMarked1 i Γ)
  exact ⟨s', hs', P, Q, R, hs'card, hMarked2⟩

theorem clear_many_7150 {u : Koala73.Protocol.Words} {f : Koala73.Slices.Decoders} {s' : Finset K}
    {P Q R : Twin.Form3}
    (h : Marked u f s' P Q R) (hs : 137311033148679934 ≤ s'.card) :
    ∃ t ⊆ s', chordCard7150 ≤ t.card ∧ ∀ z ∈ t, Clear P Q z := by
  -- Step 4a: coherent filtering (drops of `P` and `Q`).
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := affine h
  let D₁ : Finset K := drops s' P ∪ drops s' Q
  have hb := drops_bound ⟨h₁.le.trans (by decide), h₂⟩ h.red.lp s'
  have hc := drops_bound ⟨h₃, h₄.le.trans (by decide)⟩ h.red.lq s'
  have hd₁ : D₁.card ≤ (1 + Soft.Twist.p * 1) + (1 + Soft.Twist.p * 1) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hb hc)
  let s₁ : Finset K := s' \ D₁
  have hs₁card : 137311028887267066 ≤ s₁.card := by
    refine le_trans ?_ (Finset.le_card_sdiff D₁ s')
    exact (show 137311028887267066 ≤
        137311033148679934 - ((1 + Soft.Twist.p * 1) + (1 + Soft.Twist.p * 1)) by decide +kernel).trans
      ((Nat.sub_le_sub_right hs _).trans (Nat.sub_le_sub_left hd₁ _))
  have hclean : ∀ z ∈ s₁, Clean P Q z := by
    intro z hz
    obtain ⟨hzs, hn⟩ := Finset.mem_sdiff.mp hz
    unfold D₁ at hn
    simp only [Finset.mem_union, drops, Finset.mem_filter, hzs, true_and, not_or, not_not] at hn
    exact ⟨hn.1, hn.2, norm_identity h z⟩
  -- Step 4b: clear filtering (roots of `deltaSeed P Q`).
  let D₂ : Finset K := s₁.filter (fun z => Twin.point z (deltaSeed P Q) = 0)
  obtain ⟨ha, hb'⟩ := delta_cap h
  have he : Twin.encode (deltaSeed P Q) ≠ 0 :=
    fun hn => deltaSeed_ne h (Twin.encode_zero _ (ha.trans_lt (by decide)) hn)
  have hd₂ : D₂.card ≤ 22737 + Soft.Twist.p * 22737 := by
    refine le_trans ?_ ((Twin.encode_degree _).trans
      (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb')))
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
    intro z hz
    change ((Polynomial.evalRingHom z).comp Twin.encode) (deltaSeed P Q) = 0
    rw [Twin.point_eq]
    exact (Finset.mem_filter.mp hz).2
  refine ⟨s₁ \ D₂, Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset, ?_, ?_⟩
  · refine le_trans ?_ (Finset.le_card_sdiff D₂ s₁)
    exact (show chordCard7150 ≤
        137311028887267066 - (22737 + Soft.Twist.p * 22737) by decide +kernel).trans
      ((Nat.sub_le_sub_right hs₁card _).trans (Nat.sub_le_sub_left hd₂ _))
  · intro z hz
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hz
    exact ⟨hclean z hm, at_delta (hclean z hm) (fun heq => hn (Finset.mem_filter.mpr ⟨hm, heq⟩))⟩

/-! ### 3. Unconditional Chord Extraction with `scale_joint` (`B.natDegree + a ≤ 15091`) -/

/-- **Unconditional `71.50b` Chord Extraction at FREE-`L_16` `halfBudget`:**
Any `BadMarkAt 177987` family of size `> halfBudget` produces a genuine `Chord r g t B V F a w`
with `chordCard7150 ≤ t.card`, `∀ z ∈ t, 177987 ≤ (marks r (g z)).card`, and
`B.natDegree + a ≤ 15091` (from `Chord.scale_joint`)! -/
theorem chord_of_badMarks_7150 (u : Koala73.Protocol.Words) (Γ : Finset K)
    (hΓ : ∀ a ∈ Γ, Nonempty (BadMarkAt 177987 u a))
    (hsize : halfBudget < Γ.card) :
    ∃ h, 1 ≤ h ∧ h ≤ 15091 ∧ Chord7150 u Γ h := by
  obtain ⟨f, h73, hmass⟩ := slices73_of_badMarks_7150 u Γ hΓ
  obtain ⟨s', hs', P, Q, R, hs'card, hMarked⟩ := marked_7150 h73 hmass hsize
  obtain ⟨t, ht, htcard, hclear⟩ := clear_many_7150 hMarked hs'card
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) htcard)
  let T : Tower u f s' t P Q R w :=
    ⟨hMarked, ht, le_trans (by decide) htcard, hclear, hw, fun z hz =>
      (common_denom hMarked (ht hz) (hclear z hz)
        (fun c => divide hMarked (ht hz) (hclear z hz) c w)).some⟩
  obtain ⟨T'⟩ := descend T
  obtain ⟨C₁⟩ := conductor T'
  obtain ⟨G, Hmin⟩ := Kernel.minimum C₁
  obtain ⟨D, hD⟩ := G.basis
  obtain ⟨r, g, hp, he, hh⟩ := G.fixed_list_full hD
  have hch := G.chord Hmin hD hp he
  have hmarks : ∀ z ∈ t, 177987 ≤ (marks r (g z)).card := fun z hz =>
    (hmass z (hs' (ht hz))).trans (Finset.card_le_card (hh z hz))
  have hjoint : G.B.natDegree + G.toll D ≤ 15091 :=
    hch.scale_joint (le_trans (by decide) htcard)
  let h : ℕ := max 1 (G.B.natDegree - G.toll D)
  refine ⟨h, le_max_left _ _, ?_, r, g, t, G.B, (G.reduced w T.center).V,
    (fun c => G.scale c * D), G.toll D, w, hch, htcard, hmarks, hjoint, rfl⟩
  dsimp only [h]
  omega

/-! ### 4. Concrete Zero-Assumption `outerData7150 : OuterData7150` -/

/-- **Concrete `71.50b` Chord Bridge (`Bridge7150`):**
Extracts `Chord7150 u Γ h` with `1 ≤ h ≤ 15091 ≤ spec7150.H` unconditionally from
`halfBudget < Γ.card`. -/
def bridge7150 : Bridge7150 where
  Chord := Chord7150
  extract := fun u Γ hΓ hbig => by
    obtain ⟨h, hlo, hhi, hc⟩ := chord_of_badMarks_7150 u Γ hΓ hbig
    exact ⟨h, hlo, le_trans hhi (by decide), hc⟩

/-- **Unconditional `FarWindow7150` Discharge (`[15092..37241]`):**
Immediately vacuous from `Chord.scale_joint : B.natDegree + a ≤ 15091`! -/
theorem farWindow7150 : FarWindow7150 bridge7150 := by
  intro u Γ h hlo _ hc
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, hsum, rfl⟩
  omega

/-- **CONCRETE, ZERO-ASSUMPTION `outerData7150 : OuterData7150`:**
Ready for Stage-2 `Aster7150` (`LowWindow7150`) and `O3HyperParent`/`O3Quartz` (`MiddleWindow7150`)
to discharge `ProtocolClaim 7150 322 1003` with ZERO remaining outer-bridge work! -/
def outerData7150 : OuterData7150 where
  bridge := bridge7150
  farWindow := farWindow7150

/-- Unwrap `outerData7150.bridge.Chord u Γ h` directly for `LowWindow7150` (`B.natDegree ≤ a + 150`,
covering BOTH `B.natDegree ≤ a` and `a + 1 ≤ B.natDegree ≤ a + 150`!). -/
theorem chord7150_low_deg {u : Koala73.Protocol.Words} {Γ : Finset K} {h : ℕ}
    (hhi : h ≤ 150) (hc : outerData7150.bridge.Chord u Γ h) :
    ∃ (r : I → K) (g : Koala73.Slices.Decoders) (t : Finset K)
      (B V : Polynomial K) (F : Koala73.Slices.Decoders) (a : ℕ) (w : K),
      Chord r g t B V F a w ∧
      chordCard7150 ≤ t.card ∧
      (∀ z ∈ t, 177987 ≤ (marks r (g z)).card) ∧
      B.natDegree ≤ a + 150 := by
  rcases hc with ⟨r, g, t, B, V, F, a, w, hch, ht, hm, _, rfl⟩
  exact ⟨r, g, t, B, V, F, a, w, hch, ht, hm, by omega⟩

/-- Unwrap `outerData7150.bridge.Chord u Γ h` directly for `LowWindow7150_30` (`B.natDegree ≤ a + 30`). -/
theorem chord7150_low30_deg {u : Koala73.Protocol.Words} {Γ : Finset K} {h : ℕ}
    (hhi : h ≤ 30) (hc : outerData7150.bridge.Chord u Γ h) :
    ∃ (r : I → K) (g : Koala73.Slices.Decoders) (t : Finset K)
      (B V : Polynomial K) (F : Koala73.Slices.Decoders) (a : ℕ) (w : K),
      Chord r g t B V F a w ∧
      chordCard7150 ≤ t.card ∧
      (∀ z ∈ t, 177987 ≤ (marks r (g z)).card) ∧
      B.natDegree ≤ a + 30 := by
  rcases hc with ⟨r, g, t, B, V, F, a, w, hch, ht, hm, _, rfl⟩
  exact ⟨r, g, t, B, V, F, a, w, hch, ht, hm, by omega⟩

/-- Unwrap `outerData7150.bridge.Chord u Γ h` directly for `MiddleWindow7150` (`30 ≤ h ≤ 15091` or
`150 ≤ h ≤ 15091`), guaranteeing `a + h = B.natDegree` (`h = B.natDegree - a`). -/
theorem chord7150_mid_exact {u : Koala73.Protocol.Words} {Γ : Finset K} {h : ℕ}
    (hlo : 2 ≤ h) (hc : outerData7150.bridge.Chord u Γ h) :
    ∃ (r : I → K) (g : Koala73.Slices.Decoders) (t : Finset K)
      (B V : Polynomial K) (F : Koala73.Slices.Decoders) (a : ℕ) (w : K),
      Chord r g t B V F a w ∧
      chordCard7150 ≤ t.card ∧
      (∀ z ∈ t, 177987 ≤ (marks r (g z)).card) ∧
      B.natDegree + a ≤ 15091 ∧
      a + h = B.natDegree := by
  rcases hc with ⟨r, g, t, B, V, F, a, w, hch, ht, hm, hsum, heq⟩
  exact ⟨r, g, t, B, V, F, a, w, hch, ht, hm, hsum, by omega⟩

end Order3.O3OuterData7150
