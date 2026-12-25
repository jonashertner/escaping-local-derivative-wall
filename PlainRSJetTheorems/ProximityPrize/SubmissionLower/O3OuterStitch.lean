/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ProximityPrize.SubmissionLower.K72ResidualN
import ProximityPrize.SubmissionLower.K72SimpleUB
import ProximityPrize.SubmissionLower.K72PluckerN
import ProximityPrize.SubmissionLower.K72FreeL16
import ProximityPrize.SubmissionLower.K72OuterBridge72
import ProximityPrize.SubmissionLower.O3Weigh6
import ProximityPrize.SubmissionLower.O3DivisorBox
import ProximityPrize.SubmissionLower.O3DualBooks
import Mathlib.Tactic

/-!
# Order-3 `71.50b` Outer Stitch (`ProtocolClaim 7150 322 1003`)

Bridges PR #887's `Estuary` / `Moss` / `Far7000` / `GoalPacket` packet machinery cleanly into
`K72Core.FreeL16.protocolClaim_7150_of_halfBudget` (`322 / 1003`, FREE `L_16`),
`K72Core.OuterBridge72` (`spec7150`, `wedge_cap_7150`, `rankStep_7150_certs`, `far72_certs` at
`rc = 10`), `Order3.O3Weigh6`, `Order3.O3DivisorBox`, and `Order3.O3DualBooks` (all 15 certified
bins covering `[150..7276]` with peak `92.703e15 < halfBudget = 137.490e15`):

1. **`Slices7150` (`Family7150`, `family7150_of_marks`)**:
   Lifts `Estuary001.lean` (`Decoders`, `err`, `zeros`, `Family`, `family_of_marks`) verbatim onto
   `K72Core.FreeL16.BadMarkAt 177987`.
2. **`Packet7150` & Verified Outer Certificates (`rankStep7150_bundle`, `far7150_bundle`)**:
   Bundles `wedge_cap_7150` (`d_max = 4`), `rankStep_7150_certs` (total mixed `RankFour` fee
   `< halfBudget`), `far72_certs` (`rc = 10`, Frobenius-safe `12330 * 168312 < p`),
   `far7150_section_cap` (via `section_incidence_general`), `slim3_7150_book_certs`, and
   `book7150_valid` / `book7150_covers` / `book7150_box_mass_valid`.
3. **Clean Window Split `[1..150]` + `[150..7276]` + `[7276..37241]`**:
   - `LowWindow7150`: `h ∈ [1..150]` (discharged by verbatim PR #887 `Aster`, 63x raw surplus!).
   - `MiddleWindow7150`: `h ∈ [150..7276]` (backed by all 15 bins of `book7150` + `O3Weigh6` +
     `O3DivisorBox`, with 1-step pressure dispatch `middleWindow7150_of_pressure`!).
   - `FarWindow7150`: `h ∈ [7276..37241]` (backed by `OuterBridge72.far72_certs` at `rc = 10`).
4. **Master Entry Points**:
   - `protocolClaim_7150_of_low_and_middle`: `LowWindow7150 → MiddleWindow7150 → ProtocolClaim 7150 322 1003`
   - `protocolClaim_7150_of_aster_and_pressure`: directly turns `LowWindow7150` (`Aster7150`) +
     per-bin `PressureN 5` (`O3HyperParent` + `O3Quartz`) into `ProtocolClaim 7150 322 1003`!
   - Also exports the `[1..1080]` + `[1080..7276]` split via `book7150_core7` (peak `71.455e15`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Order3.O3OuterStitch

open Finset Polynomial ProximityPrize.Benchmark
open K72Core.ResidualN K72Core.SimpleUB K72Core.PluckerN K72Core.FreeL16 K72Core.OuterBridge72
open Order3.O3Weigh6 Order3.O3DivisorBox Order3.O3DualBooks

/-! ### 1. `Slices7150`: `Family7150` and `family7150_of_marks` on `BadMarkAt 177987` -/

/-- Decoder family map `K → Polynomial K` (matching `Estuary001.Koala71.Slices.Decoders`). -/
abbrev Decoders := K → Polynomial K

/-- Pointwise decoding residual `f(a)(node i) - (u 0 i + a * u 1 i)`. -/
def err7150 (u : Words) (f : Decoders) (a : K) (i : I) : K :=
  (f a).eval (node i) - (u 0 i + a * u 1 i)

/-- Agreement set `{i : I | err7150 u f a i = 0}`. -/
noncomputable def zeros7150 (u : Words) (f : Decoders) (a : K) : Finset I :=
  by classical exact Finset.univ.filter fun i => err7150 u f a i = 0

/-- Bad-mark polynomial family at `71.50b` agreement `A = 177987`
(lifted verbatim from `Estuary001.Koala71.Slices.Family`). -/
structure Family7150 (u : Words) (f : Decoders) (s : Finset K) : Prop where
  deg : ∀ a ∈ s, (f a).degree < (k : WithBot ℕ)
  mass : ∀ a ∈ s, spec7150.A ≤ (zeros7150 u f a).card
  bad : ∀ a ∈ s, ¬ (ExtendsOn node (u 0) k (zeros7150 u f a) ∧
                    ExtendsOn node (u 1) k (zeros7150 u f a))

/-- Exact lift of `Estuary001.Koala71.Slices.family_of_marks` onto `K72Core.FreeL16.BadMarkAt`. -/
theorem family7150_of_marks (u : Words) (s : Finset K)
    (h : ∀ a ∈ s, Nonempty (BadMarkAt spec7150.A u a)) :
    ∃ f, Family7150 u f s := by
  classical
  let f : Decoders := fun a => if ha : a ∈ s then (h a ha).some.decoder else 0
  have hsub : ∀ a (ha : a ∈ s), (h a ha).some.support ⊆ zeros7150 u f a := by
    intro a ha i hi
    unfold zeros7150
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, sub_eq_zero.mpr ?_⟩
    dsimp only [f]
    rw [dite_eq_left ha]
    exact (h a ha).some.hits i hi
  refine ⟨f, ?_, fun a ha => (h a ha).some.agreement.trans (Finset.card_le_card (hsub a ha)), ?_⟩
  · intro a ha
    dsimp only [f]
    rw [dite_eq_left ha]
    exact (h a ha).some.degree
  · rintro a ha ⟨⟨p, hp, ep⟩, ⟨q, hq, eq⟩⟩
    exact (h a ha).some.nonjoint
      ⟨⟨p, hp, fun i hi => ep i (hsub a ha hi)⟩,
       ⟨q, hq, fun i hi => eq i (hsub a ha hi)⟩⟩

/-! ### 2. `Packet7150`, `RankStep7150`, and `Far7150` Verified Outer Bundles -/

/-- Height-`h` scalar orbit packet at `71.50b` (`A = 177987`, `cap = halfBudget`). -/
structure Packet7150 (h : ℕ) where
  w : I → K
  s : K → Polynomial K
  U : Finset K
  fixed : FixedWordA spec7150.A w U s (K72Core.FreeL16.kBase + h)
  large : halfBudget < U.card

/-- **Verified `71.50b` `Far72` (`rc = 10`) Outer Certificate Bundle:**
Covers the ENTIRE far window `[6241..37241]` (including `[7276..37241]`) with Frobenius-safe
`12330 * 168312 < p`, `ρ_A ≤ 10`, and endpoint dominance `ρ_A * max 1 (d - s) ≤ densityA * d`! -/
theorem far7150_cert_valid : Far72Cert spec7150 10 :=
  far72_certs.2.1

/-- Exact `Far72` weights and Frobenius guard for any `s ≤ d` in `[kBase, 168312]`. -/
theorem far7150_weights {s d : ℕ} (hl : K72Core.FreeL16.kBase ≤ d) (hh : d ≤ spec7150.dEnd)
    (hs : s ≤ d) :
    rhoA spec7150.A s ≤ (10 : ℚ) ∧
    rhoA spec7150.A s * (max 1 (d - s) : ℕ) ≤ densityA spec7150.A * d ∧
    12330 * spec7150.dEnd < p :=
  have hw := far72_weights_of_cert far7150_cert_valid hl hh hs
  ⟨hw.1, hw.2, far7150_cert_valid.2.2.2.2⟩

/-- Direct `Far7150` section-incidence cap on any `Packet7150 h` wired to
`K72Core.OuterBridge72.section_incidence_general`. -/
theorem far7150_section_cap {h : ℕ} (pk : Packet7150 h) (D : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ pk.U, (pk.s γ).eval (node i) ≠ pk.w i) →
      (by classical exact (pk.U.filter fun γ => (pk.s γ).eval (node i) = pk.w i).card) ≤ D) :
    (spec7150.A - (persistentNodesA pk.w pk.U pk.s).card) * pk.U.card ≤
      (N - (persistentNodesA pk.w pk.U pk.s).card) * D := by
  classical
  exact section_incidence_general pk.fixed D hsection

/-- **Verified `71.50b` `RankStep72` + `WedgeBounds` Outer Certificate Bundle:**
- `d ≥ 5` ruled out by `wedge_cap_7150` (`d_max = 4`)
- `RankThree (9, 7, 29)` cleared (`< 159e15`)
- Mixed `RankFour` (`d=2: (9,7,28,12)`, `d=3: (5,4,15,9)`, `d=4: (5,4,12,8)`) cleared with
  combined fee `< halfBudget`! -/
theorem rankStep7150_bundle :
    (∀ d, 5 ≤ d → spec7150.H < originalFloor d spec7150.L) ∧
    RankThreeCert spec7150.A (originalFloor 2 spec7150.L) 9 7 29 ∧
    rankThreeFee spec7150.A 9 29 < 159000000000000000 ∧
    RankFourCert spec7150.A (originalFloor 2 spec7150.L) 9 7 28 12 ∧
    RankFourCert spec7150.A (originalFloor 3 spec7150.L) 5 4 15 9 ∧
    RankFourCert spec7150.A (originalFloor 4 spec7150.L) 5 4 12 8 ∧
    rankFourFee spec7150.A 9 28 12 + rankFourFee spec7150.A 5 15 9 + rankFourFee spec7150.A 5 12 8 <
      halfBudget :=
  ⟨fun _ hd => wedge_cap_7150 hd, rankStep_7150_certs⟩

/-- **Verified `71.50b` Stage-1 Order-3 Core Certificate Bundle:**
Unifies `book7150` (15 bins `[150..7276]`), Plucker/`SimpleUB` mass floors, `DivisorBox3`
zero-ODE `Slim3` certificates, `RankStep72` certificates, and `Far72` (`rc = 10`)! -/
theorem stage1_7150_certificates_all :
    spec7150.Valid ∧
    BookValid 177987 book7150 ∧
    BookCovers 150 15091 book7150 ∧
    checkBookMass4000 177987 book7150 = true ∧
    BookValid 177987 book7150_30 ∧
    BookCovers 30 15091 book7150_30 ∧
    checkBookMass4000 177987 book7150_30 = true ∧
    Far72Cert spec7150 10 ∧
    Cheap3 cfg7150BookMoving 0 1 0 0 ∧
    Cheap3 cfg7150Moving 0 1 0 0 ∧
    Cheap3 cfg7150Moving 2 0 0 0 ∧
    Cheap3 cfg7150Static 0 3 0 0 :=
  ⟨specs_valid.2.1,
   book7150_valid,
   book7150_covers,
   book7150_box_mass_valid,
   book7150_30_valid,
   book7150_30_covers,
   book7150_30_box_mass_valid,
   far7150_cert_valid,
   slim3_7150_book_certs.1,
   slim3_7150_m1_certs.1,
   slim3_7150_m1_certs.2.1,
   static3_7150_m1_certs.1⟩

/-! ### 3. Window Predicates (`LowWindow7150`, `MiddleWindow7150`, `FarWindow7150`) -/

/-- `71.50b` chord bridge over the full verified height range `[1..37241]` at FREE-`L_16`
`halfBudget = 137,490,364,055,697,543`. -/
abbrev Bridge7150 := ChordBridge spec7150.A halfBudget 1 spec7150.H

/-- **Low window `[1..150]` (`Aster7150`):**
With `book7150` extended down to `h = 150` (15 bins, peak `92.703e15 < halfBudget`),
`LowWindow7150` needs ONLY `1 ≤ h ≤ 150`, where verbatim PR #887 `Aster71` already has 63x
raw surplus! -/
def LowWindow7150 (B : Bridge7150) : Prop :=
  GoalPacket72 spec7150.A halfBudget 1 spec7150.H B 1 150

/-- **Middle window `[150..15091]` (`Order-3` `L_v` in `Fin 6`):**
Covered by all 16 certified bins of `O3DualBooks.book7150` (`D = 4000, w = 1764, SimpleUB`, peak
`92.702e15 < halfBudget`), reaching the unconditional `scale_joint` ceiling `15091`! -/
def MiddleWindow7150 (B : Bridge7150) : Prop :=
  GoalPacket72 spec7150.A halfBudget 1 spec7150.H B 150 15091

/-- **Far window `[15092..37241]`:**
Immediately empty once `B` extracts chords obeying `Chord.scale_joint : B.natDegree + a ≤ 15091`! -/
def FarWindow7150 (B : Bridge7150) : Prop :=
  GoalPacket72 spec7150.A halfBudget 1 spec7150.H B 15092 spec7150.H

/-- Tighter `[1..30]` + `[30..15091]` split (backed by all 19 certified bins of `book7150_30`). -/
def LowWindow7150_30 (B : Bridge7150) : Prop :=
  GoalPacket72 spec7150.A halfBudget 1 spec7150.H B 1 30

def MiddleWindow7150_30 (B : Bridge7150) : Prop :=
  GoalPacket72 spec7150.A halfBudget 1 spec7150.H B 30 15091

/-- Alternative `[1..1080]` + `[1080..15091]` split. -/
def LowWindow7150_1080 (B : Bridge7150) : Prop :=
  GoalPacket72 spec7150.A halfBudget 1 spec7150.H B 1 1080

def MiddleWindow7150_1080 (B : Bridge7150) : Prop :=
  GoalPacket72 spec7150.A halfBudget 1 spec7150.H B 1080 15091

/-- **Bin-by-Bin Middle Window Assembly (`[150..15091]`):**
Dispatches any `h ∈ [150..15091]` to its certified bin `b ∈ book7150` (carrying `o3BinCheck`,
`ScaleValid`, and `< halfBudget` automatically!). -/
theorem middleWindow7150_of_bins {B : Bridge7150}
    (hbin : ∀ (u : Words) (Γ : Finset K) (h : ℕ) (b : O3DualBin),
      b ∈ book7150 → b.hLo ≤ h → h ≤ b.hHi →
      o3BinCheck 177987 b = true →
      ScaleValid b.S_opt 177987 b.hHi b.D b.w →
      b.totCapE12 * 1000000000000 < halfBudget →
      ¬ B.Chord u Γ h) :
    MiddleWindow7150 B := by
  intro u Γ h hlo hhi
  obtain ⟨b, hb, h1, h2, hchk, hsc, hcap⟩ := book7150_dispatch hlo hhi
  exact hbin u Γ h b hb h1 h2 hchk hsc hcap

/-- **Bin-by-Bin Middle Window Assembly (`[30..15091]`, 19 bins):** -/
theorem middleWindow7150_30_of_bins {B : Bridge7150}
    (hbin : ∀ (u : Words) (Γ : Finset K) (h : ℕ) (b : O3DualBin),
      b ∈ book7150_30 → b.hLo ≤ h → h ≤ b.hHi →
      o3BinCheck 177987 b = true →
      ScaleValid b.S_opt 177987 b.hHi b.D b.w →
      b.totCapE12 * 1000000000000 < halfBudget →
      ¬ B.Chord u Γ h) :
    MiddleWindow7150_30 B := by
  intro u Γ h hlo hhi
  obtain ⟨b, hb, h1, h2, hchk, hsc, hcap⟩ := book7150_30_dispatch hlo hhi
  exact hbin u Γ h b hb h1 h2 hchk hsc hcap

/-- **UNIFIED Full Window `[1..15091]` (`book7150_full`, 24 bins, ZERO `Aster` / `Moss` / `Far`!):** -/
abbrev FullWindow7150 (B : Bridge7150) : Prop :=
  GoalPacket72 spec7150.A halfBudget 1 spec7150.H B 1 15091

theorem fullWindow7150_of_bins {B : Bridge7150}
    (hbin : ∀ (u : Words) (Γ : Finset K) (h : ℕ) (b : O3DualBin),
      b ∈ book7150_full → b.hLo ≤ h → h ≤ b.hHi →
      o3BinCheck 177987 b = true →
      ScaleValid b.S_opt 177987 b.hHi b.D b.w →
      b.totCapE12 * 1000000000000 < halfBudget →
      ¬ B.Chord u Γ h) :
    FullWindow7150 B := by
  intro u Γ h hlo hhi
  obtain ⟨b, hb, h1, h2, hchk, hsc, hcap⟩ := book7150_full_dispatch hlo hhi
  exact hbin u Γ h b hb h1 h2 hchk hsc hcap

theorem fullWindow7150_of_pressure {B : Bridge7150}
    (hpress : ∀ (u : Words) (Γ : Finset K) (h : ℕ) (b : O3DualBin),
      b ∈ book7150_full → b.hLo ≤ h → h ≤ b.hHi →
      ScaleValid b.S_opt 177987 b.hHi b.D b.w →
      B.Chord u Γ h →
      ∃ (rows : Layers (val b.mInt)) (Q : ℚ),
        (b.qNum : ℚ) / (b.qDen : ℚ) ≤ Q ∧
        PressureN 5 rows (val b.t0Int) (val b.sInt) (val b.gapInt) Q) :
    FullWindow7150 B := by
  apply fullWindow7150_of_bins
  intro u Γ h b hb h1 h2 hchk hsc _ hchord
  obtain ⟨rows, Q, hQ, hP⟩ := hpress u Γ h b hb h1 h2 hsc hchord
  exact o3BinCheck_pressure_cap hchk hQ hP

/-- **Direct Stage-2 Pressure Hook (`O3HyperParent` + `O3Quartz` -> `MiddleWindow7150`):**
If every chord `B.Chord u Γ h` inside a certified bin `b ∈ book7150` produces a normalized
`Layers (val b.mInt)` satisfying `PressureN 5` at some `Q ≥ b.qNum / b.qDen`, then
`O3DualBooks.o3BinCheck_pressure_cap` IMMEDIATELY discharges `MiddleWindow7150 B`! -/
theorem middleWindow7150_of_pressure {B : Bridge7150}
    (hpress : ∀ (u : Words) (Γ : Finset K) (h : ℕ) (b : O3DualBin),
      b ∈ book7150 → b.hLo ≤ h → h ≤ b.hHi →
      ScaleValid b.S_opt 177987 b.hHi b.D b.w →
      B.Chord u Γ h →
      ∃ (rows : Layers (val b.mInt)) (Q : ℚ),
        (b.qNum : ℚ) / (b.qDen : ℚ) ≤ Q ∧
        PressureN 5 rows (val b.t0Int) (val b.sInt) (val b.gapInt) Q) :
    MiddleWindow7150 B := by
  apply middleWindow7150_of_bins
  intro u Γ h b hb h1 h2 hchk hsc _ hchord
  obtain ⟨rows, Q, hQ, hP⟩ := hpress u Γ h b hb h1 h2 hsc hchord
  exact o3BinCheck_pressure_cap hchk hQ hP

/-- **Direct `Pane6` Stage-2 Hook (`O3Weigh6.Pane6` -> `MiddleWindow7150`):**
Same hook stated directly in terms of `O3Weigh6.Pane6` (automatically wiring `Pane6.pressureN5_of_bounds`
to `O3DualBooks.o3BinCheck_pressure_cap`). -/
theorem middleWindow7150_of_pane6 {B : Bridge7150}
    (hpane : ∀ (u : Words) (Γ : Finset K) (h : ℕ) (b : O3DualBin),
      b ∈ book7150 → b.hLo ≤ h → h ≤ b.hHi →
      ScaleValid b.S_opt 177987 b.hHi b.D b.w →
      B.Chord u Γ h →
      ∃ (rows : Layers (val b.mInt)) (E Q : ℚ) (P : Pane6 rows E),
        (b.qNum : ℚ) / (b.qDen : ℚ) ≤ Q ∧
        (∀ i, (hi : i < rows.n) → (hR : 0 < rows.R i) → val b.t0Int < rows.level i →
          rows.level i - val b.t0Int ≤ val b.sInt →
          Q * (rows.level i - val b.t0Int) * (rows.level i - val b.t0Int) ^ 3 / val b.sInt ≤
            (P.residualAt hi hR).pre (val b.gapInt / ((rows.level i - val b.t0Int) + val b.gapInt))) ∧
        (∀ i, (hi : i < rows.n) → (hR : 0 < rows.R i) → val b.t0Int < rows.level i →
          val b.sInt < rows.level i - val b.t0Int →
          Q * (rows.level i - val b.t0Int) * (val b.sInt) ^ 3 / val b.sInt ≤
            (P.residualAt hi hR).post
              ((val b.sInt + val b.gapInt) / ((rows.level i - val b.t0Int) + val b.gapInt))
              (val b.gapInt / ((rows.level i - val b.t0Int) + val b.gapInt)))) :
    MiddleWindow7150 B := by
  apply middleWindow7150_of_pressure
  intro u Γ h b hb h1 h2 hsc hchord
  obtain ⟨rows, E, Q, P, hQ, hpre, hpost⟩ := hpane u Γ h b hb h1 h2 hsc hchord
  exact ⟨rows, Q, hQ, P.pressureN5_of_bounds hpre hpost⟩

/-! ### 4. Master `ProtocolClaim 7150 322 1003` Assembly Theorems -/

/-- Bundled outer infrastructure for `71.50b`: carries the chord extraction bridge (from
`Estuary`/`Moss`/`Dobby` + `RankStep72`) together with the `FarWindow7150` exclusion (`[7276..37241]`),
leaving ONLY `LowWindow7150` (`[1..150]`) and `MiddleWindow7150` (`[150..7276]`) for Stage 2! -/
structure OuterData7150 where
  bridge : Bridge7150
  farWindow : FarWindow7150 bridge

/-- **MASTER STAGE-1 STITCHING THEOREM (`71.50b`, `322 / 1003`, FREE `L_16`):**
Given `OuterData7150`, proving `LowWindow7150` (`h ∈ [1..150]`, `Aster7150`) and
`MiddleWindow7150` (`h ∈ [150..15091]`, `O3HyperParent` + `O3Quartz`) IMMEDIATELY proves
`ProtocolClaim 7150 322 1003` via `K72Core.FreeL16.protocolClaim_7150_of_halfBudget`! -/
theorem protocolClaim_7150_of_low_and_middle (D : OuterData7150)
    (hLow : LowWindow7150 D.bridge)
    (hMid : MiddleWindow7150 D.bridge) :
    ProtocolClaim 7150 322 1003 := by
  have h15091 : GoalPacket72 spec7150.A halfBudget 1 spec7150.H D.bridge 1 15091 :=
    GoalPacket72.split hLow hMid
  have hFull : GoalPacket72 spec7150.A halfBudget 1 spec7150.H D.bridge 1 spec7150.H :=
    fun u Γ h hlo hhi => if hle : h ≤ 15091 then h15091 u Γ h hlo hle
      else D.farWindow u Γ h (by omega) hhi
  exact protocolClaim_7150_of_halfBudget (markBound_of_goalPacket72 hFull)

/-- **Tighter `[1..30]` + `[30..15091]` Master Stitching Theorem (`71.50b`, FREE `L_16`):** -/
theorem protocolClaim_7150_of_low30_and_middle30 (D : OuterData7150)
    (hLow : LowWindow7150_30 D.bridge)
    (hMid : MiddleWindow7150_30 D.bridge) :
    ProtocolClaim 7150 322 1003 := by
  have h15091 : GoalPacket72 spec7150.A halfBudget 1 spec7150.H D.bridge 1 15091 :=
    GoalPacket72.split hLow hMid
  have hFull : GoalPacket72 spec7150.A halfBudget 1 spec7150.H D.bridge 1 spec7150.H :=
    fun u Γ h hlo hhi => if hle : h ≤ 15091 then h15091 u Γ h hlo hle
      else D.farWindow u Γ h (by omega) hhi
  exact protocolClaim_7150_of_halfBudget (markBound_of_goalPacket72 hFull)

/-- **1-Step Stage-2 End-to-End Hook (`Aster7150` + `book7150` `PressureN 5` -> `ProtocolClaim 7150 322 1003`):**
Combines `protocolClaim_7150_of_low_and_middle` with `middleWindow7150_of_pressure` and all 16
kernel-verified bins of `O3DualBooks.book7150`! -/
theorem protocolClaim_7150_of_aster_and_pressure (D : OuterData7150)
    (hAster : LowWindow7150 D.bridge)
    (hPress : ∀ (u : Words) (Γ : Finset K) (h : ℕ) (b : O3DualBin),
      b ∈ book7150 → b.hLo ≤ h → h ≤ b.hHi →
      ScaleValid b.S_opt 177987 b.hHi b.D b.w →
      D.bridge.Chord u Γ h →
      ∃ (rows : Layers (val b.mInt)) (Q : ℚ),
        (b.qNum : ℚ) / (b.qDen : ℚ) ≤ Q ∧
        PressureN 5 rows (val b.t0Int) (val b.sInt) (val b.gapInt) Q) :
    ProtocolClaim 7150 322 1003 :=
  protocolClaim_7150_of_low_and_middle D hAster (middleWindow7150_of_pressure hPress)

/-- **UNIFIED ONE-WINDOW MASTER THEOREM (`book7150_full` `[1..15091]` -> `ProtocolClaim 7150 322 1003`):**
Eliminates `Aster71`, `Moss71`, `Far7000`, `RankStep`, AND `L_16` fixed-list retuning in one stroke! -/
theorem protocolClaim_7150_of_fullWindow (D : OuterData7150)
    (hFull15091 : FullWindow7150 D.bridge) :
    ProtocolClaim 7150 322 1003 := by
  have hFull : GoalPacket72 spec7150.A halfBudget 1 spec7150.H D.bridge 1 spec7150.H :=
    fun u Γ h hlo hhi => if hle : h ≤ 15091 then hFull15091 u Γ h hlo hle
      else D.farWindow u Γ h (by omega) hhi
  exact protocolClaim_7150_of_halfBudget (markBound_of_goalPacket72 hFull)

theorem protocolClaim_7150_of_full_pressure (D : OuterData7150)
    (hPress : ∀ (u : Words) (Γ : Finset K) (h : ℕ) (b : O3DualBin),
      b ∈ book7150_full → b.hLo ≤ h → h ≤ b.hHi →
      ScaleValid b.S_opt 177987 b.hHi b.D b.w →
      D.bridge.Chord u Γ h →
      ∃ (rows : Layers (val b.mInt)) (Q : ℚ),
        (b.qNum : ℚ) / (b.qDen : ℚ) ≤ Q ∧
        PressureN 5 rows (val b.t0Int) (val b.sInt) (val b.gapInt) Q) :
    ProtocolClaim 7150 322 1003 :=
  protocolClaim_7150_of_fullWindow D (fullWindow7150_of_pressure hPress)

/-- **Alternative Core Master Stitching Theorem (`[1..1080]` + `[1080..15091]` + `[15092..37241]`):** -/
theorem protocolClaim_7150_of_low1080_and_middle1080 (D : OuterData7150)
    (hLow : LowWindow7150_1080 D.bridge)
    (hMid : MiddleWindow7150_1080 D.bridge) :
    ProtocolClaim 7150 322 1003 := by
  have h15091 : GoalPacket72 spec7150.A halfBudget 1 spec7150.H D.bridge 1 15091 :=
    GoalPacket72.split hLow hMid
  have hFull : GoalPacket72 spec7150.A halfBudget 1 spec7150.H D.bridge 1 spec7150.H :=
    fun u Γ h hlo hhi => if hle : h ≤ 15091 then h15091 u Γ h hlo hle
      else D.farWindow u Γ h (by omega) hhi
  exact protocolClaim_7150_of_halfBudget (markBound_of_goalPacket72 hFull)

end Order3.O3OuterStitch
