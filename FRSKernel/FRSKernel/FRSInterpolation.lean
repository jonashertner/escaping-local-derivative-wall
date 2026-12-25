/-
  FRSKernel/FRSInterpolation.lean
  Pure-kernel Lean 4.36.0 machine-checked proofs for Shift-Chain Folded Reed-Solomon (`FRS_{s,omega}`)
  over ANY commutative field `KField K` (ZERO `char(K) > k` assumption: holds identically for prime
  fields `KoalaBear`/`Goldilocks` AND characteristic-2 binary fields `BF64`/`BF128`!):
    1. `frs_curve_interpolation_exists`: Existence of nonzero constant-operator interpolation polynomial
       `Q(Z; X, Y_1, ..., Y_t) = A_0(Z, X) + sum_{i=1}^t A_i(X) Y_i` with nonzero Y-part `(A_1,...,A_t) ≠ 0`.
    2. `frs_agreeing_satisfies_recurrence`: Every agreeing codeword `f_r` satisfies the coefficient-level
       linear recurrence `A_0(r, X) + sum_{i=1}^t A_i(X) f_r(omega^{i-1} X) = 0`.
    3. `frs_subspace_decomposition`: Exact lower-triangular kernel bound `m = |Z_B| ≤ t - 1` and explicit
       Z-independent linearly independent basis `H : Fin m → Fin k → K` + degree-≤d curve `F0`,
       covering BOTH early-divisibility obstruction (`|G| ≤ d`) and full affine subspace containment.
    4. `fri_coset_kernel_blowup`: Formal separation theorem proving why FRI coset grouping (`zeta^s = 1`)
       has kernel dimension `≥ k / s`, whereas shift-chain `FRS_{s,omega}` (`ord(omega) ≥ k`) locks `dim ≤ t - 1`.
-/

import FRSKernel.Algebra

namespace FRSKernel

section FRSDefinition

variable {K : Type} [KField K]

/-- Shift-Chain Folded Reed-Solomon code `FRS_{s, omega}(anchors, k)` over ANY field `K`.
    Notice: ZERO characteristic restriction (`char(K) = 2` is fully permitted!).
    Requires only pairwise distinct evaluation points `omega^i * anchors j` and `ord(omega) ≥ k`. -/
structure FRSCode (K : Type) [KField K] where
  M : Nat
  s : Nat
  k : Nat
  hM_pos : 1 ≤ M
  hs_pos : 1 ≤ s
  hk_pos : 1 ≤ k
  omega : K
  homega_ne : omega ≠ KField.zero
  anchors : Fin M → K
  hanchors_ne : ∀ j : Fin M, anchors j ≠ KField.zero
  hpts_distinct : ∀ (j₁ j₂ : Fin M) (i₁ i₂ : Fin s),
    KField.mul (KField.kpow omega i₁.val) (anchors j₁) =
    KField.mul (KField.kpow omega i₂.val) (anchors j₂) →
    j₁ = j₂ ∧ i₁ = i₂
  homega_order : ∀ (a b : Fin k), a ≠ b →
    KField.kpow omega a.val ≠ KField.kpow omega b.val

/-- Evaluation point `(j, i)` of `FRS_{s, omega}`: `omega^i * anchors j`. -/
def frsPoint (C : FRSCode K) (j : Fin C.M) (i : Fin C.s) : K :=
  KField.mul (KField.kpow C.omega i.val) (C.anchors j)

/-- Encode polynomial `f : Fin C.k → K` (degree `< k`) as an `FRS_{s, omega}` codeword in `(K^s)^M`. -/
def frsEncode (C : FRSCode K) (f : Fin C.k → K) (j : Fin C.M) (i : Fin C.s) : K :=
  evalPolyLt f (frsPoint C j i)

/-- Exact block agreement predicate: `f` agrees with received word `y` on all `s` entries of block `j`. -/
def blockAgrees (C : FRSCode K) (f : Fin C.k → K) (y : Fin C.M → Fin C.s → K) (j : Fin C.M) : Prop :=
  ∀ i : Fin C.s, frsEncode C f j i = y j i

/-- Evaluate a degree-`≤ d` curve of received words `u : Fin (d + 1) → Fin M → Fin s → K` at `r : K`. -/
def evalCurveWord {M s d : Nat} (u : Fin (d + 1) → Fin M → Fin s → K) (r : K) : Fin M → Fin s → K :=
  fun j i => evalPoly (fun l => u l j i) r

/-- Evaluate a degree-`≤ d` curve of polynomials `F : Fin (d + 1) → Fin k → K` at `r : K`. -/
def evalCurvePoly {k d : Nat} (F : Fin (d + 1) → Fin k → K) (r : K) : Fin k → K :=
  fun idx => evalPoly (fun l => F l idx) r

theorem frsEncode_evalCurvePoly (C : FRSCode K) {d : Nat} (F : Fin (d + 1) → Fin C.k → K)
    (r : K) (j : Fin C.M) (i : Fin C.s) :
    frsEncode C (evalCurvePoly F r) j i = evalPoly (fun l => frsEncode C (F l) j i) r := by
  unfold frsEncode evalCurvePoly evalPolyLt evalPoly
  have h1 : finSum (fun idx : Fin C.k =>
      KField.mul (finSum (fun l : Fin (d + 1) => KField.mul (F l idx) (KField.kpow r l.val)))
        (KField.kpow (frsPoint C j i) idx.val)) =
      finSum (fun idx : Fin C.k =>
        finSum (fun l : Fin (d + 1) =>
          KField.mul (KField.mul (F l idx) (KField.kpow (frsPoint C j i) idx.val)) (KField.kpow r l.val))) := by
    apply finSum_congr; intro idx
    rw [← finSum_mul_right]
    apply finSum_congr; intro l
    rw [KField.mul_assoc, KField.mul_comm (KField.kpow r l.val), ← KField.mul_assoc]
  rw [h1, finSum_comm]
  apply finSum_congr; intro l
  rw [finSum_mul_right]

theorem frsEncode_add (C : FRSCode K) (f g : Fin C.k → K) (j : Fin C.M) (i : Fin C.s) :
    frsEncode C (fun idx => KField.add (f idx) (g idx)) j i =
      KField.add (frsEncode C f j i) (frsEncode C g j i) := by
  unfold frsEncode evalPolyLt
  rw [← finSum_add]
  apply finSum_congr; intro idx; exact KField.right_distrib _ _ _

theorem frsEncode_smul (C : FRSCode K) (c : K) (f : Fin C.k → K) (j : Fin C.M) (i : Fin C.s) :
    frsEncode C (fun idx => KField.mul c (f idx)) j i =
      KField.mul c (frsEncode C f j i) := by
  unfold frsEncode evalPolyLt
  rw [← finSum_mul_left]
  apply finSum_congr; intro idx; exact KField.mul_assoc _ _ _

theorem frsEncode_linComb (C : FRSCode K) {m : Nat} (c : Fin m → K) (H : Fin m → Fin C.k → K)
    (j : Fin C.M) (i : Fin C.s) :
    frsEncode C (fun idx => finSum (fun ν => KField.mul (c ν) (H ν idx))) j i =
      finSum (fun ν => KField.mul (c ν) (frsEncode C (H ν) j i)) := by
  unfold frsEncode evalPolyLt
  have h1 : finSum (fun idx : Fin C.k =>
      KField.mul (finSum (fun ν : Fin m => KField.mul (c ν) (H ν idx)))
        (KField.kpow (frsPoint C j i) idx.val)) =
      finSum (fun idx : Fin C.k =>
        finSum (fun ν : Fin m =>
          KField.mul (c ν) (KField.mul (H ν idx) (KField.kpow (frsPoint C j i) idx.val)))) := by
    apply finSum_congr; intro idx
    rw [← finSum_mul_right]
    apply finSum_congr; intro ν
    rw [KField.mul_assoc]
  rw [h1, finSum_comm]
  apply finSum_congr; intro ν
  rw [finSum_mul_left]

end FRSDefinition

-- =============================================================================
-- 1. Helper Lemmas on Distinct Evaluation Point Lists
-- =============================================================================

section DistinctLists

variable {K : Type} [KField K]

/-- Map a nodup list of blocks `S` and window width `W ≤ s` to `S.length * W` distinct evaluation points. -/
def windowPoints (C : FRSCode K) (W : Nat) (hW : W ≤ C.s) (S : List (Fin C.M)) : List K :=
  S.flatMap (fun j => (List.finRange W).map (fun w => frsPoint C j ⟨w.val, Nat.lt_of_lt_of_le w.isLt hW⟩))

theorem windowPoints_length (C : FRSCode K) (W : Nat) (hW : W ≤ C.s) (S : List (Fin C.M)) :
    (windowPoints C W hW S).length = S.length * W := by
  induction S with
  | nil => simp [windowPoints]
  | cons j rest ih =>
    unfold windowPoints at *
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, List.length_cons]
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem mem_windowPoints (C : FRSCode K) (W : Nat) (hW : W ≤ C.s) (S : List (Fin C.M)) (x : K) :
    x ∈ windowPoints C W hW S ↔
      ∃ j ∈ S, ∃ w : Fin W, frsPoint C j ⟨w.val, Nat.lt_of_lt_of_le w.isLt hW⟩ = x := by
  unfold windowPoints
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]

-- Pure-Init `List.Nodup` helper lemmas (ZERO Mathlib dependency!)
private theorem list_nodup_map {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have h := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hfb⟩ := hmem
    have heq := hinj b a hfb
    subst heq
    exact h.1 hb

private theorem list_nodup_filter {α : Type} (p : α → Bool) {l : List α} (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have h := List.nodup_cons.mp hnd
    rw [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ite_false]; exact ih h.2
    · simp only [ite_true, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

private theorem list_nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a rest ih =>
    have h := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hm : a ∈ rest := by rw [heq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
        exact h.1 hm
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hm : a ∈ rest := by rw [← heq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
        exact h.1 hm
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih h.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem windowPoints_nodup (C : FRSCode K) (W : Nat) (hW : W ≤ C.s)
    (S : List (Fin C.M)) (hS : S.Nodup) : (windowPoints C W hW S).Nodup := by
  induction S with
  | nil => simp [windowPoints]
  | cons j rest ih =>
    have hnd := List.nodup_cons.mp hS
    unfold windowPoints
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨?_, ih hnd.2, ?_⟩
    · apply list_nodup_map _ (List.nodup_finRange W)
      intro w₁ w₂ heq
      have h := C.hpts_distinct j j ⟨w₁.val, Nat.lt_of_lt_of_le w₁.isLt hW⟩
                  ⟨w₂.val, Nat.lt_of_lt_of_le w₂.isLt hW⟩ heq
      exact Fin.ext (by simpa using congrArg Fin.val h.2)
    · intro x hx1 y hy2 hxy
      subst hxy
      simp only [List.mem_map, List.mem_finRange, true_and] at hx1
      obtain ⟨w₁, hw₁⟩ := hx1
      rw [← hw₁] at hy2
      have hmem := (mem_windowPoints C W hW rest _).mp hy2
      obtain ⟨j₂, hj₂, w₂, heq⟩ := hmem
      have h := C.hpts_distinct j₂ j ⟨w₂.val, Nat.lt_of_lt_of_le w₂.isLt hW⟩
                  ⟨w₁.val, Nat.lt_of_lt_of_le w₁.isLt hW⟩ heq
      have hjEq : j₂ = j := h.1
      rw [hjEq] at hj₂
      exact hnd.1 hj₂

end DistinctLists

-- =============================================================================
-- 2. Constant-Operator Interpolation Existence (`Theorem 1`)
-- =============================================================================

section Interpolation

variable {K : Type} [KField K]

/-- Coefficient-level action of the homogeneous shift operator
    `(L_A f)(X) = sum_{i < t} A_i(X) * f(omega^i * X)` at monomial `X^e` (`e < D + k`). -/
def shiftOpCoeff (C : FRSCode K) {t D : Nat}
    (Ai : Fin t → Fin (D + 1) → K) (f : Fin C.k → K) (e : Nat) : K :=
  finSum (fun idx : Fin C.k =>
    if idx.val ≤ e ∧ e - idx.val ≤ D then
      KField.mul (f idx)
        (finSum (fun i : Fin t =>
          if h : e - idx.val < D + 1 then
            KField.mul (Ai i ⟨e - idx.val, h⟩) (KField.kpow C.omega (i.val * idx.val))
          else KField.zero))
    else KField.zero)

/-- Exact polynomial evaluation identity: evaluating the coefficient vector
    `e ↦ A0_r(e) + shiftOpCoeff Ai f e` (`e < D + k`) at any `x : K` equals
    `A0_r(x) + sum_{i < t} Ai_i(x) * f(omega^i * x)`! -/
theorem evalPolyLt_recurrence (C : FRSCode K) {t D : Nat}
    (A0r : Fin (D + C.k) → K) (Ai : Fin t → Fin (D + 1) → K) (f : Fin C.k → K) (x : K) :
    evalPolyLt (fun e : Fin (D + C.k) => KField.add (A0r e) (shiftOpCoeff C Ai f e.val)) x =
      KField.add (evalPolyLt A0r x)
        (finSum (fun i : Fin t =>
          KField.mul (evalPoly (Ai i) x) (evalPolyLt f (KField.mul (KField.kpow C.omega i.val) x)))) := by
  unfold evalPolyLt
  have hsplit : finSum (fun e : Fin (D + C.k) =>
      KField.mul (KField.add (A0r e) (shiftOpCoeff C Ai f e.val)) (KField.kpow x e.val)) =
      KField.add
        (finSum (fun e : Fin (D + C.k) => KField.mul (A0r e) (KField.kpow x e.val)))
        (finSum (fun e : Fin (D + C.k) => KField.mul (shiftOpCoeff C Ai f e.val) (KField.kpow x e.val))) := by
    rw [← finSum_add]
    apply finSum_congr; intro e; exact KField.right_distrib _ _ _
  rw [hsplit]
  congr 1
  -- Expand LHS second term: sum_{e < D+k} sum_{idx < k} ... and swap sums!
  have hlhs : finSum (fun e : Fin (D + C.k) => KField.mul (shiftOpCoeff C Ai f e.val) (KField.kpow x e.val)) =
      finSum (fun idx : Fin C.k =>
        finSum (fun i : Fin t =>
          finSum (fun m : Fin (D + 1) =>
            KField.mul
              (KField.mul (Ai i m) (KField.kpow x m.val))
              (KField.mul (f idx) (KField.kpow (KField.mul (KField.kpow C.omega i.val) x) idx.val))))) := by
    -- First pull `x^e` into `shiftOpCoeff` and swap `e` and `idx`
    have h1 : finSum (fun e : Fin (D + C.k) => KField.mul (shiftOpCoeff C Ai f e.val) (KField.kpow x e.val)) =
        finSum (fun idx : Fin C.k =>
          finSum (fun e : Fin (D + C.k) =>
            if idx.val ≤ e.val ∧ e.val - idx.val ≤ D then
              KField.mul
                (KField.mul (f idx)
                  (finSum (fun i : Fin t =>
                    if h : e.val - idx.val < D + 1 then
                      KField.mul (Ai i ⟨e.val - idx.val, h⟩) (KField.kpow C.omega (i.val * idx.val))
                    else KField.zero)))
                (KField.kpow x e.val)
            else KField.zero)) := by
      rw [← finSum_comm]
      apply finSum_congr; intro e
      unfold shiftOpCoeff
      rw [← finSum_mul_right]
      apply finSum_congr; intro idx
      split
      · rfl
      · exact KField.zero_mul _
    rw [h1]
    apply finSum_congr; intro idx
    -- Re-index `e = m + idx` (`m : Fin (D + 1)`) using `finSum_single`!
    have hreindex : finSum (fun e : Fin (D + C.k) =>
        if idx.val ≤ e.val ∧ e.val - idx.val ≤ D then
          KField.mul
            (KField.mul (f idx)
              (finSum (fun i : Fin t =>
                if h : e.val - idx.val < D + 1 then
                  KField.mul (Ai i ⟨e.val - idx.val, h⟩) (KField.kpow C.omega (i.val * idx.val))
                else KField.zero)))
            (KField.kpow x e.val)
        else KField.zero) =
        finSum (fun m : Fin (D + 1) =>
          KField.mul
            (KField.mul (f idx)
              (finSum (fun i : Fin t =>
                KField.mul (Ai i m) (KField.kpow C.omega (i.val * idx.val)))))
            (KField.kpow x (m.val + idx.val))) := by
      -- Express each `e`-term as sum over `m : Fin (D + 1)` with Kronecker `e.val = m.val + idx.val`
      have hkron : ∀ e : Fin (D + C.k),
          (if idx.val ≤ e.val ∧ e.val - idx.val ≤ D then
            KField.mul
              (KField.mul (f idx)
                (finSum (fun i : Fin t =>
                  if h : e.val - idx.val < D + 1 then
                    KField.mul (Ai i ⟨e.val - idx.val, h⟩) (KField.kpow C.omega (i.val * idx.val))
                  else KField.zero)))
              (KField.kpow x e.val)
          else KField.zero) =
          finSum (fun m : Fin (D + 1) =>
            if m.val + idx.val = e.val then
              KField.mul
                (KField.mul (f idx)
                  (finSum (fun i : Fin t =>
                    KField.mul (Ai i m) (KField.kpow C.omega (i.val * idx.val)))))
                (KField.kpow x (m.val + idx.val))
            else KField.zero) := by
        intro e
        by_cases hc : idx.val ≤ e.val ∧ e.val - idx.val ≤ D
        · simp only [hc.1, hc.2, and_self, ite_true]
          let m0 : Fin (D + 1) := ⟨e.val - idx.val, Nat.lt_succ_of_le hc.2⟩
          have hm0_eq : m0.val + idx.val = e.val := Nat.sub_add_cancel hc.1
          rw [finSum_congr (g := fun m : Fin (D + 1) =>
              if m = m0 then
                KField.mul
                  (KField.mul (f idx)
                    (finSum (fun i : Fin t =>
                      KField.mul (Ai i m0) (KField.kpow C.omega (i.val * idx.val)))))
                  (KField.kpow x e.val)
              else KField.zero)]
          · rw [finSum_single]
            congr 1; congr 1
            apply finSum_congr; intro i
            have hlt : e.val - idx.val < D + 1 := Nat.lt_succ_of_le hc.2
            simp [hlt, m0]
          · intro m
            have hiff : m.val + idx.val = e.val ↔ m = m0 := by
              constructor
              · intro he; exact Fin.ext (by simp [m0]; omega)
              · intro he; rw [he]; exact hm0_eq
            by_cases hm : m = m0
            · subst hm; simp [hm0_eq]
            · simp [hm, show m.val + idx.val ≠ e.val from fun h => hm (hiff.mp h)]
        · simp only [hc, ite_false]
          symm
          rw [finSum_congr (g := fun _ => KField.zero)]
          · exact finSum_zero (D + 1)
          · intro m
            have hne : m.val + idx.val ≠ e.val := by
              intro he
              apply hc
              exact ⟨by omega, by have := m.isLt; omega⟩
            simp [hne]
      rw [finSum_congr hkron, finSum_comm]
      apply finSum_congr; intro m
      let e0 : Fin (D + C.k) := ⟨m.val + idx.val, by have := m.isLt; have := idx.isLt; omega⟩
      rw [finSum_congr (g := fun e : Fin (D + C.k) =>
          if e = e0 then
            KField.mul
              (KField.mul (f idx)
                (finSum (fun i : Fin t =>
                  KField.mul (Ai i m) (KField.kpow C.omega (i.val * idx.val)))))
              (KField.kpow x (m.val + idx.val))
          else KField.zero)]
      · exact finSum_single e0 _
      · intro e
        have hiff : m.val + idx.val = e.val ↔ e = e0 := by
          constructor
          · intro he; exact Fin.ext (by simp [e0, he])
          · intro he; rw [he]
        by_cases he : e = e0
        · subst he; simp [e0]
        · simp [he, show m.val + idx.val ≠ e.val from fun h => he (hiff.mp h)]
    rw [hreindex]
    -- Now distribute over `i : Fin t` and swap `m` and `i`!
    have hdist : finSum (fun m : Fin (D + 1) =>
        KField.mul
          (KField.mul (f idx)
            (finSum (fun i : Fin t =>
              KField.mul (Ai i m) (KField.kpow C.omega (i.val * idx.val)))))
          (KField.kpow x (m.val + idx.val))) =
        finSum (fun m : Fin (D + 1) =>
          finSum (fun i : Fin t =>
            KField.mul
              (KField.mul (Ai i m) (KField.kpow x m.val))
              (KField.mul (f idx) (KField.kpow (KField.mul (KField.kpow C.omega i.val) x) idx.val)))) := by
      apply finSum_congr; intro m
      rw [← finSum_mul_left, ← finSum_mul_right]
      apply finSum_congr; intro i
      rw [KField.kpow_add, KField.mul_kpow, ← KField.kpow_mul]
      -- Commutative-associative rearrangement of 4 factors:
      -- (f idx * (Ai i m * w^(i*idx))) * (x^m * x^idx) = (Ai i m * x^m) * (f idx * (w^(i*idx) * x^idx))
      have ha : KField.mul (KField.mul (f idx) (KField.mul (Ai i m) (KField.kpow C.omega (i.val * idx.val))))
                  (KField.mul (KField.kpow x m.val) (KField.kpow x idx.val)) =
                KField.mul (KField.mul (Ai i m) (KField.kpow x m.val))
                  (KField.mul (f idx) (KField.mul (KField.kpow C.omega (i.val * idx.val)) (KField.kpow x idx.val))) := by
        -- Pure AC rearrangement of 5 factors: `(f * (a * w)) * (xm * xk) = (a * xm) * (f * (w * xk))`
        have s1 : KField.mul (f idx) (KField.mul (Ai i m) (KField.kpow C.omega (i.val * idx.val))) =
                  KField.mul (Ai i m) (KField.mul (f idx) (KField.kpow C.omega (i.val * idx.val))) := by
          rw [← KField.mul_assoc, KField.mul_comm (f idx) (Ai i m), KField.mul_assoc]
        rw [s1, KField.mul_assoc (Ai i m)]
        rw [KField.mul_assoc (Ai i m)]
        congr 1
        rw [← KField.mul_assoc (KField.mul (f idx) (KField.kpow C.omega (i.val * idx.val))),
            KField.mul_comm (KField.mul (f idx) (KField.kpow C.omega (i.val * idx.val))) (KField.kpow x m.val),
            KField.mul_assoc (KField.kpow x m.val), KField.mul_assoc (f idx)]
      exact ha
    rw [hdist, finSum_comm]
  rw [hlhs, finSum_comm]
  apply finSum_congr; intro i
  unfold evalPoly
  rw [← finSum_mul_right]
  rw [finSum_comm]
  apply finSum_congr; intro m
  rw [← finSum_mul_left]

/-- **THEOREM 1 (FRS CONSTANT-OPERATOR INTERPOLATION EXISTENCE: PURE-KERNEL, ANY FIELD `K`):**
    For any `1 ≤ t ≤ s`, curve degree `d ≥ 0`, received words `u : Fin (d+1) → Fin M → Fin s → K`,
    and integer `D` satisfying:
      - `(d + 1) * M * (s - t + 1) < (d + 1) * (D + k) + t * (D + 1)` (underdetermined linear system),
      - `D + k ≤ M * (s - t + 1)` (rules out `A_1 = ... = A_t = 0`),
    there exist `A0 : Fin (d + 1) → Fin (D + k) → K` and `Ai : Fin t → Fin (D + 1) → K` such that:
      (1) The Y-part is NONZERO: `∃ i e, Ai i e ≠ 0`, AND
      (2) For ALL `l : Fin (d+1)`, `j : Fin M`, `w : Fin (s - t + 1)`:
          `A0_l(x_{j,w}) + sum_{i < t} Ai_i(x_{j,w}) * u_l(j, w + i) = 0`. -/
theorem frs_curve_interpolation_exists (C : FRSCode K) {t d D : Nat}
    (ht_pos : 1 ≤ t) (ht_le : t ≤ C.s)
    (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (hunder : (d + 1) * C.M * (C.s - t + 1) < (d + 1) * (D + C.k) + t * (D + 1))
    (hnondeg : D + C.k ≤ C.M * (C.s - t + 1)) :
    ∃ (A0 : Fin (d + 1) → Fin (D + C.k) → K) (Ai : Fin t → Fin (D + 1) → K),
      (∃ i : Fin t, ∃ e : Fin (D + 1), Ai i e ≠ KField.zero) ∧
      ∀ (l : Fin (d + 1)) (j : Fin C.M) (w : Fin (C.s - t + 1)),
        KField.add
          (evalPolyLt (A0 l) (frsPoint C j ⟨w.val, by omega⟩))
          (finSum (fun i : Fin t =>
            KField.mul (evalPoly (Ai i) (frsPoint C j ⟨w.val, by omega⟩))
              (u l j ⟨w.val + i.val, by omega⟩))) = KField.zero := by
  let W := C.s - t + 1
  have hW_pos : 1 ≤ W := by omega
  have hW_le : W ≤ C.s := by omega
  let nA0 := D + C.k
  let nAi := D + 1
  let nrows := (d + 1) * C.M * W
  let ncols := (d + 1) * nA0 + t * nAi
  -- Flatten row index `(l, j, w)` into `Fin nrows`
  let rowIdx (l : Fin (d + 1)) (j : Fin C.M) (w : Fin W) : Fin nrows :=
    ⟨(l.val * C.M + j.val) * W + w.val, by
      have h1 : l.val * C.M + j.val < (d + 1) * C.M := by
        calc l.val * C.M + j.val < l.val * C.M + C.M := Nat.add_lt_add_left j.isLt _
        _ = (l.val + 1) * C.M := by rw [Nat.succ_mul]
        _ ≤ (d + 1) * C.M := Nat.mul_le_mul_right C.M (Nat.succ_le_of_lt l.isLt)
      calc (l.val * C.M + j.val) * W + w.val
        < (l.val * C.M + j.val) * W + W := Nat.add_lt_add_left w.isLt _
      _ = (l.val * C.M + j.val + 1) * W := by rw [Nat.succ_mul]
      _ ≤ ((d + 1) * C.M) * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt h1)⟩
  -- Unpack row index back to `(l, j, w)`
  let rowToL (r : Fin nrows) : Fin (d + 1) :=
    ⟨(r.val / W) / C.M, by
      have h1 : r.val / W < (d + 1) * C.M := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact r.isLt)
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)⟩
  let rowToJ (r : Fin nrows) : Fin C.M :=
    ⟨(r.val / W) % C.M, Nat.mod_lt _ C.hM_pos⟩
  let rowToW (r : Fin nrows) : Fin W :=
    ⟨r.val % W, Nat.mod_lt _ hW_pos⟩
  -- Build interpolation matrix `Mat : Fin nrows → Fin ncols → K`
  let Mat : Fin nrows → Fin ncols → K := fun r c =>
    let l := rowToL r
    let j := rowToJ r
    let w := rowToW r
    let x := frsPoint C j ⟨w.val, by have := w.isLt; omega⟩
    if h : c.val < (d + 1) * nA0 then
      let cl := c.val / nA0
      let ce := c.val % nA0
      if cl = l.val then KField.kpow x ce else KField.zero
    else
      let off := c.val - (d + 1) * nA0
      let ci := off / nAi
      let ce := off % nAi
      if hci : ci < t then
        KField.mul (KField.kpow x ce) (u l j ⟨w.val + ci, by have := w.isLt; omega⟩)
      else KField.zero
  -- Invoke constructive Gaussian elimination!
  obtain ⟨v, ⟨c0, hc0⟩, hv⟩ := exists_nonzero_nullspace hunder Mat
  -- Unpack `v` into `A0` and `Ai`
  let A0 : Fin (d + 1) → Fin nA0 → K := fun l e =>
    v ⟨l.val * nA0 + e.val, by
      have h1 : l.val * nA0 + e.val < (d + 1) * nA0 := by
        calc l.val * nA0 + e.val < l.val * nA0 + nA0 := Nat.add_lt_add_left e.isLt _
        _ = (l.val + 1) * nA0 := by rw [Nat.succ_mul]
        _ ≤ (d + 1) * nA0 := Nat.mul_le_mul_right nA0 (Nat.succ_le_of_lt l.isLt)
      exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)⟩
  let Ai : Fin t → Fin nAi → K := fun i e =>
    v ⟨(d + 1) * nA0 + i.val * nAi + e.val, by
      have h1 : i.val * nAi + e.val < t * nAi := by
        calc i.val * nAi + e.val < i.val * nAi + nAi := Nat.add_lt_add_left e.isLt _
        _ = (i.val + 1) * nAi := by rw [Nat.succ_mul]
        _ ≤ t * nAi := Nat.mul_le_mul_right nAi (Nat.succ_le_of_lt i.isLt)
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_left h1 _⟩
  have hrow_eq : ∀ (l : Fin (d + 1)) (j : Fin C.M) (w : Fin W),
      KField.add
        (evalPolyLt (A0 l) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩))
        (finSum (fun i : Fin t =>
          KField.mul (evalPoly (Ai i) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩))
            (u l j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩))) = KField.zero := by
    intro l j w
    let r := rowIdx l j w
    have hrL : rowToL r = l := by
      apply Fin.ext
      simp only [rowToL, r, rowIdx]
      have hdiv1 : ((l.val * C.M + j.val) * W + w.val) / W = l.val * C.M + j.val := by
        rw [Nat.mul_comm (l.val * C.M + j.val) W, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt w.isLt, Nat.add_zero]
      rw [hdiv1, Nat.mul_comm l.val C.M, Nat.mul_add_div C.hM_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hrJ : rowToJ r = j := by
      apply Fin.ext
      simp only [rowToJ, r, rowIdx]
      have hdiv1 : ((l.val * C.M + j.val) * W + w.val) / W = l.val * C.M + j.val := by
        rw [Nat.mul_comm (l.val * C.M + j.val) W, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt w.isLt, Nat.add_zero]
      rw [hdiv1, Nat.mul_comm l.val C.M, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hrW : rowToW r = w := by
      apply Fin.ext
      simp only [rowToW, r, rowIdx]
      rw [Nat.mul_comm (l.val * C.M + j.val) W, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
    have hvr := hv r
    -- Split `finSum` over `Fin ncols` into `A0` part (`c < (d+1)*nA0`) + `Ai` part!
    let x := frsPoint C j ⟨w.val, by have := w.isLt; omega⟩
    have hnA0_pos : 0 < nA0 := by have := C.hk_pos; omega
    have hnAi_pos : 0 < nAi := by omega
    have hsplit_col : finSum (fun c : Fin ncols => KField.mul (Mat r c) (v c)) =
        KField.add
          (evalPolyLt (A0 l) x)
          (finSum (fun i : Fin t =>
            KField.mul (evalPoly (Ai i) x) (u l j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩))) := by
      -- Express `Mat r c * v c` as sum of Kronecker indicators over `e : Fin nA0` + `(i, e) : Fin t × Fin nAi`
      have hpt : ∀ c : Fin ncols,
          KField.mul (Mat r c) (v c) =
            KField.add
              (finSum (fun e : Fin nA0 =>
                if c.val = l.val * nA0 + e.val then KField.mul (A0 l e) (KField.kpow x e.val) else KField.zero))
              (finSum (fun i : Fin t =>
                finSum (fun e : Fin nAi =>
                  if c.val = (d + 1) * nA0 + i.val * nAi + e.val then
                    KField.mul (KField.mul (Ai i e) (KField.kpow x e.val))
                      (u l j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)
                  else KField.zero))) := by
        intro c
        by_cases hc : c.val < (d + 1) * nA0
        · -- In A0 block: second double sum is 0
          have h2zero : finSum (fun i : Fin t => finSum (fun e : Fin nAi =>
              if c.val = (d + 1) * nA0 + i.val * nAi + e.val then
                KField.mul (KField.mul (Ai i e) (KField.kpow x e.val))
                  (u l j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)
              else KField.zero)) = KField.zero := by
            rw [finSum_congr (g := fun _ => KField.zero)]
            · exact finSum_zero t
            · intro i
              rw [finSum_congr (g := fun _ => KField.zero)]
              · exact finSum_zero nAi
              · intro e; have hne : c.val ≠ (d + 1) * nA0 + i.val * nAi + e.val := by omega
                simp [hne]
          rw [h2zero, KField.add_zero]
          simp only [Mat, hrL, hrJ, hrW, hc, dite_true]
          by_cases hcl : c.val / nA0 = l.val
          · simp only [hcl, ite_true]
            let e0 : Fin nA0 := ⟨c.val % nA0, Nat.mod_lt _ hnA0_pos⟩
            have he0_eq : c.val = l.val * nA0 + e0.val := by
              rw [← hcl]; simp only [e0]; rw [Nat.mul_comm]; exact (Nat.div_add_mod c.val nA0).symm
            rw [finSum_congr (g := fun e : Fin nA0 => if e = e0 then KField.mul (A0 l e0) (KField.kpow x e0.val) else KField.zero)]
            · rw [finSum_single]
              have hve : A0 l e0 = v c := by simp only [A0]; congr 1; exact Fin.ext he0_eq.symm
              rw [hve, KField.mul_comm]
            · intro e
              have hiff : c.val = l.val * nA0 + e.val ↔ e = e0 := by
                constructor
                · intro h; exact Fin.ext (by omega)
                · intro h; rw [h]; exact he0_eq
              by_cases he : e = e0
              · subst he; simp [he0_eq]
              · simp [he, show c.val ≠ l.val * nA0 + e.val from fun h => he (hiff.mp h)]
          · simp only [hcl, ite_false, KField.zero_mul]
            symm
            rw [finSum_congr (g := fun _ => KField.zero)]
            · exact finSum_zero nA0
            · intro e
              have hne : c.val ≠ l.val * nA0 + e.val := by
                intro he
                apply hcl
                rw [he, Nat.mul_comm l.val nA0, Nat.mul_add_div hnA0_pos, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
              simp [hne]
        · -- In Ai block: first sum is 0
          have h1zero : finSum (fun e : Fin nA0 =>
              if c.val = l.val * nA0 + e.val then KField.mul (A0 l e) (KField.kpow x e.val) else KField.zero) =
              KField.zero := by
            rw [finSum_congr (g := fun _ => KField.zero)]
            · exact finSum_zero nA0
            · intro e
              have hlt : l.val * nA0 + e.val < (d + 1) * nA0 := by
                calc l.val * nA0 + e.val < l.val * nA0 + nA0 := Nat.add_lt_add_left e.isLt _
                _ = (l.val + 1) * nA0 := by rw [Nat.succ_mul]
                _ ≤ (d + 1) * nA0 := Nat.mul_le_mul_right nA0 (Nat.succ_le_of_lt l.isLt)
              have hne : c.val ≠ l.val * nA0 + e.val := by omega
              simp [hne]
          rw [h1zero, KField.zero_add]
          let off := c.val - (d + 1) * nA0
          have hoff_lt : off < t * nAi := by have := c.isLt; omega
          have hci_lt : off / nAi < t := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hoff_lt)
          let i0 : Fin t := ⟨off / nAi, hci_lt⟩
          let e0 : Fin nAi := ⟨off % nAi, Nat.mod_lt _ hnAi_pos⟩
          have hce0 : c.val = (d + 1) * nA0 + i0.val * nAi + e0.val := by
            have hdm : nAi * (off / nAi) + off % nAi = off := Nat.div_add_mod off nAi
            simp only [i0, e0]; rw [Nat.mul_comm (off / nAi) nAi]; omega
          simp only [Mat, hrL, hrJ, hrW, hc, dite_false]
          have hci_eq : (c.val - (d + 1) * nA0) / nAi < t := hci_lt
          simp only [hci_eq, dite_true]
          rw [finSum_congr (g := fun i : Fin t =>
              if i = i0 then
                KField.mul (KField.mul (Ai i0 e0) (KField.kpow x e0.val))
                  (u l j ⟨w.val + i0.val, by have := w.isLt; have := i0.isLt; omega⟩)
              else KField.zero)]
          · rw [finSum_single]
            have hvai : Ai i0 e0 = v c := by simp only [Ai]; congr 1; exact Fin.ext hce0.symm
            rw [hvai]
            -- Rearrange `(x^e0 * u) * v c = (v c * x^e0) * u`
            rw [KField.mul_comm _ (v c), ← KField.mul_assoc]
          · intro i
            by_cases hi : i = i0
            · subst hi
              simp only [ite_true]
              rw [finSum_congr (g := fun e : Fin nAi =>
                  if e = e0 then
                    KField.mul (KField.mul (Ai i0 e0) (KField.kpow x e0.val))
                      (u l j ⟨w.val + i0.val, by have := w.isLt; have := i0.isLt; omega⟩)
                  else KField.zero)]
              · exact finSum_single e0 _
              · intro e
                have hiff : c.val = (d + 1) * nA0 + i0.val * nAi + e.val ↔ e = e0 := by
                  constructor
                  · intro h; exact Fin.ext (by omega)
                  · intro h; rw [h]; exact hce0
                by_cases he : e = e0
                · subst he; simp [hce0]
                · simp [he, show c.val ≠ (d + 1) * nA0 + i0.val * nAi + e.val from fun h => he (hiff.mp h)]
            · simp only [hi, ite_false]
              rw [finSum_congr (g := fun _ => KField.zero)]
              · exact finSum_zero nAi
              · intro e
                have hne : c.val ≠ (d + 1) * nA0 + i.val * nAi + e.val := by
                  intro he
                  apply hi
                  apply Fin.ext
                  have hsub : off = i.val * nAi + e.val := by omega
                  simp only [i0]
                  rw [hsub, Nat.mul_comm i.val nAi, Nat.mul_add_div hnAi_pos, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
                simp [hne]
      rw [finSum_congr hpt, finSum_add]
      congr 1
      · -- First sum collapses via `finSum_comm` + `finSum_single` to `evalPolyLt (A0 l) x`
        rw [finSum_comm]
        unfold evalPolyLt
        apply finSum_congr; intro e
        let c1 : Fin ncols := ⟨l.val * nA0 + e.val, by
          have h1 : l.val * nA0 + e.val < (d + 1) * nA0 := by
            calc l.val * nA0 + e.val < l.val * nA0 + nA0 := Nat.add_lt_add_left e.isLt _
            _ = (l.val + 1) * nA0 := by rw [Nat.succ_mul]
            _ ≤ (d + 1) * nA0 := Nat.mul_le_mul_right nA0 (Nat.succ_le_of_lt l.isLt)
          omega⟩
        rw [finSum_congr (g := fun c : Fin ncols => if c = c1 then KField.mul (A0 l e) (KField.kpow x e.val) else KField.zero)]
        · exact finSum_single c1 _
        · intro c
          have hiff : c.val = l.val * nA0 + e.val ↔ c = c1 := by
            constructor
            · intro h; exact Fin.ext h
            · intro h; rw [h]
          by_cases hc : c = c1
          · subst hc; simp [c1]
          · simp [hc, show c.val ≠ l.val * nA0 + e.val from fun h => hc (hiff.mp h)]
      · -- Second sum collapses to `finSum_i (evalPoly (Ai i) x * u l j (w + i))`
        rw [finSum_comm]
        apply finSum_congr; intro i
        rw [finSum_comm]
        unfold evalPoly
        rw [← finSum_mul_right]
        apply finSum_congr; intro e
        let c2 : Fin ncols := ⟨(d + 1) * nA0 + i.val * nAi + e.val, by
          have h1 : i.val * nAi + e.val < t * nAi := by
            calc i.val * nAi + e.val < i.val * nAi + nAi := Nat.add_lt_add_left e.isLt _
            _ = (i.val + 1) * nAi := by rw [Nat.succ_mul]
            _ ≤ t * nAi := Nat.mul_le_mul_right nAi (Nat.succ_le_of_lt i.isLt)
          omega⟩
        rw [finSum_congr (g := fun c : Fin ncols =>
            if c = c2 then
              KField.mul (KField.mul (Ai i e) (KField.kpow x e.val))
                (u l j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)
            else KField.zero)]
        · exact finSum_single c2 _
        · intro c
          have hiff : c.val = (d + 1) * nA0 + i.val * nAi + e.val ↔ c = c2 := by
            constructor
            · intro h; exact Fin.ext h
            · intro h; rw [h]
          by_cases hc : c = c2
          · subst hc; simp [c2]
          · simp [hc, show c.val ≠ (d + 1) * nA0 + i.val * nAi + e.val from fun h => hc (hiff.mp h)]
    rw [← hsplit_col]
    exact hvr
  -- Finally prove `(Ai)` is NOT identically zero (else `A0 l` has `M*W ≥ D + k` distinct roots => `A0 l = 0` => `v = 0`!)
  refine ⟨A0, Ai, ?_, hrow_eq⟩
  by_cases hAi : ∃ i : Fin t, ∃ e : Fin nAi, Ai i e ≠ KField.zero
  · exact hAi
  · exfalso
    have hAi0 : ∀ i : Fin t, ∀ e : Fin nAi, Ai i e = KField.zero := by
      intro i e; exact Classical.byContradiction (fun h => hAi ⟨i, e, h⟩)
    -- Then for every `l`, `A0 l` vanishes at ALL `M * W` distinct points of `windowPoints C W hW_le (List.finRange C.M)`!
    have hA0_zero : ∀ l : Fin (d + 1), ∀ e : Fin nA0, A0 l e = KField.zero := by
      intro l
      by_cases hne : ∃ e : Fin nA0, A0 l e ≠ KField.zero
      · exfalso
        let pts := windowPoints C W hW_le (List.finRange C.M)
        have hnd : pts.Nodup := windowPoints_nodup C W hW_le (List.finRange C.M) (List.nodup_finRange C.M)
        have hlen : pts.length = C.M * W := by
          rw [windowPoints_length, List.length_finRange]
        have hroots : ∀ x ∈ pts, evalPolyLt (A0 l) x = KField.zero := by
          intro x hx
          obtain ⟨j, _, w, hxj⟩ := (mem_windowPoints C W hW_le (List.finRange C.M) x).mp hx
          rw [← hxj]
          have hreq := hrow_eq l j w
          have hsum0 : finSum (fun i : Fin t =>
              KField.mul (evalPoly (Ai i) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩))
                (u l j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)) = KField.zero := by
            rw [finSum_congr (g := fun _ => KField.zero)]
            · exact finSum_zero t
            · intro i
              have hev : evalPoly (Ai i) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩) = KField.zero := by
                unfold evalPoly
                rw [finSum_congr (g := fun _ => KField.zero)]
                · exact finSum_zero nAi
                · intro e; rw [hAi0 i e, KField.zero_mul]
              rw [hev, KField.zero_mul]
          rw [hsum0, KField.add_zero] at hreq
          exact hreq
        have hbound := evalPolyLt_roots_lt (by have := C.hk_pos; omega) (A0 l) hne pts hnd hroots
        rw [hlen] at hbound
        have h1 : C.M * (C.s - t + 1) ≤ (D + C.k) - 1 := hbound
        have hk1 : 1 ≤ C.k := C.hk_pos
        omega
      · intro e; exact Classical.byContradiction (fun h => hne ⟨e, h⟩)
    apply hc0
    by_cases hc : c0.val < (d + 1) * nA0
    · have hnA0_pos : 0 < nA0 := by have := C.hk_pos; omega
      have hc' : c0.val < nA0 * (d + 1) := Nat.lt_of_lt_of_eq hc (Nat.mul_comm (d + 1) nA0)
      let l0 : Fin (d + 1) := ⟨c0.val / nA0, Nat.div_lt_of_lt_mul hc'⟩
      let e0 : Fin nA0 := ⟨c0.val % nA0, Nat.mod_lt _ hnA0_pos⟩
      have heq : A0 l0 e0 = v c0 := by
        simp only [A0]; congr 1; apply Fin.ext
        simp only [l0, e0]; rw [Nat.mul_comm]; exact Nat.div_add_mod c0.val nA0
      rw [← heq]; exact hA0_zero l0 e0
    · have hnAi_pos : 0 < nAi := by omega
      let off := c0.val - (d + 1) * nA0
      have hc0_lt : c0.val < (d + 1) * nA0 + t * nAi := c0.isLt
      have hoff_lt : off < t * nAi := by dsimp only [off]; omega
      let i0 : Fin t := ⟨off / nAi, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hoff_lt)⟩
      let e0 : Fin nAi := ⟨off % nAi, Nat.mod_lt _ hnAi_pos⟩
      have heq : Ai i0 e0 = v c0 := by
        simp only [Ai]; congr 1; apply Fin.ext
        simp only [i0, e0]; have hdm := Nat.div_add_mod off nAi; rw [Nat.mul_comm (off / nAi) nAi]; omega
      rw [← heq]; exact hAi0 i0 e0

/-- **AGREEMENT-TO-RECURRENCE VANISHING THEOREM:**
    If `(A0, Ai)` interpolates the curve `u` and `f_r` agrees with `evalCurveWord u r` on a nodup
    list `S` of blocks with `S.length * (s - t + 1) ≥ D + k`, then EVERY coefficient `e < D + k`
    of `A0(r, X) + sum_{i < t} Ai_i(X) * f_r(omega^i * X)` is IDENTICALLY ZERO! -/
theorem frs_agreeing_satisfies_recurrence (C : FRSCode K) {t d D : Nat}
    (ht_pos : 1 ≤ t) (ht_le : t ≤ C.s)
    (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (A0 : Fin (d + 1) → Fin (D + C.k) → K) (Ai : Fin t → Fin (D + 1) → K)
    (hinterp : ∀ (l : Fin (d + 1)) (j : Fin C.M) (w : Fin (C.s - t + 1)),
      KField.add
        (evalPolyLt (A0 l) (frsPoint C j ⟨w.val, by omega⟩))
        (finSum (fun i : Fin t =>
          KField.mul (evalPoly (Ai i) (frsPoint C j ⟨w.val, by omega⟩))
            (u l j ⟨w.val + i.val, by omega⟩))) = KField.zero)
    (r : K) (f : Fin C.k → K)
    (S : List (Fin C.M)) (hS_nd : S.Nodup)
    (hS_agr : ∀ j ∈ S, blockAgrees C f (evalCurveWord u r) j)
    (hA_thresh : D + C.k ≤ S.length * (C.s - t + 1)) :
    ∀ e : Fin (D + C.k),
      KField.add (evalPoly (fun l => A0 l e) r) (shiftOpCoeff C Ai f e.val) = KField.zero := by
  let A0r : Fin (D + C.k) → K := fun e => evalPoly (fun l => A0 l e) r
  let R : Fin (D + C.k) → K := fun e => KField.add (A0r e) (shiftOpCoeff C Ai f e.val)
  by_cases hne : ∃ e : Fin (D + C.k), R e ≠ KField.zero
  · exfalso
    let W := C.s - t + 1
    have hW_le : W ≤ C.s := by omega
    let pts := windowPoints C W hW_le S
    have hnd : pts.Nodup := windowPoints_nodup C W hW_le S hS_nd
    have hlen : pts.length = S.length * W := windowPoints_length C W hW_le S
    have hroots : ∀ x ∈ pts, evalPolyLt R x = KField.zero := by
      intro x hx
      obtain ⟨j, hjS, w, hxj⟩ := (mem_windowPoints C W hW_le S x).mp hx
      rw [← hxj]
      have hev := evalPolyLt_recurrence C A0r Ai f (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩)
      change evalPolyLt R (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩) = KField.zero
      rw [hev]
      -- Show `evalPolyLt f (omega^i * frsPoint C j w) = evalCurveWord u r j (w + i)`!
      have harg : ∀ i : Fin t,
          evalPolyLt f (KField.mul (KField.kpow C.omega i.val) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩)) =
            evalCurveWord u r j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩ := by
        intro i
        have hpt_eq : KField.mul (KField.kpow C.omega i.val) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩) =
            frsPoint C j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩ := by
          unfold frsPoint
          rw [← KField.mul_assoc, ← KField.kpow_add, Nat.add_comm]
        rw [hpt_eq]
        exact hS_agr j hjS ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩
      -- Also expand `evalPolyLt A0r x` = `evalPoly (fun l => evalPolyLt (A0 l) x) r`
      have hA0r_eval : evalPolyLt A0r (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩) =
          evalPoly (fun l => evalPolyLt (A0 l) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩)) r := by
        unfold evalPolyLt A0r evalPoly
        have h1 : finSum (fun e : Fin (D + C.k) =>
            KField.mul (finSum (fun l : Fin (d + 1) => KField.mul (A0 l e) (KField.kpow r l.val)))
              (KField.kpow (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩) e.val)) =
            finSum (fun e : Fin (D + C.k) =>
              finSum (fun l : Fin (d + 1) =>
                KField.mul
                  (KField.mul (A0 l e) (KField.kpow (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩) e.val))
                  (KField.kpow r l.val))) := by
          apply finSum_congr; intro e
          rw [← finSum_mul_right]
          apply finSum_congr; intro l
          rw [KField.mul_assoc, KField.mul_comm (KField.kpow r l.val), ← KField.mul_assoc]
        rw [h1, finSum_comm]
        apply finSum_congr; intro l
        rw [finSum_mul_right]
      -- And expand `sum_i Ai_i(x) * evalCurveWord u r j (w+i)` = `evalPoly (fun l => sum_i Ai_i(x) * u l j (w+i)) r`
      have hsum_eval : finSum (fun i : Fin t =>
          KField.mul (evalPoly (Ai i) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩))
            (evalPolyLt f (KField.mul (KField.kpow C.omega i.val) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩)))) =
          evalPoly (fun l =>
            finSum (fun i : Fin t =>
              KField.mul (evalPoly (Ai i) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩))
                (u l j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩))) r := by
        have h2 : finSum (fun i : Fin t =>
            KField.mul (evalPoly (Ai i) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩))
              (evalPolyLt f (KField.mul (KField.kpow C.omega i.val) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩)))) =
            finSum (fun i : Fin t =>
              finSum (fun l : Fin (d + 1) =>
                KField.mul
                  (KField.mul (evalPoly (Ai i) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩))
                    (u l j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩))
                  (KField.kpow r l.val))) := by
          apply finSum_congr; intro i
          rw [harg i]
          unfold evalCurveWord evalPoly
          rw [← finSum_mul_left]
          apply finSum_congr; intro l
          rw [KField.mul_assoc]
        rw [h2, finSum_comm]
        unfold evalPoly
        apply finSum_congr; intro l
        rw [finSum_mul_right]
      rw [hA0r_eval, hsum_eval, ← evalPoly_add]
      have hz : (fun l : Fin (d + 1) =>
          KField.add
            (evalPolyLt (A0 l) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩))
            (finSum (fun i : Fin t =>
              KField.mul (evalPoly (Ai i) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩))
                (u l j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)))) =
          fun _ => KField.zero := by
        funext l; exact hinterp l j w
      rw [hz, evalPoly_zero]
    have hbound := evalPolyLt_roots_lt (by have := C.hk_pos; omega) R hne pts hnd hroots
    rw [hlen] at hbound
    have h1 : S.length * (C.s - t + 1) ≤ (D + C.k) - 1 := hbound
    have hk1 : 1 ≤ C.k := C.hk_pos
    omega
  · intro e; exact Classical.byContradiction (fun h => hne ⟨e, h⟩)

end Interpolation

-- =============================================================================
-- 3. Lower-Triangular Kernel Dimension Bound `m ≤ t - 1` & Explicit Basis (`Theorem 2`)
-- =============================================================================

section SubspaceKernel

variable {K : Type} [KField K]

/-- Find minimal `X`-degree `e0 ≤ D` where some `Ai i e0 ≠ 0`. -/
def minNonzeroDeg {t D : Nat} (Ai : Fin t → Fin (D + 1) → K) : Nat :=
  let rec go (e : Nat) : Nat :=
    if h : e < D + 1 then
      if (List.finRange t).any (fun i => decide (Ai i ⟨e, h⟩ ≠ KField.zero)) then e
      else go (e + 1)
    else D + 1
  termination_by (D + 1) - e
  go 0

theorem minNonzeroDeg_spec {t D : Nat} (Ai : Fin t → Fin (D + 1) → K)
    (hne : ∃ i : Fin t, ∃ e : Fin (D + 1), Ai i e ≠ KField.zero) :
    ∃ he0 : minNonzeroDeg Ai < D + 1,
      (∃ i : Fin t, Ai i ⟨minNonzeroDeg Ai, he0⟩ ≠ KField.zero) ∧
       ∀ (i : Fin t) (e : Fin (D + 1)), e.val < minNonzeroDeg Ai → Ai i e = KField.zero := by
  have hgo : ∀ (rem start : Nat), rem = (D + 1) - start →
      (∀ (i : Fin t) (e : Fin (D + 1)), e.val < start → Ai i e = KField.zero) →
      ∃ he0 : minNonzeroDeg.go Ai start < D + 1,
        (∃ i : Fin t, Ai i ⟨minNonzeroDeg.go Ai start, he0⟩ ≠ KField.zero) ∧
         ∀ (i : Fin t) (e : Fin (D + 1)), e.val < minNonzeroDeg.go Ai start → Ai i e = KField.zero := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hprev
      exfalso
      obtain ⟨i, e, hie⟩ := hne
      have hlt : e.val < start := by have := e.isLt; omega
      exact hie (hprev i e hlt)
    | succ rem ih =>
      intro start hrem hprev
      have hlt : start < D + 1 := by omega
      have hstep : minNonzeroDeg.go Ai start =
          if (List.finRange t).any (fun i => decide (Ai i ⟨start, hlt⟩ ≠ KField.zero)) then start
          else minNonzeroDeg.go Ai (start + 1) := by
        rw [minNonzeroDeg.go]
        simp only [hlt, dite_true]
      by_cases hany : (List.finRange t).any (fun i => decide (Ai i ⟨start, hlt⟩ ≠ KField.zero)) = true
      · have heq : minNonzeroDeg.go Ai start = start := by rw [hstep]; simp only [hany, ite_true]
        rw [heq]
        refine ⟨hlt, ?_, hprev⟩
        rw [List.any_eq_true] at hany
        obtain ⟨i, _, hi⟩ := hany
        exact ⟨i, of_decide_eq_true hi⟩
      · have heq : minNonzeroDeg.go Ai start = minNonzeroDeg.go Ai (start + 1) := by
          rw [hstep]; simp only [hany, Bool.false_eq_true, ite_false]
        rw [heq]
        have hstart0 : ∀ i : Fin t, Ai i ⟨start, hlt⟩ = KField.zero := by
          intro i
          exact Classical.byContradiction fun hnz =>
            hany (List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true hnz⟩)
        have hprev' : ∀ (i : Fin t) (e : Fin (D + 1)), e.val < start + 1 → Ai i e = KField.zero := by
          intro i e he
          by_cases hlt' : e.val < start
          · exact hprev i e hlt'
          · have heq' : e = ⟨start, hlt⟩ := Fin.ext (by simp; omega)
            rw [heq']; exact hstart0 i
        exact ih (start + 1) (by omega) hprev'
  exact hgo (D + 1) 0 (by omega) (fun _ _ h => absurd h (Nat.not_lt_zero _))

/-- Diagonal entry `B(omega^d) = sum_{i < t} Ai_i(e0) * (omega^d)^i` of the lower-triangular system. -/
def diagEntry (C : FRSCode K) {t D : Nat} (Ai : Fin t → Fin (D + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1) (idx : Fin C.k) : K :=
  evalPolyLt (fun i : Fin t => Ai i ⟨e0, he0⟩) (KField.kpow C.omega idx.val)

/-- Strict lower-triangular coefficient `c_{d, m}` (`m < d`) at equation `X^{e0 + d}`. -/
def lowerEntry (C : FRSCode K) {t D : Nat} (Ai : Fin t → Fin (D + 1) → K)
    (e0 d m : Nat) : K :=
  if h : e0 + d - m < D + 1 then
    finSum (fun i : Fin t => KField.mul (Ai i ⟨e0 + d - m, h⟩) (KField.kpow C.omega (i.val * m)))
  else KField.zero

/-- **EXACT LOWER-TRIANGULAR DECOMPOSITION OF `shiftOpCoeff` AT `e = e0 + d`:**
    Because `Ai i e = 0` for all `e < e0`, all terms with `idx > d` vanish, leaving:
      `shiftOpCoeff Ai f (e0 + d) = diagEntry(d) * f(d) + sum_{m < d} lowerEntry(d, m) * f(m)`! -/
theorem shiftOpCoeff_lowerTriangular (C : FRSCode K) {t D : Nat}
    (Ai : Fin t → Fin (D + 1) → K) (e0 : Nat) (he0 : e0 < D + 1)
    (hmin : ∀ (i : Fin t) (e : Fin (D + 1)), e.val < e0 → Ai i e = KField.zero)
    (f : Fin C.k → K) (idx : Fin C.k) :
    shiftOpCoeff C Ai f (e0 + idx.val) =
      KField.add
        (KField.mul (diagEntry C Ai e0 he0 idx) (f idx))
        (finSum (fun m : Fin C.k =>
          if m.val < idx.val then KField.mul (lowerEntry C Ai e0 idx.val m.val) (f m)
          else KField.zero)) := by
  unfold shiftOpCoeff
  have hpt : ∀ m : Fin C.k,
      (if m.val ≤ e0 + idx.val ∧ e0 + idx.val - m.val ≤ D then
        KField.mul (f m)
          (finSum (fun i : Fin t =>
            if h : e0 + idx.val - m.val < D + 1 then
              KField.mul (Ai i ⟨e0 + idx.val - m.val, h⟩) (KField.kpow C.omega (i.val * m.val))
            else KField.zero))
      else KField.zero) =
      KField.add
        (if m = idx then KField.mul (diagEntry C Ai e0 he0 idx) (f idx) else KField.zero)
        (if m.val < idx.val then KField.mul (lowerEntry C Ai e0 idx.val m.val) (f m) else KField.zero) := by
    intro m
    by_cases hlt : m.val < idx.val
    · have hne : m ≠ idx := fun h => Nat.lt_irrefl _ (by rw [h] at hlt; exact hlt)
      simp only [hne, hlt, ite_false, ite_true, KField.zero_add]
      unfold lowerEntry
      by_cases hle : e0 + idx.val - m.val ≤ D
      · have h1a : m.val ≤ e0 + idx.val := by omega
        have h2 : e0 + idx.val - m.val < D + 1 := Nat.lt_succ_of_le hle
        simp only [h1a, hle, and_self, h2, ite_true, dite_true]
        rw [KField.mul_comm]
      · have h1 : ¬ (m.val ≤ e0 + idx.val ∧ e0 + idx.val - m.val ≤ D) := fun h => hle h.2
        have h2 : ¬ (e0 + idx.val - m.val < D + 1) := by omega
        simp only [h1, h2, ite_false, dite_false, KField.zero_mul]
    · by_cases heq : m = idx
      · subst heq
        have h1a : m.val ≤ e0 + m.val := by omega
        have h1b : e0 + m.val - m.val ≤ D := by omega
        simp only [hlt, ite_true, ite_false, KField.add_zero, h1a, h1b, and_self]
        have hsub : e0 + m.val - m.val = e0 := by omega
        rw [KField.mul_comm]
        congr 1
        unfold diagEntry evalPolyLt
        apply finSum_congr; intro i
        have hltD : e0 + m.val - m.val < D + 1 := by omega
        simp only [hltD, dite_true]
        have hfin : (⟨e0 + m.val - m.val, hltD⟩ : Fin (D + 1)) = ⟨e0, he0⟩ := Fin.ext hsub
        rw [hfin, Nat.mul_comm, KField.kpow_mul]
      · simp only [heq, hlt, ite_false, KField.add_zero]
        by_cases hcond : m.val ≤ e0 + idx.val ∧ e0 + idx.val - m.val ≤ D
        · simp only [hcond.1, hcond.2, and_self, ite_true]
          have hsum0 : finSum (fun i : Fin t =>
              if h : e0 + idx.val - m.val < D + 1 then
                KField.mul (Ai i ⟨e0 + idx.val - m.val, h⟩) (KField.kpow C.omega (i.val * m.val))
              else KField.zero) = KField.zero := by
            rw [finSum_congr (g := fun _ => KField.zero)]
            · exact finSum_zero t
            · intro i
              have hltD : e0 + idx.val - m.val < D + 1 := Nat.lt_succ_of_le hcond.2
              simp only [hltD, dite_true]
              have hmgt : idx.val < m.val := by
                have hne' : m.val ≠ idx.val := fun h => heq (Fin.ext h)
                omega
              have he_lt : (⟨e0 + idx.val - m.val, hltD⟩ : Fin (D + 1)).val < e0 := by simp; omega
              rw [hmin i ⟨e0 + idx.val - m.val, hltD⟩ he_lt, KField.zero_mul]
          rw [hsum0, KField.mul_zero]
        · simp only [hcond, ite_false]
  rw [finSum_congr hpt, finSum_add, finSum_single]

/-- Exact lower-triangular back-substitution solver for ANY right-hand side `rhs : Fin k → K`
    and ANY free-coordinate assignment `freeVal : Fin k → K` (only read at indices where `diag = 0`). -/
def backSubSolve (C : FRSCode K) {t D : Nat} (Ai : Fin t → Fin (D + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1)
    (rhs : Fin C.k → K) (freeVal : Fin C.k → K) : Fin C.k → K :=
  fun idx =>
    let rec go (n : Nat) (hn : n < C.k) : K :=
      let dFin : Fin C.k := ⟨n, hn⟩
      let diag := diagEntry C Ai e0 he0 dFin
      if diag = KField.zero then
        freeVal dFin
      else
        let prevSum := finSum (fun m : Fin C.k =>
          if hm : m.val < n then
            KField.mul (lowerEntry C Ai e0 n m.val) (go m.val (Nat.lt_trans hm hn))
          else KField.zero)
        KField.mul (KField.inv diag) (KField.neg (KField.add (rhs dFin) prevSum))
    termination_by n
    go idx.val idx.isLt

theorem backSubSolve_eq_at_zero_diag (C : FRSCode K) {t D : Nat} (Ai : Fin t → Fin (D + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1) (rhs freeVal : Fin C.k → K) (idx : Fin C.k)
    (hdiag : diagEntry C Ai e0 he0 idx = KField.zero) :
    backSubSolve C Ai e0 he0 rhs freeVal idx = freeVal idx := by
  unfold backSubSolve
  unfold backSubSolve.go
  simp [hdiag]

theorem backSubSolve_eq_at_nonzero_diag (C : FRSCode K) {t D : Nat} (Ai : Fin t → Fin (D + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1) (rhs freeVal : Fin C.k → K) (idx : Fin C.k)
    (hdiag : diagEntry C Ai e0 he0 idx ≠ KField.zero) :
    backSubSolve C Ai e0 he0 rhs freeVal idx =
      KField.mul (KField.inv (diagEntry C Ai e0 he0 idx))
        (KField.neg (KField.add (rhs idx)
          (finSum (fun m : Fin C.k =>
            if m.val < idx.val then
              KField.mul (lowerEntry C Ai e0 idx.val m.val) (backSubSolve C Ai e0 he0 rhs freeVal m)
            else KField.zero)))) := by
  have hunf : backSubSolve C Ai e0 he0 rhs freeVal idx =
      let diag := diagEntry C Ai e0 he0 idx
      if diag = KField.zero then freeVal idx
      else
        let prevSum := finSum (fun m : Fin C.k =>
          if hm : m.val < idx.val then
            KField.mul (lowerEntry C Ai e0 idx.val m.val)
              (backSubSolve.go C Ai e0 he0 rhs freeVal m.val (Nat.lt_trans hm idx.isLt))
          else KField.zero)
        KField.mul (KField.inv diag) (KField.neg (KField.add (rhs idx) prevSum)) := by
    unfold backSubSolve
    rw [backSubSolve.go]
  rw [hunf]
  simp only [hdiag, ite_false]
  rfl

/-- **UNIQUENESS OF BACK-SUBSTITUTION SOLUTION:** -/
theorem eq_backSubSolve_of_recurrence (C : FRSCode K) {t D : Nat} (Ai : Fin t → Fin (D + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1) (rhs f : Fin C.k → K)
    (hrec : ∀ idx : Fin C.k,
      KField.add (rhs idx)
        (KField.add (KField.mul (diagEntry C Ai e0 he0 idx) (f idx))
          (finSum (fun m : Fin C.k =>
            if m.val < idx.val then KField.mul (lowerEntry C Ai e0 idx.val m.val) (f m)
            else KField.zero))) = KField.zero) :
    ∀ idx : Fin C.k, f idx = backSubSolve C Ai e0 he0 rhs f idx := by
  have hstrong : ∀ (n : Nat), (hn : n < C.k) →
      f ⟨n, hn⟩ = backSubSolve C Ai e0 he0 rhs f ⟨n, hn⟩ := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih hn
    let idx : Fin C.k := ⟨n, hn⟩
    by_cases hdiag : diagEntry C Ai e0 he0 idx = KField.zero
    · rw [backSubSolve_eq_at_zero_diag C Ai e0 he0 rhs f idx hdiag]
    · rw [backSubSolve_eq_at_nonzero_diag C Ai e0 he0 rhs f idx hdiag]
      have hr := hrec idx
      have hsum_eq : finSum (fun m : Fin C.k =>
          if m.val < idx.val then KField.mul (lowerEntry C Ai e0 idx.val m.val) (f m) else KField.zero) =
          finSum (fun m : Fin C.k =>
            if m.val < idx.val then
              KField.mul (lowerEntry C Ai e0 idx.val m.val) (backSubSolve C Ai e0 he0 rhs f m)
            else KField.zero) := by
        apply finSum_congr; intro m
        by_cases hm : m.val < idx.val
        · simp only [hm, ite_true]
          rw [ih m.val hm m.isLt]
        · simp only [hm, ite_false]
      rw [hsum_eq] at hr
      have h1 : KField.add
          (KField.add (rhs idx)
            (finSum (fun m : Fin C.k =>
              if m.val < idx.val then
                KField.mul (lowerEntry C Ai e0 idx.val m.val) (backSubSolve C Ai e0 he0 rhs f m)
              else KField.zero)))
          (KField.mul (diagEntry C Ai e0 he0 idx) (f idx)) = KField.zero := by
        rw [KField.add_comm (KField.mul (diagEntry C Ai e0 he0 idx) (f idx))] at hr
        rw [← KField.add_assoc] at hr
        exact hr
      have h2 := KField.neg_eq_of_add_eq_zero h1
      have h3 := congrArg (KField.mul (KField.inv (diagEntry C Ai e0 he0 idx))) h2
      rw [← KField.mul_assoc, KField.inv_mul_cancel hdiag, KField.one_mul] at h3
      exact h3
  intro idx; exact hstrong idx.val idx.isLt

theorem backSubSolve_add (C : FRSCode K) {t D : Nat} (Ai : Fin t → Fin (D + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1) (rhs₁ rhs₂ fv₁ fv₂ : Fin C.k → K) :
    ∀ idx : Fin C.k,
      backSubSolve C Ai e0 he0 (fun i => KField.add (rhs₁ i) (rhs₂ i)) (fun i => KField.add (fv₁ i) (fv₂ i)) idx =
        KField.add (backSubSolve C Ai e0 he0 rhs₁ fv₁ idx) (backSubSolve C Ai e0 he0 rhs₂ fv₂ idx) := by
  have hstrong : ∀ (n : Nat), (hn : n < C.k) →
      backSubSolve C Ai e0 he0 (fun i => KField.add (rhs₁ i) (rhs₂ i)) (fun i => KField.add (fv₁ i) (fv₂ i)) ⟨n, hn⟩ =
        KField.add (backSubSolve C Ai e0 he0 rhs₁ fv₁ ⟨n, hn⟩) (backSubSolve C Ai e0 he0 rhs₂ fv₂ ⟨n, hn⟩) := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih hn
    let idx : Fin C.k := ⟨n, hn⟩
    by_cases hdiag : diagEntry C Ai e0 he0 idx = KField.zero
    · rw [backSubSolve_eq_at_zero_diag _ _ _ _ _ _ _ hdiag,
          backSubSolve_eq_at_zero_diag _ _ _ _ _ _ _ hdiag,
          backSubSolve_eq_at_zero_diag _ _ _ _ _ _ _ hdiag]
    · rw [backSubSolve_eq_at_nonzero_diag _ _ _ _ _ _ _ hdiag,
          backSubSolve_eq_at_nonzero_diag _ _ _ _ _ _ _ hdiag,
          backSubSolve_eq_at_nonzero_diag _ _ _ _ _ _ _ hdiag]
      have hsum : finSum (fun m : Fin C.k =>
          if m.val < idx.val then
            KField.mul (lowerEntry C Ai e0 idx.val m.val)
              (backSubSolve C Ai e0 he0 (fun i => KField.add (rhs₁ i) (rhs₂ i)) (fun i => KField.add (fv₁ i) (fv₂ i)) m)
          else KField.zero) =
          KField.add
            (finSum (fun m : Fin C.k =>
              if m.val < idx.val then
                KField.mul (lowerEntry C Ai e0 idx.val m.val) (backSubSolve C Ai e0 he0 rhs₁ fv₁ m)
              else KField.zero))
            (finSum (fun m : Fin C.k =>
              if m.val < idx.val then
                KField.mul (lowerEntry C Ai e0 idx.val m.val) (backSubSolve C Ai e0 he0 rhs₂ fv₂ m)
              else KField.zero)) := by
        rw [← finSum_add]
        apply finSum_congr; intro m
        by_cases hm : m.val < idx.val
        · simp only [hm, ite_true]
          rw [ih m.val hm m.isLt, KField.left_distrib]
        · simp only [hm, ite_false, KField.zero_add]
      rw [hsum]
      rw [← KField.left_distrib, ← KField.neg_add_distrib]
      congr 1; congr 1
      rw [KField.add_assoc, KField.add_assoc]
      congr 1
      rw [← KField.add_assoc (rhs₂ idx), KField.add_comm (rhs₂ idx), KField.add_assoc]
  intro idx; exact hstrong idx.val idx.isLt

theorem backSubSolve_smul (C : FRSCode K) {t D : Nat} (Ai : Fin t → Fin (D + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1) (c : K) (rhs fv : Fin C.k → K) :
    ∀ idx : Fin C.k,
      backSubSolve C Ai e0 he0 (fun i => KField.mul c (rhs i)) (fun i => KField.mul c (fv i)) idx =
        KField.mul c (backSubSolve C Ai e0 he0 rhs fv idx) := by
  have hstrong : ∀ (n : Nat), (hn : n < C.k) →
      backSubSolve C Ai e0 he0 (fun i => KField.mul c (rhs i)) (fun i => KField.mul c (fv i)) ⟨n, hn⟩ =
        KField.mul c (backSubSolve C Ai e0 he0 rhs fv ⟨n, hn⟩) := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih hn
    let idx : Fin C.k := ⟨n, hn⟩
    by_cases hdiag : diagEntry C Ai e0 he0 idx = KField.zero
    · rw [backSubSolve_eq_at_zero_diag _ _ _ _ _ _ _ hdiag,
          backSubSolve_eq_at_zero_diag _ _ _ _ _ _ _ hdiag]
    · rw [backSubSolve_eq_at_nonzero_diag _ _ _ _ _ _ _ hdiag,
          backSubSolve_eq_at_nonzero_diag _ _ _ _ _ _ _ hdiag]
      have hsum : finSum (fun m : Fin C.k =>
          if m.val < idx.val then
            KField.mul (lowerEntry C Ai e0 idx.val m.val)
              (backSubSolve C Ai e0 he0 (fun i => KField.mul c (rhs i)) (fun i => KField.mul c (fv i)) m)
          else KField.zero) =
          KField.mul c (finSum (fun m : Fin C.k =>
            if m.val < idx.val then
              KField.mul (lowerEntry C Ai e0 idx.val m.val) (backSubSolve C Ai e0 he0 rhs fv m)
            else KField.zero)) := by
        rw [← finSum_mul_left]
        apply finSum_congr; intro m
        by_cases hm : m.val < idx.val
        · simp only [hm, ite_true]
          rw [ih m.val hm m.isLt, ← KField.mul_assoc, KField.mul_comm _ c, KField.mul_assoc]
        · simp only [hm, ite_false, KField.mul_zero]
      rw [hsum, ← KField.left_distrib, KField.mul_neg, KField.mul_neg, KField.mul_neg,
          ← KField.mul_assoc, KField.mul_comm (KField.inv _) c, KField.mul_assoc]
  intro idx; exact hstrong idx.val idx.isLt

theorem backSubSolve_zero (C : FRSCode K) {t D : Nat} (Ai : Fin t → Fin (D + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1) :
    ∀ idx : Fin C.k,
      backSubSolve C Ai e0 he0 (fun _ => KField.zero) (fun _ => KField.zero) idx = KField.zero := by
  intro idx
  have h := backSubSolve_smul C Ai e0 he0 (KField.zero : K) (fun _ => KField.zero) (fun _ => KField.zero) idx
  have hz : (fun _ : Fin C.k => KField.mul (KField.zero : K) KField.zero) = fun _ => KField.zero := by
    funext _; exact KField.zero_mul _
  rw [hz, KField.zero_mul] at h
  exact h

theorem backSubSolve_finSum (C : FRSCode K) {t D : Nat} (Ai : Fin t → Fin (D + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1) {m : Nat} (rhs fv : Fin m → Fin C.k → K) :
    ∀ idx : Fin C.k,
      backSubSolve C Ai e0 he0 (fun i => finSum (fun ν => rhs ν i)) (fun i => finSum (fun ν => fv ν i)) idx =
        finSum (fun ν => backSubSolve C Ai e0 he0 (rhs ν) (fv ν) idx) := by
  induction m with
  | zero =>
    intro idx
    simp only [finSum]
    exact backSubSolve_zero C Ai e0 he0 idx
  | succ m ih =>
    intro idx
    simp only [finSum]
    rw [backSubSolve_add, ih]

/-- **FREE-INDEX CARDINALITY BOUND (`|Z_B| ≤ t - 1`) OVER ANY `KField K`:**
    Because `B(W) = sum_{i < t} Ai_i(e0) W^i` is nonzero of degree `≤ t - 1` and `omega^0, ..., omega^{k-1}`
    are pairwise distinct in `K`, AT MOST `t - 1` indices `idx : Fin k` satisfy `diagEntry idx = 0`! -/
def freeIndices (C : FRSCode K) {t D : Nat} (Ai : Fin t → Fin (D + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1) : List (Fin C.k) :=
  (List.finRange C.k).filter (fun idx => decide (diagEntry C Ai e0 he0 idx = KField.zero))

theorem freeIndices_nodup (C : FRSCode K) {t D : Nat} (Ai : Fin t → Fin (D + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1) : (freeIndices C Ai e0 he0).Nodup :=
  list_nodup_filter _ (List.nodup_finRange C.k)

theorem freeIndices_length_le (C : FRSCode K) {t D : Nat} (ht_pos : 1 ≤ t)
    (Ai : Fin t → Fin (D + 1) → K) (e0 : Nat) (he0 : e0 < D + 1)
    (hBne : ∃ i : Fin t, Ai i ⟨e0, he0⟩ ≠ KField.zero) :
    (freeIndices C Ai e0 he0).length ≤ t - 1 := by
  let Z := freeIndices C Ai e0 he0
  let pts : List K := Z.map (fun idx => KField.kpow C.omega idx.val)
  have hpts_len : pts.length = Z.length := List.length_map _
  have hpts_nd : pts.Nodup := by
    apply list_nodup_map _ (freeIndices_nodup C Ai e0 he0)
    intro a b heq
    exact Classical.byContradiction fun hne => C.homega_order a b hne heq
  have hpts_zero : ∀ x ∈ pts, evalPolyLt (fun i : Fin t => Ai i ⟨e0, he0⟩) x = KField.zero := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨idx, hidx, rfl⟩ := hx
    have hfilt := (List.mem_filter.mp hidx).2
    exact of_decide_eq_true hfilt
  have hbound := evalPolyLt_roots_lt ht_pos (fun i : Fin t => Ai i ⟨e0, he0⟩) hBne pts hpts_nd hpts_zero
  rw [hpts_len] at hbound
  exact hbound

/-- **THEOREM 2 (EXACT LOWER-TRIANGULAR SUBSPACE DECOMPOSITION, `dim ≤ t - 1`, ANY `KField K`):**
    Given `(A0, Ai)` with nonzero Y-part `(A_1, ..., A_t) ≠ 0` and minimal nonzero X-degree `e0`:
    EITHER:
      (Left: Early Obstruction): `∃ m < e0`, the polynomial `l ↦ A0 l m` is nonzero of degree `≤ d`
        and vanishes at EVERY `r : K` admitting a solution `f_r` of the recurrence!
    OR:
      (Right: Constant-Operator Affine Subspace of Dimension `m ≤ t - 1`):
        There exist `m ≤ t - 1`, a degree-`≤ d` particular curve `F0 : Fin (d+1) → Fin k → K`,
        and `m` Z-independent linearly independent basis vectors `H : Fin m → Fin k → K` such that
        for EVERY `r : K` and EVERY `f : Fin k → K` satisfying the recurrence at `r`, there exists
        `λ : Fin m → K` with `f = evalCurvePoly F0 r + sum_{ν < m} λ_ν * H_ν`! -/
theorem frs_subspace_decomposition (C : FRSCode K) {t d D : Nat}
    (ht_pos : 1 ≤ t)
    (A0 : Fin (d + 1) → Fin (D + C.k) → K) (Ai : Fin t → Fin (D + 1) → K)
    (hAi_ne : ∃ i : Fin t, ∃ e : Fin (D + 1), Ai i e ≠ KField.zero) :
    (∃ (p : Fin (d + 1) → K), (∃ l : Fin (d + 1), p l ≠ KField.zero) ∧
      ∀ (r : K) (f : Fin C.k → K),
        (∀ e : Fin (D + C.k), KField.add (evalPoly (fun l => A0 l e) r) (shiftOpCoeff C Ai f e.val) = KField.zero) →
        evalPoly p r = KField.zero)
    ∨
    (∃ (m : Nat) (_hm : m ≤ t - 1)
       (F0 : Fin (d + 1) → Fin C.k → K) (H : Fin m → Fin C.k → K),
      -- Linear independence of `H` over `K`
      (∀ c : Fin m → K,
        (∀ idx : Fin C.k, finSum (fun ν => KField.mul (c ν) (H ν idx)) = KField.zero) →
        ∀ ν : Fin m, c ν = KField.zero) ∧
      -- Exact affine containment of EVERY recurrence solution `f` at EVERY `r : K`
      (∀ (r : K) (f : Fin C.k → K),
        (∀ e : Fin (D + C.k), KField.add (evalPoly (fun l => A0 l e) r) (shiftOpCoeff C Ai f e.val) = KField.zero) →
        ∃ lam : Fin m → K, ∀ idx : Fin C.k,
          f idx = KField.add (evalCurvePoly F0 r idx) (finSum (fun ν => KField.mul (lam ν) (H ν idx))))) := by
  obtain ⟨he0, hBne, hmin⟩ := minNonzeroDeg_spec Ai hAi_ne
  let e0 := minNonzeroDeg Ai
  -- Check whether any `e < e0` has some `A0 l e ≠ 0`
  by_cases hearly : ∃ (e : Fin (D + C.k)), e.val < e0 ∧ ∃ l : Fin (d + 1), A0 l e ≠ KField.zero
  · left
    obtain ⟨e, he_lt, l0, hl0⟩ := hearly
    refine ⟨fun l => A0 l e, ⟨l0, hl0⟩, ?_⟩
    intro r f hrec
    have hre := hrec e
    -- Show `shiftOpCoeff C Ai f e.val = 0` because `e.val < e0`!
    have hsh0 : shiftOpCoeff C Ai f e.val = KField.zero := by
      unfold shiftOpCoeff
      rw [finSum_congr (g := fun _ => KField.zero)]
      · exact finSum_zero C.k
      · intro idx
        by_cases hc : idx.val ≤ e.val ∧ e.val - idx.val ≤ D
        · simp only [hc.1, hc.2, and_self, ite_true]
          have hsum0 : finSum (fun i : Fin t =>
              if h : e.val - idx.val < D + 1 then
                KField.mul (Ai i ⟨e.val - idx.val, h⟩) (KField.kpow C.omega (i.val * idx.val))
              else KField.zero) = KField.zero := by
            rw [finSum_congr (g := fun _ => KField.zero)]
            · exact finSum_zero t
            · intro i
              have hltD : e.val - idx.val < D + 1 := Nat.lt_succ_of_le hc.2
              simp only [hltD, dite_true]
              rw [hmin i ⟨e.val - idx.val, hltD⟩ (by simp; omega), KField.zero_mul]
          rw [hsum0, KField.mul_zero]
        · simp only [hc, ite_false]
    rw [hsh0, KField.add_zero] at hre
    exact hre
  · right
    let Z := freeIndices C Ai e0 he0
    let m := Z.length
    have hm : m ≤ t - 1 := freeIndices_length_le C ht_pos Ai e0 he0 hBne
    -- Shifted RHS for each `l : Fin (d + 1)`: `rhs l idx = A0 l (e0 + idx)`
    let rhs : Fin (d + 1) → Fin C.k → K := fun l idx =>
      A0 l ⟨e0 + idx.val, by have := idx.isLt; omega⟩
    let F0 : Fin (d + 1) → Fin C.k → K := fun l =>
      backSubSolve C Ai e0 he0 (rhs l) (fun _ => KField.zero)
    let H : Fin m → Fin C.k → K := fun ν =>
      backSubSolve C Ai e0 he0 (fun _ => KField.zero)
        (fun idx => if idx = Z[ν.val]'(ν.isLt) then KField.one else KField.zero)
    -- Every `Z[ν]` has `diagEntry = 0`!
    have hZ_diag : ∀ ν : Fin m, diagEntry C Ai e0 he0 (Z[ν.val]'(ν.isLt)) = KField.zero := by
      intro ν
      have hmem : Z[ν.val]'(ν.isLt) ∈ Z := List.getElem_mem ν.isLt
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    -- `H ν (Z[μ]) = δ_{ν, μ}`!
    have hH_delta : ∀ ν μ : Fin m,
        H ν (Z[μ.val]'(μ.isLt)) = if μ = ν then KField.one else KField.zero := by
      intro ν μ
      unfold H
      rw [backSubSolve_eq_at_zero_diag C Ai e0 he0 _ _ _ (hZ_diag μ)]
      have hiff : Z[μ.val]'(μ.isLt) = Z[ν.val]'(ν.isLt) ↔ μ = ν := by
        constructor
        · intro heq
          have hnd := freeIndices_nodup C Ai e0 he0
          exact Fin.ext (list_nodup_getElem_inj hnd μ.isLt ν.isLt heq)
        · intro heq; subst heq; rfl
      by_cases h : μ = ν
      · subst h; simp
      · simp [h, show Z[μ.val]'(μ.isLt) ≠ Z[ν.val]'(ν.isLt) from fun he => h (hiff.mp he)]
    refine ⟨m, hm, F0, H, ?_, ?_⟩
    · -- Linear independence of `H` over `K` in 5 lines!
      intro c hzero ν
      have hval := hzero (Z[ν.val]'(ν.isLt))
      have hcollapse : finSum (fun μ : Fin m => KField.mul (c μ) (H μ (Z[ν.val]'(ν.isLt)))) = c ν := by
        rw [finSum_congr (g := fun μ : Fin m => if μ = ν then c ν else KField.zero)]
        · exact finSum_single ν (c ν)
        · intro μ
          rw [hH_delta μ ν]
          by_cases h : μ = ν
          · subst h; simp [KField.mul_one]
          · simp [h, Ne.symm h, KField.mul_zero]
      rw [hcollapse] at hval
      exact hval
    · -- Exact affine containment for EVERY `r` and EVERY solution `f`!
      intro r f hrec
      let lam : Fin m → K := fun ν => f (Z[ν.val]'(ν.isLt))
      refine ⟨lam, ?_⟩
      -- Show `f` satisfies the lower-triangular system with `rhs_r(idx) = evalPoly (fun l => rhs l idx) r`
      let rhs_r : Fin C.k → K := fun idx => evalPoly (fun l => rhs l idx) r
      have hf_rec : ∀ idx : Fin C.k,
          KField.add (rhs_r idx)
            (KField.add (KField.mul (diagEntry C Ai e0 he0 idx) (f idx))
              (finSum (fun j : Fin C.k =>
                if j.val < idx.val then KField.mul (lowerEntry C Ai e0 idx.val j.val) (f j)
                else KField.zero))) = KField.zero := by
        intro idx
        have he := hrec ⟨e0 + idx.val, by have := idx.isLt; omega⟩
        rw [shiftOpCoeff_lowerTriangular C Ai e0 he0 hmin f idx] at he
        exact he
      have hf_eq := eq_backSubSolve_of_recurrence C Ai e0 he0 rhs_r f hf_rec
      -- Also `f` at every `diag = 0` index equals `finSum_ν (lam ν * δ_{idx, Z[ν]})`!
      let fv_comb : Fin C.k → K := fun idx =>
        finSum (fun ν : Fin m =>
          KField.mul (lam ν) (if idx = Z[ν.val]'(ν.isLt) then KField.one else KField.zero))
      have hfv_eq : ∀ idx : Fin C.k, diagEntry C Ai e0 he0 idx = KField.zero → fv_comb idx = f idx := by
        intro idx hdz
        have hmem : idx ∈ Z := List.mem_filter.mpr ⟨List.mem_finRange idx, decide_eq_true hdz⟩
        obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.getElem_of_mem hmem
        let ν0 : Fin m := ⟨pos, hpos_lt⟩
        unfold fv_comb
        rw [finSum_congr (g := fun ν : Fin m => if ν = ν0 then f idx else KField.zero)]
        · exact finSum_single ν0 (f idx)
        · intro ν
          have hiff : idx = Z[ν.val]'(ν.isLt) ↔ ν = ν0 := by
            constructor
            · intro heq
              have hnd := freeIndices_nodup C Ai e0 he0
              have heq2 : Z[ν.val]'(ν.isLt) = Z[ν0.val]'(ν0.isLt) := by rw [← heq, hpos_eq]
              exact Fin.ext (list_nodup_getElem_inj hnd ν.isLt ν0.isLt heq2)
            · intro heq; subst heq; exact hpos_eq.symm
          by_cases hν : ν = ν0
          · subst hν
            have heq : idx = Z[ν0.val]'(ν0.isLt) := hpos_eq.symm
            simp only [heq, ite_true, KField.mul_one, lam]
          · simp [hν, show idx ≠ Z[ν.val]'(ν.isLt) from fun h => hν (hiff.mp h), KField.mul_zero]
      have hbs_fv : ∀ idx : Fin C.k,
          backSubSolve C Ai e0 he0 rhs_r f idx = backSubSolve C Ai e0 he0 rhs_r fv_comb idx := by
        have hst : ∀ (n : Nat), (hn : n < C.k) →
            backSubSolve C Ai e0 he0 rhs_r f ⟨n, hn⟩ = backSubSolve C Ai e0 he0 rhs_r fv_comb ⟨n, hn⟩ := by
          intro n
          refine Nat.strongRecOn n ?_
          intro n ih hn
          let idx : Fin C.k := ⟨n, hn⟩
          by_cases hdiag : diagEntry C Ai e0 he0 idx = KField.zero
          · rw [backSubSolve_eq_at_zero_diag _ _ _ _ _ _ _ hdiag,
                backSubSolve_eq_at_zero_diag _ _ _ _ _ _ _ hdiag]
            exact (hfv_eq idx hdiag).symm
          · rw [backSubSolve_eq_at_nonzero_diag _ _ _ _ _ _ _ hdiag,
                backSubSolve_eq_at_nonzero_diag _ _ _ _ _ _ _ hdiag]
            congr 1; congr 1; congr 1
            apply finSum_congr; intro j
            by_cases hj : j.val < idx.val
            · simp only [hj, ite_true]; rw [ih j.val hj j.isLt]
            · simp only [hj, ite_false]
        intro idx; exact hst idx.val idx.isLt
      intro idx
      rw [hf_eq idx, hbs_fv idx]
      have hsplit_bs : backSubSolve C Ai e0 he0 rhs_r fv_comb idx =
          KField.add (backSubSolve C Ai e0 he0 rhs_r (fun _ => KField.zero) idx)
                     (backSubSolve C Ai e0 he0 (fun _ => KField.zero) fv_comb idx) := by
        have h := backSubSolve_add C Ai e0 he0 rhs_r (fun _ => KField.zero) (fun _ => KField.zero) fv_comb idx
        have h0 : (fun i => KField.add (rhs_r i) KField.zero) = rhs_r := by
          funext i; exact KField.add_zero _
        have h1 : (fun i => KField.add KField.zero (fv_comb i)) = fv_comb := by
          funext i; exact KField.zero_add _
        rw [h0, h1] at h
        exact h
      rw [hsplit_bs]
      congr 1
      · unfold evalCurvePoly F0 evalPoly
        have hrhs_exp : rhs_r = fun i => finSum (fun l : Fin (d + 1) => KField.mul (KField.kpow r l.val) (rhs l i)) := by
          funext i; unfold rhs_r evalPoly
          apply finSum_congr; intro l; exact KField.mul_comm _ _
        have hz_exp2 : (fun _ : Fin C.k => (KField.zero : K)) =
            fun _ => finSum (fun l : Fin (d + 1) => KField.mul (KField.kpow r l.val) KField.zero) := by
          funext _; rw [finSum_congr (g := fun _ => KField.zero)]
          · exact (finSum_zero (d + 1)).symm
          · intro _; exact KField.mul_zero _
        have hstep := backSubSolve_finSum C Ai e0 he0
          (fun l i => KField.mul (KField.kpow r l.val) (rhs l i))
          (fun l _ => KField.mul (KField.kpow r l.val) KField.zero) idx
        rw [← hrhs_exp, ← hz_exp2] at hstep
        rw [hstep]
        apply finSum_congr; intro l
        rw [backSubSolve_smul, KField.mul_comm]
      · have hz_exp : (fun _ : Fin C.k => (KField.zero : K)) =
            fun _ => finSum (fun ν : Fin m => KField.mul (lam ν) KField.zero) := by
          funext _; rw [finSum_congr (g := fun _ => KField.zero)]
          · exact (finSum_zero m).symm
          · intro _; exact KField.mul_zero _
        have hstep := backSubSolve_finSum C Ai e0 he0
          (fun ν _ => KField.mul (lam ν) KField.zero)
          (fun ν i => KField.mul (lam ν) (if i = Z[ν.val]'(ν.isLt) then KField.one else KField.zero)) idx
        rw [← hz_exp] at hstep
        change backSubSolve C Ai e0 he0 (fun _ => KField.zero)
          (fun i => finSum (fun ν => KField.mul (lam ν) (if i = Z[ν.val]'(ν.isLt) then KField.one else KField.zero))) idx = _
        rw [hstep]
        apply finSum_congr; intro ν
        rw [backSubSolve_smul]

end SubspaceKernel

-- =============================================================================
-- 4. Formal Separation Theorem: Why FRI Cosets (`zeta^s = 1`) Blow Up Kernel Dim!
-- =============================================================================

section CosetSeparation

variable {K : Type} [KField K]

/-- **FORMAL SEPARATION THEOREM (FRI COSET KERNEL BLOWUP):**
    If `zeta^s = 1` (a FRI coset generator of order `s`) and `s * q ≤ k`, then the `q` monomials
    `g_r(X) = X^{s * r}` (`r : Fin q`) are linearly independent over `K` AND EVERY ONE of them
    satisfies `g_r(zeta * X) - g_r(X) = 0` identically!
    Hence a FRI coset operator has kernel dimension `≥ k / s` (exponential list blowup), whereas
    Theorem 2 proves shift-chain `FRS_{s, omega}` (`ord(omega) ≥ k`) locks kernel dimension `≤ t - 1`! -/
theorem fri_coset_kernel_blowup {s q k : Nat} (hs_pos : 1 ≤ s) (hsq : s * q ≤ k)
    (zeta : K) (hzeta : KField.kpow zeta s = KField.one) :
    let basis : Fin q → Fin k → K := fun r idx =>
      if idx.val = s * r.val then KField.one else KField.zero
    -- (1) Linearly independent over `K` (dimension ≥ q = k / s)
    (∀ c : Fin q → K,
      (∀ idx : Fin k, finSum (fun r => KField.mul (c r) (basis r idx)) = KField.zero) →
      ∀ r : Fin q, c r = KField.zero) ∧
    -- (2) Every `basis r` lies in `ker(f ↦ f(zeta * X) - f(X))`!
    (∀ (r : Fin q) (x : K),
      KField.sub (evalPolyLt (basis r) (KField.mul zeta x)) (evalPolyLt (basis r) x) = KField.zero) := by
  intro basis
  constructor
  · intro c hzero r
    let idx0 : Fin k := ⟨s * r.val, by
      calc s * r.val < s * (r.val + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ s * q := Nat.mul_le_mul_left s (Nat.succ_le_of_lt r.isLt)
      _ ≤ k := hsq⟩
    have hv := hzero idx0
    have hcol : finSum (fun r' : Fin q => KField.mul (c r') (basis r' idx0)) = c r := by
      rw [finSum_congr (g := fun r' : Fin q => if r' = r then c r else KField.zero)]
      · exact finSum_single r (c r)
      · intro r'
        simp only [basis, idx0]
        have hiff : s * r.val = s * r'.val ↔ r' = r := by
          constructor
          · intro heq
            have : r.val = r'.val := Nat.eq_of_mul_eq_mul_left hs_pos heq
            exact Fin.ext this.symm
          · intro heq; subst heq; rfl
        by_cases hr' : r' = r
        · subst hr'; simp [KField.mul_one]
        · simp [hr', show s * r.val ≠ s * r'.val from fun h => hr' (hiff.mp h), KField.mul_zero]
    rw [hcol] at hv
    exact hv
  · intro r x
    let idx0 : Fin k := ⟨s * r.val, by
      calc s * r.val < s * (r.val + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ s * q := Nat.mul_le_mul_left s (Nat.succ_le_of_lt r.isLt)
      _ ≤ k := hsq⟩
    have heval : ∀ y : K, evalPolyLt (basis r) y = KField.kpow y (s * r.val) := by
      intro y
      unfold evalPolyLt
      rw [finSum_congr (g := fun idx : Fin k => if idx = idx0 then KField.kpow y (s * r.val) else KField.zero)]
      · exact finSum_single idx0 _
      · intro idx
        simp only [basis, idx0]
        have hiff : idx.val = s * r.val ↔ idx = idx0 := by
          constructor
          · intro h; exact Fin.ext h
          · intro h; rw [h]
        by_cases hi : idx = idx0
        · subst hi; simp [idx0, KField.one_mul]
        · have hne : idx.val ≠ s * r.val := fun h => hi (hiff.mp h)
          change KField.mul (if idx.val = s * r.val then KField.one else KField.zero) (KField.kpow y idx.val) =
                 if idx = idx0 then KField.kpow y (s * r.val) else KField.zero
          simp only [hne, hi, ite_false, KField.zero_mul]
    rw [heval (KField.mul zeta x), heval x, KField.mul_kpow, KField.kpow_mul, hzeta]
    have hone_pow : ∀ n : Nat, KField.kpow (KField.one : K) n = KField.one := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [KField.kpow, ih, KField.one_mul]
    rw [hone_pow r.val, KField.one_mul, KField.sub_self]

end CosetSeparation

end FRSKernel
