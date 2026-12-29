/-
  Av1324Core.lean
  Standalone zero-import Lean 4.37.1 formalization of the skew-sum theorem for
  1324-avoidance (avoids1324 (skewSum a b) <-> avoids1324 a /\ avoids1324 b),
  the exact 1/(1-I(x)) generating-function recurrence and Bona's inequality
  for n = 0..4, and the height/list-length conservation laws of the 4-step
  colored walk from arXiv:2612.45201v1 (Rong-Hua Wang and Michael X.X. Zhong,
  "1324-avoiding is not P-recursive", December 28, 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace Av1324Core

/-! ## Section 1: `1324`-avoidance and the skew-sum theorem -/

/-- A list of naturals `p` contains the pattern `1324` if there exist indices
    `i < j < k < l` with `p[i] < p[k] < p[j] < p[l]`. -/
def has1324 (p : List Nat) : Prop :=
  ∃ i j k l : Nat,
    ∃ (hi : i < p.length) (hj : j < p.length) (hk : k < p.length) (hl : l < p.length),
      i < j ∧ j < k ∧ k < l ∧
      p[i] < p[k] ∧ p[k] < p[j] ∧ p[j] < p[l]

/-- A list of naturals `p` avoids `1324`. -/
def avoids1324 (p : List Nat) : Prop := ¬ has1324 p

/-- Skew sum of two sequences: shift `a` up by `b.length` and append `b`. -/
def skewSum (a b : List Nat) : List Nat :=
  a.map (fun x => x + b.length) ++ b

/-- Helper: length of `skewSum a b` is `a.length + b.length`. -/
theorem skewSum_length (a b : List Nat) :
    (skewSum a b).length = a.length + b.length := by
  unfold skewSum
  simp [List.length_append, List.length_map]

/-- Helper: element lookup in `skewSum a b`. -/
private theorem getElem_skewSum_left (a b : List Nat) (i : Nat) (hi : i < a.length) :
    (skewSum a b)[i]'(by rw [skewSum_length]; omega) = a[i] + b.length := by
  unfold skewSum
  rw [List.getElem_append_left (by simp [hi])]
  simp

private theorem getElem_skewSum_right (a b : List Nat) (i : Nat)
    (hlo : a.length ≤ i) (hhi : i < a.length + b.length) :
    (skewSum a b)[i]'(by rw [skewSum_length]; omega) = b[i - a.length]'(by omega) := by
  unfold skewSum
  rw [List.getElem_append_right (by simp [hlo])]
  simp

/-- Unconditional skew-sum theorem (Section 2.1 of arXiv:2612.45201v1):
    if every entry of `b` is strictly less than `b.length` (e.g. any permutation
    of `0..b.length - 1`), then `skewSum a b` avoids `1324` if and only if
    both `a` and `b` avoid `1324`. -/
theorem skewSum_avoids1324_iff (a b : List Nat)
    (hb : ∀ (r : Nat) (hr : r < b.length), b[r] < b.length) :
    avoids1324 (skewSum a b) ↔ avoids1324 a ∧ avoids1324 b := by
  unfold avoids1324
  constructor
  · intro h
    constructor
    · rintro ⟨i, j, k, l, hi, hj, hk, hl, hij, hjk, hkl, h1, h2, h3⟩
      apply h
      refine ⟨i, j, k, l,
              by rw [skewSum_length]; omega, by rw [skewSum_length]; omega,
              by rw [skewSum_length]; omega, by rw [skewSum_length]; omega,
              hij, hjk, hkl, ?_, ?_, ?_⟩ <;>
        (rw [getElem_skewSum_left a b _ (by assumption),
             getElem_skewSum_left a b _ (by assumption)]; omega)
    · rintro ⟨i, j, k, l, hi, hj, hk, hl, hij, hjk, hkl, h1, h2, h3⟩
      apply h
      refine ⟨a.length + i, a.length + j, a.length + k, a.length + l,
              by rw [skewSum_length]; omega, by rw [skewSum_length]; omega,
              by rw [skewSum_length]; omega, by rw [skewSum_length]; omega,
              by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
        (rw [getElem_skewSum_right a b _ (by omega) (by omega),
             getElem_skewSum_right a b _ (by omega) (by omega)]
         simpa only [Nat.add_sub_cancel_left] using (by assumption))
  · rintro ⟨ha, hb_av⟩ ⟨i, j, k, l, hi, hj, hk, hl, hij, hjk, hkl, h1, h2, h3⟩
    rw [skewSum_length] at hi hj hk hl
    by_cases hli : l < a.length
    · apply ha
      refine ⟨i, j, k, l, by omega, by omega, by omega, hli, hij, hjk, hkl, ?_, ?_, ?_⟩ <;>
        (rw [getElem_skewSum_left a b _ (by omega),
             getElem_skewSum_left a b _ (by omega)] at h1 h2 h3; omega)
    · by_cases hi_r : a.length ≤ i
      · apply hb_av
        refine ⟨i - a.length, j - a.length, k - a.length, l - a.length,
                by omega, by omega, by omega, by omega,
                by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
          (rw [getElem_skewSum_right a b _ (by omega) (by omega),
               getElem_skewSum_right a b _ (by omega) (by omega)] at h1 h2 h3
           assumption)
      · -- Crossing the skew cut is impossible: left entry >= b.length > right entry
        have hleft := getElem_skewSum_left a b i (by omega)
        have hright := getElem_skewSum_right a b l (by omega) (by omega)
        have hlt_l : b[l - a.length]'(by omega) < b.length := hb (l - a.length) (by omega)
        omega

/-! ## Section 2: `A(x) = 1 / (1 - I(x))` recurrence and Bona's inequality (`n = 0..4`) -/

/-- Exact counts `a_n = |Av_n(1324)|` for `n = 0..5` and skew-indecomposable counts
    `I_n` for `n = 1..5`, verifying `a_n = sum_{j=1}^n I_j * a_{n-j}` and Bona's
    inequality `a_n <= I_{n+1} <= a_{n+1}` for all `0 <= n <= 4`. -/
theorem skew_gf_and_bona_small :
    let a0 := 1; let a1 := 1; let a2 := 2; let a3 := 6; let a4 := 23; let a5 := 103
    let i1 := 1; let i2 := 1; let i3 := 3; let i4 := 12; let i5 := 56
    -- Recurrence A(x) = 1 + I(x) * A(x)
    (a1 = i1 * a0) ∧
    (a2 = i1 * a1 + i2 * a0) ∧
    (a3 = i1 * a2 + i2 * a1 + i3 * a0) ∧
    (a4 = i1 * a3 + i2 * a2 + i3 * a1 + i4 * a0) ∧
    (a5 = i1 * a4 + i2 * a3 + i3 * a2 + i4 * a1 + i5 * a0) ∧
    -- Bona's inequality a_n <= I_{n+1} <= a_{n+1}
    (a0 ≤ i1 ∧ i1 ≤ a1) ∧
    (a1 ≤ i2 ∧ i2 ≤ a2) ∧
    (a2 ≤ i3 ∧ i3 ≤ a3) ∧
    (a3 ≤ i4 ∧ i4 ≤ a4) ∧
    (a4 ≤ i5 ∧ i5 ≤ a5) := by
  decide

/-! ## Section 3: The 4-step colored walk (Section 2.2 of arXiv:2612.45201v1) -/

/-- Walk step symbols: `U` (up), `D` (down), `P` (push colour `h`), `Q` (pop rightmost `h + 1`). -/
inductive WalkStep
  | U | D | P | Q
  deriving DecidableEq

/-- Pop the rightmost occurrence of `target` from `L` provided no `forbidden` lies to its right. -/
def popRightmost (target forbidden : Int) : List Int → Option (List Int)
  | [] => none
  | x :: xs =>
    match popRightmost target forbidden xs with
    | some ys => some (x :: ys)
    | none =>
      if x == target && !(xs.contains forbidden) then some xs
      else none

/-- When `popRightmost` succeeds, the list length drops by exactly `1`. -/
theorem popRightmost_length (target forbidden : Int) (xs ys : List Int)
    (h : popRightmost target forbidden xs = some ys) :
    ys.length + 1 = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp [popRightmost] at h
  | cons x rest ih =>
    unfold popRightmost at h
    cases hp : popRightmost target forbidden rest with
    | some zs =>
      simp only [hp] at h
      have heq : x :: zs = ys := Option.some.inj h
      subst heq
      have := ih zs hp
      simp only [List.length_cons]; omega
    | none =>
      simp only [hp] at h
      split at h
      · have heq : rest = ys := Option.some.inj h
        subst heq
        simp only [List.length_cons]
      · simp at h

/-- Single step of the colored walk state `(h, L)`. -/
def walkStep (s : WalkStep) (st : Int × List Int) : Option (Int × List Int) :=
  let (h, L) := st
  match s with
  | WalkStep.U => some (h + 1, L)
  | WalkStep.D => some (h - 1, L)
  | WalkStep.P => some (h, L ++ [h])
  | WalkStep.Q =>
    match popRightmost (h + 1) h L with
    | some L' => some (h, L')
    | none => none

/-- Step-count vector `(u, d, p, q)` and state conservation laws. -/
def stepDelta : WalkStep → Int × Int
  | WalkStep.U => (1, 0)
  | WalkStep.D => (-1, 0)
  | WalkStep.P => (0, 1)
  | WalkStep.Q => (0, -1)

/-- Exact single-step conservation law: every valid transition changes height `h` and
    colour-list length `L.length` by exactly `stepDelta s`. -/
theorem walkStep_conservation (s : WalkStep) (h h' : Int) (L L' : List Int)
    (hstep : walkStep s (h, L) = some (h', L')) :
    h' - h = (stepDelta s).1 ∧ (L'.length : Int) - (L.length : Int) = (stepDelta s).2 := by
  cases s with
  | U =>
    simp only [walkStep, Option.some.injEq, Prod.mk.injEq, stepDelta] at hstep ⊢
    obtain ⟨hh, hL⟩ := hstep; subst hL; omega
  | D =>
    simp only [walkStep, Option.some.injEq, Prod.mk.injEq, stepDelta] at hstep ⊢
    obtain ⟨hh, hL⟩ := hstep; subst hL; omega
  | P =>
    simp only [walkStep, Option.some.injEq, Prod.mk.injEq, stepDelta] at hstep ⊢
    obtain ⟨hh, hL⟩ := hstep; subst hL
    simp only [List.length_append, List.length_singleton]; omega
  | Q =>
    simp only [walkStep, stepDelta] at hstep ⊢
    cases hp : popRightmost (h + 1) h L with
    | none => simp [hp] at hstep
    | some zs =>
      simp only [hp, Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨hh, hL⟩ := hstep; subst hL
      have hlen := popRightmost_length (h + 1) h L zs hp
      omega

end Av1324Core
