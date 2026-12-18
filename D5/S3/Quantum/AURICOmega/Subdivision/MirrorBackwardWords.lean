/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorBackwardWords
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorBackwardWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A word of corner and central steps acts on pairs of polynomials by (P, Q) -> (X P + Q, Q) for a corner step and (P, Q) -> (Q, Q + 2 P) for a central step, the head acting last. Over an ordered field F with w in F, for polynomials P, Q over a ring R with Q(w) != 0 and P(w) / Q(w) >= 0 and a word with w >= 0 or without corner steps, the image pair (P_l, Q_l) has Q_l(w) != 0, P_l(w) / Q_l(w) >= 0, and the backward reading of the word at w from 2 P(w) / Q(w) is 2 P_l(w) / Q_l(w). For real lam, x >= 0, a real start t and n steps of the mirror-line reading, t = back(lam^(-1), x, l) for an admissible word l of length n (lam > 0 or no corner step) implies that the n-th point of the orbit of t is x, and the converse holds when x != 0 or lam != 0. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` sends `t > 2` to `lam * (t - 2)`
(corner step) and `t ≤ 2` to `2 / t - 1` (central step). The backward reading
`back w ρ l` of `MirrorEvenBlocks` reads a word `l` of corner steps (`true`) and central steps
(`false`) backwards from `ρ`: a corner step is inverted by `u ↦ 2 + w * u`, a central step by
`u ↦ 2 / (1 + u)`, and the head of the word is the first forward step.

**Polynomial pairs.** `backPair l (P, Q)` lets a word act on a pair of polynomials, a corner step
by `(P, Q) ↦ (X * P + Q, Q)` and a central step by `(P, Q) ↦ (Q, Q + 2 * P)`, the head acting
last. `back_eq_backPair`: over an ordered field `F`, for `w : F` and polynomials `P`, `Q` over a
commutative ring `R` with `Q(w) ≠ 0`, `0 ≤ P(w) / Q(w)`, and a word with `0 ≤ w` or without corner
steps, the image pair `(P_l, Q_l)` has `Q_l(w) ≠ 0`, `0 ≤ P_l(w) / Q_l(w)`, and the backward
reading of the word at `w` from `2 * P(w) / Q(w)` is `2 * P_l(w) / Q_l(w)`.

**Reaching words.** `mirrorStep_iterate_eq_back`: for real `lam` and `x ≥ 0`, call a word
admissible when `0 < lam` or it has no corner step. A start `t` that is the backward reading
`back lam⁻¹ x l` of an admissible word of length `n` reaches `x` after `n` steps, and when
`x ≠ 0` or `lam ≠ 0` every start reaching `x` after `n` steps is such a reading. Here
`lam⁻¹ = 0` for `lam = 0`, and division by `0` gives `0`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords

open Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks

/-- The action of a word on a pair of polynomials; the head acts last, as in `back`:
a corner step sends `(P, Q)` to `(X * P + Q, Q)`, a central step to `(Q, Q + 2 * P)`. -/
noncomputable def backPair {R : Type*} [CommRing R] : List Bool → R[X] × R[X] → R[X] × R[X]
  | [], p => p
  | true :: l, p => (X * (backPair l p).1 + (backPair l p).2, (backPair l p).2)
  | false :: l, p => ((backPair l p).2, (backPair l p).2 + 2 * (backPair l p).1)

/-- Let `F` be an ordered field, `w ∈ F`, `R` a commutative ring with an algebra map to `F`,
`P`, `Q` polynomials over `R` with `Q(w) ≠ 0` and `0 ≤ P(w) / Q(w)`, and `l` a word with
`0 ≤ w` or without corner steps. Then `(P_l, Q_l) = backPair l (P, Q)` satisfies `Q_l(w) ≠ 0`,
`0 ≤ P_l(w) / Q_l(w)`, and `back w (2 * P(w) / Q(w)) l = 2 * P_l(w) / Q_l(w)`. -/
theorem back_eq_backPair {R F : Type*} [CommRing R] [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Algebra R F] {w : F} {P Q : R[X]} {l : List Bool}
    (hl : 0 ≤ w ∨ true ∉ l) (hQ : aeval w Q ≠ 0) (hx : 0 ≤ aeval w P / aeval w Q) :
    aeval w (backPair l (P, Q)).2 ≠ 0 ∧
      0 ≤ aeval w (backPair l (P, Q)).1 / aeval w (backPair l (P, Q)).2 ∧
      back w (2 * aeval w P / aeval w Q) l =
        2 * aeval w (backPair l (P, Q)).1 / aeval w (backPair l (P, Q)).2 := by
  induction l with
  | nil => exact ⟨hQ, hx, rfl⟩
  | cons b l ih =>
    have hl' : 0 ≤ w ∨ true ∉ l :=
      hl.imp id fun h hm => h (List.mem_cons_of_mem _ hm)
    obtain ⟨hq, hr, hback⟩ := ih hl'
    set p := aeval w (backPair l (P, Q)).1 with hp
    set q := aeval w (backPair l (P, Q)).2 with hqdef
    cases b with
    | true =>
      have hw : 0 ≤ w := hl.resolve_right (by simp)
      have hv1 : aeval w (backPair (true :: l) (P, Q)).1 = w * p + q := by
        simp only [backPair, map_add, map_mul, aeval_X, p, q]
      have hv2 : aeval w (backPair (true :: l) (P, Q)).2 = q := by
        simp only [backPair, q]
      rw [hv1, hv2, back, hback]
      have hratio : (w * p + q) / q = w * (p / q) + 1 := by field_simp
      refine ⟨hq, ?_, ?_⟩
      · rw [hratio]; have := mul_nonneg hw hr; linarith
      · field_simp
        ring
    | false =>
      have hv1 : aeval w (backPair (false :: l) (P, Q)).1 = q := by
        simp only [backPair, q]
      have hv2 : aeval w (backPair (false :: l) (P, Q)).2 = q + 2 * p := by
        simp only [backPair, map_add, map_mul, map_ofNat, p, q]
      rw [hv1, hv2, back, hback]
      have hfac : q + 2 * p = q * (1 + 2 * (p / q)) := by field_simp
      have hpos : 0 < 1 + 2 * (p / q) := by linarith
      have hne : q + 2 * p ≠ 0 := by rw [hfac]; exact mul_ne_zero hq hpos.ne'
      refine ⟨hne, ?_, ?_⟩
      · rw [hfac, div_mul_eq_div_div, div_self hq]; positivity
      · have h1 : 1 + 2 * p / q = (q + 2 * p) / q := by field_simp
        rw [h1, div_div_eq_mul_div]

/-- Let `lam` be real, `x ≥ 0`, `t` real and `n` natural; call a word admissible when
`0 < lam` or it has no corner step. If `t = back lam⁻¹ x l` for an admissible word `l` of
length `n`, then the `n`-th point of the orbit of `t` under `mirrorStep lam` is `x`. Conversely,
if `x ≠ 0` or `lam ≠ 0` and the `n`-th point of the orbit of `t` is `x`, then `t = back lam⁻¹ x l`
for an admissible word `l` of length `n`. -/
theorem mirrorStep_iterate_eq_back {lam x : ℝ} (hx : 0 ≤ x) (t : ℝ) (n : ℕ) :
    ((∃ l : List Bool, l.length = n ∧ (0 < lam ∨ true ∉ l) ∧ t = back lam⁻¹ x l) →
      (mirrorStep lam)^[n] t = x) ∧
    (x ≠ 0 ∨ lam ≠ 0 → (mirrorStep lam)^[n] t = x →
      ∃ l : List Bool, l.length = n ∧ (0 < lam ∨ true ∉ l) ∧ t = back lam⁻¹ x l) := by
  -- Readings of admissible words are nonnegative: `back_eq_backPair` at `P = x / 2`, `Q = 1`.
  have hread : ∀ l : List Bool, (0 < lam ∨ true ∉ l) → 0 ≤ back lam⁻¹ x l := by
    intro l hl
    have h := back_eq_backPair (R := ℝ) (w := lam⁻¹) (P := C (x / 2)) (Q := 1) (l := l)
      (hl.imp (fun h => (inv_pos.2 h).le) id) (by simp) (by simp; linarith)
    have hx2 : 2 * aeval lam⁻¹ (C (x / 2)) / aeval lam⁻¹ (1 : ℝ[X]) = x := by simp; ring
    rw [hx2] at h
    rw [h.2.2, mul_div_assoc]
    exact mul_nonneg zero_le_two h.2.1
  have hadm : ∀ (b : Bool) (l : List Bool), (0 < lam ∨ true ∉ b :: l) → (0 < lam ∨ true ∉ l) :=
    fun b l h => h.imp id fun h hm => h (List.mem_cons_of_mem _ hm)
  -- Readings of nonempty admissible words are positive.
  have hpos : ∀ (b : Bool) (l : List Bool), (0 < lam ∨ true ∉ b :: l) →
      0 < back lam⁻¹ x (b :: l) := by
    intro b l hl
    have hs := hread l (hadm b l hl)
    cases b with
    | true =>
      have hlam : 0 < lam := hl.resolve_right (by simp)
      have := mul_nonneg (inv_pos.2 hlam).le hs
      simp only [back]; linarith
    | false =>
      simp only [back]; positivity
  -- ① the inverse corner step is a section for `0 < lam`.
  have hcorner : ∀ s : ℝ, 0 < lam → 0 ≤ s → mirrorStep lam (2 + lam⁻¹ * s) = s := by
    intro s hlam hs
    rcases hs.lt_or_eq with hs | rfl
    · have h2 : 2 < 2 + lam⁻¹ * s := by have := mul_pos (inv_pos.2 hlam) hs; linarith
      simp only [mirrorStep, h2, ite_true]
      field_simp
      ring
    · simp only [mirrorStep, mul_zero, add_zero, lt_irrefl, ite_false]
      norm_num
  -- ② the inverse central step is a section.
  have hcentral : ∀ s : ℝ, 0 ≤ s → mirrorStep lam (2 / (1 + s)) = s := by
    intro s hs
    have h2 : ¬ 2 < 2 / (1 + s) := by
      rw [not_lt, div_le_iff₀ (by linarith)]; linarith
    simp only [mirrorStep, h2, ite_false]
    rw [div_div_eq_mul_div]
    field_simp
    ring
  -- ③ the preimages of `y` with `0 < y`, or `y = 0` and `lam ≠ 0`, are these two.
  have hpre : ∀ t y : ℝ, mirrorStep lam t = y → (0 < y ∨ (y = 0 ∧ lam ≠ 0)) →
      (0 < lam ∧ t = 2 + lam⁻¹ * y) ∨ t = 2 / (1 + y) := by
    intro t y hty hy
    by_cases h2 : 2 < t
    · simp only [mirrorStep, h2, ite_true] at hty
      rcases hy with hy | ⟨rfl, hlam⟩
      · have hlam : 0 < lam := by
          by_contra hle
          have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) (by linarith : 0 ≤ t - 2)
          linarith
        refine Or.inl ⟨hlam, ?_⟩
        rw [← hty]
        field_simp
        ring
      · rcases mul_eq_zero.1 hty with h | h
        · exact absurd h hlam
        · linarith
    · simp only [mirrorStep, h2, ite_false] at hty
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [div_zero, zero_sub] at hty
        rcases hy with hy | ⟨hy, -⟩ <;> linarith
      refine Or.inr ?_
      rw [← hty]
      field_simp
      ring
  refine ⟨?_, ?_⟩
  · rintro ⟨l, hlen, hl, rfl⟩
    subst hlen
    induction l with
    | nil => rfl
    | cons b l ih =>
      have hl' := hadm b l hl
      rw [List.length_cons, Function.iterate_succ_apply]
      have hs := hread l hl'
      have hstep : mirrorStep lam (back lam⁻¹ x (b :: l)) = back lam⁻¹ x l := by
        cases b with
        | true => exact hcorner _ (hl.resolve_right (by simp)) hs
        | false => exact hcentral _ hs
      rw [hstep]
      exact ih hl'
  · intro hxl
    induction n generalizing t with
    | zero =>
      intro h
      exact ⟨[], rfl, Or.inr (by simp), by simpa [back] using h⟩
    | succ n ih =>
      intro h
      rw [Function.iterate_succ_apply] at h
      obtain ⟨l, hlen, hl, hy⟩ := ih (mirrorStep lam t) h
      have hycond : 0 < back lam⁻¹ x l ∨ (back lam⁻¹ x l = 0 ∧ lam ≠ 0) := by
        cases l with
        | nil =>
          simp only [back]
          rcases hx.lt_or_eq with hx0 | rfl
          · exact Or.inl hx0
          · exact Or.inr ⟨rfl, hxl.resolve_left (by simp)⟩
        | cons b l => exact Or.inl (hpos b l hl)
      rcases hpre t _ hy hycond with ⟨hlam, ht⟩ | ht
      · exact ⟨true :: l, by simp [hlen], Or.inl hlam, by rw [back]; exact ht⟩
      · refine ⟨false :: l, by simp [hlen], ?_, by rw [back]; exact ht⟩
        exact hl.imp id fun h hm => h (by simpa using hm)

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords
