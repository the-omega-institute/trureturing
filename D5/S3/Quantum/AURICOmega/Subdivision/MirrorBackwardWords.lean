/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorBackwardWords
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorBackwardWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A word of corner and central steps acts on pairs of polynomials over a semiring by (P, Q) -> (X P + Q, Q) for a corner step and (P, Q) -> (Q, Q + 2 P) for a central step, the head acting last; write (P_l, Q_l) for the image of (P, Q) under the word l. Over any field F with w in F, if Q_l'(w) != 0 for every proper suffix l' of l, the backward reading of l at w from 2 P(w) / Q(w) is 2 P_l(w) / Q_l(w). Over an ordered field, Q(w) != 0, P(w) / Q(w) >= 0 and a word with w >= 0 or without corner steps give Q_l(w) != 0 and P_l(w) / Q_l(w) >= 0. For real lam, x >= 0, a real start t and n steps of the mirror-line reading, t = back(lam^(-1), x, l) for an admissible word l of length n (lam > 0 or no corner step) implies that the n-th point of the orbit of t is x, and the converse holds when x != 0 or lam != 0. Over an ordered field, for rho >= 0 and two words of equal length, each with w > 0 or without corner steps, the readings at w from rho are equal exactly when the words are equal, or rho = 0 and the words agree after dropping their last letters. -/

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
`u ↦ 2 / (1 + u)`, and the head of the word is the first forward step. Division by `0` gives
`0`, and `lam⁻¹ = 0` for `lam = 0`.

**Polynomial pairs.** `backPair l (P, Q)` lets a word act on a pair of polynomials over a
semiring, a corner step by `(P, Q) ↦ (X * P + Q, Q)` and a central step by
`(P, Q) ↦ (Q, Q + 2 * P)`, the head acting last; write `(P_l, Q_l) = backPair l (P, Q)`.
`back_eq_backPair`: over any field, if `Q_l'(w) ≠ 0` for every proper suffix `l'` of `l`, then
the backward reading of `l` at `w` from `2 * P(w) / Q(w)` is `2 * P_l(w) / Q_l(w)`.
`aeval_backPair_ne_zero_and_nonneg`: over an ordered field, `Q(w) ≠ 0`, `0 ≤ P(w) / Q(w)` and a
word with `0 ≤ w` or without corner steps give `Q_l(w) ≠ 0` and `0 ≤ P_l(w) / Q_l(w)`.

**Reaching words.** `mirrorStep_iterate_eq_back`: for real `lam` and `x ≥ 0`, call a word
admissible when `0 < lam` or it has no corner step. A start `t` that is the backward reading
`back lam⁻¹ x l` of an admissible word of length `n` reaches `x` after `n` steps, and when
`x ≠ 0` or `lam ≠ 0` every start reaching `x` after `n` steps is such a reading.

**Equal readings.** `back_eq_back_iff`: over an ordered field, for `0 ≤ ρ` and two words of the
same length, each with `0 < w` or without corner steps, the readings at `w` from `ρ` are equal
exactly when the words are equal, or `ρ = 0` and the words agree after dropping their last
letters.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords

open Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks

/-- The action of a word on a pair of polynomials; the head acts last, as in `back`:
a corner step sends `(P, Q)` to `(X * P + Q, Q)`, a central step to `(Q, Q + 2 * P)`. -/
noncomputable def backPair {R : Type*} [Semiring R] : List Bool → R[X] × R[X] → R[X] × R[X]
  | [], p => p
  | true :: l, p => (X * (backPair l p).1 + (backPair l p).2, (backPair l p).2)
  | false :: l, p => ((backPair l p).2, (backPair l p).2 + 2 * (backPair l p).1)

/-- Let `F` be a field, `w ∈ F`, `R` a commutative semiring with an algebra map to `F`, `P`, `Q`
polynomials over `R` and `l` a word, and write `(P_l', Q_l') = backPair l' (P, Q)`. If
`Q_l'(w) ≠ 0` for every proper suffix `l'` of `l`, then
`back w (2 * P(w) / Q(w)) l = 2 * P_l(w) / Q_l(w)`. -/
theorem back_eq_backPair {R F : Type*} [CommSemiring R] [Field F] [Algebra R F] {w : F}
    {P Q : R[X]} {l : List Bool}
    (h : ∀ l' : List Bool, l' <:+ l → l' ≠ l → aeval w (backPair l' (P, Q)).2 ≠ 0) :
    back w (2 * aeval w P / aeval w Q) l =
      2 * aeval w (backPair l (P, Q)).1 / aeval w (backPair l (P, Q)).2 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hq : aeval w (backPair l (P, Q)).2 ≠ 0 :=
      h l (List.suffix_cons b l) (List.cons_ne_self b l).symm
    have hback := ih fun l' hl' _ => h l' (hl'.trans (List.suffix_cons b l)) fun he => by
      have := hl'.length_le
      rw [he, List.length_cons] at this
      omega
    set p := aeval w (backPair l (P, Q)).1 with hp
    set q := aeval w (backPair l (P, Q)).2 with hqdef
    cases b with
    | true =>
      have hv1 : aeval w (backPair (true :: l) (P, Q)).1 = w * p + q := by
        simp only [backPair, map_add, map_mul, aeval_X, p, q]
      have hv2 : aeval w (backPair (true :: l) (P, Q)).2 = q := by
        simp only [backPair, q]
      rw [hv1, hv2, back, hback]
      field_simp
      ring
    | false =>
      have hv1 : aeval w (backPair (false :: l) (P, Q)).1 = q := by
        simp only [backPair, q]
      have hv2 : aeval w (backPair (false :: l) (P, Q)).2 = q + 2 * p := by
        simp only [backPair, map_add, map_mul, map_ofNat, p, q]
      rw [hv1, hv2, back, hback]
      have h1 : 1 + 2 * p / q = (q + 2 * p) / q := by field_simp
      rw [h1, div_div_eq_mul_div]

/-- Let `F` be an ordered field, `w ∈ F`, `R` a commutative semiring with an algebra map to `F`,
`P`, `Q` polynomials over `R` with `Q(w) ≠ 0` and `0 ≤ P(w) / Q(w)`, and `l` a word with `0 ≤ w`
or without corner steps. Then `(P_l, Q_l) = backPair l (P, Q)` satisfies `Q_l(w) ≠ 0` and
`0 ≤ P_l(w) / Q_l(w)`. -/
theorem aeval_backPair_ne_zero_and_nonneg {R F : Type*} [CommSemiring R] [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] [Algebra R F] {w : F} {P Q : R[X]} {l : List Bool}
    (hl : 0 ≤ w ∨ true ∉ l) (hQ : aeval w Q ≠ 0) (hx : 0 ≤ aeval w P / aeval w Q) :
    aeval w (backPair l (P, Q)).2 ≠ 0 ∧
      0 ≤ aeval w (backPair l (P, Q)).1 / aeval w (backPair l (P, Q)).2 := by
  induction l with
  | nil => exact ⟨hQ, hx⟩
  | cons b l ih =>
    have hl' : 0 ≤ w ∨ true ∉ l :=
      hl.imp id fun h hm => h (List.mem_cons_of_mem _ hm)
    obtain ⟨hq, hr⟩ := ih hl'
    set p := aeval w (backPair l (P, Q)).1 with hp
    set q := aeval w (backPair l (P, Q)).2 with hqdef
    cases b with
    | true =>
      have hw : 0 ≤ w := hl.resolve_right (by simp)
      have hv1 : aeval w (backPair (true :: l) (P, Q)).1 = w * p + q := by
        simp only [backPair, map_add, map_mul, aeval_X, p, q]
      have hv2 : aeval w (backPair (true :: l) (P, Q)).2 = q := by
        simp only [backPair, q]
      rw [hv1, hv2]
      have hratio : (w * p + q) / q = w * (p / q) + 1 := by field_simp
      refine ⟨hq, ?_⟩
      rw [hratio]
      have := mul_nonneg hw hr
      linarith
    | false =>
      have hv1 : aeval w (backPair (false :: l) (P, Q)).1 = q := by
        simp only [backPair, q]
      have hv2 : aeval w (backPair (false :: l) (P, Q)).2 = q + 2 * p := by
        simp only [backPair, map_add, map_mul, map_ofNat, p, q]
      rw [hv1, hv2]
      have hfac : q + 2 * p = q * (1 + 2 * (p / q)) := by field_simp
      have hpos : 0 < 1 + 2 * (p / q) := by linarith
      have hne : q + 2 * p ≠ 0 := by rw [hfac]; exact mul_ne_zero hq hpos.ne'
      refine ⟨hne, ?_⟩
      rw [hfac, div_mul_eq_div_div, div_self hq]
      positivity

/-- Let `lam` be real, `x ≥ 0`, `t` real and `n` natural; call a word admissible when
`0 < lam` or it has no corner step. If `t = back lam⁻¹ x l` for an admissible word `l` of
length `n`, then the `n`-th point of the orbit of `t` under `mirrorStep lam` is `x`.
Conversely, if `x ≠ 0` or `lam ≠ 0` and the `n`-th point of the orbit of `t` is `x`, then
`t = back lam⁻¹ x l` for an admissible word `l` of length `n`. -/
theorem mirrorStep_iterate_eq_back {lam x : ℝ} (hx : 0 ≤ x) (t : ℝ) (n : ℕ) :
    ((∃ l : List Bool, l.length = n ∧ (0 < lam ∨ true ∉ l) ∧ t = back lam⁻¹ x l) →
      (mirrorStep lam)^[n] t = x) ∧
    (x ≠ 0 ∨ lam ≠ 0 → (mirrorStep lam)^[n] t = x →
      ∃ l : List Bool, l.length = n ∧ (0 < lam ∨ true ∉ l) ∧ t = back lam⁻¹ x l) := by
  -- Readings of admissible words are nonnegative: `aeval_backPair_ne_zero_and_nonneg` on every
  -- suffix and `back_eq_backPair` at `P = x / 2`, `Q = 1`.
  have hread : ∀ l : List Bool, (0 < lam ∨ true ∉ l) → 0 ≤ back lam⁻¹ x l := by
    intro l hl
    have hsuf : ∀ l' : List Bool, l' <:+ l →
        aeval lam⁻¹ (backPair l' (C (x / 2), (1 : ℝ[X]))).2 ≠ 0 ∧
          0 ≤ aeval lam⁻¹ (backPair l' (C (x / 2), (1 : ℝ[X]))).1 /
            aeval lam⁻¹ (backPair l' (C (x / 2), (1 : ℝ[X]))).2 := fun l' hl' =>
      aeval_backPair_ne_zero_and_nonneg
        (hl.imp (fun h => (inv_pos.2 h).le) fun h hm => h (hl'.subset hm)) (by simp)
        (by simp; linarith)
    have h := back_eq_backPair (w := lam⁻¹) (P := C (x / 2)) (Q := (1 : ℝ[X])) (l := l)
      fun l' hl' _ => (hsuf l' hl').1
    have hx2 : 2 * aeval lam⁻¹ (C (x / 2)) / aeval lam⁻¹ (1 : ℝ[X]) = x := by simp; ring
    rw [hx2] at h
    rw [h, mul_div_assoc]
    exact mul_nonneg zero_le_two (hsuf l List.suffix_rfl).2
  have hadm : ∀ (b : Bool) (l : List Bool), (0 < lam ∨ true ∉ b :: l) →
      (0 < lam ∨ true ∉ l) :=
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

/-- Let `F` be an ordered field, `w, ρ ∈ F` with `0 ≤ ρ`, and `l`, `l'` two words of the same
length, each with `0 < w` or without corner steps. Then `back w ρ l = back w ρ l'` exactly when
`l = l'`, or `ρ = 0` and `l`, `l'` agree after dropping their last letters. -/
theorem back_eq_back_iff {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {w ρ : F} (hρ : 0 ≤ ρ) {l l' : List Bool} (hlen : l.length = l'.length)
    (hl : 0 < w ∨ true ∉ l) (hl' : 0 < w ∨ true ∉ l') :
    back w ρ l = back w ρ l' ↔ l = l' ∨ (ρ = 0 ∧ l.dropLast = l'.dropLast) := by
  -- Readings of admissible words are nonnegative: `aeval_backPair_ne_zero_and_nonneg` on every
  -- suffix and `back_eq_backPair` at `P = ρ / 2`, `Q = 1`.
  have hread : ∀ m : List Bool, (0 < w ∨ true ∉ m) → 0 ≤ back w ρ m := by
    intro m hm
    have hsuf : ∀ m' : List Bool, m' <:+ m →
        aeval w (backPair m' (C (ρ / 2), (1 : F[X]))).2 ≠ 0 ∧
          0 ≤ aeval w (backPair m' (C (ρ / 2), (1 : F[X]))).1 /
            aeval w (backPair m' (C (ρ / 2), (1 : F[X]))).2 := fun m' hm' =>
      aeval_backPair_ne_zero_and_nonneg (hm.imp le_of_lt fun h hi => h (hm'.subset hi))
        (by simp) (by simp; linarith)
    have h := back_eq_backPair (w := w) (P := C (ρ / 2)) (Q := (1 : F[X])) (l := m)
      fun m' hm' _ => (hsuf m' hm').1
    have hρ2 : 2 * aeval w (C (ρ / 2)) / aeval w (1 : F[X]) = ρ := by simp; ring
    rw [hρ2] at h
    rw [h, mul_div_assoc]
    exact mul_nonneg zero_le_two (hsuf m List.suffix_rfl).2
  have hadm : ∀ (b : Bool) (m : List Bool), (0 < w ∨ true ∉ b :: m) → (0 < w ∨ true ∉ m) :=
    fun b m h => h.imp id fun h hi => h (List.mem_cons_of_mem _ hi)
  -- Readings of nonempty admissible words are positive, so a reading is `0` only for the empty
  -- word and `ρ = 0`.
  have hzero : ∀ m : List Bool, (0 < w ∨ true ∉ m) → back w ρ m = 0 → m = [] ∧ ρ = 0 := by
    intro m hm h0
    cases m with
    | nil => exact ⟨rfl, h0⟩
    | cons b m =>
      have hs := hread m (hadm b m hm)
      exfalso
      cases b with
      | true =>
        have hw : 0 < w := hm.resolve_right (by simp)
        have := mul_nonneg hw.le hs
        simp only [back] at h0
        linarith
      | false =>
        simp only [back] at h0
        have : 0 < 2 / (1 + back w ρ m) := by positivity
        linarith
  -- A corner reading is at least `2`, a central reading at most `2`.
  have hmix : ∀ m m' : List Bool, (0 < w ∨ true ∉ true :: m) → (0 < w ∨ true ∉ false :: m') →
      back w ρ (true :: m) = back w ρ (false :: m') → m = [] ∧ m' = [] ∧ ρ = 0 := by
    intro m m' hm hm' he
    have hw : 0 < w := hm.resolve_right (by simp)
    have hs := hread m (hadm _ _ hm)
    have hs' := hread m' (hadm _ _ hm')
    simp only [back] at he
    have h1 : 2 / (1 + back w ρ m') ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hws := mul_nonneg hw.le hs
    have hs0 : back w ρ m = 0 :=
      (mul_eq_zero.1 (le_antisymm (by linarith) hws)).resolve_left hw.ne'
    have h2 : 2 / (1 + back w ρ m') = 2 := by linarith
    rw [div_eq_iff (by linarith)] at h2
    obtain ⟨rfl, hρ0⟩ := hzero m (hadm _ _ hm) hs0
    obtain ⟨rfl, -⟩ := hzero m' (hadm _ _ hm') (by linarith)
    exact ⟨rfl, rfl, hρ0⟩
  constructor
  · intro he
    induction l generalizing l' with
    | nil => exact Or.inl (List.length_eq_zero_iff.1 hlen.symm).symm
    | cons b m ih =>
      cases l' with
      | nil => simp at hlen
      | cons b' m' =>
        have hlen' : m.length = m'.length := by simpa using hlen
        have hm := hadm b m hl
        have hm' := hadm b' m' hl'
        have hs := hread m hm
        have hs' := hread m' hm'
        -- Equal heads and equal tail readings: the induction hypothesis on the tails.
        have hfin : b = b' → back w ρ m = back w ρ m' →
            b :: m = b' :: m' ∨ (ρ = 0 ∧ (b :: m).dropLast = (b' :: m').dropLast) := by
          rintro rfl hst
          rcases ih (l' := m') hlen' hm hm' hst with rfl | ⟨hρ0, hd⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨hρ0, ?_⟩
            cases m with
            | nil =>
              cases m' with
              | nil => rfl
              | cons _ _ => simp at hlen'
            | cons c m₀ =>
              cases m' with
              | nil => simp at hlen'
              | cons c' m₀' => rw [List.dropLast_cons_cons, List.dropLast_cons_cons, hd]
        cases b with
        | true =>
          cases b' with
          | true =>
            have hw : 0 < w := hl.resolve_right (by simp)
            simp only [back] at he
            exact hfin rfl (mul_left_cancel₀ hw.ne' (by linarith))
          | false =>
            obtain ⟨rfl, rfl, hρ0⟩ := hmix m m' hl hl' he
            exact Or.inr ⟨hρ0, rfl⟩
        | false =>
          cases b' with
          | true =>
            obtain ⟨rfl, rfl, hρ0⟩ := hmix m' m hl' hl he.symm
            exact Or.inr ⟨hρ0, rfl⟩
          | false =>
            simp only [back] at he
            rw [div_eq_div_iff (by linarith) (by linarith)] at he
            exact hfin rfl (by linarith)
  · rintro (rfl | ⟨rfl, hd⟩)
    · rfl
    · clear hl hl'
      induction l generalizing l' with
      | nil => rw [List.length_eq_zero_iff.1 hlen.symm]
      | cons b m ih =>
        cases l' with
        | nil => simp at hlen
        | cons b' m' =>
          have hlen' : m.length = m'.length := by simpa using hlen
          cases m with
          | nil =>
            cases m' with
            | nil => cases b <;> cases b' <;> simp [back]
            | cons _ _ => simp at hlen'
          | cons c m₀ =>
            cases m' with
            | nil => simp at hlen'
            | cons c' m₀' =>
              rw [List.dropLast_cons_cons, List.dropLast_cons_cons, List.cons.injEq] at hd
              obtain ⟨rfl, hd⟩ := hd
              have ht := ih (l' := c' :: m₀') hlen' hd
              cases b <;> simp only [back, ht]

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords
