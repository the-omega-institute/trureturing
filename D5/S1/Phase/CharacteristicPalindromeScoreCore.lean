/- GID: D5/S1/Phase/CharacteristicPalindromeScoreCore
   generality: G
   mirror-B: D5/B/S1/Phase/CharacteristicPalindromeScoreCore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound palindrome score increments and locate a large finite score by averaging. -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite characteristic phase averages

This module proves the exact finite geometric-sum estimate for the terminal
cosines and the resulting average lower bound for the phase score.  The
continued-fraction readouts and the comparison-phase distance are supplied as
explicit hypotheses.  The score witness is consumed by the palindromic-length
adapter in `CharacteristicPalindromeScore`.
-/

namespace D5.S1.Phase.CharacteristicPalindromeScoreCore

open Finset
open scoped BigOperators

noncomputable section

def orbitPosition (α : ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * α

def phase (α : ℝ) (n : ℕ) : ℝ :=
  Int.fract (orbitPosition α n)

def turnCos (x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * x)

def wave (q : ℕ) (x : ℝ) : ℝ :=
  turnCos ((q : ℝ) * x)

def score (α : ℝ) (q : ℕ → ℕ) (m n : ℕ) : ℝ :=
  ∑ k ∈ Ico 5 (m + 1), (wave (q k) (phase α 0) - wave (q k) (phase α n))

def error (α : ℝ) (p : ℕ → ℤ) (q : ℕ → ℕ) (k : ℕ) : ℝ :=
  |(q k : ℝ) * α - (p k : ℝ)|

structure ConvergentBounds (α : ℝ) (p : ℕ → ℤ) (q : ℕ → ℕ) : Prop where
  zero : q 0 = 1
  mono : Monotone q
  double : ∀ k, 2 * q k ≤ q (k + 2)
  six : 13 ≤ q 6
  error_upper : ∀ k, error α p q k ≤ 1 / (q (k + 1) : ℝ)
  error_lower : ∀ k, 1 / ((q k : ℝ) + (q (k + 1) : ℝ)) ≤ error α p q k

theorem ConvergentBounds.pos {α : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (h : ConvergentBounds α p q) (k : ℕ) : 0 < q k := by
  have hle := h.mono (Nat.zero_le k)
  rw [h.zero] at hle
  omega

theorem cutoff_exists {α : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (h : ConvergentBounds α p q) {L : ℕ} (hL : 0 < L) :
    ∃ r, q r ≤ L ∧ L < q (r + 1) := by
  have grow (n : ℕ) : n + 1 ≤ q (2 * n) := by
    induction n with
    | zero => simpa using h.zero.ge
    | succ n ih =>
      have hd := h.double (2 * n)
      rw [show 2 * n + 2 = 2 * (n + 1) by omega] at hd
      omega
  have bracket (k : ℕ) : L < q k → ∃ r, q r ≤ L ∧ L < q (r + 1) := by
    induction k with
    | zero => rw [h.zero]; omega
    | succ k ih =>
      intro hk
      by_cases hk' : q k ≤ L
      · exact ⟨k, hk', hk⟩
      · exact ih (lt_of_not_ge hk')
  exact bracket (2 * L) (by have hg := grow L; omega)

private theorem turnCos_add_int (x : ℝ) (z : ℤ) :
    turnCos (x + (z : ℝ)) = turnCos x := by
  unfold turnCos
  rw [show 2 * Real.pi * (x + (z : ℝ)) =
    2 * Real.pi * x + (z : ℝ) * (2 * Real.pi) by ring]
  exact Real.cos_add_int_mul_two_pi _ _

private theorem turnCos_sub_int (x : ℝ) (z : ℤ) :
    turnCos (x - (z : ℝ)) = turnCos x := by
  simpa only [Int.cast_neg, sub_eq_add_neg] using turnCos_add_int x (-z)

private theorem wave_reflect (q : ℕ) (x : ℝ) : wave q (1 - x) = wave q x := by
  unfold wave
  rw [show (q : ℝ) * (1 - x) = -((q : ℝ) * x) + ((q : ℤ) : ℝ) by
    push_cast; ring]
  rw [turnCos_add_int]
  simp [turnCos]

private theorem wave_phase (q : ℕ) (α : ℝ) (n : ℕ) :
    wave q (phase α n) = wave q (orbitPosition α n) := by
  unfold wave phase Int.fract
  rw [show (q : ℝ) * (orbitPosition α n - (Int.floor (orbitPosition α n) : ℝ)) =
    (q : ℝ) * orbitPosition α n -
      (((q : ℤ) * Int.floor (orbitPosition α n) : ℤ) : ℝ) by push_cast; ring]
  exact turnCos_sub_int _ _

private theorem abs_turnCos_sub_le (x y : ℝ) :
    |turnCos x - turnCos y| ≤ (2 * Real.pi) * |x - y| := by
  unfold turnCos
  calc
    _ ≤ |2 * Real.pi * x - 2 * Real.pi * y| := Real.abs_cos_sub_cos_le _ _
    _ = _ := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

private theorem abs_wave_sub_le (q : ℕ) (x y : ℝ) :
    |wave q x - wave q y| ≤ (2 * Real.pi) * |x - y| * (q : ℝ) := by
  unfold wave
  calc
    _ ≤ (2 * Real.pi) * |(q : ℝ) * x - (q : ℝ) * y| := abs_turnCos_sub_le _ _
    _ = _ := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ))]
      ring

private theorem abs_wave_orbit_sub_le (q : ℕ) (p : ℤ) (α : ℝ) {i j : ℕ} (hij : i ≤ j) :
    |wave q (phase α j) - wave q (phase α i)| ≤
      (2 * Real.pi) * ((j - i : ℕ) : ℝ) * |(q : ℝ) * α - (p : ℝ)| := by
  let L := j - i
  have horbit : orbitPosition α j = orbitPosition α i + (L : ℝ) * α := by
    have hindex : j + 1 = (i + 1) + L := by dsimp [L]; omega
    unfold orbitPosition
    rw [hindex, Nat.cast_add, add_mul]
  rw [wave_phase, wave_phase]
  change |turnCos ((q : ℝ) * orbitPosition α j) - turnCos ((q : ℝ) * orbitPosition α i)| ≤
    (2 * Real.pi) * (L : ℝ) * |(q : ℝ) * α - (p : ℝ)|
  calc
    _ = |turnCos ((q : ℝ) * orbitPosition α j - (((L : ℤ) * p : ℤ) : ℝ)) -
          turnCos ((q : ℝ) * orbitPosition α i)| := by rw [turnCos_sub_int]
    _ ≤ (2 * Real.pi) *
        |(q : ℝ) * orbitPosition α j - (((L : ℤ) * p : ℤ) : ℝ) -
          (q : ℝ) * orbitPosition α i| := abs_turnCos_sub_le _ _
    _ = _ := by
      rw [horbit]
      push_cast
      rw [show (q : ℝ) * (orbitPosition α i + (L : ℝ) * α) -
        (L : ℝ) * (p : ℝ) - (q : ℝ) * orbitPosition α i =
          (L : ℝ) * ((q : ℝ) * α - (p : ℝ)) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ (L : ℝ))]
      ring

private theorem prefix_sum_le (f : ℕ → ℝ) (h0 : ∀ k, 0 ≤ f k)
    (hmono : ∀ k, f k ≤ f (k + 1)) (hdouble : ∀ k, 2 * f k ≤ f (k + 2))
    (r : ℕ) : (∑ k ∈ range (r + 1), f k) ≤ 4 * f r := by
  induction r using Nat.twoStepInduction with
  | zero =>
    simpa using (show f 0 ≤ 4 * f 0 by linarith [h0 0])
  | one =>
    rw [sum_range_succ f 1]
    simp only [sum_range_one]
    linarith [h0 1, hmono 0]
  | more r ih _ =>
    rw [sum_range_succ f (r + 2), sum_range_succ f (r + 1)]
    linarith [hdouble r, hmono (r + 1)]

private theorem tail_sum_le (f : ℕ → ℝ) (h0 : ∀ k, 0 ≤ f k)
    (hstep : ∀ k, f (k + 1) ≤ f k) (hhalf : ∀ k, 2 * f (k + 2) ≤ f k)
    (n : ℕ) : ∀ a : ℕ, (∑ k ∈ range n, f (a + k)) ≤ 4 * f a := by
  induction n using Nat.twoStepInduction with
  | zero => intro a; simp only [range_zero, sum_empty]; linarith [h0 a]
  | one => intro a; simp only [sum_range_one, Nat.add_zero]; linarith [h0 a]
  | more n ih _ =>
    intro a
    rw [sum_range_succ' (fun k => f (a + k)) (n + 1),
      sum_range_succ' (fun k => f (a + (k + 1))) n]
    have ht : (∑ k ∈ range n, f (a + (k + 1 + 1))) ≤ 4 * f (a + 2) := by
      simpa only [Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using ih (a + 2)
    simp only [Nat.add_zero] at *
    linarith [hstep a, hhalf a]

theorem score_edge_le {α : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (h : ConvergentBounds α p q) {i j r : ℕ} (hij : i < j)
    (hL : j - i < q (r + 1))
    (hcomparison : |phase α i - (1 - phase α j)| ≤ 3 / (q r : ℝ))
    (m : ℕ) : |score α q m j - score α q m i| ≤ 32 * Real.pi := by
  let low := (Ico 5 (m + 1)).filter (fun k => k ≤ r)
  let high := (Ico 5 (m + 1)).filter (fun k => ¬ k ≤ r)
  let diff := fun k => wave (q k) (phase α i) - wave (q k) (phase α j)
  let reciprocal : ℕ → ℝ := fun k => 1 / (q (k + 1) : ℝ)
  let L := j - i
  have hqpos (k : ℕ) : 0 < (q k : ℝ) := by exact_mod_cast h.pos k
  have hqmono (k : ℕ) : (q k : ℝ) ≤ (q (k + 1) : ℝ) := by
    exact_mod_cast h.mono (Nat.le_succ k)
  have hqdouble (k : ℕ) : 2 * (q k : ℝ) ≤ (q (k + 2) : ℝ) := by exact_mod_cast h.double k
  have hrecip_step (k : ℕ) : reciprocal (k + 1) ≤ reciprocal k :=
    one_div_le_one_div_of_le (hqpos (k + 1)) (hqmono (k + 1))
  have hrecip_half (k : ℕ) : 2 * reciprocal (k + 2) ≤ reciprocal k := by
    change 2 * (1 / (q (k + 3) : ℝ)) ≤ 1 / (q (k + 1) : ℝ)
    rw [← mul_div_assoc]
    exact (div_le_div_iff₀ (hqpos _) (hqpos _)).2 (by
      simpa only [mul_one, one_mul] using hqdouble (k + 1))
  have hlo : (∑ k ∈ low, (q k : ℝ)) ≤ 4 * (q r : ℝ) := by
    have hsub : low ⊆ range (r + 1) := by
      intro k hk
      exact mem_range.mpr (by have := (mem_filter.mp hk).2; omega)
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (hqpos k).le)).trans
      (prefix_sum_le (fun k => (q k : ℝ)) (fun k => (hqpos k).le) hqmono hqdouble r)
  have hhi : (∑ k ∈ high, reciprocal k) ≤ 4 * reciprocal (r + 1) := by
    have hsub : high ⊆ Ico (r + 1) (m + 1) := by
      intro k hk
      obtain ⟨hkm, hkr⟩ := mem_filter.mp hk
      exact mem_Ico.mpr ⟨by omega, (mem_Ico.mp hkm).2⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by
      exact one_div_nonneg.mpr (hqpos (k + 1)).le)).trans ?_
    rw [sum_Ico_eq_sum_range]
    exact tail_sum_le reciprocal (fun k => one_div_nonneg.mpr (hqpos (k + 1)).le)
      hrecip_step hrecip_half _ _
  have hloTerm (k : ℕ) : |diff k| ≤ (2 * Real.pi * (3 / (q r : ℝ))) * (q k : ℝ) := by
    change |wave (q k) (phase α i) - wave (q k) (phase α j)| ≤ _
    rw [← wave_reflect (q k) (phase α j)]
    exact (abs_wave_sub_le _ _ _).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcomparison (by positivity)) (hqpos k).le)
  have hhiTerm (k : ℕ) : |diff k| ≤ (2 * Real.pi * (L : ℝ)) * reciprocal k := by
    change |wave (q k) (phase α i) - wave (q k) (phase α j)| ≤ _
    rw [abs_sub_comm]
    exact (abs_wave_orbit_sub_le (q k) (p k) α hij.le).trans
      (mul_le_mul_of_nonneg_left (h.error_upper k) (by positivity))
  have hloBound : (∑ k ∈ low, |diff k|) ≤ 24 * Real.pi := calc
    _ ≤ ∑ k ∈ low, (2 * Real.pi * (3 / (q r : ℝ))) * (q k : ℝ) :=
      sum_le_sum fun k _ => hloTerm k
    _ = (2 * Real.pi * (3 / (q r : ℝ))) * (∑ k ∈ low, (q k : ℝ)) := by rw [mul_sum]
    _ ≤ (2 * Real.pi * (3 / (q r : ℝ))) * (4 * (q r : ℝ)) :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    _ = _ := by field_simp [(hqpos r).ne'] <;> ring
  have hL' : (L : ℝ) ≤ (q (r + 2) : ℝ) := by
    have hLn : L ≤ q (r + 2) := hL.le.trans (h.mono (Nat.le_succ (r + 1)))
    exact_mod_cast hLn
  have hhiBound : (∑ k ∈ high, |diff k|) ≤ 8 * Real.pi := calc
    _ ≤ ∑ k ∈ high, (2 * Real.pi * (L : ℝ)) * reciprocal k :=
      sum_le_sum fun k _ => hhiTerm k
    _ = (2 * Real.pi * (L : ℝ)) * (∑ k ∈ high, reciprocal k) := by rw [mul_sum]
    _ ≤ (2 * Real.pi * (L : ℝ)) * (4 * reciprocal (r + 1)) :=
      mul_le_mul_of_nonneg_left hhi (by positivity)
    _ ≤ (2 * Real.pi * (q (r + 2) : ℝ)) * (4 * reciprocal (r + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL' (by positivity))
        (mul_nonneg (by norm_num) (one_div_nonneg.mpr (hqpos (r + 2)).le))
    _ = _ := by
      change (2 * Real.pi * (q (r + 2) : ℝ)) * (4 * (1 / (q (r + 2) : ℝ))) = _
      field_simp [(hqpos (r + 2)).ne'] <;> ring
  have hscore : score α q m j - score α q m i = ∑ k ∈ Ico 5 (m + 1), diff k := by
    unfold score
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    dsimp [diff]
    ring
  rw [hscore]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = (∑ k ∈ low, |diff k|) + ∑ k ∈ high, |diff k| :=
      (sum_filter_add_sum_filter_not _ (fun k => k ≤ r) (fun k => |diff k|)).symm
    _ ≤ 24 * Real.pi + 8 * Real.pi := add_le_add hloBound hhiBound
    _ = _ := by ring

private def turnExp (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private theorem turnExp_add_int (x : ℝ) (p : ℤ) :
    turnExp (x + (p : ℝ)) = turnExp x := by
  unfold turnExp
  rw [show (((2 * Real.pi * (x + (p : ℝ)) : ℝ) : ℂ) * Complex.I) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I +
      (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem turnExp_norm (x : ℝ) : ‖turnExp x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem turnExp_re (x : ℝ) : (turnExp x).re = turnCos x :=
  Complex.exp_ofReal_mul_I_re _

private theorem turnExp_nat_mul (x : ℝ) (n : ℕ) :
    turnExp ((n : ℝ) * x) = turnExp x ^ n := by
  unfold turnExp
  rw [show (((2 * Real.pi * ((n : ℝ) * x) : ℝ) : ℂ) * Complex.I) =
    (n : ℂ) * (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_nat_mul _ _

private theorem norm_turnExp_sub_one (x : ℝ) :
    ‖turnExp x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  unfold turnExp
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem turnExp_denominator (x : ℝ) (p : ℤ)
    (hsmall : |x - (p : ℝ)| ≤ 1 / 2) :
    4 * |x - (p : ℝ)| ≤ ‖turnExp x - 1‖ := by
  let d := x - (p : ℝ)
  have hshift : turnExp x = turnExp d := calc
    _ = turnExp (d + (p : ℝ)) := congrArg turnExp (by dsimp [d]; ring)
    _ = _ := turnExp_add_int d p
  have harg : |Real.pi * d| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hsmall) Real.pi_pos.le
  have hj := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_of_pos Real.pi_pos] at hj
  have hcancel : 2 / Real.pi * (Real.pi * |d|) = 2 * |d| := by
    field_simp [Real.pi_ne_zero] <;> ring
  rw [hcancel] at hj
  rw [hshift, norm_turnExp_sub_one]
  change 4 * |d| ≤ 2 * |Real.sin (Real.pi * d)|
  linarith

private theorem initial_cos_ge (x : ℝ) (p : ℤ) (hsmall : |x - (p : ℝ)| ≤ 1 / 13) :
    (3 / 4 : ℝ) ≤ turnCos x := by
  let d := x - (p : ℝ)
  rw [← turnCos_sub_int x p]
  change (3 / 4 : ℝ) ≤ Real.cos (2 * Real.pi * d)
  have harg : |2 * Real.pi * d| ≤ 8 / 13 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    calc
      _ ≤ (2 * Real.pi) * (1 / 13) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ ≤ _ := by linarith [Real.pi_lt_four]
  have hsq : (2 * Real.pi * d) ^ 2 ≤ (8 / 13 : ℝ) ^ 2 := by
    apply sq_le_sq.mpr
    simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 13)] using harg
  linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * d)]

/-- The endpoints are t + 1, so the phase multiples are t + 2. -/
theorem abs_terminal_cos_sum_le (x : ℝ) (p : ℤ) (N : ℕ)
    (hsmall : |x - (p : ℝ)| ≤ 1 / 2) (hlarge : 2 ≤ (N : ℝ) * |x - (p : ℝ)|) :
    |∑ t ∈ range N, turnCos (((t + 2 : ℕ) : ℝ) * x)| ≤ (N : ℝ) / 4 := by
  let z := turnExp x
  let ε := |x - (p : ℝ)|
  have hε : 0 < ε := by
    by_contra! hle
    have hmul : (N : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    change 2 ≤ (N : ℝ) * ε at hlarge
    linarith
  have hzNorm : ‖z‖ = 1 := turnExp_norm x
  have hden : 4 * ε ≤ ‖z - 1‖ := turnExp_denominator x p hsmall
  have hdenPos : 0 < ‖z - 1‖ := lt_of_lt_of_le (by positivity) hden
  have hz : z ≠ 1 := by
    intro he
    simp [he] at hdenPos
  have hseries : (∑ t ∈ range N, z ^ (t + 2)) =
      ((z ^ N - 1) / (z - 1)) * z ^ 2 := by
    calc
      _ = (∑ t ∈ range N, z ^ t) * z ^ 2 := by simp only [pow_add, sum_mul]
      _ = _ := by rw [geom_sum_eq hz]
  have hnum : ‖z ^ N - 1‖ ≤ (2 : ℝ) := calc
    _ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = _ := by rw [Complex.norm_pow, hzNorm, one_pow, norm_one] <;> norm_num
  have hsNorm : ‖∑ t ∈ range N, z ^ (t + 2)‖ ≤ (N : ℝ) / 4 := by
    rw [hseries, Complex.norm_mul, Complex.norm_div, Complex.norm_pow, hzNorm, one_pow, mul_one]
    apply (div_le_iff₀ hdenPos).2
    calc
      _ ≤ 2 := hnum
      _ ≤ (N : ℝ) * ε := hlarge
      _ = ((N : ℝ) / 4) * (4 * ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  have hre : (∑ t ∈ range N, z ^ (t + 2)).re =
      ∑ t ∈ range N, turnCos (((t + 2 : ℕ) : ℝ) * x) := by
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro t _
    change (turnExp x ^ (t + 2)).re = _
    rw [← turnExp_nat_mul, turnExp_re]
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans hsNorm

/-- The mean over characteristic ending lengths 1 through 4 * q (m+1). -/
theorem score_mean_ge {α : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (h : ConvergentBounds α p q) {m : ℕ} (hm : 5 ≤ m) :
    ((m : ℝ) - 4) / 2 ≤
      (∑ t ∈ range (4 * q (m + 1)), score α q m (t + 1)) / ((4 * q (m + 1) : ℕ) : ℝ) := by
  let N := 4 * q (m + 1)
  have hN : 0 < (N : ℝ) := by
    have hN' : 0 < N := Nat.mul_pos (by decide) (h.pos (m + 1))
    exact_mod_cast hN'
  change ((m : ℝ) - 4) / 2 ≤ (∑ t ∈ range N, score α q m (t + 1)) / (N : ℝ)
  have hfreq (k : ℕ) (hk : k ∈ Ico 5 (m + 1)) :
      (N : ℝ) / 2 ≤ ∑ t ∈ range N,
        (wave (q k) (phase α 0) - wave (q k) (phase α (t + 1))) := by
    have hk' := mem_Ico.mp hk
    have hq13 : (13 : ℝ) ≤ (q (k + 1) : ℝ) := by
      have hnat : 13 ≤ q (k + 1) := h.six.trans (h.mono (by omega : 6 ≤ k + 1))
      exact_mod_cast hnat
    let x := (q k : ℝ) * α
    have hupper : |x - (p k : ℝ)| ≤ 1 / 13 :=
      (h.error_upper k).trans (one_div_le_one_div_of_le (by norm_num) hq13)
    have hsmall : |x - (p k : ℝ)| ≤ 1 / 2 := hupper.trans (by norm_num)
    have hQ : (q k : ℝ) + (q (k + 1) : ℝ) ≤ 2 * (q (m + 1) : ℝ) := by
      have hA : (q k : ℝ) ≤ (q (m + 1) : ℝ) := by
        exact_mod_cast h.mono (by omega : k ≤ m + 1)
      have hB : (q (k + 1) : ℝ) ≤ (q (m + 1) : ℝ) := by
        exact_mod_cast h.mono (by omega : k + 1 ≤ m + 1)
      linarith
    have hd : 0 < (q k : ℝ) + (q (k + 1) : ℝ) := by
      have hqk : 0 < (q k : ℝ) := by exact_mod_cast h.pos k
      positivity
    have hlow : 1 ≤ ((q k : ℝ) + (q (k + 1) : ℝ)) * |x - (p k : ℝ)| := by
      have hh := (div_le_iff₀ hd).1 (h.error_lower k)
      simpa only [mul_comm, error, x] using hh
    have hlarge : 2 ≤ (N : ℝ) * |x - (p k : ℝ)| := by
      have hh := mul_le_mul_of_nonneg_right hQ (abs_nonneg (x - (p k : ℝ)))
      dsimp [N]
      push_cast
      linarith
    have hstart : (3 / 4 : ℝ) ≤ wave (q k) (phase α 0) := by
      rw [wave_phase]
      simpa [orbitPosition, wave, x] using initial_cos_ge x (p k) hupper
    have hend : (∑ t ∈ range N, wave (q k) (phase α (t + 1))) ≤ (N : ℝ) / 4 := by
      have heq : (∑ t ∈ range N, wave (q k) (phase α (t + 1))) =
          ∑ t ∈ range N, turnCos (((t + 2 : ℕ) : ℝ) * x) := by
        apply sum_congr rfl
        intro t _
        rw [wave_phase]
        unfold wave orbitPosition
        apply congrArg turnCos
        change (q k : ℝ) * (((t + 2 : ℕ) : ℝ) * α) =
          (((t + 2 : ℕ) : ℝ) * ((q k : ℝ) * α))
        ring
      rw [heq]
      exact (le_abs_self _).trans (abs_terminal_cos_sum_le x (p k) N hsmall hlarge)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    have hs := mul_le_mul_of_nonneg_left hstart hN.le
    linarith
  apply (le_div_iff₀ hN).2
  calc
    _ = ∑ _k ∈ Ico 5 (m + 1), (N : ℝ) / 2 := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul,
        show m + 1 - 5 = m - 4 by omega, Nat.cast_sub (by omega : 4 ≤ m)]
      ring
    _ ≤ ∑ k ∈ Ico 5 (m + 1), ∑ t ∈ range N,
        (wave (q k) (phase α 0) - wave (q k) (phase α (t + 1))) :=
      sum_le_sum hfreq
    _ = _ := sum_comm

theorem exists_score_witness {α : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (h : ConvergentBounds α p q) {m : ℕ} (hm : 5 ≤ m) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 4 * q (m + 1) ∧ ((m : ℝ) - 4) / 2 ≤ score α q m n := by
  let N := 4 * q (m + 1)
  have hN : 0 < N := Nat.mul_pos (by decide) (h.pos (m + 1))
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have havg := (le_div_iff₀ hNreal).1 (score_mean_ge h hm)
  by_contra hmiss
  have hstrict : (∑ t ∈ range N, score α q m (t + 1)) <
      ∑ _t ∈ range N, ((m : ℝ) - 4) / 2 := by
    apply sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hN⟩
    intro t ht
    apply lt_of_not_ge
    intro hscore
    exact hmiss ⟨t + 1, by omega, by have ht' := mem_range.mp ht; omega, hscore⟩
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm (N : ℝ)] at hstrict
  exact (not_lt_of_ge havg) hstrict

@[simp] theorem score_zero (α : ℝ) (q : ℕ → ℕ) (m : ℕ) : score α q m 0 = 0 := by
  simp [score]

end

end D5.S1.Phase.CharacteristicPalindromeScoreCore
