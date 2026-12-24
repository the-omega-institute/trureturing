/- GID: D5/S3/Quantum/Dynamics/GroverBand/GroverAmplitudeDenominators
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/GroverBand/GroverAmplitudeDenominators
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reduced denominators, exact hits and coincidences of Grover success probabilities. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.GroverBand.GroverAmplitudeDenominators

open Real

/-- The amplitude after `t` steps divided by the initial amplitude. -/
private def ratio (lam : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => 3 - 4 * lam
  | t + 2 => (2 - 4 * lam) * ratio lam (t + 1) - ratio lam t

/-- The integer numerator of `ratio` over the denominator `d ^ t`, where `4 * lam = r / d`. -/
private def numer (r d : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 3 * d - r
  | t + 2 => (2 * d - r) * numer r d (t + 1) - d ^ 2 * numer r d t

private theorem numer_coprime {r d : ℤ} (h : IsCoprime r d) (t : ℕ) :
    IsCoprime (numer r d t) d := by
  induction t using Nat.twoStepInduction with
  | zero => exact isCoprime_one_left
  | one =>
    have h' : IsCoprime (-r + d * 3) d := IsCoprime.add_mul_left_left h.neg_left 3
    simpa only [numer, show 3 * d - r = -r + d * 3 by ring] using h'
  | more t _ ih =>
    have h' : IsCoprime (-r * numer r d (t + 1)
        + d * (2 * numer r d (t + 1) - d * numer r d t)) d :=
      IsCoprime.add_mul_left_left (h.neg_left.mul_left ih) _
    simpa only [numer, show (2 * d - r) * numer r d (t + 1) - d ^ 2 * numer r d t =
      -r * numer r d (t + 1) + d * (2 * numer r d (t + 1) - d * numer r d t) by ring] using h'

private theorem ratio_eq_numer_div {lam : ℚ} {r d : ℤ} (hd : (d : ℚ) ≠ 0)
    (h : 4 * lam = r / d) (t : ℕ) : ratio lam t = (numer r d t : ℚ) / ((d ^ t : ℤ) : ℚ) := by
  induction t using Nat.twoStepInduction with
  | zero => simp [ratio, numer]
  | one => simp only [ratio, numer, h]; push_cast; field_simp
  | more t ih0 ih1 =>
    simp only [ratio, numer, h, ih0, ih1]
    push_cast
    field_simp
    ring

private theorem ratio_den (lam : ℚ) (t : ℕ) : (ratio lam t).den = (4 * lam).den ^ t := by
  have hpos : (0 : ℤ) < ((4 * lam).den : ℤ) := by exact_mod_cast (4 * lam).pos
  have hcop := (numer_coprime (Rat.isCoprime_num_den (4 * lam)) t).pow_right (n := t)
  have h := Rat.den_div_eq_of_coprime (pow_pos hpos t) (Int.isCoprime_iff_gcd_eq_one.1 hcop)
  rw [← ratio_eq_numer_div (by exact_mod_cast hpos.ne') (by
    simpa using (Rat.num_div_den (4 * lam)).symm)] at h
  exact_mod_cast h

/-- A certain hit forces the denominator of `4 * lam` to be one. -/
private theorem den_eq_one_of_mul_sq {lam : ℚ} {t : ℕ} (h : lam * ratio lam t ^ 2 = 1) :
    (4 * lam).den = 1 := by
  set r := (4 * lam).num
  set d : ℤ := ((4 * lam).den : ℤ) with hd
  have hpos : (0 : ℤ) < d := by simpa [hd] using (4 * lam).pos
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hr : 4 * lam = r / d := by simpa [hd] using (Rat.num_div_den (4 * lam)).symm
  have hcop : IsCoprime r d := Rat.isCoprime_num_den (4 * lam)
  have hw := numer_coprime hcop t
  have hEq : r * numer r d t ^ 2 = d * (4 * (d ^ t) ^ 2) := by
    have h4 : (4 * lam) * ratio lam t ^ 2 = 4 := by linear_combination 4 * h
    rw [ratio_eq_numer_div hdQ hr, hr] at h4
    push_cast at h4
    field_simp at h4
    have : (r : ℚ) * (numer r d t : ℚ) ^ 2 = d * (4 * (d ^ t) ^ 2) := by
      linear_combination h4
    exact_mod_cast this
  have hunit : IsUnit d := (hcop.mul_left hw.pow_left).isUnit_of_dvd' ⟨_, hEq⟩ dvd_rfl
  have := Int.isUnit_iff.1 hunit
  omega

/-- The amplitude identity on the closed interval of probabilities. -/
private theorem sin_eq_ratio {lam : ℚ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (t : ℕ) :
    sin ((2 * t + 1) * arcsin √(lam : ℝ)) = √(lam : ℝ) * (ratio lam t : ℝ) := by
  have h0' : (0 : ℝ) ≤ lam := by exact_mod_cast h0
  have h1' : √(lam : ℝ) ≤ 1 := Real.sqrt_le_one.2 (by exact_mod_cast h1)
  have hs : sin (arcsin √(lam : ℝ)) = √(lam : ℝ) :=
    sin_arcsin (by linarith [Real.sqrt_nonneg (lam : ℝ)]) h1'
  have hsq : √(lam : ℝ) ^ 2 = lam := Real.sq_sqrt h0'
  set θ := arcsin √(lam : ℝ)
  induction t using Nat.twoStepInduction with
  | zero => simp [ratio, hs]
  | one =>
    have : sin (3 * θ) = _ := sin_three_mul θ
    rw [show (2 * ((1 : ℕ) : ℝ) + 1) * θ = 3 * θ by push_cast; ring, this, hs]
    simp only [ratio]; push_cast
    linear_combination -4 * √(lam : ℝ) * hsq
  | more t ih0 ih1 =>
    have hc : cos (2 * θ) = 1 - 2 * lam := by rw [cos_two_mul, cos_sq', hs, hsq]; ring
    have hadd := sin_add ((2 * ((t + 1 : ℕ) : ℝ) + 1) * θ) (2 * θ)
    have hsub := sin_sub ((2 * ((t + 1 : ℕ) : ℝ) + 1) * θ) (2 * θ)
    rw [show (2 * ((t + 1 : ℕ) : ℝ) + 1) * θ + 2 * θ = (2 * ((t + 2 : ℕ) : ℝ) + 1) * θ by
      push_cast; ring] at hadd
    rw [show (2 * ((t + 1 : ℕ) : ℝ) + 1) * θ - 2 * θ = (2 * (t : ℝ) + 1) * θ by
      push_cast; ring] at hsub
    simp only [ratio]; push_cast at hadd hsub ih0 ih1 ⊢
    rw [hc] at hadd hsub
    linear_combination hadd + hsub - ih0 + 2 * (1 - 2 * (lam : ℝ)) * ih1

private theorem den_eq_one_cases {lam : ℚ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (h : (4 * lam).den = 1) :
    lam = 0 ∨ lam = 1 / 4 ∨ lam = 1 / 2 ∨ lam = 3 / 4 ∨ lam = 1 := by
  have hn : ((4 * lam).num : ℚ) = 4 * lam := Rat.den_eq_one_iff _ |>.1 h
  have hl : (0 : ℤ) ≤ (4 * lam).num := by
    have : (0 : ℚ) ≤ (4 * lam).num := by rw [hn]; linarith
    exact_mod_cast this
  have hu : (4 * lam).num ≤ 4 := by
    have : ((4 * lam).num : ℚ) ≤ 4 := by rw [hn]; linarith
    exact_mod_cast this
  generalize (4 * lam).num = n at *
  interval_cases n <;> norm_num at hn
  · exact .inl hn
  · exact .inr (.inl (by linarith))
  · exact .inr (.inr (.inl (by linarith)))
  · exact .inr (.inr (.inr (.inl (by linarith))))
  · exact .inr (.inr (.inr (.inr (by linarith))))

private theorem ratio_sq_half (t : ℕ) : ratio (1 / 2) t ^ 2 = 1 := by
  induction t using Nat.twoStepInduction with
  | zero => norm_num [ratio]
  | one => norm_num [ratio]
  | more t ih0 _ => norm_num [ratio]; simpa using ih0

private theorem ratio_one (t : ℕ) : ratio 1 t ^ 2 = 1 := by
  have h : ratio 1 t = (-1) ^ t := by
    induction t using Nat.twoStepInduction with
    | zero => simp [ratio]
    | one => norm_num [ratio]
    | more t ih0 ih1 => simp only [ratio, ih0, ih1]; ring
  rw [h, ← pow_mul, mul_comm, pow_mul]; norm_num

private theorem sq_of_period {lam : ℚ} (hp : ∀ t, ratio lam (t + 3) ^ 2 = ratio lam t ^ 2)
    (h2 : ratio lam 2 ^ 2 = 1) (t : ℕ) :
    ratio lam t ^ 2 = if t % 3 = 1 then (3 - 4 * lam) ^ 2 else 1 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    match t with
    | 0 => simp [ratio]
    | 1 => simp [ratio]
    | 2 => simpa using h2
    | t + 3 => rw [hp, ih t (by omega), Nat.add_mod_right]

private theorem ratio_quarter (t : ℕ) :
    ratio (1 / 4) t ^ 2 = if t % 3 = 1 then 4 else 1 := by
  rw [sq_of_period (fun t => by simp only [ratio]; ring) (by norm_num [ratio])]; norm_num

private theorem ratio_three_quarters (t : ℕ) :
    ratio (3 / 4) t ^ 2 = if t % 3 = 1 then 0 else 1 := by
  rw [sq_of_period (fun t => by simp only [ratio]; ring) (by norm_num [ratio])]; norm_num

/-- Grover success probabilities at a rational initial success probability `lam`, with
`P t = sin ((2 * t + 1) * arcsin √lam) ^ 2` after `t` steps. The amplitude is `√lam` times a
rational number whose reduced denominator is exactly the `t`-th power of the denominator of
`4 * lam`. If that denominator is not one, the values `P t` are pairwise distinct and lie strictly
between zero and one. The remaining conclusions list all `lam` and `t` with a certain miss or a
certain hit, all `lam` at which some success probability repeats, and all pairs of steps with equal
success probability. -/
theorem grover_amplitude_denominators (lam : ℚ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let P : ℕ → ℝ := fun t => sin ((2 * t + 1) * arcsin √(lam : ℝ)) ^ 2
    (∃ W : ℕ → ℚ, ∀ t, (W t).den = (4 * lam).den ^ t ∧
      sin ((2 * t + 1) * arcsin √(lam : ℝ)) = √(lam : ℝ) * W t ∧ P t = lam * (W t : ℝ) ^ 2) ∧
    ((4 * lam).den ≠ 1 → Function.Injective P ∧ ∀ t, 0 < P t ∧ P t < 1) ∧
    (∀ t, P t = 0 ↔ lam = 0 ∨ lam = 3 / 4 ∧ t % 3 = 1) ∧
    (∀ t, P t = 1 ↔ lam = 1 ∨ lam = 1 / 4 ∧ t % 3 = 1) ∧
    (Function.Injective P ↔
      lam ≠ 0 ∧ lam ≠ 1 / 4 ∧ lam ≠ 1 / 2 ∧ lam ≠ 3 / 4 ∧ lam ≠ 1) ∧
    (∀ s t, P s = P t ↔ s = t ∨ lam = 0 ∨ lam = 1 / 2 ∨ lam = 1 ∨
      (lam = 1 / 4 ∨ lam = 3 / 4) ∧ (s % 3 = 1 ↔ t % 3 = 1)) := by
  intro P
  have hP : ∀ t, P t = ((lam * ratio lam t ^ 2 : ℚ) : ℝ) := by
    intro t
    have hsq : √(lam : ℝ) ^ 2 = lam := Real.sq_sqrt (by exact_mod_cast h0)
    change sin _ ^ 2 = _
    rw [sin_eq_ratio h0 h1 t, mul_pow, hsq]; push_cast; ring
  have hzero : ∀ t, P t = 0 ↔ lam * ratio lam t ^ 2 = 0 := fun t => by
    rw [hP]; exact_mod_cast Iff.rfl
  have hone : ∀ t, P t = 1 ↔ lam * ratio lam t ^ 2 = 1 := fun t => by
    rw [hP]; exact_mod_cast Iff.rfl
  have hlam : (4 * lam).den ≠ 1 → lam ≠ 0 := by rintro h rfl; exact h (by norm_num)
  have hinj : (4 * lam).den ≠ 1 → Function.Injective P := by
    intro hD s t hst
    rw [hP, hP] at hst
    have h2 : ratio lam s ^ 2 = ratio lam t ^ 2 :=
      mul_left_cancel₀ (hlam hD) (by exact_mod_cast hst)
    have hden : (4 * lam).den ^ s = (4 * lam).den ^ t := by
      rw [← ratio_den, ← ratio_den]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h <;> simp [h]
    exact Nat.pow_right_injective (by have := (4 * lam).pos; omega) hden
  have hne0 : (4 * lam).den ≠ 1 → ∀ t, P t ≠ 0 := by
    intro hD t ht
    have hz : ratio lam t = 0 := by simpa [hlam hD] using (hzero t).1 ht
    have hden := ratio_den lam t
    rw [hz] at hden
    rcases Nat.pow_eq_one.1 hden.symm with h | h
    · exact hD h
    · subst h; norm_num [ratio] at hz
  have hne1 : (4 * lam).den ≠ 1 → ∀ t, P t ≠ 1 := fun hD t ht =>
    hD (den_eq_one_of_mul_sq ((hone t).1 ht))
  refine ⟨⟨ratio lam, fun t => ⟨ratio_den lam t, sin_eq_ratio h0 h1 t, ?_⟩⟩, fun hD =>
    ⟨hinj hD, fun t => ⟨lt_of_le_of_ne (sq_nonneg _) (hne0 hD t).symm,
      lt_of_le_of_ne (sin_sq_le_one _) (hne1 hD t)⟩⟩, fun t => ?_, fun t => ?_, ⟨?_, ?_⟩,
    fun s t => ?_⟩
  · rw [hP]; push_cast; ring
  · by_cases hD : (4 * lam).den = 1
    · rw [hzero]
      rcases den_eq_one_cases h0 h1 hD with rfl | rfl | rfl | rfl | rfl <;>
        (try simp only [ratio_quarter, ratio_sq_half, ratio_three_quarters, ratio_one]) <;>
        (try split_ifs) <;> norm_num [*]
    · refine iff_of_false (hne0 hD t) ?_
      rintro (rfl | ⟨rfl, _⟩) <;> exact hD (by norm_num)
  · by_cases hD : (4 * lam).den = 1
    · rw [hone]
      rcases den_eq_one_cases h0 h1 hD with rfl | rfl | rfl | rfl | rfl <;>
        (try simp only [ratio_quarter, ratio_sq_half, ratio_three_quarters, ratio_one]) <;>
        (try split_ifs) <;> norm_num [*]
    · refine iff_of_false (hne1 hD t) ?_
      rintro (rfl | ⟨rfl, _⟩) <;> exact hD (by norm_num)
  · intro hi
    have h02 : P 0 ≠ P 2 := hi.ne (by decide)
    rw [hP, hP] at h02
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact h02 (by norm_num [ratio])
  · rintro ⟨a, b, c, d, e⟩
    exact hinj fun hD => by
      rcases den_eq_one_cases h0 h1 hD with h | h | h | h | h <;> contradiction
  · by_cases hD : (4 * lam).den = 1
    · rw [hP, hP, Rat.cast_inj]
      rcases den_eq_one_cases h0 h1 hD with rfl | rfl | rfl | rfl | rfl <;>
        (try simp only [ratio_quarter, ratio_sq_half, ratio_three_quarters, ratio_one]) <;>
        (try split_ifs) <;> norm_num [*] <;> omega
    · refine (hinj hD).eq_iff.trans ⟨.inl, ?_⟩
      rintro (h | rfl | rfl | rfl | ⟨rfl | rfl, _⟩) <;>
        first | exact h | exact absurd (by norm_num) hD

end D5.S3.Quantum.Dynamics.GroverBand.GroverAmplitudeDenominators
