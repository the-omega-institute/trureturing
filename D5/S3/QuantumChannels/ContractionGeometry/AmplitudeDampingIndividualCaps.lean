/- GID: D5/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingIndividualCaps
   generality: G
   mirror-B: D5/B/S3/QuantumChannels/ContractionGeometry/AmplitudeDampingIndividualCaps
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Amplitude-damping chord orientations and distances under individual caps. -/

import D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval

/-! # Amplitude damping under individual excitation caps -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps

open AmplitudeDampingDistanceInterval
open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)
open D5.S3.Quantum.Foundation.FiniteTraceDistance
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum (bloch)

noncomputable section

private abbrev Qubit := DensityState (Fin 2)

/-- The two labeled individual excitation caps in the standard basis. -/
def Prepared (c₁ c₂ : ℝ) (r s : Qubit) : Prop :=
  (r.val 1 1).re ≤ (1 - c₁) / 2 ∧ (s.val 1 1).re ≤ (1 - c₂) / 2

private theorem axial_population (r s : Qubit) :
    axialHalfChord r s = |(r.val 1 1).re - (s.val 1 1).re| := by
  have trace (v : Qubit) : (v.val 0 0).re + (v.val 1 1).re = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using congrArg Complex.re v.2.2
  change |(((r.val 0 0).re - (r.val 1 1).re) -
      ((s.val 0 0).re - (s.val 1 1).re)) / 2| = _
  rw [← abs_neg ((r.val 1 1).re - (s.val 1 1).re)]
  congr 1
  linarith [trace r, trace s]

private theorem axial_scalar {d C t : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hc : 0 ≤ C) (ht : 0 ≤ t) (htd : t ≤ d) :
    (d ^ 2 + C ^ 2 ≤ 1 ∧ t ≤ axialLimit d C) ↔
      C ≤ 1 - t ∧ (t ≤ d ^ 2 → d ^ 2 * C ^ 2 ≤ (1 - d ^ 2) * (d ^ 2 - t ^ 2)) := by
  by_cases hz : d = 0
  · subst d
    have htZ : t = 0 := le_antisymm htd ht
    subst t
    have hlimit : axialLimit 0 C = 0 := by unfold axialLimit; split_ifs <;> first | rfl | linarith
    rw [hlimit]
    have he : C ^ 2 ≤ 1 ↔ C ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ hc (by norm_num : (0 : ℝ) ≤ 1))
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, le_refl, and_true,
      sub_zero, zero_mul, mul_zero, implies_true] using he
  have hdq : d ^ 2 ≤ d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd₁)]
  have hρ : 0 ≤ 1 - d ^ 2 := by nlinarith [sq_nonneg C]
  by_cases hC : C ≤ 1 - d ^ 2
  · have hf : d ^ 2 + C ^ 2 ≤ 1 := by
      nlinarith only [(sq_le_sq₀ hc hρ).2 hC, mul_nonneg hρ (sq_nonneg d)]
    have hpoly : t ≤ d ^ 2 → d ^ 2 * C ^ 2 ≤ (1 - d ^ 2) * (d ^ 2 - t ^ 2) := by
      intro h
      have h₁ := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hc hρ).2 hC) (sq_nonneg d)
      have h₂ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht (sq_nonneg d)).2 h) hρ
      nlinarith only [h₁, h₂]
    by_cases hfirst : C ≤ 1 - d
    · simp only [axialLimit, ite_eq_left hfirst, hf, htd, and_self, true_iff]
      exact ⟨by linarith, hpoly⟩
    · simp only [axialLimit, ite_eq_right hfirst, ite_eq_left hC, hf, true_and]
      exact ⟨fun h => ⟨by linarith, hpoly⟩, fun h => by linarith [h.1]⟩
  · have hfirst : ¬ C ≤ 1 - d := by linarith
    have convert (hf : d ^ 2 + C ^ 2 ≤ 1) :
        t ≤ axialLimit d C ↔ d ^ 2 * C ^ 2 ≤ (1 - d ^ 2) * (d ^ 2 - t ^ 2) := by
      have hρ' : 0 < 1 - d ^ 2 := by
        have : 0 < C := hρ.trans_lt (lt_of_not_ge hC)
        nlinarith [sq_pos_of_pos this]
      have hx : 0 ≤ 1 - C ^ 2 / (1 - d ^ 2) :=
        sub_nonneg.mpr ((div_le_iff₀ hρ').2 (by linarith))
      simp only [axialLimit, ite_eq_right hfirst, ite_eq_right hC]
      rw [← sq_le_sq₀ ht (by positivity : 0 ≤ d * Real.sqrt _), mul_pow, Real.sq_sqrt hx,
        ← mul_le_mul_iff_of_pos_right hρ']
      have he := congrArg (fun x : ℝ => d ^ 2 * x) (div_mul_cancel₀ (C ^ 2) hρ'.ne')
      constructor <;> intro h <;> nlinarith only [he, h]
    constructor
    · rintro ⟨hf, ha⟩
      have hp := (convert hf).mp ha
      have hid : d ^ 2 * (1 - t) ^ 2 - (1 - d ^ 2) * (d ^ 2 - t ^ 2) =
          (d ^ 2 - t) ^ 2 := by ring
      have hcap : C ≤ 1 - t := by
        apply (sq_le_sq₀ hc (by linarith)).1
        apply (mul_le_mul_iff_of_pos_left (sq_pos_of_ne_zero hz)).1
        nlinarith only [hp, hid, sq_nonneg (d ^ 2 - t)]
      exact ⟨hcap, fun _ => hp⟩
    · rintro ⟨hcap, hp⟩
      have htq : t ≤ d ^ 2 := by linarith
      have h := hp htq
      have hdq' := sq_pos_of_ne_zero hz
      have hh := mul_nonneg hρ (sq_nonneg t)
      have hf : d ^ 2 + C ^ 2 ≤ 1 := by
        have hc' : d ^ 2 * C ^ 2 ≤ d ^ 2 * (1 - d ^ 2) := by nlinarith only [h, hh]
        linarith [(mul_le_mul_iff_of_pos_left hdq').1 hc']
      exact ⟨hf, (convert hf).2 h⟩

/-- Division-free joint attainability for separate caps on two labeled preparations. -/
theorem amplitude_damping_individual_joint_iff (a d c₁ c₂ t D : ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    (∃ r s : DensityState (Fin 2), traceDistance r s = d ∧ Prepared c₁ c₂ r s ∧
      axialHalfChord r s = t ∧
      traceDistance (dampedState a ha₀ ha₁ r) (dampedState a ha₀ ha₁ s) = D) ↔
    0 ≤ d ∧ d ≤ 1 ∧ 0 ≤ t ∧ t ≤ d ∧
      max (max c₁ c₂ - t) (min c₁ c₂ + t) ≤ 1 - t ∧
      (t ≤ d ^ 2 → d ^ 2 * max (max c₁ c₂ - t) (min c₁ c₂ + t) ^ 2 ≤
        (1 - d ^ 2) * (d ^ 2 - t ^ 2)) ∧ D = chordOutput a d t := by
  let C := max (max c₁ c₂ - t) (min c₁ c₂ + t)
  have hc (ht : 0 ≤ t) : 0 ≤ C :=
    (add_nonneg (le_min hc₁ hc₂) ht).trans (le_max_right _ _)
  have sort (x y : ℝ) (hxy : 0 ≤ x - y) (ht : x - y = t) :
      (x ≤ (1 - c₁) / 2 ∧ y ≤ (1 - c₂) / 2 ∨
        y ≤ (1 - c₁) / 2 ∧ x ≤ (1 - c₂) / 2) ↔ (x + y) / 2 ≤ (1 - C) / 2 := by
    dsimp only [C]
    rw [show (x + y) / 2 ≤ (1 - max (max c₁ c₂ - t) (min c₁ c₂ + t)) / 2 ↔
        max (max c₁ c₂ - t) (min c₁ c₂ + t) ≤ 1 - x - y by
      constructor <;> intro h <;> linarith, max_le_iff]
    rcases le_total c₁ c₂ with h | h
    · rw [max_eq_right h, min_eq_left h]
      constructor
      · rintro (h' | h') <;> exact ⟨by linarith [h'.1, h'.2], by linarith [h'.1, h'.2]⟩
      · exact fun h' => Or.inl ⟨by linarith [h'.2], by linarith [h'.1]⟩
    · rw [max_eq_left h, min_eq_right h]
      constructor
      · rintro (h' | h') <;> exact ⟨by linarith [h'.1, h'.2], by linarith [h'.1, h'.2]⟩
      · exact fun h' => Or.inr ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have caps (r s : Qubit) (ht : axialHalfChord r s = t) :
      (Prepared c₁ c₂ r s ∨ Prepared c₁ c₂ s r) ↔
        pairAverageExcitation r s ≤ (1 - C) / 2 := by
    rw [axial_population] at ht
    rcases le_total (s.val 1 1).re (r.val 1 1).re with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at ht
      exact sort _ _ (sub_nonneg.mpr h) ht
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at ht
      simpa only [Prepared, or_comm, pairAverageExcitation, add_comm] using
        sort _ _ (sub_nonneg.mpr h) ht
  constructor
  · rintro ⟨r, s, hd, hp, ht, hD⟩
    have ht₀ : 0 ≤ t := ht ▸ abs_nonneg _
    obtain ⟨hd₀, hf, -, hT, hval⟩ := (amplitude_damping_chord_iff a d C t D ha₀ ha₁ (hc ht₀)).1
      ⟨r, s, hd, (caps r s ht).1 (Or.inl hp), ht, hD⟩
    have hd₁ : d ≤ 1 := by nlinarith [sq_nonneg C]
    have htd : t ≤ d := hT.trans (by
      unfold axialLimit
      split_ifs with h₁ h₂
      · exact le_rfl
      · linarith
      · have hρ : 0 ≤ 1 - d ^ 2 := by nlinarith [sq_nonneg C]
        have hs : Real.sqrt (1 - C ^ 2 / (1 - d ^ 2)) ≤ 1 :=
          (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith [div_nonneg (sq_nonneg C) hρ]⟩
        simpa using mul_le_mul_of_nonneg_left hs hd₀)
    obtain ⟨hcap, hpoly⟩ := (axial_scalar hd₀ hd₁ (hc ht₀) ht₀ htd).1 ⟨hf, hT⟩
    exact ⟨hd₀, hd₁, ht₀, htd, hcap, hpoly, hval⟩
  · rintro ⟨hd₀, hd₁, ht₀, htd, hcap, hpoly, hval⟩
    obtain ⟨hf, hT⟩ := (axial_scalar hd₀ hd₁ (hc ht₀) ht₀ htd).2 ⟨hcap, hpoly⟩
    obtain ⟨r, s, hd, he, ht, hD⟩ := (amplitude_damping_chord_iff a d C t D ha₀ ha₁ (hc ht₀)).2
      ⟨hd₀, hf, ht₀, hT, hval⟩
    rcases (caps r s ht).2 he with hp | hp
    · exact ⟨r, s, hd, hp, ht, hD⟩
    · exact ⟨s, r, (traceDistance_symm _ _).trans hd, hp,
        (by rw [axial_population, abs_sub_comm, ← axial_population]; exact ht),
        (traceDistance_symm _ _).trans hD⟩

end

end D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps
