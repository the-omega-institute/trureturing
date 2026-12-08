/- GID: D5/S3/Quantum/QPECircularTailThreshold
   generality: G
   mirror-B: D5/B/S3/Quantum/QPECircularTailThreshold
   mirror-E: none(waiver:analytic-finite-register-proof)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Group.AddCircle]
   utility: none
   digest: Exact inclusive circular QPE thresholds for small windows and degenerate grids. -/

import D5.S3.Quantum.QPECircularTail

/-! # Exact inclusive circular thresholds -/

noncomputable section
open scoped BigOperators
namespace QuantumPhaseEstimationGeneral

/-- Circular phase error for the specified inverse Fourier outcome. -/
def circularDistance (Q : ℕ) (θ : ℝ) (j : Fin Q) : ℝ :=
  ‖((θ - (j.val : ℝ) / Q : ℝ) : UnitAddCircle)‖

/-- Mass of the inclusive bad event from Appendix K.1. -/
def circularTail (n : ℕ) (θ ε : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => ε ≤ circularDistance (2 ^ n) θ j),
    probability (2 ^ n) θ j

/-- Distance in grid units from the phase to the nearest grid point. -/
def foldedOffset (Q : ℕ) (θ : ℝ) : ℝ := ‖(((Q : ℝ) * θ : ℝ) : UnitAddCircle)‖

private lemma circle_int (z : ℤ) : ((z : ℝ) : UnitAddCircle) = 0 := by
  apply norm_eq_zero.mp
  simp [UnitAddCircle.norm_eq]

private lemma circle_sub_int (x : ℝ) (z : ℤ) :
    ((x - z : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [AddCircle.coe_sub, circle_int, sub_zero]

private lemma mul_abs_of_nonneg {q x : ℝ} (hq : 0 ≤ q) :
    q * |x| = |q * x| := by rw [abs_mul, abs_of_nonneg hq]

private lemma scaled_distance (Q : ℕ) (hQ : 0 < Q) (θ : ℝ) (j : Fin Q) :
    (Q : ℝ) * circularDistance Q θ j =
      |(Q : ℝ) * θ - ((j.val : ℤ) + (Q : ℤ) * round (θ - (j.val : ℝ) / Q) : ℤ)| := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [circularDistance, UnitAddCircle.norm_eq, mul_abs_of_nonneg hQ'.le]
  congr 1
  push_cast
  field_simp [hQ'.ne']
  ring

private lemma folded_le_scaled (Q : ℕ) (hQ : 0 < Q) (θ : ℝ) (j : Fin Q) :
    foldedOffset Q θ ≤ (Q : ℝ) * circularDistance Q θ j := by
  rw [foldedOffset, UnitAddCircle.norm_eq, scaled_distance Q hQ]
  exact round_le _ _

private lemma exists_nearest_scaled (Q : ℕ) (hQ : 0 < Q) (θ : ℝ) :
    ∃ j : Fin Q, (Q : ℝ) * circularDistance Q θ j = foldedOffset Q θ := by
  let k : ℤ := round ((Q : ℝ) * θ)
  let z : ℤ := k / Q
  have hQi : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hrem := Int.emod_nonneg k hQi.ne'
  have hlt := Int.emod_lt_of_pos k hQi
  let j : Fin Q := ⟨(k % Q).toNat, by omega⟩
  have hj : (j.val : ℤ) + (Q : ℤ) * z = k := by
    change ((k % Q).toNat : ℤ) + (Q : ℤ) * z = k
    rw [Int.toNat_of_nonneg hrem]
    exact Int.emod_add_mul_ediv k Q
  have hjr : (j.val : ℝ) + (Q : ℝ) * z = k := by exact_mod_cast hj
  have he : (Q : ℝ) * (θ - (j.val : ℝ) / Q - z) = (Q : ℝ) * θ - k := by
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hQr.ne']
    linarith
  refine ⟨j, le_antisymm ?_ (folded_le_scaled Q hQ θ j)⟩
  rw [circularDistance, UnitAddCircle.norm_eq, foldedOffset, UnitAddCircle.norm_eq]
  calc
    (Q : ℝ) * |θ - (j.val : ℝ) / Q - round (θ - (j.val : ℝ) / Q)| ≤
        (Q : ℝ) * |θ - (j.val : ℝ) / Q - z| :=
      mul_le_mul_of_nonneg_left (round_le _ _) hQr.le
    _ = |(Q : ℝ) * θ - k| := by rw [mul_abs_of_nonneg hQr.le, he]

private lemma tail_add_good (n : ℕ) (θ ε : ℝ) :
    circularTail n θ ε +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => ¬ ε ≤ circularDistance (2 ^ n) θ j),
        probability (2 ^ n) θ j) = 1 := by
  rw [circularTail, Finset.sum_filter_add_sum_filter_not]
  exact qpe_probability_normalized (by positivity) θ

/-- The inclusive tail has unit mass exactly when the nearest grid label lies in it. -/
theorem circularTail_eq_one_iff (n : ℕ) (θ ε : ℝ) :
    circularTail n θ ε = 1 ↔ (2 : ℝ) ^ n * ε ≤ foldedOffset (2 ^ n) θ := by
  have hQ : 0 < (2 : ℕ) ^ n := by positivity
  have hQr : 0 < (2 : ℝ) ^ n := by positivity
  have hfold : foldedOffset (2 ^ n) θ ≤ 1 / 2 := by
    rw [foldedOffset, UnitAddCircle.norm_eq]
    exact abs_sub_round _
  constructor
  · intro ht
    by_contra! he
    obtain ⟨j, hj⟩ := exists_nearest_scaled (2 ^ n) hQ θ
    push_cast at hj
    have hnear : Nearest (2 ^ n) θ j := by
      refine ⟨round (θ - (j.val : ℝ) / (↑((2 : ℕ) ^ n) : ℝ)), ?_⟩
      push_cast
      rw [le_div_iff₀ (by positivity)]
      have h := hj.le.trans hfold
      rw [circularDistance, UnitAddCircle.norm_eq] at h
      push_cast at h
      linarith
    have hp := qpe_arbitrary_phase_lower_bound (2 ^ n) hQ θ j hnear
    have hjgood : ¬ ε ≤ circularDistance (2 ^ n) θ j := by
      intro h
      exact he.not_ge (hj ▸ mul_le_mul_of_nonneg_left h hQr.le)
    have hmem : j ∈ Finset.univ.filter
        (fun k : Fin (2 ^ n) => ¬ ε ≤ circularDistance (2 ^ n) θ k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjgood⟩
    have hsum := Finset.single_le_sum
      (f := fun j => probability (2 ^ n) θ j)
      (fun k _ => sq_nonneg ‖amplitude (2 ^ n) θ k‖)
      hmem
    have hpos : 0 < 4 / Real.pi ^ 2 := by positivity
    linarith [tail_add_good n θ ε]
  · intro he
    have hall (j : Fin (2 ^ n)) : ε ≤ circularDistance (2 ^ n) θ j := by
      have h := he.trans (folded_le_scaled (2 ^ n) hQ θ j)
      push_cast at h
      exact (mul_le_mul_iff_right₀ hQr).mp (by simpa only [mul_comm] using h)
    simpa [circularTail, hall] using
      (qpe_probability_normalized (N := 2 ^ n) hQ θ)

private lemma norm_circle_eq_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    ‖(x : UnitAddCircle)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using hx)

private lemma abs_sin_pi_sub_int (x : ℝ) (z : ℤ) :
    |Real.sin (Real.pi * (x - z))| = |Real.sin (Real.pi * x)| := by
  rw [show Real.pi * (x - z) = Real.pi * x - (z : ℝ) * Real.pi by ring,
    Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private lemma abs_sin_pi_circle (x : ℝ) :
    |Real.sin (Real.pi * x)| = Real.sin (Real.pi * ‖(x : UnitAddCircle)‖) := by
  rw [← abs_sin_pi_sub_int x (round x), UnitAddCircle.norm_eq]
  let y := x - (round x : ℝ)
  change |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|)
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  have hsin : 0 ≤ Real.sin (Real.pi * |y|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hsin ⊢
    exact abs_of_nonneg hsin
  · rw [abs_of_nonpos h, mul_neg, Real.sin_neg] at hsin ⊢
    exact abs_of_nonpos (by linarith)

/-- The existing inverse Fourier probability in terms of actual circular distance. -/
theorem probability_circular_kernel (n : ℕ) (θ : ℝ) (j : Fin (2 ^ n)) :
    probability (2 ^ n) θ j =
      if circularDistance (2 ^ n) θ j = 0 then 1
      else (Real.sin (Real.pi * foldedOffset (2 ^ n) θ) /
        ((2 : ℝ) ^ n * Real.sin (Real.pi * circularDistance (2 ^ n) θ j))) ^ 2 := by
  have hQ : 0 < (2 : ℕ) ^ n := by positivity
  let δ := θ - (j.val : ℝ) / (↑((2 : ℕ) ^ n) : ℝ)
  have hd : circularDistance (2 ^ n) θ j = ‖(δ : UnitAddCircle)‖ := rfl
  split_ifs with hz
  · rw [probability, amplitude_of_integral _ hQ]
    · simp
    · apply (phase_eq_one_iff _).mpr
      refine ⟨round δ, ?_⟩
      rw [hd, UnitAddCircle.norm_eq, abs_eq_zero, sub_eq_zero] at hz
      exact hz
  · have hδ : ¬ ∃ z : ℤ, δ = z := by
      rintro ⟨z, hz'⟩
      exact hz (by rw [hd, hz', circle_int, norm_zero])
    rw [probability, qpe_geometric_sum_closed_form _ hQ _ _ hδ]
    change (|Real.sin (Real.pi * (↑((2 : ℕ) ^ n) : ℝ) * δ)| /
      ((↑((2 : ℕ) ^ n) : ℝ) * |Real.sin (Real.pi * δ)|)) ^ 2 = _
    have he : Real.pi * (↑((2 : ℕ) ^ n) : ℝ) * δ =
        Real.pi * ((↑((2 : ℕ) ^ n) : ℝ) * θ - ((j.val : ℤ) : ℝ)) := by
      dsimp [δ]
      have hQr : (0 : ℝ) < (↑((2 : ℕ) ^ n) : ℝ) := by positivity
      push_cast
      field_simp
    rw [he, abs_sin_pi_sub_int, abs_sin_pi_circle, abs_sin_pi_circle]
    simp only [foldedOffset, hd, Nat.cast_pow, Nat.cast_ofNat]

private lemma two_amplitude (θ : ℝ) (j : Fin 2) :
    amplitude 2 θ j = (2 : ℂ)⁻¹ * (1 + phase (θ - (j.val : ℝ) / 2)) := by
  simp [amplitude, Fin.sum_univ_two]

private lemma phase_neg_half : phase (- (1 / 2 : ℝ)) = -1 := by
  rw [phase, show Complex.I * ((2 * Real.pi * -(1 / 2 : ℝ) : ℝ) : ℂ) =
    -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private lemma prob_two_far (θ : ℝ) :
    probability 2 θ 1 = Real.sin (Real.pi * circularDistance 2 θ 0) ^ 2 := by
  have hδ : θ - ((1 : Fin 2).val : ℝ) / 2 = θ + -(1 / 2 : ℝ) := by norm_num; ring
  rw [probability, two_amplitude, hδ, phase_add, phase_neg_half]
  rw [show 1 + phase θ * (-1) = -(phase θ - 1) by ring,
    norm_mul, norm_neg, phase_sub_one_norm, norm_inv]
  simp only [Complex.norm_ofNat]
  rw [abs_sin_pi_circle]
  change (_ * (2 * Real.sin (Real.pi * ‖(θ : UnitAddCircle)‖))) ^ 2 = _
  have hc : circularDistance 2 θ 0 = ‖(θ : UnitAddCircle)‖ := by
    simp [circularDistance]
  rw [hc]
  ring

private lemma two_distances (θ : ℝ) :
    circularDistance 2 θ 0 + circularDistance 2 θ 1 = 1 / 2 := by
  let z := round θ
  let x := θ - (z : ℝ)
  have hx : |x| ≤ 1 / 2 := abs_sub_round θ
  have d₀ : circularDistance 2 θ 0 = |x| := by
    simpa [circularDistance, z, x] using (UnitAddCircle.norm_eq (x := θ))
  have d₁ : circularDistance 2 θ 1 = ‖((x - (1 / 2 : ℝ) : ℝ) : UnitAddCircle)‖ := by
    simp only [circularDistance, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    rw [show x - (1 / 2 : ℝ) = (θ - 1 / 2) - z by dsimp [x]; ring, circle_sub_int]
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  rw [d₀, d₁]
  rcases le_total 0 x with hp | hn
  · rw [norm_circle_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩),
      abs_of_nonneg hp, abs_of_nonpos (by linarith : x - 1 / 2 ≤ 0)]
    ring
  · rw [show x - (1 / 2 : ℝ) = (x + 1 / 2) - ((1 : ℤ) : ℝ) by norm_num; ring,
      circle_sub_int, norm_circle_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩),
      abs_of_nonpos hn, abs_of_nonneg (by linarith : 0 ≤ x + 1 / 2)]
    ring

private lemma two_folded (θ : ℝ) :
    foldedOffset 2 θ = 2 * min (circularDistance 2 θ 0) (circularDistance 2 θ 1) := by
  have h₀ := folded_le_scaled 2 (by decide) θ 0
  have h₁ := folded_le_scaled 2 (by decide) θ 1
  obtain ⟨j, hj⟩ := exists_nearest_scaled 2 (by decide) θ
  norm_num at h₀ h₁ hj
  fin_cases j
  · change 2 * circularDistance 2 θ 0 = foldedOffset 2 θ at hj
    rw [min_eq_left (by linarith)]
    linarith
  · change 2 * circularDistance 2 θ 1 = foldedOffset 2 θ at hj
    rw [min_eq_right (by linarith)]
    linarith

/-- Complete two-outcome tail, with the farther label included at equality. -/
theorem circularTail_two (θ ε : ℝ) :
    circularTail 1 θ ε =
      if 2 * ε ≤ foldedOffset 2 θ then 1
      else if 2 * ε ≤ 1 - foldedOffset 2 θ then
        Real.sin (Real.pi * (foldedOffset 2 θ / 2)) ^ 2
      else 0 := by
  split_ifs with ha hb
  · exact (circularTail_eq_one_iff 1 θ ε).2 (by simpa using ha)
  all_goals
    rw [two_folded θ] at *
    have hdist := two_distances θ
    have hp₁ := prob_two_far θ
    have hn := qpe_probability_normalized (N := 2) (by decide) θ
    rw [Fin.sum_univ_two] at hn
    have hp₀ : probability 2 θ 0 = Real.sin (Real.pi * circularDistance 2 θ 1) ^ 2 := by
      rw [show Real.pi * circularDistance 2 θ 1 =
        Real.pi / 2 - Real.pi * circularDistance 2 θ 0 by linarith [congrArg (Real.pi * ·) hdist],
        Real.sin_pi_div_two_sub]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * circularDistance 2 θ 0)]
    change (∑ j ∈ Finset.univ.filter (fun j : Fin 2 => ε ≤ circularDistance 2 θ j),
      probability 2 θ j) = _
    rw [Finset.sum_filter, Fin.sum_univ_two]
    rcases le_total (circularDistance 2 θ 0) (circularDistance 2 θ 1) with h | h
    · rw [min_eq_left h] at *
      simp only [ite_eq_right (show ¬ ε ≤ circularDistance 2 θ 0 by linarith)]
      try rw [ite_eq_left (show ε ≤ circularDistance 2 θ 1 by linarith), zero_add, hp₁,
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      try rw [ite_eq_right (show ¬ ε ≤ circularDistance 2 θ 1 by linarith), add_zero]
    · rw [min_eq_right h] at *
      simp only [ite_eq_right (show ¬ ε ≤ circularDistance 2 θ 1 by linarith)]
      try rw [ite_eq_left (show ε ≤ circularDistance 2 θ 0 by linarith), add_zero, hp₀,
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      try rw [ite_eq_right (show ¬ ε ≤ circularDistance 2 θ 0 by linarith), add_zero]

private lemma sin_sq_pi_strictMono :
    StrictMonoOn (fun x : ℝ => Real.sin (Real.pi * x) ^ 2) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hmem (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
      Real.pi * z ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    obtain ⟨hl, hu⟩ := hz
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hs := Real.strictMonoOn_sin (hmem x hx) (hmem y hy)
    (mul_lt_mul_of_pos_left hxy Real.pi_pos)
  have hpos := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hx.1) ((hmem x hx).2.trans (by linarith [Real.pi_pos]))
  exact (sq_lt_sq₀ hpos (hpos.trans hs.le)).2 hs

/-- The two-label maximum at intermediate radii, and its complete equality condition. -/
theorem circularTail_two_middle (θ ε : ℝ) (hl : 1 / 4 < ε) (hu : ε < 1 / 2) :
    circularTail 1 θ ε ≤ Real.sin (Real.pi * (1 / 2 - ε)) ^ 2 ∧
    (circularTail 1 θ ε = Real.sin (Real.pi * (1 / 2 - ε)) ^ 2 ↔
      foldedOffset 2 θ = 1 - 2 * ε) := by
  rw [circularTail_two]
  have ha : foldedOffset 2 θ ≤ 1 / 2 := by
    rw [foldedOffset, UnitAddCircle.norm_eq]
    exact abs_sub_round _
  have hnon : 0 ≤ foldedOffset 2 θ := norm_nonneg _
  rw [ite_eq_right (show ¬ 2 * ε ≤ foldedOffset 2 θ by linarith)]
  have hx : foldedOffset 2 θ / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hy : 1 / 2 - ε ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  split_ifs with hb
  · refine ⟨sin_sq_pi_strictMono.monotoneOn hx hy (by linarith), ?_⟩
    constructor
    · intro he
      have := sin_sq_pi_strictMono.injOn hx hy he
      linarith
    · intro he
      rw [show foldedOffset 2 θ / 2 = 1 / 2 - ε by linarith]
  · have h : 0 < Real.sin (Real.pi * (1 / 2 - ε)) ^ 2 := by
      simpa using sin_sq_pi_strictMono
        (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) by constructor <;> norm_num)
        hy (show 0 < 1 / 2 - ε by linarith)
    exact ⟨h.le, iff_of_false h.ne (by intro he; apply hb; linarith)⟩

end QuantumPhaseEstimationGeneral
