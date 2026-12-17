/- GID: D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/TwoBoostRapidityBudget
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact phase disk, inverse split, and minimum total rapidity for two planar boosts. -/

import D5.S3.Geometry.Lorentz.TwoBoostWigner

/-! The total budget counts full input rapidities. The target phase records the
hyperbolic cosine of half the resultant rapidity and the signed Wigner half-angle. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget
open Real TwoBoostWigner

private theorem amplitude_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ amplitude a b :=
  mul_nonneg (sinh_nonneg_iff.mpr (by positivity)) (sinh_nonneg_iff.mpr (by positivity))

private theorem endpoint_circle {a b : ℝ} {z : ℂ} (hx : 0 < z.re) :
    (∃ θ, phasePoint a b θ = z) ↔
      z.im ^ 2 = (z.re - cosh ((a - b) / 2)) * (cosh ((a + b) / 2) - z.re) := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp at hx
  simp only [Complex.ext_norm_arg_iff (x := phasePoint a b _)]
  change (∃ θ, radius a b θ = ‖z‖ ∧ halfAngle a b θ = z.arg) ↔ _
  rw [(joint_image a b ‖z‖ z.arg).1, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  rw [← center_add_amplitude, ← center_sub_amplitude]
  constructor
  · rintro ⟨_, _, h⟩
    linear_combination h
  · intro h
    refine ⟨norm_pos_iff.mpr hz, Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx), ?_⟩
    linear_combination h

private theorem phase_bounds {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cosh ((a - b) / 2) ≤ (phasePoint a b θ).re ∧
    (phasePoint a b θ).re ≤ cosh ((a + b) / 2) := by
  rw [← center_add_amplitude, ← center_sub_amplitude]
  have hB := amplitude_nonneg ha hb
  change _ ≤ center a b + amplitude a b * cos θ ∧
    center a b + amplitude a b * cos θ ≤ _
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos θ) hB],
    by linarith [mul_le_mul_of_nonneg_left (cos_le_one θ) hB]⟩

private theorem disk_mono {C C' : ℝ} {z : ℂ} (hCC : C ≤ C')
    (h : 1 ≤ z.re ∧ z.re ≤ C ∧ z.im ^ 2 ≤ (z.re - 1) * (C - z.re)) :
    1 ≤ z.re ∧ z.re ≤ C' ∧ z.im ^ 2 ≤ (z.re - 1) * (C' - z.re) :=
  ⟨h.1, h.2.1.trans hCC, h.2.2.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hCC _) (sub_nonneg.mpr h.1))⟩

private theorem split_at_endpoint {s D : ℝ} (hs : 0 ≤ s)
    (hD : 1 ≤ D) (hDC : D ≤ cosh (s / 2)) :
    let d := 2 * arcosh D
    let a := (s + d) / 2
    let b := (s - d) / 2
    0 ≤ a ∧ 0 ≤ b ∧ a + b = s ∧ cosh ((a - b) / 2) = D := by
  dsimp only
  have hd := arcosh_nonneg hD
  have hle : arcosh D ≤ s / 2 := by
    apply (cosh_strictMonoOn.le_iff_le hd (by positivity : 0 ≤ s / 2)).mp
    rwa [cosh_arcosh hD]
  refine ⟨by linarith, by linarith, by ring, ?_⟩
  rw [show ((s + 2 * arcosh D) / 2 - (s - 2 * arcosh D) / 2) / 2 =
    arcosh D by ring, cosh_arcosh hD]

/-- The exact-sum and bounded-sum images are the same closed phase disk. -/
theorem phase_disk {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    let C := cosh (s / 2)
    let disk := 1 ≤ z.re ∧ z.re ≤ C ∧ z.im ^ 2 ≤ (z.re - 1) * (C - z.re)
    ((∃ a b θ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = s ∧ phasePoint a b θ = z) ↔ disk) ∧
    ((∃ a b θ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ s ∧ phasePoint a b θ = z) ↔ disk) := by
  dsimp only
  have forward (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      1 ≤ (phasePoint a b θ).re ∧ (phasePoint a b θ).re ≤ cosh ((a + b) / 2) ∧
      (phasePoint a b θ).im ^ 2 ≤
        ((phasePoint a b θ).re - 1) * (cosh ((a + b) / 2) - (phasePoint a b θ).re) := by
    obtain ⟨hl, hu⟩ := phase_bounds (θ := θ) ha hb
    have hx := (one_le_cosh _).trans hl
    rw [(endpoint_circle (zero_lt_one.trans_le hx)).mp ⟨θ, rfl⟩]
    exact ⟨hx, hu, mul_le_mul_of_nonneg_right (sub_le_sub_left (one_le_cosh _) _)
      (sub_nonneg.mpr hu)⟩
  have reverse (h : 1 ≤ z.re ∧ z.re ≤ cosh (s / 2) ∧
      z.im ^ 2 ≤ (z.re - 1) * (cosh (s / 2) - z.re)) :
      ∃ a b θ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = s ∧ phasePoint a b θ = z := by
    let C := cosh (s / 2)
    obtain ⟨hx, hC, hy⟩ := h
    rcases hC.lt_or_eq with hlt | he
    · have hgap : 0 < C - z.re := sub_pos.mpr hlt
      let D := z.re - z.im ^ 2 / (C - z.re)
      have hD : 1 ≤ D := by
        dsimp [D]
        linarith [(div_le_iff₀ hgap).mpr hy]
      have hD' : D ≤ C := by
        dsimp [D]
        linarith [div_nonneg (sq_nonneg z.im) hgap.le]
      let d := 2 * arcosh D
      obtain ⟨ha, hb, hs', hD''⟩ := split_at_endpoint hs hD hD'
      obtain ⟨θ, hθ⟩ := (endpoint_circle (a := (s + d) / 2) (b := (s - d) / 2)
        (zero_lt_one.trans_le hx)).mpr (by
          rw [hs', hD'']
          change z.im ^ 2 = (z.re - D) * (C - z.re)
          rw [show z.re - D = z.im ^ 2 / (C - z.re) by dsimp [D]; ring,
            div_mul_cancel₀ _ hgap.ne'])
      exact ⟨_, _, θ, ha, hb, hs', hθ⟩
    · have hy0 : z.im = 0 := by
        rw [he, sub_self, mul_zero] at hy
        nlinarith
      refine ⟨s, 0, 0, hs, le_rfl, add_zero _, ?_⟩
      apply Complex.ext
      · simpa [phasePoint, center, amplitude] using he.symm
      · simpa [phasePoint] using hy0.symm
  refine ⟨⟨?_, reverse⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, θ, ha, hb, rfl, rfl⟩
    exact forward a b θ ha hb
  · rintro ⟨a, b, θ, ha, hb, hsum, rfl⟩
    exact disk_mono
      (cosh_strictMonoOn.monotoneOn (div_nonneg (add_nonneg ha hb) (by norm_num)) (by exact div_nonneg hs (by norm_num))
        (by linarith))
      (forward a b θ ha hb)
  · intro h
    obtain ⟨a, b, θ, ha, hb, hsum, hz⟩ := reverse h
    exact ⟨a, b, θ, ha, hb, hsum.le, hz⟩

/-- Away from the right tip, the disk point fixes the unordered input split.
The ordered realizations differ only by exchange. -/
theorem inverse_split {s a b : ℝ} {z : ℂ}
    (hsum : a + b = s)
    (hx : 1 ≤ z.re) (hlt : z.re < cosh (s / 2))
    (hy : z.im ^ 2 ≤ (z.re - 1) * (cosh (s / 2) - z.re)) :
    let D := z.re - z.im ^ 2 / (cosh (s / 2) - z.re)
    let d := 2 * arcosh D
    (∃ θ, phasePoint a b θ = z) ↔
      (a = (s + d) / 2 ∧ b = (s - d) / 2) ∨ (b = (s + d) / 2 ∧ a = (s - d) / 2) := by
  dsimp only
  let C := cosh (s / 2)
  let D := z.re - z.im ^ 2 / (C - z.re)
  let d := 2 * arcosh D
  have hgap : 0 < C - z.re := sub_pos.mpr hlt
  have hD : 1 ≤ D := by
    dsimp [D]
    linarith [(div_le_iff₀ hgap).mpr hy]
  have hd : 0 ≤ d := mul_nonneg (by norm_num) (arcosh_nonneg hD)
  rw [endpoint_circle (a := a) (b := b) (zero_lt_one.trans_le hx), hsum]
  have hdifference : z.im ^ 2 = (z.re - cosh ((a - b) / 2)) * (C - z.re) ↔
      |a - b| = d := by
    constructor
    · intro h
      have he : cosh ((a - b) / 2) = D := by
        have h' := (div_eq_iff hgap.ne').mpr h
        dsimp [D]
        linarith
      have hh := congrArg arcosh he
      rw [← cosh_abs, arcosh_cosh (abs_nonneg _), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        at hh
      dsimp [d]
      linarith
    · intro h
      have he : cosh ((a - b) / 2) = D := by
        rw [← cosh_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), h]
        dsimp [d]
        rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), cosh_arcosh hD]
      rw [he, show z.re - D = z.im ^ 2 / (C - z.re) by dsimp [D]; ring,
        div_mul_cancel₀ _ hgap.ne']
  rw [hdifference]
  change |a - b| = d ↔ _
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor
    · intro he
      exact Or.inl ⟨by linarith, by linarith⟩
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor
    · intro he
      exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> linarith

/-- The right tip is attained exactly by alignment, with no direction constraint when
one of the rapidities is zero. -/
theorem right_tip {a b θ : ℝ} :
    phasePoint a b θ = (cosh ((a + b) / 2) : ℂ) ↔
      a = 0 ∨ b = 0 ∨ cos θ = 1 := by
  have hB : amplitude a b = 0 ↔ a = 0 ∨ b = 0 := by
    simp [amplitude, mul_eq_zero]
  rw [← center_add_amplitude]
  constructor
  · intro h
    have hr := congrArg Complex.re h
    change center a b + amplitude a b * cos θ = center a b + amplitude a b at hr
    have he : amplitude a b * (cos θ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp he with h | h
    · exact (hB.mp h).elim Or.inl (fun hb => Or.inr (Or.inl hb))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))
  · intro h
    have aux (h : amplitude a b = 0) :
        phasePoint a b θ = ((center a b + amplitude a b : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [phasePoint, h]
    rcases h with ha | hb | hc
    · exact aux (hB.mpr (Or.inl ha))
    · exact aux (hB.mpr (Or.inr hb))
    · have hsin : sin θ = 0 := by nlinarith [sin_sq_add_cos_sq θ]
      apply Complex.ext <;> simp [phasePoint, hc, hsin]

/-- All attainable sums. The identity is attainable at every nonnegative sum.
For a target with real part greater than one the attainable sums form a closed ray,
and every other target is excluded. -/
theorem attainable_sums (s : ℝ) (z : ℂ) :
    (∃ a b θ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = s ∧ phasePoint a b θ = z) ↔
      (z = 1 ∧ 0 ≤ s) ∨
        (1 < z.re ∧ 2 * arcosh (z.re + z.im ^ 2 / (z.re - 1)) ≤ s) := by
  by_cases hx : 1 < z.re
  · have hK : 1 ≤ z.re + z.im ^ 2 / (z.re - 1) :=
      hx.le.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sub_pos.mpr hx).le))
    have hT := arcosh_nonneg hK
    have hne : z ≠ 1 := by
      rintro rfl
      simp at hx
    simp only [hne, false_and, false_or, hx, true_and]
    constructor
    · rintro ⟨a, b, θ, ha, hb, hsum, hθ⟩
      have hs : 0 ≤ s := hsum ▸ add_nonneg ha hb
      obtain ⟨_, _, hy⟩ := (phase_disk hs z).1.mp ⟨a, b, θ, ha, hb, hsum, hθ⟩
      have hle : z.re + z.im ^ 2 / (z.re - 1) ≤ cosh (s / 2) := by
        have hd : z.im ^ 2 / (z.re - 1) ≤ cosh (s / 2) - z.re :=
          (div_le_iff₀ (sub_pos.mpr hx)).mpr (mul_comm (z.re - 1) (cosh (s / 2) - z.re) ▸ hy)
        linarith
      rw [← cosh_arcosh hK] at hle
      have := (cosh_strictMonoOn.le_iff_le hT (div_nonneg hs (by norm_num))).mp hle
      linarith
    · intro h
      have hs : 0 ≤ s := by linarith
      have hdiv := div_nonneg (sq_nonneg z.im) (sub_pos.mpr hx).le
      have hle : z.re + z.im ^ 2 / (z.re - 1) ≤ cosh (s / 2) := by
        rw [← cosh_arcosh hK]
        exact cosh_strictMonoOn.monotoneOn hT (div_nonneg hs (by norm_num)) (by linarith)
      apply (phase_disk hs z).1.mpr
      exact ⟨hx.le, by linarith,
        by
          have hd : z.im ^ 2 / (z.re - 1) ≤ cosh (s / 2) - z.re := by linarith
          simpa [mul_comm] using (div_le_iff₀ (sub_pos.mpr hx)).mp hd⟩
  · simp only [hx, false_and, or_false]
    constructor
    · rintro ⟨a, b, θ, ha, hb, hsum, hθ⟩
      have hs : 0 ≤ s := hsum ▸ add_nonneg ha hb
      obtain ⟨hlo, _, hy⟩ := (phase_disk hs z).1.mp ⟨a, b, θ, ha, hb, hsum, hθ⟩
      have he : z.re = 1 := le_antisymm (le_of_not_gt hx) hlo
      rw [he, sub_self, zero_mul] at hy
      exact ⟨Complex.ext (by simpa using he) (by change z.im = 0; nlinarith), hs⟩
    · rintro ⟨rfl, hs⟩
      apply (phase_disk hs 1).1.mpr
      simp [one_le_cosh]

/-- At the least sum, a nonreal target specifies equal inputs and both direction coordinates.
A real target is attained by alignment or a zero input. -/
theorem minimizing_splits {a b θ : ℝ} {z : ℂ}
    (hx : 1 < z.re)
    (hsum : a + b = 2 * arcosh (z.re + z.im ^ 2 / (z.re - 1))) :
    let C := z.re + z.im ^ 2 / (z.re - 1)
    (z.im ≠ 0 → (phasePoint a b θ = z ↔
      a = b ∧ cos θ = (2 * z.re - C - 1) / (C - 1) ∧ sin θ = 2 * z.im / (C - 1))) ∧
    (z.im = 0 → (phasePoint a b θ = z ↔ a = 0 ∨ b = 0 ∨ cos θ = 1)) := by
  dsimp only
  let C := z.re + z.im ^ 2 / (z.re - 1)
  have hgap : 0 < z.re - 1 := sub_pos.mpr hx
  have hC : 1 < C := hx.trans_le (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hgap.le))
  have hcosh : cosh ((a + b) / 2) = C := by
    rw [hsum, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), cosh_arcosh hC.le]
  have equal_inputs (hy : z.im ≠ 0) (hz : phasePoint a b θ = z) : a = b := by
    have hxC : 0 < C - z.re := by
      dsimp [C]
      simpa only [add_sub_cancel_left] using div_pos (sq_pos_of_ne_zero hy) hgap
    have he₁ := (endpoint_circle (zero_lt_one.trans hx)).mp ⟨θ, hz⟩
    rw [hcosh] at he₁
    have he₂ : z.im ^ 2 = (z.re - 1) * (C - z.re) := by
      rw [show C - z.re = z.im ^ 2 / (z.re - 1) by simp [C], mul_comm, div_mul_cancel₀ _ hgap.ne']
    have hD : cosh ((a - b) / 2) = 1 := by
      have he := mul_right_cancel₀ hxC.ne' (he₁.symm.trans he₂)
      linarith
    have h0 : (a - b) / 2 = 0 := by
      by_contra hn
      exact ((one_lt_cosh.mpr hn).ne' hD)
    linarith
  have coefficients (hab : a = b) :
      center a b = (C + 1) / 2 ∧ amplitude a b = (C - 1) / 2 := by
    have hadd := (center_add_amplitude a b).trans hcosh
    have hsub : center a b - amplitude a b = 1 := by
      rw [center_sub_amplitude, hab, sub_self, zero_div, cosh_zero]
    exact ⟨by linarith, by linarith⟩
  constructor
  · intro hy
    change phasePoint a b θ = z ↔
      a = b ∧ cos θ = (2 * z.re - C - 1) / (C - 1) ∧ sin θ = 2 * z.im / (C - 1)
    have hden := (sub_pos.mpr hC).ne'
    constructor
    · intro hz
      have hab := equal_inputs hy hz
      obtain ⟨hc, hB⟩ := coefficients hab
      have hr := congrArg Complex.re hz
      have hi := congrArg Complex.im hz
      change center a b + amplitude a b * cos θ = z.re at hr
      change amplitude a b * sin θ = z.im at hi
      rw [hc, hB] at hr
      rw [hB] at hi
      exact ⟨hab, (eq_div_iff hden).mpr (by linarith),
        (eq_div_iff hden).mpr (by linarith)⟩
    · rintro ⟨hab, hcos, hsin⟩
      obtain ⟨hc, hB⟩ := coefficients hab
      apply Complex.ext
      · change center a b + amplitude a b * cos θ = z.re
        rw [hc, hB]
        linarith [(eq_div_iff hden).mp hcos]
      · change amplitude a b * sin θ = z.im
        rw [hB]
        linarith [(eq_div_iff hden).mp hsin]
  · intro hy
    have hre : cosh ((a + b) / 2) = z.re := by simp [hcosh, C, hy]
    rw [show z = ((cosh ((a + b) / 2) : ℝ) : ℂ) by
      apply Complex.ext
      · simpa only [Complex.ofReal_re] using hre.symm
      · simpa only [Complex.ofReal_im] using hy]
    exact right_tip

end D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget
