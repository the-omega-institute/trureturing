-- Insert within LongWindowPoleExclusion after importing FiniteLaurentCoefficientDraft.

/-- Cofinal one-sided windows exclude isolated nonreal poles of arbitrary finite order. -/
theorem long_window_finite_pole_exclusion {g : ℝ → ℝ} {F : ℂ → ℂ}
    {Z : Set ℂ} {n : ℂ → ℕ} {a : ℂ → ℕ → ℂ} {M θ δ C : ℝ}
    (hg : Measurable g) (hM : ∀ u, 0 ≤ u → |g u| ≤ M * Real.exp (2 * u))
    (htransform : ∀ z : ℂ, 2 < z.re → laplace g z = F z)
    (hZ : ∀ z ∈ Z, z.re ≤ 1)
    (hdiscrete : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z)
    (hF : ∀ z : ℂ, 0 < z.re → z ∉ Z → AnalyticAt ℂ F z)
    (hpole : ∀ ρ ∈ Z, ∃ H : ℂ → ℂ, AnalyticAt ℂ H ρ ∧
      F =ᶠ[𝓝[≠] ρ] fun z =>
        FiniteLaurentCoefficientDraft.principalPart ρ (n ρ) (a ρ) z + H z)
    (hlead : ∀ ρ ∈ Z, a ρ (n ρ) ≠ 0)
    (hreal : ∀ β : ℝ, (β : ℂ) ∉ Z)
    (hθ : 0 ≤ θ) (hδ : 0 < δ)
    (hwindow : ∀ U₀ : ℝ, ∃ U : ℝ, U₀ ≤ U ∧
      ∀ u ∈ Icc U ((1 + δ) * U), g u ≤ C * Real.exp (θ * u)) :
    ∀ ρ ∈ Z, ¬ θ < ρ.re := by
  intro ρ hρ hρright
  obtain ⟨σ, K, hσ, _, hK, hbound⟩ :=
    normalized_window_bound hg hM htransform hθ (by linarith : 1 < 1 + δ)
  have hleft : ∀ z ∈ Z, z.re < σ := fun z hz => (hZ z hz).trans_lt (by linarith)
  let ε := (θ + ρ.re) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hθε : θ < ε := by dsimp [ε]; linarith
  have hερ : ε < ρ.re := by dsimp [ε]; linarith
  have hDσ : σ - ε < σ := sub_lt_self σ hε
  rcases real_center_spectral_dichotomy hdiscrete hleft hε hρ hερ with
    ⟨D, _, hDE, hfree, ρ₁, hρ₁, haccessible⟩ |
    ⟨β, hβ, _, _, _, _, _⟩
  · obtain ⟨t, _, r, hr, R, hnear, hRD, hisolate⟩ :=
      isolated_nearest_of_vertical_perturbation hdiscrete hleft
        (hDE.trans_lt hDσ) zero_lt_one hρ₁ haccessible
    let z := verticalCenter σ t
    let d := ‖z - r‖
    let e := (d + R) / 2
    have hzre : z.re = σ := rfl
    have hzr : z ≠ r := by
      intro heq
      have h := hleft r hr
      rw [← heq, hzre] at h
      exact h.false
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hzr)
    have hdR : d < R := by simpa only [d, dist_eq_norm] using hnear
    have hde : d < e := by dsimp [e]; linarith
    have heR : e < R := by dsimp [e]; linarith
    have he : 0 < e := hd.trans hde
    have heD : e < D := heR.trans_le hRD
    have hdθ : d < σ - θ := by linarith [heD.trans_le hDE]
    obtain ⟨B, c, _, hc, hlower⟩ :=
      FiniteLaurentCoefficientDraft.eventually_finite_pole_lower_of_isolated_ball
        hF hpole hlead hr hzr
        (show R < z.re by rw [hzre]; linarith)
        hisolate he heR
    obtain ⟨N, hlowerN⟩ := Filter.eventually_atTop.1 hlower
    obtain ⟨A, _, hupper⟩ := free_disk_bound hF
      (show D < (σ : ℂ).re by simpa only [Complex.ofReal_re] using hDE.trans_lt hDσ)
      hfree he heD
    refine landau_window_contra (M := A + B) (C := K) hc hd hde hdθ ?_
    intro η hη U₀
    let cutoff : ℝ := max U₀ (max 1 (N : ℝ))
    obtain ⟨U, hU, hw⟩ := hwindow cutoff
    have hU₀ : U₀ ≤ U := (le_max_left _ _).trans hU
    have hUmin : max 1 (N : ℝ) ≤ U := (le_max_right _ _).trans hU
    obtain ⟨hk, hmoment⟩ := hbound U ((le_max_left _ _).trans hUmin) hw
    let k := ⌊σ * ((1 + (1 + δ)) / 2) * U⌋₊
    have hNk : N ≤ k := by
      have hNk' : (N : ℝ) ≤ (k : ℝ) := ((le_max_right _ _).trans hUmin).trans hk
      exact_mod_cast hNk'
    have hloc : c / d ^ k ≤ ‖coefficient F k z‖ + B / e ^ k := by
      simpa only [d, coefficient] using hlowerN k hNk
    have hrealbound : -(A / e ^ k) ≤ (alternating F k (σ : ℂ)).re := by
      have hre := (abs_le.mp (Complex.abs_re_le_norm (alternating F k (σ : ℂ)))).1
      have hn : ‖alternating F k (σ : ℂ)‖ = ‖coefficient F k (σ : ℂ)‖ := by
        simp [alternating, norm_pow]
      rw [hn] at hre
      linarith [hupper k]
    have hsum : c / d ^ k ≤ (A + B) / e ^ k + K / (σ - θ) ^ k := by
      rw [add_div]
      linarith only [hloc, hrealbound, hmoment z hzre]
    refine ⟨U, hU₀, k, hk, hsum.trans ?_⟩
    have hUone : 1 ≤ U := (le_max_left _ _).trans hUmin
    have hexp : 1 ≤ Real.exp (η * U) := Real.one_le_exp (by positivity)
    have hratio : K / (σ - θ) ^ k ≤ K * Real.exp (η * U) / (σ - θ) ^ k :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right hK hexp)
        (pow_nonneg (hd.trans hdθ).le k)
    exact add_le_add_right hratio _
  · exact hreal β hβ
