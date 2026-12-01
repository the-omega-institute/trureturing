namespace ScaleGammaSpectralDraft

open Filter
open scoped Topology

private theorem norm_phase (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

private theorem phase_square_ne_one {x : ℝ} (hx : ∀ m : ℤ, x ≠ (m : ℝ) * Real.pi) :
    Complex.exp ((x : ℂ) * Complex.I) ^ 2 ≠ 1 := by
  intro he
  rw [pow_two, ← Complex.exp_add] at he
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
  rw [show (x : ℂ) * Complex.I + (x : ℂ) * Complex.I =
      ((2 * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (m : ℂ) * (2 * Real.pi * Complex.I) =
      ((2 * (m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring] at hm
  have hi := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_one, mul_zero, add_zero] at hi
  exact hx m (by linarith only [hi])

private theorem eventually_signed_block_violation {A τ ω : ℝ} {f : ℝ → ℝ}
    {c : ℂ} (hc : c ≠ 0) (hA : τ < A)
    (hω : ∀ m : ℤ, ω * Real.log 2 ≠ (m : ℝ) * Real.pi)
    (hlim : Tendsto (fun t : ℝ =>
      Real.exp (-A * t) * f t -
        2 * (c * Complex.exp ((t : ℂ) * (ω : ℂ) * Complex.I)).re) atTop (𝓝 0))
    {ε C : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (N J₀ : ℕ), ∀ J ≥ J₀, ∃ j : ℕ, j < N ∧
      C * Real.exp (τ * ((J + j : ℕ) : ℝ) * Real.log 2) <
        ε * f (((J + j : ℕ) : ℝ) * Real.log 2) := by
  let L := Real.log 2
  let w := Complex.exp (((ω * L : ℝ) : ℂ) * Complex.I)
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hw : ‖w‖ = 1 := norm_phase _
  have hw₂ : w ^ 2 ≠ 1 := phase_square_ne_one hω
  obtain ⟨N, hN⟩ := DyadicSingleFrequencyDraft.exists_uniform_two_sign_block hw hw₂
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have ht : Tendsto (fun j : ℕ => (j : ℝ) * L) atTop atTop := by
    simpa only [Function.comp_def, id_eq, mul_comm] using
      (tendsto_id.const_mul_atTop hL).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop)
  have herr : ∀ᶠ j : ℕ in atTop,
      |Real.exp (-A * ((j : ℝ) * L)) * f ((j : ℝ) * L) -
        2 * (c * w ^ j).re| < ‖c‖ / 8 := by
    have h := Metric.tendsto_nhds.mp (hlim.comp ht) (‖c‖ / 8) (by positivity)
    have he (j : ℕ) : Complex.exp (((j : ℝ) * L : ℝ) * (ω : ℂ) * Complex.I) = w ^ j := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simpa only [Function.comp_def, Real.dist_eq, sub_zero, he] using h
  have hdecay : Tendsto (fun j : ℕ => C * Real.exp (-(A - τ) * ((j : ℝ) * L))) atTop (𝓝 0) := by
    have hreal := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hA)))
    simpa only [Function.comp_def, id_eq, mul_zero] using (hreal.comp ht).const_mul C
  have hs : ∀ᶠ j : ℕ in atTop,
      C * Real.exp (-(A - τ) * ((j : ℝ) * L)) < ‖c‖ / 8 :=
    hdecay.eventually_lt_const (by positivity)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (herr.and hs)
  refine ⟨N, J₀, ?_⟩
  intro J hJ
  let d : ℂ := (c / (‖c‖ : ℂ)) * w ^ J
  have hd : ‖d‖ = 1 := by
    simp only [d, norm_mul, norm_div, norm_pow, hw, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hcn.le, div_self hcn.ne']
  have hfactor (j : ℕ) : c * w ^ (J + j) = (‖c‖ : ℂ) * (d * w ^ j) := by
    have hn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcn.ne'
    unfold d
    rw [pow_add]
    calc
      _ = c * (w ^ J * w ^ j) := rfl
      _ = (‖c‖ : ℂ) * (c / (‖c‖ : ℂ) * w ^ J * w ^ j) := by
        field_simp [hn]
  have hfind : ∃ j < N, ‖c‖ / 4 < ε * (2 * (c * w ^ (J + j)).re) := by
    rcases hε with rfl | rfl
    · obtain ⟨j, hj, hre⟩ := (hN d hd).1
      refine ⟨j, hj, ?_⟩
      rw [hfactor, Complex.re_ofReal_mul, one_mul]
      nlinarith only [mul_lt_mul_of_pos_left hre hcn]
    · obtain ⟨j, hj, hre⟩ := (hN d hd).2
      refine ⟨j, hj, ?_⟩
      rw [hfactor, Complex.re_ofReal_mul]
      nlinarith only [mul_lt_mul_of_pos_left hre hcn]
  obtain ⟨j, hj, hsignal⟩ := hfind
  refine ⟨j, hj, ?_⟩
  let t : ℝ := ((J + j : ℕ) : ℝ) * L
  obtain ⟨herror, hvanish⟩ := hJ₀ (J + j) (hJ.trans (Nat.le_add_right J j))
  have hactual : ‖c‖ / 8 < Real.exp (-A * t) * (ε * f t) := by
    have hlo := (abs_lt.mp herror).1
    have hhi := (abs_lt.mp herror).2
    rcases hε with rfl | rfl <;> dsimp only [t] at * <;> linarith only [hlo, hhi, hsignal]
  change C * Real.exp (τ * ((J + j : ℕ) : ℝ) * L) < ε * f t
  rw [mul_assoc]
  apply (mul_lt_mul_iff_right₀ (Real.exp_pos (-A * t))).mp
  calc
    _ = C * Real.exp (-(A - τ) * t) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ < _ := hvanish.trans hactual

end ScaleGammaSpectralDraft
