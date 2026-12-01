import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Liouville

/- Source-only candidate for Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
   No elaboration, compilation, kernel check, or independent review is asserted.
   The second PL step uses the existing horizontal-strip theorem directly.
   The exact public and helper telescopes were frozen before these bodies. -/

set_option autoImplicit false

noncomputable section

open Set Filter Asymptotics Complex Bornology
open scoped Topology Real

namespace SourceFiniteExponentialType

private theorem weighted_norm (f : ℂ → ℂ) (a b : ℝ) (z : ℂ) :
    ‖f z * Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * z)‖ =
      ‖f z‖ * Real.exp (a * z.re - b * z.im) := by
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im]

private theorem weighted_type
    (f : ℂ → ℂ) (A τ : ℝ) (hA : 0 ≤ A)
    (htype : ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (τ * ‖z‖))
    (a : ℂ) (z : ℂ) :
    ‖f z * Complex.exp (a * z)‖ ≤
      A * Real.exp ((τ + ‖a‖) * ‖z‖) := by
  have hre : (a * z).re ≤ ‖a‖ * ‖z‖ := by
    calc
      (a * z).re ≤ ‖a * z‖ := Complex.re_le_norm _
      _ = ‖a‖ * ‖z‖ := norm_mul _ _
  rw [norm_mul, Complex.norm_exp]
  calc
    ‖f z‖ * Real.exp (a * z).re ≤
        (A * Real.exp (τ * ‖z‖)) * Real.exp (‖a‖ * ‖z‖) :=
      mul_le_mul (htype z) (Real.exp_le_exp.2 hre)
        (Real.exp_pos _).le (mul_nonneg hA (Real.exp_pos _).le)
    _ = A * Real.exp ((τ + ‖a‖) * ‖z‖) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem quadrant_decay
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (A B τ δ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (htype : ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (τ * ‖z‖))
    (hdecay : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ B * Real.exp (-δ * |x|))
    (z : ℂ) :
    ‖f z‖ ≤ max A B * Real.exp (-δ * |z.re| + τ * |z.im|) := by
  let M : ℝ := max A B
  let g : ℝ → ℝ → ℂ → ℂ := fun a b w =>
    f w * Complex.exp (((a : ℂ) + (b : ℂ) * Complex.I) * w)
  have gd (a b : ℝ) : Differentiable ℂ (g a b) :=
    hf.mul ((differentiable_id.const_mul
      ((a : ℂ) + (b : ℂ) * Complex.I)).cexp)
  have gn (a b : ℝ) (w : ℂ) :
      ‖g a b w‖ = ‖f w‖ * Real.exp (a * w.re - b * w.im) :=
    weighted_norm f a b w
  have hO (a b : ℝ) (l : Filter ℂ) :
      ∃ c < (2 : ℝ), ∃ D : ℝ,
        (g a b) =O[l] (fun w : ℂ => Real.exp (D * ‖w‖ ^ c)) := by
    refine ⟨1, one_lt_two, τ + ‖(a : ℂ) + (b : ℂ) * Complex.I‖, ?_⟩
    refine IsBigO.of_bound A (Eventually.of_forall fun w => ?_)
    simpa only [g, Real.rpow_one, Real.norm_eq_abs, Real.abs_exp] using
      weighted_type f A τ hA htype ((a : ℂ) + (b : ℂ) * Complex.I) w
  have hr (a b x : ℝ) (hx : a * x ≤ δ * |x|) : ‖g a b (x : ℂ)‖ ≤ M := by
    rw [gn]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    calc
      ‖f (x : ℂ)‖ * Real.exp (a * x) ≤
          (B * Real.exp (-δ * |x|)) * Real.exp (a * x) :=
        mul_le_mul_of_nonneg_right (hdecay x) (Real.exp_pos _).le
      _ = B * Real.exp (-δ * |x| + a * x) := by
        rw [mul_assoc, ← Real.exp_add]
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.2 (by linarith)) hB
      _ ≤ M := by simpa only [mul_one] using le_max_right A B
  have hi (a b x : ℝ) (hx : τ * |x| ≤ b * x) :
      ‖g a b ((x : ℂ) * Complex.I)‖ ≤ M := by
    have hft : ‖f ((x : ℂ) * Complex.I)‖ ≤ A * Real.exp (τ * |x|) := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one] using htype ((x : ℂ) * Complex.I)
    rw [gn]
    simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_im,
      Complex.ofReal_re, neg_zero, mul_zero, zero_sub]
    calc
      ‖f ((x : ℂ) * Complex.I)‖ * Real.exp (-(b * x)) ≤
          (A * Real.exp (τ * |x|)) * Real.exp (-(b * x)) :=
        mul_le_mul_of_nonneg_right hft (Real.exp_pos _).le
      _ = A * Real.exp (τ * |x| - b * x) := by
        rw [mul_assoc, ← Real.exp_add]
        rw [sub_eq_add_neg]
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.2 (by linarith)) hA
      _ ≤ M := by simpa only [mul_one] using le_max_left A B
  have unweight (a b : ℝ) (hh : ‖g a b z‖ ≤ M) :
      ‖f z‖ ≤ M * Real.exp (-a * z.re + b * z.im) := by
    have hc : Real.exp (a * z.re - b * z.im) *
        Real.exp (-a * z.re + b * z.im) = 1 := by
      rw [← Real.exp_add,
        show (a * z.re - b * z.im) + (-a * z.re + b * z.im) = 0 by ring,
        Real.exp_zero]
    calc
      ‖f z‖ = ‖g a b z‖ * Real.exp (-a * z.re + b * z.im) := by
        rw [gn, mul_assoc, hc, mul_one]
      _ ≤ M * Real.exp (-a * z.re + b * z.im) :=
        mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
  rcases le_total 0 z.re with hzr | hzr
  · rcases le_total 0 z.im with hzi | hzi
    · have hh : ‖g δ τ z‖ ≤ M := PhragmenLindelof.quadrant_I
        (gd δ τ).diffContOnCl (hO δ τ _)
        (fun x hx => hr δ τ x (by simp [abs_of_nonneg hx]))
        (fun x hx => hi δ τ x (by simp [abs_of_nonneg hx])) hzr hzi
      simpa only [M, abs_of_nonneg hzr, abs_of_nonneg hzi] using unweight δ τ hh
    · have hh : ‖g δ (-τ) z‖ ≤ M := PhragmenLindelof.quadrant_IV
        (gd δ (-τ)).diffContOnCl (hO δ (-τ) _)
        (fun x hx => hr δ (-τ) x (by simp [abs_of_nonneg hx]))
        (fun x hx => hi δ (-τ) x (by simp [abs_of_nonpos hx, neg_mul, mul_neg]))
        hzr hzi
      simpa only [M, abs_of_nonneg hzr, abs_of_nonpos hzi, neg_mul, mul_neg] using
        unweight δ (-τ) hh
  · rcases le_total 0 z.im with hzi | hzi
    · have hh : ‖g (-δ) τ z‖ ≤ M := PhragmenLindelof.quadrant_II
        (gd (-δ) τ).diffContOnCl (hO (-δ) τ _)
        (fun x hx => hr (-δ) τ x (by simp [abs_of_nonpos hx, neg_mul, mul_neg]))
        (fun x hx => hi (-δ) τ x (by simp [abs_of_nonneg hx])) hzr hzi
      simpa only [M, abs_of_nonpos hzr, abs_of_nonneg hzi, neg_neg,
        neg_mul, mul_neg] using unweight (-δ) τ hh
    · have hh : ‖g (-δ) (-τ) z‖ ≤ M := PhragmenLindelof.quadrant_III
        (gd (-δ) (-τ)).diffContOnCl (hO (-δ) (-τ) _)
        (fun x hx => hr (-δ) (-τ) x (by simp [abs_of_nonpos hx, neg_mul, mul_neg]))
        (fun x hx => hi (-δ) (-τ) x (by simp [abs_of_nonpos hx, neg_mul, mul_neg]))
        hzr hzi
      simpa only [M, abs_of_nonpos hzr, abs_of_nonpos hzi, neg_neg,
        neg_mul, mul_neg] using unweight (-δ) (-τ) hh

private theorem small_angle (τ δ : ℝ) (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 4 ∧
      -δ * Real.cos θ + τ * Real.sin θ < 0 := by
  have hc : Continuous (fun t : ℝ => -δ * Real.cos t + τ * Real.sin t) := by
    fun_prop
  have hzero : -δ * Real.cos (0 : ℝ) + τ * Real.sin 0 < 0 := by
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
    linarith
  have hn : ∀ᶠ t : ℝ in 𝓝 0, -δ * Real.cos t + τ * Real.sin t < 0 :=
    hc.continuousAt.eventually (gt_mem_nhds hzero)
  obtain ⟨ε, hε, hlocal⟩ := Metric.eventually_nhds_iff.1 hn
  let θ : ℝ := min ε (Real.pi / 4) / 2
  have hm : 0 < min ε (Real.pi / 4) := lt_min hε (by positivity)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθε : θ < ε := by
    have := min_le_left ε (Real.pi / 4)
    dsimp [θ]
    linarith
  have hθπ : θ < Real.pi / 4 := by
    have := min_le_right ε (Real.pi / 4)
    dsimp [θ]
    linarith
  refine ⟨θ, hθ, hθπ, hlocal ?_⟩
  simpa only [Real.dist_eq, sub_zero, abs_of_pos hθ] using hθε

private theorem upper_half_plane_bound
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (A B τ δ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hτ : 0 ≤ τ) (hδ : 0 < δ)
    (htype : ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (τ * ‖z‖))
    (hdecay : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ B * Real.exp (-δ * |x|))
    (z : ℂ) (hz : 0 ≤ z.im) : ‖f z‖ ≤ max A B := by
  let M : ℝ := max A B
  have hM : 0 ≤ M := hA.trans (le_max_left A B)
  have hindicator := quadrant_decay f hf A B τ δ hA hB htype hdecay
  obtain ⟨θ, hθ, hθπ, hgap⟩ := small_angle τ δ hδ
  have hnear (t : ℝ) (ht : t ∈ Icc 0 θ) :
      -δ * |Real.cos t| + τ * |Real.sin t| ≤ 0 := by
    have hcos0 : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
    have hsin0 : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc
      ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    have hcos : Real.cos θ ≤ Real.cos t :=
      Real.cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos]) ht.2
    have hsin : Real.sin t ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1, Real.pi_pos])
        (by linarith [Real.pi_pos]) ht.2
    rw [abs_of_nonneg hcos0, abs_of_nonneg hsin0]
    nlinarith [mul_le_mul_of_nonneg_left hcos hδ.le,
      mul_le_mul_of_nonneg_left hsin hτ]
  have hangle (t : ℝ) (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi)
      (hout : t ≤ θ ∨ Real.pi - θ ≤ t) :
      -δ * |Real.cos t| + τ * |Real.sin t| ≤ 0 := by
    rcases hout with ht | ht
    · exact hnear t ⟨ht0, ht⟩
    · simpa only [Real.cos_pi_sub, Real.sin_pi_sub, abs_neg] using
        hnear (Real.pi - t) ⟨by linarith, by linarith⟩
  have hpolar (w : ℂ) (r t : ℝ) (hr : 0 ≤ r)
      (hre : w.re = r * Real.cos t) (him : w.im = r * Real.sin t)
      (ht : -δ * |Real.cos t| + τ * |Real.sin t| ≤ 0) : ‖f w‖ ≤ M := by
    have he : -δ * |w.re| + τ * |w.im| ≤ 0 := by
      rw [hre, him]
      simp only [abs_mul, abs_of_nonneg hr]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hr ht]
    calc
      ‖f w‖ ≤ M * Real.exp (-δ * |w.re| + τ * |w.im|) := hindicator w
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 he) hM
      _ = M := mul_one _
  have hstrip : ∀ ζ : ℂ, θ ≤ ζ.im → ζ.im ≤ Real.pi - θ →
      ‖f (Complex.exp ζ)‖ ≤ M := by
    intro ζ hζa hζb
    have hwidth : 0 < (Real.pi - θ) - θ := by linarith [Real.pi_pos]
    refine PhragmenLindelof.horizontal_strip
      (f := fun w : ℂ => f (Complex.exp w))
      (hf.comp Complex.differentiable_exp).diffContOnCl ?_ ?_ ?_ hζa hζb
    · refine ⟨1, (lt_div_iff₀ hwidth).2 (by linarith), τ, ?_⟩
      refine IsBigO.of_bound A (Eventually.of_forall fun w => ?_)
      simp only [Real.norm_eq_abs, Real.abs_exp, one_mul]
      calc
        ‖f (Complex.exp w)‖ ≤ A * Real.exp (τ * ‖Complex.exp w‖) :=
          htype (Complex.exp w)
        _ ≤ A * Real.exp (τ * Real.exp |w.re|) := by
          rw [Complex.norm_exp]
          gcongr
          exact le_abs_self _
    · intro w hw
      exact hpolar (Complex.exp w) (Real.exp w.re) θ (Real.exp_pos _).le
        (by simp only [Complex.exp_re, hw])
        (by simp only [Complex.exp_im, hw])
        (hangle θ hθ.le (by linarith [Real.pi_pos]) (Or.inl le_rfl))
    · intro w hw
      exact hpolar (Complex.exp w) (Real.exp w.re) (Real.pi - θ)
        (Real.exp_pos _).le
        (by simp only [Complex.exp_re, hw])
        (by simp only [Complex.exp_im, hw])
        (hangle (Real.pi - θ) (by linarith [Real.pi_pos])
          (by linarith) (Or.inr le_rfl))
  by_cases hz0 : z = 0
  · subst z
    have hzero : ‖f 0‖ ≤ B := by simpa using hdecay 0
    exact hzero.trans (le_max_right A B)
  have harg0 : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 hz
  have hargπ : z.arg ≤ Real.pi := Complex.arg_le_pi z
  by_cases hright : z.arg ≤ θ
  · exact hpolar z ‖z‖ z.arg (norm_nonneg _)
      (Complex.norm_mul_cos_arg z).symm (Complex.norm_mul_sin_arg z).symm
      (hangle z.arg harg0 hargπ (Or.inl hright))
  by_cases hleft : Real.pi - θ ≤ z.arg
  · exact hpolar z ‖z‖ z.arg (norm_nonneg _)
      (Complex.norm_mul_cos_arg z).symm (Complex.norm_mul_sin_arg z).symm
      (hangle z.arg harg0 hargπ (Or.inr hleft))
  have hh := hstrip (Complex.log z)
    (by rw [Complex.log_im]; exact (lt_of_not_ge hright).le)
    (by rw [Complex.log_im]; exact (lt_of_not_ge hleft).le)
  simpa only [Complex.exp_log hz0] using hh

theorem finiteType_twoSidedDecay_eq_zero
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (A B τ δ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hτ : 0 ≤ τ) (hδ : 0 < δ)
    (htype : ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (τ * ‖z‖))
    (hdecay : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ B * Real.exp (-δ * |x|)) :
    f = 0 := by
  have hb : ∀ z : ℂ, ‖f z‖ ≤ max A B := by
    intro z
    by_cases hz : 0 ≤ z.im
    · exact upper_half_plane_bound f hf A B τ δ hA hB hτ hδ htype hdecay z hz
    · have hg : Differentiable ℂ (fun w : ℂ => f (-w)) := hf.comp differentiable_neg
      have hgt (w : ℂ) : ‖f (-w)‖ ≤ A * Real.exp (τ * ‖w‖) := by
        simpa only [norm_neg] using htype (-w)
      have hgr (x : ℝ) : ‖f (-(x : ℂ))‖ ≤ B * Real.exp (-δ * |x|) := by
        simpa only [Complex.ofReal_neg, abs_neg] using hdecay (-x)
      have hh := upper_half_plane_bound (fun w : ℂ => f (-w)) hg
        A B τ δ hA hB hτ hδ hgt hgr (-z)
        (by simp only [Complex.neg_im]; linarith)
      simpa only [neg_neg] using hh
  have hbounded : Bornology.IsBounded (Set.range f) :=
    isBounded_iff_forall_norm_le.2 ⟨max A B, by
      rintro w ⟨z, rfl⟩
      exact hb z⟩
  have hconst (z : ℂ) : f z = f 0 := hf.apply_eq_apply_of_bounded hbounded z 0
  have hlim : Tendsto (fun x : ℝ => B * Real.exp (-δ * x)) atTop (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => Real.exp (-δ * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (by linarith : -δ < 0) tendsto_id)
    simpa only [mul_zero] using he.const_mul B
  have hnorm : ‖f 0‖ ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa only [hconst (x : ℂ), abs_of_nonneg hx] using hdecay x)
  have hzero : f 0 = 0 := norm_le_zero_iff.1 hnorm
  funext z
  exact (hconst z).trans hzero

private theorem reflected_tail_bound
    (f : ℂ → ℂ) (hf : Continuous f)
    (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hreflect : ∀ z : ℂ, f (1 - z) = f z)
    (htail : ∀ᶠ x : ℝ in Filter.atTop,
      ‖f (x : ℂ)‖ ≤ C * Real.exp (-δ * x)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ B * Real.exp (-δ * |x|) := by
  obtain ⟨R₀, htailR⟩ := eventually_atTop.1 htail
  let R : ℝ := max 1 R₀
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  have hRR : R₀ ≤ R := le_max_right _ _
  let q : ℝ → ℝ := fun x => ‖f (x : ℂ)‖ * Real.exp (δ * |x|)
  have hq : Continuous q := by
    exact (hf.comp Complex.continuous_ofReal).norm.mul
      ((continuous_const.mul continuous_abs).rexp)
  obtain ⟨D, hD⟩ := (isCompact_Icc.bddAbove_image hq.continuousOn :
    BddAbove (q '' Icc (-R) R))
  let B : ℝ := max C (max D 0)
  have hCB : C ≤ B := le_max_left _ _
  have hDB : D ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB : 0 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, hB, fun x => ?_⟩
  by_cases hright : R ≤ x
  · have hx : 0 ≤ x := hR.trans hright
    calc
      ‖f (x : ℂ)‖ ≤ C * Real.exp (-δ * x) := htailR x (hRR.trans hright)
      _ ≤ B * Real.exp (-δ * |x|) := by
        rw [abs_of_nonneg hx]
        exact mul_le_mul_of_nonneg_right hCB (Real.exp_pos _).le
  by_cases hleft : x ≤ -R
  · have hx : x ≤ 0 := by linarith
    have hy : R₀ ≤ 1 - x := by linarith
    have ht := htailR (1 - x) hy
    rw [Complex.ofReal_sub, Complex.ofReal_one, hreflect] at ht
    have he : -δ * (1 - x) ≤ -δ * |x| := by
      rw [abs_of_nonpos hx]
      linarith
    calc
      ‖f (x : ℂ)‖ ≤ C * Real.exp (-δ * (1 - x)) := ht
      _ ≤ C * Real.exp (-δ * |x|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 he) hC
      _ ≤ B * Real.exp (-δ * |x|) :=
        mul_le_mul_of_nonneg_right hCB (Real.exp_pos _).le
  · have hx : x ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
    have hqD : q x ≤ D := hD ⟨x, hx, rfl⟩
    have hqB : ‖f (x : ℂ)‖ * Real.exp (δ * |x|) ≤ B := hqD.trans hDB
    have hc : Real.exp (δ * |x|) * Real.exp (-δ * |x|) = 1 := by
      rw [← Real.exp_add, show δ * |x| + -δ * |x| = 0 by ring, Real.exp_zero]
    calc
      ‖f (x : ℂ)‖ = (‖f (x : ℂ)‖ * Real.exp (δ * |x|)) *
          Real.exp (-δ * |x|) := by rw [mul_assoc, hc, mul_one]
      _ ≤ B * Real.exp (-δ * |x|) :=
        mul_le_mul_of_nonneg_right hqB (Real.exp_pos _).le

theorem finiteType_reflected_eventualTail_eq_zero
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (A C τ δ : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hτ : 0 ≤ τ) (hδ : 0 < δ)
    (htype : ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (τ * ‖z‖))
    (hreflect : ∀ z : ℂ, f (1 - z) = f z)
    (htail : ∀ᶠ x : ℝ in Filter.atTop,
      ‖f (x : ℂ)‖ ≤ C * Real.exp (-δ * x)) :
    f = 0 := by
  obtain ⟨B, hB, hdecay⟩ :=
    reflected_tail_bound f hf.continuous C δ hC hδ hreflect htail
  exact finiteType_twoSidedDecay_eq_zero f hf A B τ δ hA hB hτ hδ htype hdecay

set_option pp.all true
#check @weighted_norm
#print axioms weighted_norm
#check @weighted_type
#print axioms weighted_type
#check @quadrant_decay
#print axioms quadrant_decay
#check @small_angle
#print axioms small_angle
#check @upper_half_plane_bound
#print axioms upper_half_plane_bound
#check @finiteType_twoSidedDecay_eq_zero
#print axioms finiteType_twoSidedDecay_eq_zero
#check @reflected_tail_bound
#print axioms reflected_tail_bound
#check @finiteType_reflected_eventualTail_eq_zero
#print axioms finiteType_reflected_eventualTail_eq_zero

end SourceFiniteExponentialType

end
