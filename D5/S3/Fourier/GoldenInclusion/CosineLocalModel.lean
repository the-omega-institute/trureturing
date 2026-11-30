/- GID: D5/S3/Fourier/GoldenInclusion/CosineLocalModel
   generality: I
   mirror-B: D5/B/S3/Fourier/GoldenInclusion/CosineLocalModel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual golden cosine translation error has a coercive quadratic local model. -/

import D5.S3.Fourier.GoldenInclusion.CosineTranslation
import D5.S3.Fourier.GoldenInclusion.TransverseWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Omega original.

# The local model for the golden cosine translation error

The derivative is taken in the phase coordinates measured in turns. Its supremum
defines a norm, and a uniform quadratic remainder compares this norm to the actual
displacement. This gives transverse windows for the nearest integer indices of the real
almost periods in Przybylski, arXiv:2611.00973v3, §8.8.
-/

namespace D5.S3.Fourier.GoldenInclusion

noncomputable section

open Set

local notation "ω" => (2 * Real.pi)
local notation "φ" => Real.goldenRatio

private def phaseOf (h : ℝ × ℝ) : Torus := (↑h.1, ↑h.2)

private theorem phaseOf_add (z h : ℝ × ℝ) : phaseOf (z + h) = phaseOf z + phaseOf h :=
  Prod.ext (AddCircle.coe_add 1 _ _) (AddCircle.coe_add 1 _ _)

private theorem phaseOf_surjective : Function.Surjective phaseOf := by
  rintro ⟨x, y⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨(u, v), rfl⟩

/-- The torus displacement evaluated at a real pair of phase shifts. -/
def cosineDefect (h : ℝ × ℝ) : ℝ := torusDisplacement (phaseOf h)

theorem translationError_eq_cosineDefect (τ : ℝ) :
    translationError τ = cosineDefect (τ, φ * τ) :=
  translationError_eq_torusDisplacement τ

private theorem continuous_cosineDefect : Continuous cosineDefect :=
  continuous_torusDisplacement.comp
    (((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' 1).comp continuous_snd))

private theorem cosineDefect_periodic (h : ℝ × ℝ) (n m : ℤ) :
    cosineDefect (h + ((n : ℝ), (m : ℝ))) = cosineDefect h := by
  have int_zero (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp [zsmul_eq_mul]⟩
  rw [cosineDefect, phaseOf_add]
  simp [phaseOf, int_zero, cosineDefect]

/-- The real phase shifts of zero defect are exactly the integer lattice. -/
theorem cosineDefect_eq_zero_iff (h : ℝ × ℝ) :
    cosineDefect h = 0 ↔ ∃ n m : ℤ, h = (↑n, ↑m) := by
  obtain ⟨x, y⟩ := h
  rw [cosineDefect, phaseOf, torusDisplacement_coe_eq_zero_iff]
  simp only [Prod.mk.injEq]
  exact ⟨fun ⟨n, m, hn, hm⟩ => ⟨n, m, hn.symm, hm.symm⟩,
    fun ⟨n, m, hn, hm⟩ => ⟨n, m, hn.symm, hm.symm⟩⟩

/-- The defect has a uniform positive gap outside any fixed neighborhood of the lattice. -/
theorem cosineDefect_gap_away_from_lattice {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ h : ℝ × ℝ,
      δ ≤ ‖(h.1 - ↑(round h.1), h.2 - ↑(round h.2))‖ → η < cosineDefect h := by
  obtain ⟨η, hη, hloc⟩ := torusDisplacement_localizes hδ
  refine ⟨η, hη, fun h hfar => lt_of_not_ge fun hsmall => ?_⟩
  have hnear := hloc (phaseOf h) hsmall
  rw [Prod.dist_eq] at hnear
  change max (dist (↑h.1 : UnitAddCircle) 0) (dist (↑h.2 : UnitAddCircle) 0) < δ at hnear
  simp only [dist_zero_right, UnitAddCircle.norm_eq] at hnear
  exact hnear.not_ge (by simpa only [Prod.norm_mk, Real.norm_eq_abs] using hfar)

private def circleRe (x : UnitAddCircle) : ℝ := (AddCircle.toCircle x : ℂ).re
private def circleIm (x : UnitAddCircle) : ℝ := (AddCircle.toCircle x : ℂ).im

@[simp] private theorem circleRe_coe (x : ℝ) :
    circleRe (↑x : UnitAddCircle) = Real.cos (ω * x) := by
  simpa [circleRe, AddCircle.toCircle_apply_mk, Circle.coe_exp] using
    Complex.exp_ofReal_mul_I_re (ω * x)

@[simp] private theorem circleIm_coe (x : ℝ) :
    circleIm (↑x : UnitAddCircle) = Real.sin (ω * x) := by
  simpa [circleIm, AddCircle.toCircle_apply_mk, Circle.coe_exp] using
    Complex.exp_ofReal_mul_I_im (ω * x)

/-- At each torus point the derivative along a real phase shift is linear in that shift. -/
def cosineDirectionalDerivative (z : Torus) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  (-2 * ω * circleIm z.2 * (1 + circleRe (z.1 + z.2))) • LinearMap.snd ℝ ℝ ℝ +
    (-2 * ω * circleIm (z.1 + z.2) * (1 + circleRe z.2)) •
      (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)

private theorem cosineDirectionalDerivative_lift (z h : ℝ × ℝ) :
    cosineDirectionalDerivative (phaseOf z) h =
      2 * ((-Real.sin (ω * z.2) * (ω * h.2)) * (1 + Real.cos (ω * (z.1 + z.2))) +
        (1 + Real.cos (ω * z.2)) * (-Real.sin (ω * (z.1 + z.2)) * (ω * (h.1 + h.2)))) := by
  simp only [cosineDirectionalDerivative, phaseOf, ← AddCircle.coe_add, circleIm_coe,
    circleRe_coe, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, smul_eq_mul]
  ring

private theorem torusCosine_path (z h : ℝ × ℝ) (t : ℝ) :
    torusCosine (phaseOf z + phaseOf (t • h)) =
      2 * (1 + Real.cos (ω * z.2 + t * (ω * h.2))) *
        (1 + Real.cos (ω * (z.1 + z.2) + t * (ω * (h.1 + h.2)))) - 2 := by
  rw [← phaseOf_add]
  change torusCosine (↑((z + t • h).1), ↑((z + t • h).2)) = _
  rw [torusCosine_coe_eq_product]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show ω * z.2 + t * (ω * h.2) = 2 * (Real.pi * (z.2 + t * h.2)) by ring,
    show ω * (z.1 + z.2) + t * (ω * (h.1 + h.2)) =
      2 * (Real.pi * (z.1 + t * h.1 + (z.2 + t * h.2))) by ring, Real.cos_two_mul,
    Real.cos_two_mul]
  ring

private theorem hasDerivAt_cos_affine (a u t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (a + s * u)) (-Real.sin (a + t * u) * u) t := by
  have h : HasDerivAt (fun s : ℝ => a + s * u) u t := by
    simpa only [id_eq, one_mul] using (((hasDerivAt_id t).mul_const u).const_add a)
  exact (Real.hasDerivAt_cos _).comp t h

theorem hasDerivAt_torusCosine_shift (z : Torus) (h : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => torusCosine (z + ((↑(t * h.1), ↑(t * h.2)) : Torus)))
      (cosineDirectionalDerivative z h) 0 := by
  change HasDerivAt (fun t : ℝ => torusCosine (z + phaseOf (t • h))) _ _
  obtain ⟨z, rfl⟩ := phaseOf_surjective z
  simp only [torusCosine_path, cosineDirectionalDerivative_lift]
  have hu := (hasDerivAt_cos_affine (ω * z.2) (ω * h.2) 0).const_add 1
  have hv := (hasDerivAt_cos_affine (ω * (z.1 + z.2)) (ω * (h.1 + h.2)) 0).const_add 1
  convert ((hu.mul hv).const_mul 2).sub_const 2 using 1
  · funext t
    simp only [Pi.mul_apply]
    ring
  · simp only [zero_mul, add_zero]

private theorem abs_one_add_cos_le (x : ℝ) : |1 + Real.cos x| ≤ 2 := by
  rw [abs_of_nonneg (by linarith [Real.neg_one_le_cos x])]
  linarith [Real.cos_le_one x]

private theorem abs_fst_le (h : ℝ × ℝ) : |h.1| ≤ ‖h‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact le_max_left _ _

private theorem abs_snd_le (h : ℝ × ℝ) : |h.2| ≤ ‖h‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact le_max_right _ _

private theorem abs_sum_le (h : ℝ × ℝ) : |h.1 + h.2| ≤ 2 * ‖h‖ :=
  (abs_add_le _ _).trans (by linarith [abs_fst_le h, abs_snd_le h])

private theorem abs_turns (x : ℝ) : |ω * x| = ω * |x| := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < ω)]

private theorem abs_cosineDirectionalDerivative_le (z : Torus) (h : ℝ × ℝ) :
    |cosineDirectionalDerivative z h| ≤ 24 * Real.pi * ‖h‖ := by
  obtain ⟨z, rfl⟩ := phaseOf_surjective z
  rw [cosineDirectionalDerivative_lift, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)).trans ?_
  simp only [abs_mul, abs_neg, abs_of_nonneg Real.pi_pos.le,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * (1 * (ω * ‖h‖) * 2 + 2 * (1 * (ω * (2 * ‖h‖)))) := by
      gcongr <;> first | exact Real.abs_sin_le_one _ | exact abs_one_add_cos_le _ |
        exact abs_snd_le _ | exact abs_sum_le _
    _ = _ := by ring

private def sampleSeminorm (z : Torus) : Seminorm ℝ (ℝ × ℝ) :=
  (normSeminorm ℝ ℝ).comp (cosineDirectionalDerivative z)

private theorem bddAbove_sampleSeminorm : BddAbove (range sampleSeminorm) :=
  Seminorm.bddAbove_range_iff.mpr fun h =>
    ⟨24 * Real.pi * ‖h‖, forall_mem_range.mpr fun z => by
      simpa only [sampleSeminorm, Seminorm.comp_apply, coe_normSeminorm, Real.norm_eq_abs]
        using abs_cosineDirectionalDerivative_le z h⟩

/-- The supremum of the absolute directional derivative over the full phase torus. -/
def cosineDirectionalNorm : Seminorm ℝ (ℝ × ℝ) := ⨆ z : Torus, sampleSeminorm z

theorem cosineDirectionalNorm_eq_iSup (h : ℝ × ℝ) :
    cosineDirectionalNorm h = ⨆ z : Torus, |cosineDirectionalDerivative z h| := by
  simpa only [cosineDirectionalNorm, sampleSeminorm, Seminorm.comp_apply, coe_normSeminorm,
    Real.norm_eq_abs] using Seminorm.iSup_apply bddAbove_sampleSeminorm (x := h)

private theorem abs_derivative_le_directionalNorm (z : Torus) (h : ℝ × ℝ) :
    |cosineDirectionalDerivative z h| ≤ cosineDirectionalNorm h := by
  rw [cosineDirectionalNorm_eq_iSup]
  exact le_ciSup ⟨24 * Real.pi * ‖h‖,
    forall_mem_range.mpr fun w => abs_cosineDirectionalDerivative_le w h⟩ z

theorem cosineDirectionalNorm_le (h : ℝ × ℝ) :
    cosineDirectionalNorm h ≤ 24 * Real.pi * ‖h‖ := by
  rw [cosineDirectionalNorm_eq_iSup]
  exact ciSup_le fun z => abs_cosineDirectionalDerivative_le z h

/-- The two quarter-turn samples separately detect the sheared coordinates. -/
theorem max_le_cosineDirectionalNorm (h : ℝ × ℝ) :
    8 * Real.pi * max |h.2| |h.1 + h.2| ≤ cosineDirectionalNorm h := by
  have h₁ : cosineDirectionalDerivative (phaseOf (-1 / 4, 1 / 4)) h =
      -(8 * Real.pi) * h.2 := by
    rw [cosineDirectionalDerivative_lift]
    dsimp only
    rw [show ω * (1 / 4) = Real.pi / 2 by ring,
      show ω * (-1 / 4 + 1 / 4) = 0 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.sin_zero, Real.cos_zero]
    ring
  have h₂ : cosineDirectionalDerivative (phaseOf (1 / 4, 0)) h =
      -(8 * Real.pi) * (h.1 + h.2) := by
    rw [cosineDirectionalDerivative_lift]
    dsimp only
    simp only [add_zero, mul_zero, Real.sin_zero, Real.cos_zero]
    rw [show ω * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hpos : 0 ≤ 8 * Real.pi := by positivity
  rw [mul_max_of_nonneg _ _ hpos]
  apply max_le
  · simpa only [h₁, abs_mul, abs_neg, abs_of_nonneg hpos] using
      abs_derivative_le_directionalNorm (phaseOf (-1 / 4, 1 / 4)) h
  · simpa only [h₂, abs_mul, abs_neg, abs_of_nonneg hpos] using
      abs_derivative_le_directionalNorm (phaseOf (1 / 4, 0)) h

theorem cosineDirectionalNorm_coercive (h : ℝ × ℝ) :
    4 * Real.pi * ‖h‖ ≤ cosineDirectionalNorm h := by
  let R := max |h.2| |h.1 + h.2|
  have hy : |h.2| ≤ R := le_max_left _ _
  have hx : |h.1| ≤ 2 * R := by
    calc
      |h.1| = |h.1 + h.2 - h.2| := by rw [add_sub_cancel_right]
      _ ≤ |h.1 + h.2| + |h.2| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (h.1 + h.2) (-h.2)
      _ ≤ 2 * R := by linarith [le_max_right |h.2| |h.1 + h.2|]
  have hnorm : ‖h‖ ≤ 2 * R := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hx (by linarith [abs_nonneg h.2])
  calc
    4 * Real.pi * ‖h‖ ≤ 4 * Real.pi * (2 * R) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = 8 * Real.pi * R := by ring
    _ ≤ _ := max_le_cosineDirectionalNorm h

private theorem cos_taylor_bound (a u : ℝ) :
    |Real.cos (a + u) - Real.cos a - (-Real.sin a * u)| ≤ |u| ^ 2 := by
  let f (t : ℝ) := Real.cos (a + t * u) - t * (-Real.sin a * u)
  have hderiv (t : ℝ) : HasDerivAt f ((Real.sin a - Real.sin (a + t * u)) * u) t := by
    convert (hasDerivAt_cos_affine a u t).sub ((hasDerivAt_id t).mul_const
      (-Real.sin a * u)) using 1
    · rfl
    · ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hderiv t).hasDerivWithinAt) (C := |u| ^ 2) ?_
  · simpa only [f, Real.norm_eq_abs, one_mul, zero_mul, add_zero, sub_zero,
      sub_right_comm (Real.cos (a + u)) (-Real.sin a * u) (Real.cos a)] using h
  · intro t ht
    rw [Real.norm_eq_abs, abs_mul, pow_two]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg u)
    calc
      |Real.sin a - Real.sin (a + t * u)| ≤ |a - (a + t * u)| :=
        Real.abs_sin_sub_sin_le _ _
      _ = t * |u| := by
        rw [show a - (a + t * u) = -(t * u) by ring, abs_neg, abs_mul, abs_of_nonneg ht.1]
      _ ≤ |u| := mul_le_of_le_one_left (abs_nonneg u) ht.2.le

private theorem product_cos_taylor_bound (a b u v : ℝ) :
    |(2 * (1 + Real.cos (a + u)) * (1 + Real.cos (b + v)) - 2) -
      (2 * (1 + Real.cos a) * (1 + Real.cos b) - 2) -
      2 * ((-Real.sin a * u) * (1 + Real.cos b) + (1 + Real.cos a) * (-Real.sin b * v))|
    ≤ 4 * |u| ^ 2 + 4 * |v| ^ 2 + 2 * (|u| * |v|) := by
  let du := Real.cos (a + u) - Real.cos a
  let dv := Real.cos (b + v) - Real.cos b
  let eu := du - (-Real.sin a * u)
  let ev := dv - (-Real.sin b * v)
  have hdu : |du| ≤ |u| := by
    simpa [du] using Real.abs_cos_sub_cos_le (a + u) a
  have hdv : |dv| ≤ |v| := by
    simpa [dv] using Real.abs_cos_sub_cos_le (b + v) b
  have hu : |eu| ≤ |u| ^ 2 := cos_taylor_bound a u
  have hv : |ev| ≤ |v| ^ 2 := cos_taylor_bound b v
  have heq :
      (2 * (1 + Real.cos (a + u)) * (1 + Real.cos (b + v)) - 2) -
        (2 * (1 + Real.cos a) * (1 + Real.cos b) - 2) -
        2 * ((-Real.sin a * u) * (1 + Real.cos b) + (1 + Real.cos a) * (-Real.sin b * v)) =
      2 * (eu * (1 + Real.cos b) + (1 + Real.cos a) * ev + du * dv) := by
    dsimp only [eu, ev, du, dv]
    ring
  rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum := (abs_add_le (eu * (1 + Real.cos b) + (1 + Real.cos a) * ev) (du * dv)).trans
    (add_le_add (abs_add_le (eu * (1 + Real.cos b)) ((1 + Real.cos a) * ev)) le_rfl)
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ 2 * (|u| ^ 2 * 2 + 2 * |v| ^ 2 + |u| * |v|) := by
      gcongr <;> exact abs_one_add_cos_le _
    _ = _ := by ring

private theorem torusCosine_taylor_bound (z : Torus) (h : ℝ × ℝ) :
    |torusCosine (z + phaseOf h) - torusCosine z - cosineDirectionalDerivative z h| ≤
      (96 * Real.pi ^ 2) * ‖h‖ ^ 2 := by
  obtain ⟨z, rfl⟩ := phaseOf_surjective z
  have h₁ := torusCosine_path z h 1
  have h₀ := torusCosine_path z h 0
  simp only [one_smul, one_mul] at h₁
  have hzero : phaseOf 0 = 0 := by simp [phaseOf]
  simp only [zero_smul, hzero, zero_mul, add_zero] at h₀
  rw [h₁, h₀, cosineDirectionalDerivative_lift]
  have hu : |ω * h.2| ≤ ω * ‖h‖ := by
    rw [abs_turns]
    exact mul_le_mul_of_nonneg_left (abs_snd_le h) (by positivity)
  have hv : |ω * (h.1 + h.2)| ≤ ω * (2 * ‖h‖) := by
    rw [abs_turns]
    exact mul_le_mul_of_nonneg_left (abs_sum_le h) (by positivity)
  refine (product_cos_taylor_bound _ _ _ _).trans ?_
  calc
    _ ≤ 4 * (ω * ‖h‖) ^ 2 + 4 * (ω * (2 * ‖h‖)) ^ 2 +
        2 * ((ω * ‖h‖) * (ω * (2 * ‖h‖))) := by gcongr
    _ = _ := by ring

/-- A quadratic Taylor estimate for the actual displacement, uniform over all real lifts. -/
theorem cosineDefect_taylor_bound (h : ℝ × ℝ) :
    |cosineDefect h - cosineDirectionalNorm h| ≤ (96 * Real.pi ^ 2) * ‖h‖ ^ 2 := by
  let R := (96 * Real.pi ^ 2) * ‖h‖ ^ 2
  have pointwise (z : Torus) :
      abs (|torusCosine (z + phaseOf h) - torusCosine z| - |cosineDirectionalDerivative z h|) ≤ R :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (torusCosine_taylor_bound z h)
  have hdefect : cosineDefect h ≤ cosineDirectionalNorm h + R := by
    change (⨆ z : Torus, |torusCosine (z + phaseOf h) - torusCosine z|) ≤
      cosineDirectionalNorm h + R
    refine ciSup_le fun z => ?_
    have hpoint := (abs_sub_le_iff.mp (pointwise z)).1
    linarith only [hpoint, abs_derivative_le_directionalNorm z h]
  have hnorm : cosineDirectionalNorm h ≤ cosineDefect h + R := by
    rw [cosineDirectionalNorm_eq_iSup]
    refine ciSup_le fun z => ?_
    have hpoint := (abs_sub_le_iff.mp (pointwise z)).2
    have hdisp : |torusCosine (z + phaseOf h) - torusCosine z| ≤ cosineDefect h :=
      le_torusDisplacement (phaseOf h) z
    linarith only [hpoint, hdisp]
  exact abs_sub_le_iff.mpr ⟨by linarith only [hdefect], by linarith only [hnorm]⟩

/-- The concrete transverse window for the actual real translation error at scale one. -/
theorem cosine_transverse_window_sandwich :
    ∃ s₀ κ A B ε₀ : ℝ, κ = cosineDirectionalNorm (s₀, φ * s₀ + 1) ∧ 0 < κ ∧
      (∀ s : ℝ, κ ≤ cosineDirectionalNorm (s, φ * s + 1)) ∧
      0 < A ∧ 0 < B ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        (∀ n : ℤ,
          let δ := φ * (n : ℝ) - ↑(round (φ * (n : ℝ)))
          let τ := (n : ℝ) + s₀ * δ
          |δ| ≤ ε / κ - B * ε ^ 2 →
            translationError τ ≤ ε ∧ |τ - (n : ℝ)| ≤ A * ε ∧ round τ = n) ∧
        (∀ τ : ℝ, translationError τ ≤ ε →
          let n := round τ
          |τ - (n : ℝ)| ≤ A * ε ∧
            |φ * (n : ℝ) - ↑(round (φ * (n : ℝ)))| ≤ ε / κ + B * ε ^ 2) := by
  simpa only [translationError_eq_cosineDefect] using
    Omega.Fourier.GoldenInclusion.transverse_window_sandwich φ cosineDirectionalNorm
      continuous_cosineDefect (fun h => torusDisplacement_nonneg (phaseOf h))
      cosineDefect_periodic (fun h => (cosineDefect_eq_zero_iff h).mp)
      (c := 4 * Real.pi) (C := 24 * Real.pi) (M := 96 * Real.pi ^ 2) (r := 1)
      (by positivity) (by positivity) zero_lt_one
      cosineDirectionalNorm_coercive cosineDirectionalNorm_le
      (fun h _ => cosineDefect_taylor_bound h)

end

end D5.S3.Fourier.GoldenInclusion
