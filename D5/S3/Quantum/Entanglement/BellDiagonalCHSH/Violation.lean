/- GID: D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Saturation threshold and strict increase of the conditional CHSH violation area. -/

import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Distribution

/-! The strict violation probability and the geometry of its saturation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.BellDiagonalCHSH

open Set MeasureTheory
open scoped ENNReal

noncomputable def critical : ℝ := (3 / Real.sqrt 2 - 1) / 2
noncomputable def centroid (c : ℝ) : ℝ × ℝ := ((1+2*c)/3, (1+2*c)/3)

/-- The strict violation probability, complementary to the closed sublevel probability. -/
noncomputable def violation (c : ℝ) : ℝ := 1 - cdf c 1

theorem critical_mem : critical ∈ Ioo (0 : ℝ) 1 := by
  have h : 0 < Real.sqrt 2 := by positivity
  have h' : Real.sqrt 2 < 3 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  unfold critical
  exact ⟨by linarith [(one_lt_div h).2 h'], by
    have h₁ := Real.one_lt_sqrt_two
    have := (div_lt_iff₀ h).2 (show (3 : ℝ) < 3 * Real.sqrt 2 by linarith)
    linarith⟩

theorem lower_critical : lower critical = 1 := by
  have h : 0 < Real.sqrt 2 := by positivity
  unfold lower critical
  field_simp
  ring

theorem violation_saturated {c : ℝ} (hc : critical ≤ c) (hc' : c < 1) :
    violation c = 1 := by
  have h := critical_mem.1.trans_le hc
  have h' : 1 ≤ lower c := by
    rw [← lower_critical]
    unfold lower
    gcongr
  rw [violation, cdf_eq_sectorCDF hc', sectorCDF_of_le_lower h h', sub_zero]

/-- At saturation threshold the centroid is the unique point at CHSH equality. -/
theorem threshold_sublevel :
    slice critical ∩ {p | score critical p ≤ 1} = {centroid critical} := by
  have hc := critical_mem.1
  let a := (1 + 2 * critical) / 3
  have ha : 0 < a := by dsimp [a]; positivity
  have ha2 : 2 * a ^ 2 = 1 := by
    have h : Real.sqrt 2 * a = 1 := by
      unfold a
      calc
        _ = lower critical := by unfold lower; ring
        _ = _ := lower_critical
    have he := congrArg (fun x : ℝ => x ^ 2) h
    simpa [mul_pow, sqrt_two_sq] using he
  ext ⟨x,y⟩
  let z := third critical (x,y)
  have hsum : x+y+z = 3*a := by simp [z, third, a]; ring
  constructor
  · rintro ⟨hp,hs⟩
    change score critical (x,y) ≤ 1 at hs
    unfold score at hs
    rw [Real.sqrt_le_iff] at hs
    have hsq := hs.2
    change scoreSq x (-y) z ≤ 1 ^ 2 at hsq
    simp only [scoreSq, even_two.neg_pow, max_le_iff, one_pow] at hsq
    obtain ⟨hxy,hxz,hyz⟩ := hsq
    have bound (u v : ℝ) (h : u ^ 2 + v ^ 2 ≤ 1) : u+v ≤ 2*a := by
      by_contra! ht
      have hh := (sq_lt_sq₀ (by linarith : 0 ≤ 2*a) (by linarith : 0 ≤ u+v)).2 ht
      nlinarith [sq_nonneg (u-v)]
    have hb₁ := bound x y hxy
    have hb₂ := bound x z hxz
    have hb₃ := bound y z hyz
    exact Set.mem_singleton_iff.mpr (Prod.ext (by change x = a; linarith)
      (by change y = a; linarith))
  · intro hp
    have he : (x,y) = centroid critical := hp
    rw [he]
    have hz : third critical (centroid critical) = a := by
      unfold third centroid a
      dsimp
      ring
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · change critical ≤ a
      dsimp [a]
      linarith [critical_mem.2]
    · change critical ≤ a
      dsimp [a]
      linarith [critical_mem.2]
    · rw [hz]
      dsimp [a]
      linarith [critical_mem.2]
    · change Real.sqrt (scoreSq a (-a) (third critical (centroid critical))) ≤ 1
      rw [hz, Real.sqrt_le_iff]
      simp [scoreSq, even_two.neg_pow]
      linarith

/-- Common coordinates transport every concurrence slice from the simplex at zero. -/
def simplexChart (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c+(1-c)*p.1,c+(1-c)*p.2)

private theorem third_simplexChart (c : ℝ) (p : ℝ × ℝ) :
    third c (simplexChart c p) = c+(1-c)*third 0 p := by
  unfold simplexChart third
  dsimp
  ring

private theorem simplex_mem_iff {c : ℝ} (hc : c < 1) (p : ℝ × ℝ) :
    simplexChart c p ∈ slice c ↔ p ∈ slice 0 := by
  change (c ≤ c+(1-c)*p.1 ∧ c ≤ c+(1-c)*p.2 ∧ c ≤ third c (simplexChart c p)) ↔
    (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ third 0 p)
  simp only [third_simplexChart, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left (by linarith : 0 < 1-c)]

private theorem simplex_surjective {c : ℝ} (hc : c < 1) :
    Function.Surjective (simplexChart c) := by
  intro p
  have h : 1-c ≠ 0 := by linarith
  refine ⟨((p.1-c)/(1-c),(p.2-c)/(1-c)), ?_⟩
  apply Prod.ext <;> simp [simplexChart, mul_div_cancel₀ _ h]

private theorem simplex_volume (c : ℝ) (S : Set (ℝ × ℝ)) :
    volume (simplexChart c '' S) = ENNReal.ofReal ((1-c)^2) * volume S := by
  have he : simplexChart c = (fun p => planeLinear (1-c) 0 0 (1-c) p + (c,c)) := by
    funext p
    apply Prod.ext <;> simp [simplexChart, planeLinear, add_comm]
  rw [he, volume_planeAffine]
  simp [← pow_two, abs_of_nonneg (sq_nonneg (1-c))]

private noncomputable def coupledScore (c : ℝ) (p : ℝ × ℝ) : ℝ := score c (simplexChart c p)

private theorem continuous_coupledScore (c : ℝ) : Continuous (coupledScore c) :=
  (continuous_score c).comp (by unfold simplexChart; fun_prop)

/-- At each fixed reference-simplex point the score strictly increases with positive concurrence. -/
theorem simplex_score_strict {c d : ℝ} (hc : 0 < c) (hcd : c < d) (hd : d < 1)
    {p : ℝ × ℝ} (hp : p ∈ slice 0) :
    score c (simplexChart c p) < score d (simplexChart d p) := by
  obtain ⟨hx,hy,hz⟩ := hp
  let x := p.1
  let y := p.2
  let z := third 0 p
  have hsum : x+y+z = 1 := by simp [x, y, z, third]
  let f := fun (t u : ℝ) => t+(1-t)*u
  have hcone : 0 < 1-c := by linarith
  have pair (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v ≤ 1) :
      f c u ^ 2 + f c v ^ 2 < f d u ^ 2 + f d v ^ 2 := by
    have hm (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : f c u ^ 2 ≤ f d u ^ 2 := by
      have h₀ : 0 ≤ f c u := by dsimp [f]; positivity
      have h₁ : f c u ≤ f d u := by
        dsimp [f]
        nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hcd.le)]
      exact (sq_le_sq₀ h₀ (h₀.trans h₁)).2 h₁
    have hs' (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) : f c u ^ 2 < f d u ^ 2 := by
      have h₀ : 0 ≤ f c u := by dsimp [f]; positivity
      have h₁ : f c u < f d u := by
        dsimp [f]
        nlinarith [mul_pos (sub_pos.mpr hu') (sub_pos.mpr hcd)]
      exact (sq_lt_sq₀ h₀ (h₀.trans h₁.le)).2 h₁
    by_cases h : u < 1
    · exact add_lt_add_of_lt_of_le (hs' u hu h) (hm v hv (by linarith))
    · exact add_lt_add_of_le_of_lt (hm u hu (by linarith)) (hs' v hv (by linarith))
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have hz' : 0 ≤ z := hz
  unfold score
  rw [third_simplexChart, third_simplexChart]
  change Real.sqrt (scoreSq (f c x) (-(f c y)) (f c z)) <
    Real.sqrt (scoreSq (f d x) (-(f d y)) (f d z))
  apply Real.sqrt_lt_sqrt (by unfold scoreSq; positivity)
  have hxy := pair x y hx' hy' (by linarith)
  have hxz := pair x z hx' hz' (by linarith)
  have hyz := pair y z hy' hz' (by linarith)
  simp only [scoreSq, even_two.neg_pow, max_lt_iff]
  exact ⟨hxy.trans_le (le_max_left _ _), hxz.trans_le ((le_max_left _ _).trans
    (le_max_right _ _)), hyz.trans_le ((le_max_right _ _).trans (le_max_right _ _))⟩


private noncomputable def referenceSublevel (c : ℝ) : Set (ℝ × ℝ) :=
  slice 0 ∩ {p | coupledScore c p ≤ 1}

private theorem reference_measurable (c : ℝ) : MeasurableSet (referenceSublevel c) :=
  (slice_measurable 0).inter (measurableSet_le (continuous_coupledScore c).measurable
    measurable_const)

private theorem reference_cdf {c : ℝ} (hc : c < 1) :
    cdf c 1 = 2 * volume.real (referenceSublevel c) := by
  have h : simplexChart c '' referenceSublevel c = slice c ∩ {p | score c p ≤ 1} := by
    ext p
    constructor
    · rintro ⟨q, ⟨hq, hs⟩, rfl⟩
      exact ⟨(simplex_mem_iff hc q).mpr hq, hs⟩
    · rintro ⟨hp,hs⟩
      obtain ⟨q,rfl⟩ := simplex_surjective hc p
      exact ⟨q,⟨(simplex_mem_iff hc q).mp hp,hs⟩,rfl⟩
  unfold cdf
  rw [← h, measureReal_def, measureReal_def, measureReal_def, simplex_volume, volume_slice hc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

private noncomputable def axis (t : ℝ) : ℝ × ℝ :=
  ((1+2*t)/3, (1-t)/3)

private theorem third_axis (t : ℝ) : third 0 (axis t) = (1-t)/3 := by
  unfold axis third
  dsimp
  ring

private theorem centroid_score (c : ℝ) (hc : 0 ≤ c) : coupledScore c (axis 0) = lower c := by
  let a := (1+2*c)/3
  have hx : simplexChart c (axis 0) = centroid c := by
    apply Prod.ext <;> simp [simplexChart, axis, centroid] <;> ring
  have hz : third c (centroid c) = a := by unfold third centroid a; dsimp; ring
  unfold coupledScore score
  rw [hx, hz]
  change Real.sqrt (scoreSq a (-a) a) = lower c
  simp [scoreSq, even_two.neg_pow]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (lower_nonneg hc)).mp
  rw [Real.sq_sqrt (by positivity)]
  have he : lower c = Real.sqrt 2 * a := by unfold lower a; ring
  rw [he, mul_pow, sqrt_two_sq]
  ring

private theorem vertex_score (c : ℝ) (hc : 0 < c) :
    1 < coupledScore c (axis 1) := by
  have he : simplexChart c (axis 1) = (1,c) := by
    apply Prod.ext <;> simp [axis, simplexChart]; ring
  unfold coupledScore score
  rw [he]
  apply Real.lt_sqrt_of_sq_lt
  change 1 ^ 2 < scoreSq 1 (-c) (third c (1,c))
  exact (by nlinarith [sq_pos_of_pos hc] : 1 ^ 2 < 1 ^ 2 + (-c)^2).trans_le (le_max_left _ _)

/-- Strict increase up to and including the saturation threshold. -/
theorem violation_strictMono : StrictMonoOn violation (Ioc 0 critical) := by
  intro c hc d hd hcd
  have h1 : c < 1 := hc.2.trans_lt critical_mem.2
  have h2 : d < 1 := hd.2.trans_lt critical_mem.2
  have hsub : referenceSublevel d ⊆ referenceSublevel c := by
    rintro p ⟨hp,hs⟩
    exact ⟨hp, (simplex_score_strict hc.1 hcd h2 hp).le.trans hs⟩
  let mid := (c+d)/2
  have hcm : c < mid := by dsimp [mid]; linarith
  have hmd : mid < d := by dsimp [mid]; linarith
  have hm0 : 0 < mid := hc.1.trans hcm
  have hm1 : mid < 1 := hmd.trans h2
  let F := fun t => coupledScore mid (axis t)
  have hF : Continuous F :=
    (continuous_coupledScore mid).comp (by unfold axis; fun_prop)
  have hF0 : F 0 < 1 := by
    change coupledScore mid (axis 0) < 1
    rw [centroid_score mid hm0.le, ← lower_critical]
    have hh := hmd.trans_le hd.2
    unfold lower
    gcongr
  have hF1 : 1 < F 1 := vertex_score mid hm0
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hF.continuousOn
    (show (1 : ℝ) ∈ Icc (F 0) (F 1) from ⟨hF0.le,hF1.le⟩)
  have ht0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact hF0.ne he)
  have ht1 : t < 1 := ht.2.lt_of_ne (by rintro rfl; exact hF1.ne he.symm)
  let W : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ 0 < third 0 p ∧
    coupledScore c p < 1 ∧ 1 < coupledScore d p}
  have hW : IsOpen W := by
    have hthird : Continuous (third 0) := by unfold third; fun_prop
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt continuous_const hthird).inter
          ((isOpen_lt (continuous_coupledScore c) continuous_const).inter
            (isOpen_lt continuous_const (continuous_coupledScore d)))))
  have hpoint : axis t ∈ W := by
    have hp₁ : 0 < (axis t).1 := by unfold axis; dsimp; positivity
    have hp₂ : 0 < (axis t).2 := by unfold axis; dsimp; linarith
    have hp₃ : 0 < third 0 (axis t) := by rw [third_axis]; linarith
    have hp : axis t ∈ slice 0 := ⟨hp₁.le,hp₂.le,hp₃.le⟩
    exact ⟨hp₁,hp₂,hp₃,(simplex_score_strict hc.1 hcm hm1 hp).trans_eq he,
      he.symm.trans_lt (simplex_score_strict hm0 hmd h2 hp)⟩
  have hWs : W ⊆ referenceSublevel c \ referenceSublevel d := by
    rintro p ⟨hx,hy,hz,hlt,hgt⟩
    exact ⟨⟨⟨hx.le,hy.le,hz.le⟩,hlt.le⟩,fun h => hgt.not_ge h.2⟩
  have hfinite : volume (referenceSublevel c) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left (by rw [volume_slice (by norm_num : (0 : ℝ) < 1)]; finiteness)
  have hdif : volume (referenceSublevel c \ referenceSublevel d) ≠ ∞ := measure_ne_top_of_subset
    (s := referenceSublevel c) sdiff_subset hfinite
  have hpositive := (hW.measure_pos volume ⟨axis t,hpoint⟩).trans_le (measure_mono hWs)
  have hpositive' : 0 < volume.real (referenceSublevel c \ referenceSublevel d) :=
    ENNReal.toReal_pos hpositive.ne' hdif
  rw [measureReal_sdiff hsub (reference_measurable d) hfinite] at hpositive'
  rw [violation, violation, reference_cdf h1, reference_cdf h2]
  linarith


theorem threshold_centroid_score : score critical (centroid critical) = 1 := by
  have h := centroid_score critical critical_mem.1.le
  have hx : simplexChart critical (axis 0) = centroid critical := by
    apply Prod.ext <;> simp [simplexChart, axis, centroid] <;> ring
  unfold coupledScore at h
  rwa [hx, lower_critical] at h

/-- The strict violation fraction on the half-concurrence slice. -/
theorem violation_half : violation (1/2) = 21/5 - 24 * Real.arctan (1/7) := by
  let s := Real.sqrt 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s^2 = 2 := sqrt_two_sq
  have hsl : s < 3/2 := (sq_lt_sq₀ hs.le (by norm_num)).1 (by rw [hs2]; norm_num)
  have hA : lower (1/2) = 2*s/3 := by unfold lower s; ring
  have hB : 1 ≤ right (1/2) := by
    unfold right
    apply (le_div_iff₀ hs).2
    change 1*s ≤ 1+1/2
    linarith
  have hU : 1 < upper (1/2) := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num
  have hk : (9 * lower (1/2) + Real.sqrt (10*(1 : ℝ)^2-9*(lower (1/2))^2))/10 =
      7*s/10 := by
    rw [hA, div_pow, mul_pow, hs2]
    norm_num
    change 9*(2*s/3)+s = 7*s
    ring
  have hArc : arc 1 (7*s/10) = s/10 := by
    unfold arc
    rw [div_pow, mul_pow, hs2]
    have h : (1 : ℝ)^2 - 7^2*2/10^2 = 1/50 := by norm_num
    rw [h]
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num), div_pow, hs2]
    norm_num
  have hk0 : 0 ≤ 7*s/10 := by positivity
  have hang : Real.arcsin (7*s/10) = Real.pi/2 - Real.arctan (1/7) := by
    have hbig : Real.sqrt (1-(s/10)^2) = 7*s/10 := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hk0).mp
      rw [Real.sq_sqrt (by rw [div_pow, hs2]; norm_num), div_pow, div_pow, mul_pow, hs2]
      norm_num
    have hs' : s/10 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [← hbig, ← Real.arccos_eq_arcsin (show 0 ≤ s/10 by positivity), Real.arccos_eq_pi_div_two_sub_arcsin,
      Real.arcsin_eq_arctan hs', hbig]
    congr 2
    field_simp
  have h := cdf_exact (by norm_num : (0 : ℝ) < 1/2) (by norm_num) 1
  rw [ite_eq_right (show ¬ (1 : ℝ) ≤ lower (1/2) by rw [hA]; linarith), ite_eq_right hU.not_ge] at h
  dsimp only at h
  rw [hk, min_eq_right hB, hA] at h
  rw [violation, h]
  unfold arcPrimitive
  rw [hArc, div_one, div_one, Real.arcsin_one, hang]
  norm_num [arc]
  linear_combination (8/5 : ℝ) * hs2

end D5.S3.Quantum.Entanglement.BellDiagonalCHSH
