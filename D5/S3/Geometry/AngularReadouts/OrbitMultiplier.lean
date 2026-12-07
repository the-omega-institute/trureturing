/- GID: D5/S3/Geometry/AngularReadouts/OrbitMultiplier
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/OrbitMultiplier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two rational native-leaf selectors tune a prescribed orbit multiplier to any rational target. -/
import D5.S3.Geometry.AngularReadouts.CenterLeafFilter

namespace D5.S3.Geometry.AngularReadouts.OrbitMultiplier
open D5.S3.Geometry.AngularReadouts.CenterLeafFilter
open D5.S3.Geometry.AngularReadouts.SupportExtension (center)
set_option autoImplicit false

private theorem reference_rows : 0 < rowSum center ∧ 0 < rowSum 1 ∧ rowSum center ≠ rowSum 1 := by
  decide +kernel

/-- Relative weight of the selected orbit, after removing the common leaf weight. -/
def multiplier (w t : ℚ) : ℚ := 1+w*(leaf 1 t/leaf center t)

private theorem ratio (z : ℚ) (hz : z * rowSum center ≠ rowSum 1) :
    ∃ t : ℚ, leaf center t ≠ 0 ∧ leaf 1 t/leaf center t = z := by
  let d := z*rowSum center-rowSum 1
  have hd : d ≠ 0 := sub_ne_zero.mpr hz
  let t := 1+64*(1-z)/d
  have hc : leaf center t*d = 64*(rowSum center-rowSum 1) := by
    rw [leaf_affine]
    dsimp [t]
    field_simp [hd]
    dsimp [d]
    ring
  have hc0 : leaf center t ≠ 0 := by
    intro h
    rw [h,zero_mul] at hc
    exact (mul_ne_zero (by norm_num : (64:ℚ)≠0) (sub_ne_zero.mpr reference_rows.2.2)) hc.symm
  refine ⟨t,hc0,(div_eq_iff hc0).2 ?_⟩
  rw [leaf_affine,leaf_affine]
  dsimp [t]
  field_simp [hd]
  dsimp [d]
  ring

private theorem one (w m : ℚ) (hw : 0 < w) (hm : m ≠ 1+w*rowSum 1/rowSum center) :
    ∃ t : ℚ, leaf center t ≠ 0 ∧ multiplier w t = m := by
  have z : (m-1)/w * rowSum center ≠ rowSum 1 := by
    intro h
    apply hm
    have hc := reference_rows.1.ne'
    field_simp [hw.ne'] at h
    field_simp [hc]
    linarith
  obtain ⟨t,ht,e⟩ := ratio _ z
  refine ⟨t,ht,?_⟩
  rw [multiplier,e]
  field_simp [hw.ne']
  ring

/-- The two leaf parameters are rational constants, also for zero and negative target weights. -/
theorem two (w h : ℚ) (hw : 0 < w) :
    ∃ s t : ℚ, leaf center s ≠ 0 ∧ leaf center t ≠ 0 ∧
      multiplier w s * multiplier w t = h := by
  let b := 1+w*rowSum 1/rowSum center
  have hb : 0 < b := add_pos zero_lt_one (div_pos (mul_pos hw reference_rows.2.1) reference_rows.1)
  let g := |h/b|+b+1
  have hp : 0 ≤ |h/b| := abs_nonneg _
  have hg : 0 < g := by dsimp [g]; linarith
  have gb : g ≠ b := by dsimp [g]; linarith
  have gh : g ≠ h/b := by dsimp [g]; linarith [le_abs_self (h/b)]
  obtain ⟨s,hs,es⟩ := one w g hw gb
  have hgb : h/g ≠ b := by
    intro eq
    apply gh
    apply (eq_div_iff hb.ne').2
    rw [mul_comm]
    exact ((div_eq_iff hg.ne').1 eq).symm
  obtain ⟨t,ht,et⟩ := one w (h/g) hw hgb
  refine ⟨s,t,hs,ht,?_⟩
  rw [es,et]
  field_simp [hg.ne']

end D5.S3.Geometry.AngularReadouts.OrbitMultiplier
