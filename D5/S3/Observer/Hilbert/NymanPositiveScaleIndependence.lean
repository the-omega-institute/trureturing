/- GID: D5/S3/Observer/Hilbert/NymanPositiveScaleIndependence
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanPositiveScaleIndependence
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: Distinct positive Nyman scales are independent in the half-line carrier. -/

import D5.S3.Observer.Hilbert.NymanHalflineMellinKernel
import Mathlib.Data.Finset.Max

/-! The first active jump separates finite relations among positive real Nyman scales. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace D5.S3.Observer.Hilbert.NymanPositiveScaleIndependence

open Set MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct

private theorem source_memLp (a : ℝ) (ha : 0 < a) :
    MemLp (fun x : ℝ => Int.fract (1 / (a * x))) 2 positiveMeasure := by
  have hm : Measurable (fun x : ℝ => Int.fract (1 / (a * x))) :=
    (measurable_const.div (measurable_const.mul measurable_id)).fract
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable.restrict).2
  change IntegrableOn (fun x : ℝ => Int.fract (1 / (a * x)) ^ 2) (Ioi 0)
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 / a by positivity), integrableOn_union]
  constructor
  · apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
      (hm.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [Int.fract_nonneg (1 / (a * x)), Int.fract_lt_one (1 / (a * x))]
  · have hp : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi (1 / a)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by positivity)
    have hscaled : IntegrableOn (fun x : ℝ => (1 / a ^ 2) * x ^ (-2 : ℝ))
        (Ioi (1 / a)) := hp.const_mul _
    refine hscaled.congr_fun ?_ measurableSet_Ioi
    intro x hx
    change (1 / a ^ 2) * x ^ (-2 : ℝ) = Int.fract (1 / (a * x)) ^ 2
    have hx0 : 0 < x := (by positivity : 0 < 1 / a).trans hx
    have hax : 1 < a * x := by
      have := (div_lt_iff₀ ha).mp hx
      nlinarith
    have hf : Int.fract (1 / (a * x)) = 1 / (a * x) :=
      Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one (by positivity)).mpr hax⟩
    rw [hf, Real.rpow_neg hx0.le, Real.rpow_two]
    simp [mul_pow, div_eq_mul_inv, mul_comm]

/-- The literal fractional reciprocal at any positive real scale, in the existing carrier. -/
def source (a : ℝ) (ha : 0 < a) : Carrier :=
  if h : 1 ≤ a then NymanHalflineMellinKernel.realSourceVector a h else
    (Complex.ofRealCLM.comp_memLp' (source_memLp a ha)).toLp
      (fun x : ℝ => ((Int.fract (1 / (a * x)) : ℝ) : ℂ))

private theorem source_coe_ae (a : ℝ) (ha : 0 < a) :
    (source a ha : ℝ → ℂ) =ᵐ[positiveMeasure]
      fun x => ((Int.fract (1 / (a * x)) : ℝ) : ℂ) :=
  by
    unfold source
    split
    · exact NymanHalflineMellinKernel.realSourceVector_coe_ae _ _
    · exact MemLp.coeFn_toLp _

private theorem zero_on_interval {f : ℝ → ℂ}
    (hz : f =ᵐ[positiveMeasure] 0) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    ∃ x ∈ Ioo u v, f x = 0 := by
  have hs : Ioo u v ⊆ Ioi (0 : ℝ) := fun x hx => hu.trans_lt hx.1
  have hv : positiveMeasure (Ioo u v) ≠ 0 := by
    rw [positiveMeasure, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr hs, Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv))
  exact Measure.exists_mem_of_measure_ne_zero_of_ae hv (ae_restrict_of_ae hz)

private theorem reciprocal_sum {ι : Type*} (t : Finset ι) (a : ι → ℝ)
    (c : ι → ℂ) (x : ℝ) :
    (∑ i ∈ t, c i * ((1 / (a i * x) : ℝ) : ℂ)) =
      (∑ i ∈ t, c i / (a i : ℂ)) / (x : ℂ) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem coefficients_zero {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 < a i)
    (hi : Set.InjOn a s) (c : ι → ℂ)
    (hz : (fun x : ℝ => ∑ i ∈ s,
      c i * ((Int.fract (1 / (a i * x)) : ℝ) : ℂ)) =ᵐ[positiveMeasure] 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨j, hjs, hjc⟩ := h
  let t := s.filter (fun i => c i ≠ 0)
  have ht : t.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hjs, hjc⟩⟩
  have hts : ∀ i ∈ t, i ∈ s := fun i hi => (Finset.mem_filter.mp hi).1
  have htc : ∀ i ∈ t, c i ≠ 0 := fun i hi => (Finset.mem_filter.mp hi).2
  have hz' : (fun x : ℝ => ∑ i ∈ t,
      c i * ((Int.fract (1 / (a i * x)) : ℝ) : ℂ)) =ᵐ[positiveMeasure] 0 := by
    have heq : (fun x : ℝ => ∑ i ∈ t,
        c i * ((Int.fract (1 / (a i * x)) : ℝ) : ℂ)) =
        (fun x : ℝ => ∑ i ∈ s, c i * ((Int.fract (1 / (a i * x)) : ℝ) : ℂ)) := by
      funext x
      apply Finset.sum_subset (by intro k hk; exact hts k hk)
      intro k hks hkt
      have hc : c k = 0 := by
        by_contra hne
        exact hkt (Finset.mem_filter.mpr ⟨hks, hne⟩)
      simp [hc]
    rw [heq]
    exact hz
  obtain ⟨i, hit, hmin⟩ := t.exists_min_image a ht
  have hai : 0 < a i := ha i (hts i hit)
  let S : ℂ := ∑ k ∈ t, c k / (a k : ℂ)
  have htail {x : ℝ} (hx : 1 / a i < x) :
      (∑ k ∈ t, c k * ((Int.fract (1 / (a k * x)) : ℝ) : ℂ)) = S / (x : ℂ) := by
    change _ = (∑ k ∈ t, c k / (a k : ℂ)) / (x : ℂ)
    rw [← reciprocal_sum]
    apply Finset.sum_congr rfl
    intro k hkt
    have hak := ha k (hts k hkt)
    have hx0 : 0 < x := (by positivity : 0 < 1 / a i).trans hx
    have hkx : 1 < a k * x := by
      have hh := (div_lt_iff₀ hai).mp hx
      have hh' := mul_le_mul_of_nonneg_right (hmin k hkt) hx0.le
      nlinarith
    rw [Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one (by positivity)).mpr hkx⟩]
  have hS : S = 0 := by
    obtain ⟨x, hx, he⟩ := zero_on_interval hz' (by positivity : 0 ≤ 1 / a i)
      (show 1 / a i < 1 / a i + 1 by linarith)
    rw [htail hx.1] at he
    exact ((div_eq_zero_iff).mp he).resolve_right
      (by exact_mod_cast (show x ≠ 0 from ne_of_gt ((by positivity : 0 < 1 / a i).trans hx.1)))
  let B : Finset ℝ := insert (2 * a i) ((t.erase i).image a)
  have hB : B.Nonempty := Finset.insert_nonempty _ _
  let b : ℝ := B.min' hB
  have hib : a i < b := by
    apply (Finset.lt_min'_iff _ _).mpr
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · linarith
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      have hkt := Finset.mem_of_mem_erase hk
      have hne := Finset.ne_of_mem_erase hk
      exact lt_of_le_of_ne (hmin k hkt) (fun he => hne (hi (hts k hkt) (hts i hit) he.symm))
  have hb2 : b ≤ 2 * a i := Finset.min'_le B _ (Finset.mem_insert_self _ _)
  have hbk : ∀ k ∈ t, k ≠ i → b ≤ a k := by
    intro k hk hki
    exact Finset.min'_le B _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, hk⟩, rfl⟩))
  have hb0 : 0 < b := hai.trans hib
  have hinterval : 1 / b < 1 / a i := one_div_lt_one_div_of_lt hai hib
  obtain ⟨x, hx, he⟩ := zero_on_interval hz' (by positivity : 0 ≤ 1 / b) hinterval
  have hx0 : 0 < x := (by positivity : 0 < 1 / b).trans hx.1
  have hfirst : Int.fract (1 / (a i * x)) = 1 / (a i * x) - 1 := by
    have hlow : 1 < 1 / (a i * x) := by
      apply (lt_div_iff₀ (mul_pos hai hx0)).mpr
      have := (lt_div_iff₀ hai).mp hx.2
      nlinarith
    have hupp : 1 / (a i * x) < 2 := by
      apply (div_lt_iff₀ (mul_pos hai hx0)).mpr
      have := (div_lt_iff₀ hb0).mp hx.1
      have := mul_le_mul_of_nonneg_right hb2 hx0.le
      nlinarith
    have hfloor : ⌊1 / (a i * x)⌋ = (1 : ℤ) :=
      Int.floor_eq_iff.mpr (by
        simpa only [Int.cast_one, one_add_one_eq_two] using And.intro hlow.le hupp)
    rw [Int.fract, hfloor]
    norm_num
  have hother : ∀ k ∈ t, k ≠ i →
      Int.fract (1 / (a k * x)) = 1 / (a k * x) := by
    intro k hk hki
    have hak := ha k (hts k hk)
    have hh := (div_lt_iff₀ hb0).mp hx.1
    have hh' := mul_le_mul_of_nonneg_right (hbk k hk hki) hx0.le
    exact Int.fract_eq_self.mpr ⟨by positivity,
      (div_lt_one (mul_pos hak hx0)).mpr (by nlinarith)⟩
  have heq : (∑ k ∈ t, c k * ((Int.fract (1 / (a k * x)) : ℝ) : ℂ)) =
      S / (x : ℂ) - c i := by
    change _ = (∑ k ∈ t, c k / (a k : ℂ)) / (x : ℂ) - c i
    rw [← reciprocal_sum]
    calc
      _ = ∑ k ∈ t, (c k * ((1 / (a k * x) : ℝ) : ℂ) - if k = i then c i else 0) := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hki : k = i
        · subst k
          rw [hfirst]
          push_cast
          simp only [ite_true]
          ring
        · rw [hother k hk hki, if_neg hki, sub_zero]
      _ = _ := by rw [Finset.sum_sub_distrib]; simp [hit]
  rw [heq, hS, zero_div, zero_sub, neg_eq_zero] at he
  exact htc i hit he

/-- All distinct positive real scales form a linearly independent family of actual L2 classes. -/
theorem positive_scale_linearIndependent :
    LinearIndependent ℂ (fun a : Ioi (0 : ℝ) => source a a.property) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hz
  have hr : ((∑ i ∈ s, c i • source i i.property : Carrier) : ℝ → ℂ) =ᵐ[positiveMeasure]
      fun x : ℝ => ∑ i ∈ s, c i * ((Int.fract (1 / ((i : ℝ) * x)) : ℝ) : ℂ) := by
    have hs : ∀ i ∈ s, (c i • source i i.property : Carrier) =ᵐ[positiveMeasure]
        fun x : ℝ => c i * ((Int.fract (1 / ((i : ℝ) * x)) : ℝ) : ℂ) := by
      intro i hi
      filter_upwards [Lp.coeFn_smul (c i) (source i i.property), source_coe_ae i i.property] with x h1 h2
      simpa only [Pi.smul_apply, smul_eq_mul, h2] using h1
    filter_upwards [Lp.coeFn_finsetSum s (fun i => c i • source i i.property),
      (Filter.eventually_all_finset s).mpr hs] with x hsum hx
    calc
      _ = ∑ i ∈ s, ((c i • source i i.property : Carrier) : ℝ → ℂ) x := by
        simpa only [Finset.sum_apply] using hsum
      _ = _ := Finset.sum_congr rfl (fun i hi => hx i hi)
  have hz' : (fun x : ℝ => ∑ i ∈ s, c i *
      ((Int.fract (1 / ((i : ℝ) * x)) : ℝ) : ℂ)) =ᵐ[positiveMeasure] 0 := by
    rw [hz] at hr
    exact hr.symm.trans (Lp.coeFn_zero ℂ 2 positiveMeasure)
  exact coefficients_zero s (fun i => (i : ℝ)) (fun i _ => i.property)
    (fun _ _ _ _ h => Subtype.ext h) c hz'

#print axioms positive_scale_linearIndependent

end D5.S3.Observer.Hilbert.NymanPositiveScaleIndependence
