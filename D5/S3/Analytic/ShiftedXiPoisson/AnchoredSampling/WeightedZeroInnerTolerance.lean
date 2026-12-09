/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Data.Real.Sqrt]
   utility: none
   digest: Zero inner tolerance preserves the exact cap law with positive anchor and outer tolerances. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

/-! For zero inner tolerance, the anchor and outer terms control different excluded edges.
With only the anchor term, shallow triangles have no minimizer. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance

open Set
open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedOuter (weightedCost weighted_outer_endpoint_at_one_of_minimum)
open AnchoredSamplingWeightedTransition
  (depthTriangle physicalDepth transformedCost transformedCost_strictConvex_of_reading
    weightedCost_attains_of_transformed weightedCost_eq_transformed
    weighted_outer_unique_transition_of_attainment)

attribute [local irreducible] weightedCost

private theorem anchorCost_strict_decrease {α a c b : ℝ} (hα : 0 < α)
    (ha : 0 < a) (hac : a < c) (hcb : c < b) (hb : b ≤ 2 / 3) :
    transformedCost α 0 0 (c, b) < transformedCost α 0 0 (a, b) := by
  let edge (u : ℝ) := 2 - u - b
  let firstDen (u : ℝ) := 2 * u ^ 2 * b * edge u
  let secondDen (u : ℝ) := 2 * u * b ^ 2 * edge u
  let firstNum := (1 - b) ^ 2 + 3
  let secondNum (u : ℝ) :=
    (1 - u) ^ 2 + (1 - u) * (1 - b) + (1 - b) ^ 2 - (1 - u) - (1 - b) + 3
  have hc : 0 < c := ha.trans hac
  have hbpos : 0 < b := hc.trans hcb
  have hea : 0 < edge a := by dsimp [edge]; linarith
  have hec : 0 < edge c := by dsimp [edge]; linarith
  have hlinear : a * edge a < c * edge c := by
    have h := mul_pos (sub_pos.mpr hac) (show 0 < 2 - a - c - b by linarith)
    dsimp [edge]
    nlinarith only [h]
  have hquadratic : a ^ 2 * edge a < c ^ 2 * edge c := calc
    a ^ 2 * edge a = a * (a * edge a) := by ring
    _ ≤ c * (a * edge a) :=
      mul_le_mul_of_nonneg_right hac.le (mul_nonneg ha.le hea.le)
    _ < c * (c * edge c) := mul_lt_mul_of_pos_left hlinear hc
    _ = c ^ 2 * edge c := by ring
  have hfirst : firstDen a < firstDen c := by
    simpa only [firstDen, mul_assoc, mul_left_comm] using
      mul_lt_mul_of_pos_left hquadratic (show 0 < 2 * b by positivity)
  have hsecond : secondDen a < secondDen c := by
    simpa only [secondDen, mul_assoc, mul_left_comm] using
      mul_lt_mul_of_pos_left hlinear (show 0 < 2 * b ^ 2 by positivity)
  have hF : 0 < firstNum := by dsimp [firstNum]; positivity
  have hH : 0 < secondNum a := by
    dsimp [secondNum]
    nlinarith only [sq_nonneg (1 - a), sq_nonneg (1 - b),
      mul_nonneg (show 0 ≤ 1 - a by linarith) (show 0 ≤ 1 - b by linarith), ha, hbpos]
  have hHle : secondNum c ≤ secondNum a := by
    have h := mul_nonneg (sub_nonneg.mpr hac.le) (show 0 ≤ 2 - a - c - b by linarith)
    dsimp [secondNum]
    nlinarith only [h]
  have hFa : 0 < firstDen a := by dsimp [firstDen]; positivity
  have hFc : 0 < firstDen c := hFa.trans hfirst
  have hHa : 0 < secondDen a := by dsimp [secondDen]; positivity
  have hHc : 0 < secondDen c := hHa.trans hsecond
  have hfirstCost : firstNum / firstDen c < firstNum / firstDen a :=
    (div_lt_div_iff₀ hFc hFa).mpr (mul_lt_mul_of_pos_left hfirst hF)
  have hsecondCost : secondNum c / secondDen c < secondNum a / secondDen a :=
    (div_le_div_of_nonneg_right hHle hHc.le).trans_lt
      ((div_lt_div_iff₀ hHc hHa).mpr (mul_lt_mul_of_pos_left hsecond hH))
  simpa only [transformedCost, Prod.fst, Prod.snd, zero_mul, add_zero,
    firstNum, secondNum, firstDen, secondDen, edge] using
      mul_lt_mul_of_pos_left (add_lt_add hfirstCost hsecondCost) hα

/-- At shallow scales, a design with only anchor uncertainty can always be improved. -/
theorem weighted_anchor_only_no_minimum {α t : ℝ} (hα : 0 < α)
    (ht : t ∈ Ioc (0 : ℝ) (8 / 9)) :
    let cost := fun z : ℝ × ℝ => weightedCost α 0 0 t z.1 z.2
    ¬ ∃ z ∈ legalRatios, IsMinOn cost legalRatios z := by
  dsimp only
  rintro ⟨z, hz, hm⟩
  have htone : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  let a := 1 - Real.sqrt (1 - t * z.1)
  let b := 1 - Real.sqrt (1 - t * z.2)
  have hty : t * z.2 ≤ 8 / 9 := (mul_le_of_le_one_right ht.1.le hz.2.2).trans ht.2
  have hxy : t * z.1 < t * z.2 := mul_lt_mul_of_pos_left hz.2.1 ht.1
  have hrootx : 0 ≤ 1 - t * z.1 := by linarith
  have hrooty : 0 ≤ 1 - t * z.2 := by linarith
  have ha : 0 < a := by
    have hr := Real.sqrt_lt_sqrt hrootx (show 1 - t * z.1 < 1 by linarith [mul_pos ht.1 hz.1])
    exact sub_pos.mpr (by simpa using hr)
  have hab : a < b := sub_lt_sub_left
    (Real.sqrt_lt_sqrt hrooty (show 1 - t * z.2 < 1 - t * z.1 by linarith)) 1
  have hb : b ≤ 2 / 3 := by
    have hroot : (1 / 3 : ℝ) ≤ Real.sqrt (1 - t * z.2) :=
      (Real.le_sqrt (by norm_num) hrooty).mpr (by linarith)
    dsimp [b]
    linarith
  have hb₁ : b ≤ 1 := hb.trans (by norm_num)
  have hpa : physicalDepth a = t * z.1 := by
    dsimp [physicalDepth, a]
    nlinarith only [Real.sq_sqrt hrootx]
  have hpb : physicalDepth b = t * z.2 := by
    dsimp [physicalDepth, b]
    nlinarith only [Real.sq_sqrt hrooty]
  have hbt : physicalDepth b ≤ t := by
    rw [hpb]
    exact mul_le_of_le_one_right ht.1.le hz.2.2
  let c := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hc := ha.trans hac
  have hpc : 0 < physicalDepth c := by
    unfold physicalDepth
    exact mul_pos hc (by linarith)
  have hpcb : physicalDepth c < physicalDepth b := by
    unfold physicalDepth
    nlinarith only [mul_pos (sub_pos.mpr hcb) (show 0 < 2 - c - b by linarith)]
  have hbx : physicalDepth b / t = z.2 := by rw [hpb, mul_comm, mul_div_cancel_right₀ _ ht.1.ne']
  have hax : physicalDepth a / t = z.1 := by rw [hpa, mul_comm, mul_div_cancel_right₀ _ ht.1.ne']
  have hlegal : (physicalDepth c / t, physicalDepth b / t) ∈ legalRatios :=
    ⟨div_pos hpc ht.1, div_lt_div_of_pos_right hpcb ht.1, hbx.symm ▸ hz.2.2⟩
  have hold : weightedCost α 0 0 t z.1 z.2 = t ^ 3 * transformedCost α 0 0 (a, b) := by
    simpa only [hax, hbx] using
      (weightedCost_eq_transformed hα.le (le_refl 0) (le_refl 0) htone ha hab hb₁ hbt)
  have hnew : weightedCost α 0 0 t (physicalDepth c / t) (physicalDepth b / t) =
      t ^ 3 * transformedCost α 0 0 (c, b) :=
    weightedCost_eq_transformed hα.le (le_refl 0) (le_refl 0) htone hc hcb hb₁ hbt
  have hmin : weightedCost α 0 0 t z.1 z.2 ≤
      weightedCost α 0 0 t (physicalDepth c / t) (physicalDepth b / t) := hm hlegal
  rw [hold, hnew] at hmin
  exact (not_lt_of_ge hmin)
    (mul_lt_mul_of_pos_left (anchorCost_strict_decrease hα ha hac hcb hb) (pow_pos ht.1 3))

private theorem zeroInner_edge_bounds {α γ a b : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    3 * α / (4 * a) ≤ transformedCost α 0 γ (a, b) ∧
      3 * γ / (4 * (b - a)) ≤ transformedCost α 0 γ (a, b) := by
  have hbpos := ha.trans hab
  have hedge : 0 < 2 - a - b := by linarith
  have hedge₂ : 2 - a - b ≤ 2 := by linarith
  have hgap := sub_pos.mpr hab
  have hcap : a ≤ 1 := hab.le.trans hb
  have hanchorDen : 2 * a ^ 2 * b * (2 - a - b) ≤ 4 * a := calc
    _ ≤ 2 * a ^ 2 * 1 * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hedge₂ hedge.le (by positivity)
    _ = 4 * a ^ 2 := by ring
    _ ≤ 4 * a := by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hcap)]
  have houterDen : b ^ 2 * (2 - b) * (b - a) * (2 - a - b) ≤ 4 * (b - a) := calc
    _ ≤ 1 * 2 * (b - a) * 2 := by
      have hbsq : b ^ 2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (by positivity : 0 ≤ 1 + b)]
      have hb₂ : 2 - b ≤ 2 := by linarith
      have h := mul_le_mul hbsq hb₂ (by linarith : 0 ≤ 2 - b) (by norm_num : (0 : ℝ) ≤ 1)
      exact mul_le_mul (mul_le_mul_of_nonneg_right h hgap.le) hedge₂ hedge.le (by positivity)
    _ = _ := by ring
  have ha₁ : 3 / (4 * a) ≤ ((1 - b) ^ 2 + 3) / (2 * a ^ 2 * b * (2 - a - b)) := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hanchorDen).trans ?_
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (1 - b)]) (by positivity)
  have hg₁ : 3 / (4 * (b - a)) ≤
      ((1 - a) ^ 2 + 3) / (b ^ 2 * (2 - b) * (b - a) * (2 - a - b)) := by
    have hb₂ : 0 < 2 - b := by linarith
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) houterDen).trans ?_
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (1 - a)]) (by positivity)
  have hH : 0 ≤ (1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2 - (1 - a) - (1 - b) + 3 := by
    nlinarith only [sq_nonneg (1 - a), sq_nonneg (1 - b), ha, hbpos,
      mul_nonneg (sub_nonneg.mpr hcap) (sub_nonneg.mpr hb)]
  have hHquot : 0 ≤ ((1 - a) ^ 2 + (1 - a) * (1 - b) + (1 - b) ^ 2 -
      (1 - a) - (1 - b) + 3) / (2 * a * b ^ 2 * (2 - a - b)) :=
    div_nonneg hH (by positivity)
  simp only [transformedCost, zero_mul, add_zero]
  constructor
  · rw [mul_comm 3 α, mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left ha₁ hα.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hHquot) hα.le).trans ?_
    have hb₂ : 0 < 2 - b := by linarith
    exact le_add_of_nonneg_right (by positivity)
  · rw [mul_comm 3 γ, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hg₁ hγ.le).trans
      (le_add_of_nonneg_left (mul_nonneg hα.le (add_nonneg (by positivity) hHquot)))

private theorem zeroInner_attains {α γ w : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hw : 0 < w) (hw₁ : w ≤ 1) :
    ∃ z ∈ depthTriangle w, IsMinOn (transformedCost α 0 γ) (depthTriangle w) z := by
  let f := transformedCost α 0 γ
  let base : ℝ × ℝ := (w / 2, w)
  have hbase : base ∈ depthTriangle w :=
    ⟨by dsimp [base]; positivity, by dsimp [base]; linarith, le_rfl⟩
  have hbasePos : 0 < f base :=
    (by positivity : 0 < 3 * α / (4 * base.1)).trans_le
      (zeroInner_edge_bounds hα hγ hbase.1 hbase.2.1 (hbase.2.2.trans hw₁)).1
  let M := f base + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let ε := min (w / 4) (min (3 * α / (4 * M)) (3 * γ / (4 * M)))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεw : ε ≤ w / 4 := min_le_left _ _
  have hεa : ε ≤ 3 * α / (4 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have hεg : ε ≤ 3 * γ / (4 * M) := (min_le_right _ _).trans (min_le_right _ _)
  let K : Set (ℝ × ℝ) := {z | ε ≤ z.1 ∧ ε ≤ z.2 - z.1 ∧ z.2 ≤ w}
  have hsub : K ⊆ depthTriangle w := fun z hz =>
    ⟨hε.trans_le hz.1, sub_pos.mp (hε.trans_le hz.2.1), hz.2.2⟩
  have hbaseK : base ∈ K :=
    ⟨by change ε ≤ w / 2; linarith, by change ε ≤ w - w / 2; linarith, le_rfl⟩
  have hclosed : IsClosed K := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
      (isClosed_le continuous_snd continuous_const))
  have hbox : K ⊆ Icc (0 : ℝ × ℝ) 1 := by
    intro z hz
    have hz' := hsub hz
    exact ⟨⟨hz'.1.le, (hz'.1.trans hz'.2.1).le⟩,
      ⟨hz'.2.1.le.trans (hz'.2.2.trans hw₁), hz'.2.2.trans hw₁⟩⟩
  have hcontinuous : ContinuousOn f (depthTriangle w) := by
    intro z hz
    have h := hz.2.2.trans hw₁
    have hz1 : z.1 ≠ 0 := hz.1.ne'
    have hz2 : z.2 ≠ 0 := (hz.1.trans hz.2.1).ne'
    have hedge : 2 - z.1 - z.2 ≠ 0 := by linarith [hz.2.1]
    have hgap : z.2 - z.1 ≠ 0 := (sub_pos.mpr hz.2.1).ne'
    have htwo : 2 - z.2 ≠ 0 := by linarith
    have htwo' : 2 - z.1 ≠ 0 := by linarith [hz.2.1]
    apply ContinuousAt.continuousWithinAt
    unfold f transformedCost
    fun_prop (disch := positivity)
  obtain ⟨z, hz, hmin⟩ := (isCompact_Icc.of_isClosed_subset hclosed hbox).exists_isMinOn
    ⟨base, hbaseK⟩ (hcontinuous.mono hsub)
  refine ⟨z, hsub hz, fun u hu => ?_⟩
  by_cases huK : u ∈ K
  · exact hmin huK
  have hout : u.1 < ε ∨ u.2 - u.1 < ε := by
    by_contra! h
    exact huK ⟨h.1, h.2, hu.2.2⟩
  have hbnd := zeroInner_edge_bounds hα hγ hu.1 hu.2.1 (hu.2.2.trans hw₁)
  have hlarge (s v : ℝ) (hv : 0 < v) (hvε : v < ε) (hs : ε ≤ 3 * s / (4 * M)) :
      M < 3 * s / (4 * v) := by
    have h := (lt_of_lt_of_le hvε hs)
    apply (lt_div_iff₀ (by positivity : 0 < 4 * v)).mpr
    have he := (lt_div_iff₀ (by positivity : 0 < 4 * M)).mp h
    simpa only [mul_assoc, mul_left_comm, mul_comm] using he
  have huM : M < f u := by
    rcases hout with ha | hg
    · exact (hlarge α u.1 hu.1 ha hεa).trans_le hbnd.1
    · exact (hlarge γ (u.2 - u.1) (sub_pos.mpr hu.2.1) hg hεg).trans_le hbnd.2
  exact (hmin hbaseK).trans ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans huM.le)

/-- With zero inner tolerance and positive anchor and outer tolerances, the optimizer is unique
at each scale. Its physical outer depth is the scale-one optimum clipped by the available depth.
The scale-one optimum reaches the endpoint exactly when the outer tolerance dominates the anchor. -/
theorem weighted_zero_inner_transition {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    let cost := fun p : ℝ × (ℝ × ℝ) => weightedCost α 0 γ p.1 p.2.1 p.2.2
    let optimal (t : ℝ) (z : ℝ × ℝ) := z ∈ legalRatios ∧
      IsMinOn (fun p => cost (t, p)) legalRatios z
    ∃ z₁, optimal 1 z₁ ∧ (z₁.2 = 1 ↔ α ≤ γ) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∃! z, optimal t z) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z, optimal t z → t * z.2 = min t z₁.2 := by
  dsimp only
  have hc := transformedCost_strictConvex_of_reading hα.le (le_refl (0 : ℝ)) hγ.le (Or.inr hγ)
  have hat (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ∃ z ∈ legalRatios, IsMinOn (fun p => weightedCost α 0 γ t p.1 p.2) legalRatios z := by
    have hw : 0 < 1 - Real.sqrt (1 - t) := by
      have hs : Real.sqrt (1 - t) < 1 := Real.sqrt_lt' zero_lt_one |>.2 (by nlinarith [ht.1])
      exact sub_pos.mpr hs
    exact weightedCost_attains_of_transformed hα.le le_rfl hγ.le ht
      (zeroInner_attains hα hγ hw (sub_le_self _ (Real.sqrt_nonneg _)))
  obtain ⟨z₁, hz₁, huniq, hcap⟩ :=
    weighted_outer_unique_transition_of_attainment hα.le le_rfl hγ.le hc hat
  exact ⟨z₁, hz₁,
    weighted_outer_endpoint_at_one_of_minimum hα.le le_rfl hγ.le (Or.inl hα) hz₁.1 hz₁.2,
    huniq, hcap⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedZeroInnerTolerance
