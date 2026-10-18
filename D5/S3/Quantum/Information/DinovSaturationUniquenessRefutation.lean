/- GID: D5/S3/Quantum/Information/DinovSaturationUniquenessRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/DinovSaturationUniquenessRefutation
   mirror-E: none(waiver:analytic-density-laws)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Information/DinovSaturationUniquenessRefutation.claim; result=D5/S3/Quantum/Information/DinovSaturationUniquenessRefutation.result; claim=D5/S3/Quantum/Information/DinovSaturationUniquenessRefutation.claim
   digest: Fourth angular harmonics distinguish Cartesian state laws at a fixed action density. -/
import D5.S3.Quantum.Information.DinovOriginalMinimumRefutation
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal

namespace D5.S3.Quantum.Information.DinovSaturationUniquenessRefutation

open DinovOriginalMinimumRefutation

local instance : Fact (0 < (2 * π : ℝ)) := ⟨by positivity⟩
local instance : MeasureSpace Real.Angle := @AddCircle.measureSpace (2 * π) ⟨by positivity⟩
local instance : BorelSpace Real.Angle := inferInstanceAs (BorelSpace (AddCircle (2 * π)))
local instance : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * π)))
local instance : SecondCountableTopology Real.Angle :=
  inferInstanceAs (SecondCountableTopology (AddCircle (2 * π)))
local instance : IsFiniteMeasure (volume : Measure Real.Angle) := ⟨by
  have h : (volume : Measure Real.Angle) univ = ENNReal.ofReal (2 * π) :=
    AddCircle.measure_univ (2 * π)
  rw [h]
  exact ENNReal.ofReal_lt_top⟩

/-- The numerator of the fourth angular harmonic in Cartesian coordinates. -/
def fourthPolynomial (x : ℝ × ℝ) : ℝ :=
  x.2 ^ 4 - 6 * x.2 ^ 2 * x.1 ^ 2 + x.1 ^ 4

/-- Angular density with respect to angular volume of mass `2 * pi`. -/
def phase4 (t : ℝ) : ℝ := (1 + cos (4 * t) / 2) / (2 * π)

/-- The fourth-harmonic density, with value zero at the origin. -/
def fourthOne (x : ℝ × ℝ) : ℝ :=
  if 0 < R2 x then
    exp (-(R2 x) / 2) / (2 * π) * (1 + fourthPolynomial x / (2 * R2 x ^ 2))
  else 0

/-- The radial comparator uses its Gaussian value also at the origin. -/
def uniformOne (x : ℝ × ℝ) : ℝ := exp (-(R2 x) / 2) / (2 * π)

def F4 (x : CartesianTwo) : ℝ := fourthOne x.1 * fourthOne x.2

def G (x : CartesianTwo) : ℝ := uniformOne x.1 * uniformOne x.2

def r0 (J : ℝ × ℝ) : ℝ := exp (-(J.1 + J.2))

/-- The symplectic form in the source order `q1,p1,q2,p2`. -/
def omega : Matrix (Bool × Bool) (Bool × Bool) ℝ := fun i k =>
  if i.1 = k.1 then if i.2 then (if k.2 then 0 else -1)
    else (if k.2 then 1 else 0) else 0

/-- Source convention: `S Omega Sᵀ = Omega`, `S Sigma Sᵀ = I`, with positive frequency one. -/
def frequencyOne (sigma : Matrix (Bool × Bool) (Bool × Bool) ℝ) : Prop :=
  (0 : ℝ) < 1 ∧ ∃ S : Matrix (Bool × Bool) (Bool × Bool) ℝ,
    S * omega * S.transpose = omega ∧ S * sigma * S.transpose = 1

/-- A necessary `n=2`, `s=0`, exponential-action specialization of state-level saturation uniqueness. -/
def claim : Prop := ∀ F H : CartesianTwo → ℝ,
  actionDensity r0 → sourceState F → sourceState H →
  commonActionMarginal F H r0 → phaseUniformProduct H r0 →
  0 ≤ sourceEntropy F → 0 ≤ sourceEntropy H →
  actualCovariance (cartesianLaw F) = 1 → actualCovariance (cartesianLaw H) = 1 →
  frequencyOne (actualCovariance (cartesianLaw F)) →
  frequencyOne (actualCovariance (cartesianLaw H)) →
  (∀ j : Bool, sourceUncertainty F j = 1) →
  (∀ j : Bool, sourceUncertainty H j = 1) → cartesianLaw F = cartesianLaw H

private theorem polynomial_bound (x : ℝ × ℝ) :
    -(R2 x ^ 2) ≤ fourthPolynomial x ∧ fourthPolynomial x ≤ R2 x ^ 2 := by
  unfold fourthPolynomial R2
  constructor
  · nlinarith [sq_nonneg (x.2 ^ 2 - x.1 ^ 2)]
  · nlinarith [mul_nonneg (sq_nonneg x.1) (sq_nonneg x.2)]

private theorem fourthOne_nonneg (x : ℝ × ℝ) : 0 ≤ fourthOne x := by
  unfold fourthOne
  split_ifs with h
  · apply mul_nonneg (by positivity)
    have hd : 0 < 2 * R2 x ^ 2 := by positivity
    have hb := (polynomial_bound x).1
    have : -(1 / 2 : ℝ) ≤ fourthPolynomial x / (2 * R2 x ^ 2) := by
      apply (le_div_iff₀ hd).2
      nlinarith
    linarith
  · rfl

private theorem uniformOne_pos (x : ℝ × ℝ) : 0 < uniformOne x := by
  unfold uniformOne
  positivity

private theorem fourthOne_measurable : Measurable fourthOne := by
  unfold fourthOne fourthPolynomial R2
  apply Measurable.ite (by measurability)
  · fun_prop
  · exact measurable_const

private theorem uniformOne_continuous : Continuous uniformOne := by
  unfold uniformOne R2
  fun_prop

private theorem F4_measurable : Measurable F4 :=
  (fourthOne_measurable.comp measurable_fst).mul
    (fourthOne_measurable.comp measurable_snd)

private theorem G_continuous : Continuous G :=
  (uniformOne_continuous.comp continuous_fst).mul
    (uniformOne_continuous.comp continuous_snd)

private theorem F4_nonneg (x : CartesianTwo) : 0 ≤ F4 x :=
  mul_nonneg (fourthOne_nonneg x.1) (fourthOne_nonneg x.2)

private theorem G_pos (x : CartesianTwo) : 0 < G x :=
  mul_pos (uniformOne_pos x.1) (uniformOne_pos x.2)

private def positiveRadii : Set CartesianTwo := {x | 0 < R2 x.1 ∧ 0 < R2 x.2}

private theorem positiveRadii_open : IsOpen positiveRadii := by
  change IsOpen ({x : CartesianTwo | 0 < R2 x.1} ∩ {x : CartesianTwo | 0 < R2 x.2})
  exact (isOpen_lt continuous_const
    (show Continuous (fun x : CartesianTwo => R2 x.1) from by unfold R2; fun_prop)).inter
    (isOpen_lt continuous_const
    (show Continuous (fun x : CartesianTwo => R2 x.2) from by unfold R2; fun_prop))

private theorem F4_continuousOn : ContinuousOn F4 positiveRadii := by
  let b : CartesianTwo → ℝ := fun x =>
    (exp (-(R2 x.1) / 2) / (2 * π) *
      (1 + fourthPolynomial x.1 / (2 * R2 x.1 ^ 2))) *
    (exp (-(R2 x.2) / 2) / (2 * π) *
      (1 + fourthPolynomial x.2 / (2 * R2 x.2 ^ 2)))
  have hc : ContinuousOn b positiveRadii := by
    unfold b fourthPolynomial R2
    fun_prop (disch := intro x hx; rcases hx with ⟨h₁, h₂⟩; positivity)
  apply hc.congr
  intro x hx
  simp only [F4, fourthOne, if_pos hx.1, if_pos hx.2]
  rfl

/-- The Cartesian density laws differ modulo null sets, rather than only at individual angles. -/
theorem cartesian_laws_ne : cartesianLaw F4 ≠ cartesianLaw G := by
  intro h
  have hae : (fun x => ENNReal.ofReal (F4 x)) =ᵐ[volume]
      (fun x => ENNReal.ofReal (G x)) :=
    (withDensity_eq_iff_of_sigmaFinite F4_measurable.ennreal_ofReal.aemeasurable
      G_continuous.measurable.ennreal_ofReal.aemeasurable).mp h
  have hreal : F4 =ᵐ[volume] G := hae.mono fun x hx =>
    (ENNReal.ofReal_eq_ofReal_iff (F4_nonneg x) (G_pos x).le).mp hx
  have heq := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hreal)
    positiveRadii_open F4_continuousOn G_continuous.continuousOn
  have hx : ((0, 1), (0, 1)) ∈ positiveRadii := by
    norm_num [positiveRadii, R2]
  have hv := heq hx
  have hu : 0 < exp (-(1 : ℝ) / 2) / (2 * π) := by positivity
  norm_num [F4, G, fourthOne, uniformOne, R2, fourthPolynomial] at hv
  nlinarith [sq_pos_of_pos hu]

private def quotientPhase4 (θ : Real.Angle) : ℝ :=
  (1 + (8 * θ.cos ^ 4 - 8 * θ.cos ^ 2 + 1) / 2) / (2 * π)

private theorem fourth_cos (t : ℝ) :
    cos (4 * t) = 8 * cos t ^ 4 - 8 * cos t ^ 2 + 1 := by
  rw [show 4 * t = 2 * (2 * t) by ring, cos_two_mul, cos_two_mul]
  ring

private theorem quotientPhase4_coe (t : ℝ) : quotientPhase4 (t : Real.Angle) = phase4 t := by
  simp only [quotientPhase4, Real.Angle.cos_coe, phase4, fourth_cos]

private theorem quotientPhase4_pos (θ : Real.Angle) : 0 < quotientPhase4 θ := by
  induction θ using Real.Angle.induction_on with
  | h t =>
    rw [quotientPhase4_coe]
    unfold phase4
    apply div_pos _ (by positivity)
    have := neg_one_le_cos (4 * t)
    linarith

private theorem quotientPhase4_continuous : Continuous quotientPhase4 := by
  unfold quotientPhase4
  have hc := Real.Angle.continuous_cos
  exact (continuous_const.add
    (((((hc.pow 4).const_mul 8).sub ((hc.pow 2).const_mul 8)).add
      continuous_const).div_const 2)).div_const (2 * π)

private theorem source_radius (z : TorusOne) (hz : 0 ≤ z.2) : R2 (PsiA z) = 2 * z.2 := by
  have hs : sqrt (2 * z.2) ^ 2 = 2 * z.2 := sq_sqrt (by positivity)
  have ht := Real.Angle.cos_sq_add_sin_sq z.1
  dsimp [R2, PsiA]
  nlinarith

private theorem source_polynomial (z : TorusOne) (hz : 0 ≤ z.2) :
    fourthPolynomial (PsiA z) = (2 * z.2) ^ 2 *
      (8 * z.1.cos ^ 4 - 8 * z.1.cos ^ 2 + 1) := by
  have hs : sqrt (2 * z.2) ^ 2 = 2 * z.2 := sq_sqrt (by positivity)
  have ht : z.1.sin ^ 2 = 1 - z.1.cos ^ 2 := by
    nlinarith [Real.Angle.cos_sq_add_sin_sq z.1]
  dsimp [fourthPolynomial, PsiA]
  simp only [mul_pow, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hs, ht]
  ring

private theorem fourthOne_source (z : TorusOne) (hz : 0 < z.2) :
    fourthOne (PsiA z) = quotientPhase4 z.1 * exp (-z.2) := by
  rw [fourthOne, if_pos (by rw [source_radius z hz.le]; positivity),
    source_polynomial z hz.le, source_radius z hz.le]
  have hj : z.2 ≠ 0 := ne_of_gt hz
  have hp : π ≠ 0 := ne_of_gt pi_pos
  rw [show -(2 * z.2) / 2 = -z.2 by ring]
  unfold quotientPhase4
  field_simp

private theorem uniformOne_source (z : TorusOne) (hz : 0 ≤ z.2) :
    uniformOne (PsiA z) = exp (-z.2) / (2 * π) := by
  rw [uniformOne, source_radius z hz]
  congr 2
  ring

private theorem source_actions_positive : ∀ᵐ z : TorusTwo ∂torusFullBase,
    0 < z.1.2 ∧ 0 < z.2.2 := by
  have h : ∀ᵐ z : TorusOne ∂torusBase, 0 < z.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (by measurability : MeasurableSet {z : TorusOne | 0 < z.2})).2
    exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi
  apply (Measure.ae_prod_iff_ae_ae
    (by measurability : MeasurableSet {z : TorusTwo | 0 < z.1.2 ∧ 0 < z.2.2})).2
  exact h.mono fun _ h₁ => h.mono fun _ h₂ => ⟨h₁, h₂⟩

private theorem source_F4_formula : sourcePullback F4 =ᵐ[torusFullBase]
    fun z => (quotientPhase4 z.1.1 * quotientPhase4 z.2.1) * r0 (actionProjection z) := by
  filter_upwards [source_actions_positive] with z hz
  simp only [sourcePullback, PsiA2, Prod.map, F4, fourthOne_source z.1 hz.1,
    fourthOne_source z.2 hz.2, r0, actionProjection]
  rw [show -(z.1.2 + z.2.2) = -z.1.2 + -z.2.2 by ring, exp_add]
  ring

private theorem source_G_formula : sourcePullback G =ᵐ[torusFullBase]
    fun z => r0 (actionProjection z) / (2 * π) ^ 2 := by
  filter_upwards [source_actions_positive] with z hz
  simp only [sourcePullback, PsiA2, Prod.map, G, uniformOne_source z.1 hz.1.le,
    uniformOne_source z.2 hz.2.le, r0, actionProjection]
  rw [show -(z.1.2 + z.2.2) = -z.1.2 + -z.2.2 by ring, exp_add]
  ring

private def realChart (z : ℝ × ℝ) : ℝ × ℝ :=
  (sqrt (2 * z.2) * sin z.1, sqrt (2 * z.2) * cos z.1)

private def squareRadial (z : ℝ × ℝ) : ℝ × ℝ := (z.2, z.1 ^ 2 / 2)

private def squareRadialDeriv (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![0, 1; z.1, 0]).toContinuousLinearMap

private theorem squareRadial_hasFDeriv (z : ℝ × ℝ) :
    HasFDerivAt squareRadial (squareRadialDeriv z) z := by
  have hf : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hg : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  unfold squareRadial squareRadialDeriv
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! hg.prodMk ((hf.pow 2).const_mul (1 / 2)) using 1 <;>
    ext x <;> simp [smul_smul, ContinuousLinearMap.smul_apply] <;> ring

private theorem squareRadial_det (z : ℝ × ℝ) :
    (squareRadialDeriv z).det = -z.1 := by
  simp [squareRadialDeriv, LinearMap.det_toContinuousLinearMap,
    LinearMap.det_toLin, Matrix.det_fin_two_of]

private theorem squareRadial_injOn : InjOn squareRadial polarCoord.target := by
  intro x hx y hy h
  have ht : x.2 = y.2 := congrArg Prod.fst h
  have hr : x.1 ^ 2 = y.1 ^ 2 := by
    have := congrArg Prod.snd h
    dsimp [squareRadial] at this
    linarith
  exact Prod.ext ((sq_eq_sq₀ hx.1.le hy.1.le).mp hr) ht

private theorem squareRadial_image :
    squareRadial '' polarCoord.target = Ioo (-π) π ×ˢ Ioi (0 : ℝ) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (x.2 ∈ Ioo (-π) π) ∧ 0 < x.1 ^ 2 / 2
    exact ⟨hx.2, div_pos (pow_pos hx.1 2) (by norm_num)⟩
  · intro hz
    have hj : 0 < z.2 := hz.2
    refine ⟨(sqrt (2 * z.2), z.1), ⟨sqrt_pos.2 (by positivity), hz.1⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change sqrt (2 * z.2) ^ 2 / 2 = z.2
      rw [sq_sqrt (by positivity)]
      ring

private theorem realChart_continuous : Continuous realChart := by
  unfold realChart
  fun_prop

private theorem realChart_squareRadial (z : ℝ × ℝ) (hz : z ∈ polarCoord.target) :
    realChart (squareRadial z) = Prod.swap (polarCoord.symm z) := by
  have hs : sqrt (2 * (z.1 ^ 2 / 2)) = z.1 := by
    rw [show 2 * (z.1 ^ 2 / 2) = z.1 ^ 2 by ring,
      sqrt_sq hz.1.le]
  simp [realChart, squareRadial, hs, polarCoord]

private theorem realChart_volume :
    Measure.map realChart ((volume.restrict (Ioc (-π) π)).prod action) = volume := by
  let weighted : Measure (ℝ × ℝ) :=
    (volume.restrict polarCoord.target).withDensity (fun z => ENNReal.ofReal z.1)
  have hH : Measure.map squareRadial weighted =
      volume.restrict (Ioo (-π) π ×ˢ Ioi (0 : ℝ)) := by
    have h := map_withDensity_abs_det_fderiv_eq_addHaar
      (μ := (volume : Measure (ℝ × ℝ)))
      polarCoord.open_target.measurableSet.nullMeasurableSet
      (fun z _ => (squareRadial_hasFDeriv z).hasFDerivWithinAt)
      squareRadial_injOn
    rw [squareRadial_image] at h
    convert h using 1
    congr 1
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with z hz
    rw [squareRadial_det, abs_neg, abs_of_pos hz.1]
  have hP : Measure.map polarCoord.symm weighted = volume := by
    have h := map_withDensity_abs_det_fderiv_eq_addHaar
      (μ := (volume : Measure (ℝ × ℝ)))
      polarCoord.open_target.measurableSet.nullMeasurableSet
      (fun z _ => (hasFDerivAt_polarCoord_symm z).hasFDerivWithinAt)
      polarCoord.symm.injOn
    rw [polarCoord.symm_image_target_eq_source,
      Measure.restrict_congr_set polarCoord_source_ae_eq_univ,
      Measure.restrict_univ] at h
    convert h using 1
    congr 1
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with z hz
    rw [det_fderivPolarCoordSymm, abs_of_pos hz.1]
  have hc : (realChart ∘ squareRadial) =ᵐ[weighted]
      (Prod.swap ∘ polarCoord.symm) := by
    apply (withDensity_absolutelyContinuous _ _).ae_eq
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with z hz
    exact realChart_squareRadial z hz
  have hdom : ((volume.restrict (Ioc (-π) π)).prod action) =
      volume.restrict (Ioo (-π) π ×ˢ Ioi (0 : ℝ)) := by
    change (volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioi (0 : ℝ))) =
      ((volume : Measure ℝ).prod volume).restrict (Ioo (-π) π ×ˢ Ioi (0 : ℝ))
    rw [← Measure.prod_restrict]
    congr 1
    exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [hdom, ← hH,
    Measure.map_map realChart_continuous.measurable (by unfold squareRadial; fun_prop),
    Measure.map_congr hc,
    ← Measure.map_map measurable_swap continuous_polarCoord_symm.measurable,
    hP]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).map_eq

private theorem PsiA_continuous : Continuous PsiA := by
  have hr : Continuous (fun z : TorusOne => sqrt (2 * z.2)) := by fun_prop
  exact (hr.mul (Real.Angle.continuous_sin.comp continuous_fst)).prodMk
    (hr.mul (Real.Angle.continuous_cos.comp continuous_fst))

private theorem quotient_chart_volume : Measure.map PsiA torusBase = volume := by
  let K : (ℝ × ℝ) → TorusOne := Prod.map (fun t : ℝ => (t : Real.Angle)) id
  have hmk : MeasurePreserving (fun t : ℝ => (t : Real.Angle))
      (volume.restrict (Ioc (-π) π)) (volume : Measure Real.Angle) := by
    convert AddCircle.measurePreserving_mk (2 * π) (-π) using 1 <;> congr 1 <;> ring
  have hK : Measure.map K ((volume.restrict (Ioc (-π) π)).prod action) = torusBase := by
    rw [← Measure.map_prod_map _ _ hmk.measurable measurable_id,
      hmk.map_eq, Measure.map_id]
  have hcomp : PsiA ∘ K = realChart := by
    funext z
    simp [PsiA, K, realChart, Real.Angle.sin_coe, Real.Angle.cos_coe]
  rw [← hK, Measure.map_map PsiA_continuous.measurable
    (hmk.measurable.prodMap measurable_id), hcomp]
  exact realChart_volume

private theorem quotient_product_volume : Measure.map PsiA2 torusFullBase = volume := by
  change Measure.map (Prod.map PsiA PsiA) (torusBase.prod torusBase) = volume
  rw [← Measure.map_prod_map _ _ PsiA_continuous.measurable PsiA_continuous.measurable,
    quotient_chart_volume]
  rfl

private def profileOne (a : Real.Angle → ℝ) (z : TorusOne) : ℝ :=
  a z.1 * exp (-z.2)

private def profileTwo (a : Real.Angle → ℝ) (z : TorusTwo) : ℝ :=
  profileOne a z.1 * profileOne a z.2

private def uniformProfile (_ : Real.Angle) : ℝ := 1 / (2 * π)

private theorem source_F4_profile : sourcePullback F4 =ᵐ[torusFullBase]
    profileTwo quotientPhase4 := by
  filter_upwards [source_F4_formula] with z hz
  rw [hz]
  simp only [profileTwo, profileOne, r0, actionProjection]
  rw [show -(z.1.2 + z.2.2) = -z.1.2 + -z.2.2 by ring, exp_add]
  ring

private theorem source_G_profile : sourcePullback G =ᵐ[torusFullBase]
    profileTwo uniformProfile := by
  filter_upwards [source_actions_positive] with z hz
  simp only [sourcePullback, PsiA2, Prod.map, G, profileTwo, profileOne, uniformProfile,
    uniformOne_source z.1 hz.1.le, uniformOne_source z.2 hz.2.le]
  ring

private theorem angle_integral (f : Real.Angle → ℝ) :
    (∫ θ : Real.Angle, f θ) = ∫ t in (-π)..π, f (t : Real.Angle) := by
  have h := AddCircle.intervalIntegral_preimage (2 * π) (-π) f
  convert h.symm using 1 <;> congr 1 <;> ring

private theorem phase_mass : (∫ θ : Real.Angle, quotientPhase4 θ) = 1 := by
  rw [angle_integral]
  simp only [quotientPhase4_coe]
  have h2 : (∫ t in (-π)..π, cos t ^ 2) = π := by
    simp only [integral_cos_sq, cos_pi, sin_pi, cos_neg, sin_neg, mul_zero,
      sub_zero, neg_zero]
    ring
  have h4 : (∫ t in (-π)..π, cos t ^ 4) = 3 * π / 4 := by
    have h := integral_cos_pow (a := -π) (b := π) (n := 2)
    norm_num [h2] at h
    exact h.trans (by ring)
  have he : phase4 = fun t : ℝ =>
      ((3 / 2 : ℝ) + 4 * cos t ^ 4 - 4 * cos t ^ 2) / (2 * π) := by
    funext t
    rw [phase4, fourth_cos]
    ring
  rw [he, intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun t : ℝ => 3 / 2 + 4 * cos t ^ 4)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => 4 * cos t ^ 2)).intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous (fun t : ℝ => 4 * cos t ^ 4)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h2, h4]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem uniform_mass : (∫ θ : Real.Angle, uniformProfile θ) = 1 := by
  rw [angle_integral]
  simp only [uniformProfile, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

private theorem phase_le_one (θ : Real.Angle) : quotientPhase4 θ ≤ 1 := by
  induction θ using Real.Angle.induction_on with
  | h t =>
    rw [quotientPhase4_coe]
    unfold phase4
    rw [div_le_iff₀ (by positivity : 0 < 2 * π)]
    linarith [cos_le_one (4 * t), pi_gt_three]

private theorem compact_profile_integrable {a : Real.Angle → ℝ} (ha : Continuous a) :
    Integrable a volume :=
  ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace a)

private theorem profile_analytics (a : Real.Angle → ℝ) (ha : Continuous a)
    (hapos : ∀ θ, 0 < a θ) (hamass : (∫ θ, a θ) = 1) (hale : ∀ θ, a θ ≤ 1) :
    Integrable (profileTwo a) torusFullBase ∧
    (∫ z, profileTwo a z ∂torusFullBase) = 1 ∧
    Integrable (fun z => profileTwo a z * log (profileTwo a z)) torusFullBase ∧
    0 ≤ -(∫ z, profileTwo a z * log (profileTwo a z) ∂torusFullBase) := by
  have he : Integrable (fun J : ℝ => exp (-J)) action := by
    simpa [action, IntegrableOn] using (GammaIntegral_convergent (s := 1) (by norm_num))
  have hje : Integrable (fun J : ℝ => J * exp (-J)) action := by
    have h := GammaIntegral_convergent (s := 2) (by norm_num)
    norm_num at h
    simpa [action, IntegrableOn, mul_comm] using h
  have hai : Integrable a volume := compact_profile_integrable ha
  have hali : Integrable (fun θ => a θ * log (a θ)) volume :=
    compact_profile_integrable (ha.mul (ha.log (fun θ => ne_of_gt (hapos θ))))
  have hoi : Integrable (profileOne a) torusBase := hai.mul_prod he
  have hop (z : TorusOne) : 0 < profileOne a z :=
    mul_pos (hapos _) (exp_pos _)
  have hom : (∫ z, profileOne a z ∂torusBase) = 1 := by
    change (∫ z : TorusOne, a z.1 * exp (-z.2) ∂torusBase) = 1
    rw [integral_prod_mul (f := a) (g := fun J : ℝ => exp (-J)),
      hamass, integral_exp_neg_Ioi_zero, mul_one]
  have hlog : (fun z => profileOne a z * log (profileOne a z)) =
      fun z : TorusOne => (a z.1 * log (a z.1)) * exp (-z.2) -
        a z.1 * (z.2 * exp (-z.2)) := by
    funext z
    simp only [profileOne, log_mul (ne_of_gt (hapos _)) (ne_of_gt (exp_pos _)), log_exp]
    ring
  have holi : Integrable (fun z => profileOne a z * log (profileOne a z)) torusBase := by
    rw [hlog]
    exact (hali.mul_prod he).sub (hai.mul_prod hje)
  have htli : Integrable (fun z => profileTwo a z * log (profileTwo a z))
      torusFullBase := by
    have hsplit : (fun z => profileTwo a z * log (profileTwo a z)) =
        fun z : TorusTwo =>
          (profileOne a z.1 * log (profileOne a z.1)) * profileOne a z.2 +
          profileOne a z.1 * (profileOne a z.2 * log (profileOne a z.2)) := by
      funext z
      simp only [profileTwo, log_mul (ne_of_gt (hop _)) (ne_of_gt (hop _))]
      ring
    rw [hsplit]
    exact (holi.mul_prod hoi).add (hoi.mul_prod holi)
  refine ⟨hoi.mul_prod hoi, ?_, htli, ?_⟩
  · change (∫ z : TorusTwo, profileOne a z.1 * profileOne a z.2 ∂torusFullBase) = 1
    rw [integral_prod_mul (f := profileOne a) (g := profileOne a), hom, mul_one]
  · rw [← integral_neg]
    apply integral_nonneg_of_ae
    filter_upwards [source_actions_positive] with z hz
    have hone (u : TorusOne) (hu : 0 < u.2) : profileOne a u ≤ 1 := by
      apply mul_le_one₀ (hale _)
      · exact (exp_pos _).le
      · exact exp_le_one_iff.mpr (by linarith)
    have hp : 0 < profileTwo a z := mul_pos (hop _) (hop _)
    have hl : profileTwo a z ≤ 1 :=
      mul_le_one₀ (hone z.1 hz.1) (hop z.2).le (hone z.2 hz.2)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le (log_nonpos hp.le hl))

private theorem source_weighted_transport (F : CartesianTwo → ℝ) (hF : Measurable F) :
    Measure.map PsiA2 (sourceTorusLaw F) = cartesianLaw F := by
  have hPsi : Measurable PsiA2 := PsiA_continuous.measurable.prodMap
    PsiA_continuous.measurable
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hPsi hs, sourceTorusLaw,
    withDensity_apply _ (hs.preimage hPsi), cartesianLaw, withDensity_apply _ hs,
    ← quotient_product_volume,
    setLIntegral_map hs hF.ennreal_ofReal hPsi]
  rfl

private theorem cartesian_analytics (F : CartesianTwo → ℝ) (hF : Measurable F)
    (hFpos : ∀ x, 0 ≤ F x) (a : Real.Angle → ℝ) (ha : Continuous a)
    (hapos : ∀ θ, 0 < a θ) (hamass : (∫ θ, a θ) = 1) (hale : ∀ θ, a θ ≤ 1)
    (hpull : sourcePullback F =ᵐ[torusFullBase] profileTwo a) :
    IsProbabilityMeasure (cartesianLaw F) ∧
    Integrable (fun x => F x * log (F x)) volume ∧
    Integrable (fun z => sourcePullback F z * log (sourcePullback F z)) torusFullBase ∧
    (∫ z, sourcePullback F z * log (sourcePullback F z) ∂torusFullBase) =
      (∫ x, F x * log (F x)) ∧
    0 ≤ sourceEntropy F := by
  obtain ⟨hi, hm, hli, hnonneg⟩ := profile_analytics a ha hapos hamass hale
  have hPsi : Measurable PsiA2 := PsiA_continuous.measurable.prodMap
    PsiA_continuous.measurable
  have hsl : (fun z => sourcePullback F z * log (sourcePullback F z)) =ᵐ[torusFullBase]
      (fun z => profileTwo a z * log (profileTwo a z)) :=
    hpull.fun_comp (fun u : ℝ => u * log u)
  have hsi : Integrable (sourcePullback F) torusFullBase := hi.congr hpull.symm
  have hsli := hli.congr hsl.symm
  have hmeas : Measurable (fun x => F x * log (F x)) :=
    hF.mul (measurable_log.comp hF)
  have hvol : MeasurePreserving PsiA2 torusFullBase volume :=
    ⟨hPsi, quotient_product_volume⟩
  have hci : Integrable (fun x => F x * log (F x)) volume :=
    (hvol.integrable_comp hmeas.aestronglyMeasurable).mp hsli
  have hentr : (∫ z, sourcePullback F z * log (sourcePullback F z) ∂torusFullBase) =
      (∫ x, F x * log (F x)) := by
    rw [← quotient_product_volume, integral_map hPsi.aemeasurable
      (hmeas.aestronglyMeasurable)]
    rfl
  have hsm : (∫ z, sourcePullback F z ∂torusFullBase) = 1 :=
    (integral_congr_ae hpull).trans hm
  have hlin : (∫⁻ z, ENNReal.ofReal (sourcePullback F z) ∂torusFullBase) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsi (ae_of_all _ (fun z => hFpos _)), hsm]
    norm_num
  have hprob : IsProbabilityMeasure (sourceTorusLaw F) := by
    constructor
    rw [sourceTorusLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hlin]
  letI := hprob
  have hcp : IsProbabilityMeasure (cartesianLaw F) := by
    rw [← source_weighted_transport F hF]
    exact Measure.isProbabilityMeasure_map hPsi.aemeasurable
  refine ⟨hcp, hci, hsli, hentr, ?_⟩
  rw [sourceEntropy, ← hentr, integral_congr_ae hsl]
  exact hnonneg

private def exponentialLaw : Measure ℝ := action.withDensity (fun J => ENNReal.ofReal (exp (-J)))

private def angleLaw (a : Real.Angle → ℝ) : Measure Real.Angle :=
  volume.withDensity (fun θ => ENNReal.ofReal (a θ))

private def profileLaw (a : Real.Angle → ℝ) : Measure TorusOne :=
  torusBase.withDensity (fun z => ENNReal.ofReal (profileOne a z))

private instance : SigmaFinite exponentialLaw := by unfold exponentialLaw; infer_instance
private instance (a : Real.Angle → ℝ) : SigmaFinite (angleLaw a) := by
  unfold angleLaw
  infer_instance
private instance (a : Real.Angle → ℝ) : SigmaFinite (profileLaw a) := by
  unfold profileLaw
  infer_instance

private theorem exponential_normalized : oneActionDensity (fun J => exp (-J)) := by
  refine ⟨by fun_prop, fun _ => (exp_pos _).le, ?_⟩
  have hi : Integrable (fun J : ℝ => exp (-J)) action := by
    simpa [action, IntegrableOn] using (GammaIntegral_convergent (s := 1) (by norm_num))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun J => (exp_pos (-J)).le)),
    integral_exp_neg_Ioi_zero]
  norm_num

private theorem r0_normalized : actionDensity r0 := by
  have hi : Integrable (fun J : ℝ => exp (-J)) action := by
    simpa [action, IntegrableOn] using (GammaIntegral_convergent (s := 1) (by norm_num))
  have hr : r0 = fun J : ℝ × ℝ => exp (-J.1) * exp (-J.2) := by
    funext J
    rw [r0, ← exp_add]
    congr 1
    ring
  refine ⟨by unfold r0; fun_prop, fun J => (exp_pos _).le, ?_⟩
  rw [hr, ← ofReal_integral_eq_lintegral_ofReal (hi.mul_prod hi)
    (ae_of_all _ (fun J => mul_nonneg (exp_pos (-J.1)).le (exp_pos (-J.2)).le)),
    integral_prod_mul (f := fun J : ℝ => exp (-J)) (g := fun J : ℝ => exp (-J)),
    integral_exp_neg_Ioi_zero]
  norm_num

private theorem actionLaw_product : actionLaw r0 = exponentialLaw.prod exponentialLaw := by
  rw [exponentialLaw, prod_withDensity (by fun_prop) (by fun_prop)]
  apply withDensity_congr_ae
  apply ae_of_all
  intro J
  change ENNReal.ofReal (r0 J) = ENNReal.ofReal (exp (-J.1)) * ENNReal.ofReal (exp (-J.2))
  unfold r0
  rw [← ENNReal.ofReal_mul (exp_pos (-J.1)).le, ← exp_add]
  congr 2
  ring

private theorem angle_probability (a : Real.Angle → ℝ) (ha : Continuous a)
    (hapos : ∀ θ, 0 < a θ) (hamass : (∫ θ, a θ) = 1) :
    IsProbabilityMeasure (angleLaw a) := by
  constructor
  rw [angleLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (compact_profile_integrable ha)
      (ae_of_all _ (fun θ => (hapos θ).le)), hamass]
  norm_num

private theorem profileLaw_product (a : Real.Angle → ℝ) (ha : Continuous a)
    (hapos : ∀ θ, 0 < a θ) : profileLaw a = (angleLaw a).prod exponentialLaw := by
  rw [angleLaw, exponentialLaw, prod_withDensity ha.measurable.ennreal_ofReal (by fun_prop)]
  apply withDensity_congr_ae
  apply ae_of_all
  intro z
  exact ENNReal.ofReal_mul (hapos z.1).le

private theorem sourceLaw_product (F : CartesianTwo → ℝ) (a : Real.Angle → ℝ)
    (ha : Continuous a) (hapos : ∀ θ, 0 < a θ)
    (hpull : sourcePullback F =ᵐ[torusFullBase] profileTwo a) :
    sourceTorusLaw F = (profileLaw a).prod (profileLaw a) := by
  have hm : Measurable (fun z : TorusOne => ENNReal.ofReal (profileOne a z)) := by
    unfold profileOne
    fun_prop
  rw [profileLaw, prod_withDensity hm hm]
  apply withDensity_congr_ae
  filter_upwards [hpull] with z hz
  rw [hz, profileTwo, ENNReal.ofReal_mul (by
    exact mul_nonneg (hapos _).le (exp_pos _).le)]

private theorem source_action_map (F : CartesianTwo → ℝ) (a : Real.Angle → ℝ)
    (ha : Continuous a) (hapos : ∀ θ, 0 < a θ) (hamass : (∫ θ, a θ) = 1)
    (hpull : sourcePullback F =ᵐ[torusFullBase] profileTwo a) :
    Measure.map actionProjection (sourceTorusLaw F) = actionLaw r0 := by
  letI := angle_probability a ha hapos hamass
  have hmap : Measure.map Prod.snd (profileLaw a) = exponentialLaw := by
    rw [profileLaw_product a ha hapos, Measure.map_snd_prod, measure_univ, one_smul]
  rw [sourceLaw_product F a ha hapos hpull, actionLaw_product]
  change Measure.map (Prod.map Prod.snd Prod.snd) ((profileLaw a).prod (profileLaw a)) = _
  rw [← Measure.map_prod_map _ _ measurable_snd measurable_snd, hmap]

private theorem radial_source (z : TorusTwo) (hz : 0 < z.1.2 ∧ 0 < z.2.2) :
    radialAction (PsiA2 z) = actionProjection z := by
  simp only [radialAction, PsiA2, Prod.map, source_radius z.1 hz.1.le,
    source_radius z.2 hz.2.le, actionProjection]
  ext <;> ring

private theorem radial_action_map (F : CartesianTwo → ℝ) (hF : Measurable F)
    (hsource : Measure.map actionProjection (sourceTorusLaw F) = actionLaw r0) :
    Measure.map radialAction (cartesianLaw F) = actionLaw r0 := by
  have hPsi : Measurable PsiA2 := PsiA_continuous.measurable.prodMap
    PsiA_continuous.measurable
  have hrad : Measurable radialAction := by unfold radialAction R2; fun_prop
  rw [← source_weighted_transport F hF, Measure.map_map hrad hPsi]
  have heq : (radialAction ∘ PsiA2) =ᵐ[sourceTorusLaw F] actionProjection := by
    apply (withDensity_absolutelyContinuous _ _).ae_eq
    exact source_actions_positive.mono (fun z hz => radial_source z hz)
  rw [Measure.map_congr heq, hsource]

private theorem fiber_certificate (F : CartesianTwo → ℝ) (a : Real.Angle → ℝ)
    (ha : Continuous a) (hamass : (∫ θ, a θ) = 1)
    (hpull : ∀ z : TorusTwo, 0 < z.1.2 ∧ 0 < z.2.2 →
      sourcePullback F z = profileTwo a z) :
    ∀ᵐ J ∂action.prod action,
      Integrable (fun ts : Real.Angle × Real.Angle =>
        sourcePullback F ((ts.1,J.1),(ts.2,J.2))) volume ∧
      (∫ ts : Real.Angle × Real.Angle, sourcePullback F ((ts.1,J.1),(ts.2,J.2))) = r0 J := by
  have hj : ∀ᵐ J : ℝ × ℝ ∂action.prod action, 0 < J.1 ∧ 0 < J.2 := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
    exact (ae_restrict_mem measurableSet_Ioi).mono (fun x hx =>
      (ae_restrict_mem measurableSet_Ioi).mono (fun y hy => ⟨hx, hy⟩))
  filter_upwards [hj] with J hJ
  have hf : (fun ts : Real.Angle × Real.Angle => sourcePullback F ((ts.1,J.1),(ts.2,J.2))) =
      fun ts : Real.Angle × Real.Angle =>
        (a ts.1 * exp (-J.1)) * (a ts.2 * exp (-J.2)) := by
    funext ts
    exact hpull _ hJ
  rw [hf]
  refine ⟨(compact_profile_integrable ha |>.mul_const _).mul_prod
    (compact_profile_integrable ha |>.mul_const _), ?_⟩
  change (∫ ts : Real.Angle × Real.Angle,
    (a ts.1 * exp (-J.1)) * (a ts.2 * exp (-J.2))
      ∂(volume : Measure Real.Angle).prod volume) = r0 J
  rw [integral_prod_mul (f := fun θ : Real.Angle => a θ * exp (-J.1))
    (g := fun θ : Real.Angle => a θ * exp (-J.2)),
    integral_mul_const, integral_mul_const, hamass,
    one_mul, one_mul, ← exp_add]
  congr 1
  ring

private theorem comparator_uniform : phaseUniformProduct G r0 := by
  refine ⟨source_G_formula, (fun J => exp (-J)), (fun J => exp (-J)),
    exponential_normalized, exponential_normalized, ?_⟩
  apply ae_of_all
  intro J
  change r0 J = exp (-J.1) * exp (-J.2)
  rw [r0, ← exp_add]
  congr 1
  ring

private def angularCoordinate (b : Bool) (θ : Real.Angle) : ℝ :=
  if b then θ.cos else θ.sin

private def profileCoordinate (b : Bool) (z : TorusOne) : ℝ :=
  sqrt (2 * z.2) * angularCoordinate b z.1

private theorem angularCoordinate_continuous (b : Bool) : Continuous (angularCoordinate b) := by
  cases b
  · exact Real.Angle.continuous_sin
  · exact Real.Angle.continuous_cos

private theorem profileCoordinate_continuous (b : Bool) : Continuous (profileCoordinate b) := by
  unfold profileCoordinate
  exact (by fun_prop : Continuous (fun z : TorusOne => sqrt (2 * z.2))).mul
    ((angularCoordinate_continuous b).comp continuous_fst)

private theorem profile_probability (a : Real.Angle → ℝ) (ha : Continuous a)
    (hapos : ∀ θ, 0 < a θ) (hamass : (∫ θ, a θ) = 1) :
    IsProbabilityMeasure (profileLaw a) := by
  letI := angle_probability a ha hapos hamass
  have hexp : IsProbabilityMeasure exponentialLaw := by
    constructor
    rw [exponentialLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact exponential_normalized.2.2
  letI := hexp
  rw [profileLaw_product a ha hapos]
  infer_instance

private theorem profile_moments (a : Real.Angle → ℝ) (ha : Continuous a)
    (hapos : ∀ θ, 0 < a θ) (hamass : (∫ θ, a θ) = 1)
    (hfirst : ∀ b, (∫ θ, angularCoordinate b θ * a θ) = 0)
    (hsecond : ∀ b c, (∫ θ, (angularCoordinate b θ * angularCoordinate c θ) * a θ) =
      if b = c then 1 / 2 else 0) :
    (∀ b, MemLp (profileCoordinate b) 2 (profileLaw a)) ∧
    (∀ b, (∫ z, profileCoordinate b z ∂profileLaw a) = 0) ∧
    (∀ b c, (∫ z, profileCoordinate b z * profileCoordinate c z ∂profileLaw a) =
      if b = c then 1 else 0) := by
  letI := profile_probability a ha hapos hamass
  have hm : Measurable (fun z : TorusOne => ENNReal.ofReal (profileOne a z)) := by
    unfold profileOne
    fun_prop
  have hp (z : TorusOne) : 0 ≤ profileOne a z := mul_nonneg (hapos _).le (exp_pos _).le
  have hje : Integrable (fun J : ℝ => J * exp (-J)) action := by
    have h := GammaIntegral_convergent (s := 2) (by norm_num)
    norm_num at h
    simpa [action, IntegrableOn, mul_comm] using h
  have hjm : (∫ J, J * exp (-J) ∂action) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1)
      (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hz : ∀ᵐ z : TorusOne ∂torusBase, 0 ≤ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
    exact ae_of_all _ (fun _ => (ae_restrict_mem measurableSet_Ioi).mono (fun _ h => h.le))
  have hprod (b c : Bool) :
      (fun z => profileCoordinate b z * profileCoordinate c z * profileOne a z) =ᵐ[torusBase]
      fun z : TorusOne =>
        ((angularCoordinate b z.1 * angularCoordinate c z.1) * a z.1) *
          (2 * (z.2 * exp (-z.2))) := by
    filter_upwards [hz] with z h
    have hs := sq_sqrt (show 0 ≤ 2 * z.2 by positivity)
    dsimp [profileCoordinate, profileOne]
    calc
      _ = (sqrt (2 * z.2)) ^ 2 *
          ((angularCoordinate b z.1 * angularCoordinate c z.1) * a z.1) * exp (-z.2) := by ring
      _ = _ := by rw [hs]; ring
  have hsq (b : Bool) : Integrable (fun z => profileCoordinate b z ^ 2) (profileLaw a) := by
    rw [profileLaw, integrable_withDensity_iff hm (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (hp _)]
    have hi := (compact_profile_integrable
      (((angularCoordinate_continuous b).mul (angularCoordinate_continuous b)).mul ha)).mul_prod
      (hje.const_mul 2)
    apply hi.congr
    filter_upwards [hprod b b] with z h
    simpa only [pow_two, Pi.mul_apply] using h.symm
  have hL2 (b : Bool) : MemLp (profileCoordinate b) 2 (profileLaw a) :=
    (memLp_two_iff_integrable_sq
      (profileCoordinate_continuous b).measurable.aestronglyMeasurable).2 (hsq b)
  refine ⟨hL2, ?_, ?_⟩
  · intro b
    change (∫ z : TorusOne, sqrt (2 * z.2) * angularCoordinate b z.1 ∂profileLaw a) = 0
    rw [profileLaw_product a ha hapos]
    have heq : (fun z : TorusOne => sqrt (2 * z.2) * angularCoordinate b z.1) =
        fun z : TorusOne => angularCoordinate b z.1 * sqrt (2 * z.2) := by
      funext z
      ring
    rw [heq, integral_prod_mul (f := angularCoordinate b) (g := fun J : ℝ => sqrt (2 * J)), angleLaw,
      integral_withDensity_eq_integral_toReal_smul ha.measurable.ennreal_ofReal
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (hapos _).le, smul_eq_mul]
    rw [show (fun θ => a θ * angularCoordinate b θ) =
      (fun θ => angularCoordinate b θ * a θ) by funext θ; ring, hfirst, zero_mul]
  · intro b c
    rw [profileLaw, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
    rw [show (fun z => profileOne a z * (profileCoordinate b z * profileCoordinate c z)) =
      (fun z => profileCoordinate b z * profileCoordinate c z * profileOne a z) by
        funext z; ring, integral_congr_ae (hprod b c),
      integral_prod_mul (f := fun θ : Real.Angle => (angularCoordinate b θ * angularCoordinate c θ) * a θ)
        (g := fun J : ℝ => 2 * (J * exp (-J))),
      hsecond, integral_const_mul, hjm]
    split_ifs <;> norm_num

private theorem covariance_certificate (F : CartesianTwo → ℝ) (hF : Measurable F)
    (a : Real.Angle → ℝ) (ha : Continuous a) (hapos : ∀ θ, 0 < a θ)
    (hamass : (∫ θ, a θ) = 1)
    (hpull : sourcePullback F =ᵐ[torusFullBase] profileTwo a)
    (hfirst : ∀ b, (∫ θ, angularCoordinate b θ * a θ) = 0)
    (hsecond : ∀ b c, (∫ θ, (angularCoordinate b θ * angularCoordinate c θ) * a θ) =
      if b = c then 1 / 2 else 0) :
    (∀ i, MemLp (actualCoordinate i) 2 (cartesianLaw F)) ∧
    actualCovariance (cartesianLaw F) = 1 := by
  obtain ⟨hlp, hmean, hproduct⟩ := profile_moments a ha hapos hamass hfirst hsecond
  letI := profile_probability a ha hapos hamass
  have hlaw : cartesianLaw F = Measure.map PsiA2 ((profileLaw a).prod (profileLaw a)) := by
    rw [← source_weighted_transport F hF, sourceLaw_product F a ha hapos hpull]
  have hPsi : Measurable PsiA2 := PsiA_continuous.measurable.prodMap
    PsiA_continuous.measurable
  have hm (i : Bool × Bool) : Measurable (actualCoordinate i) := by
    rcases i with ⟨j,b⟩
    cases j <;> cases b
    · exact measurable_fst.comp measurable_fst
    · exact measurable_snd.comp measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  have hcoords (i : Bool × Bool) : (actualCoordinate i ∘ PsiA2) =
      fun z : TorusTwo => if i.1 then profileCoordinate i.2 z.2 else profileCoordinate i.2 z.1 := by
    cases i with
    | mk j b => cases j <;> cases b <;> rfl
  have hL (i : Bool × Bool) : MemLp (actualCoordinate i) 2 (cartesianLaw F) := by
    rw [hlaw, memLp_map_measure_iff (hm i).aestronglyMeasurable hPsi.aemeasurable, hcoords]
    cases i with
    | mk j b =>
      cases j
      · simpa only [Bool.false_eq_true, Prod.fst, Prod.snd, ↓reduceIte] using (hlp b).comp_fst (profileLaw a)
      · simpa only [Prod.fst, Prod.snd, ↓reduceIte] using (hlp b).comp_snd (profileLaw a)
  refine ⟨hL, ?_⟩
  ext i k
  change ProbabilityTheory.covariance (actualCoordinate i) (actualCoordinate k) (cartesianLaw F) = _
  rw [hlaw, ProbabilityTheory.covariance_map (hm i).aestronglyMeasurable
    (hm k).aestronglyMeasurable hPsi.aemeasurable, hcoords, hcoords]
  rcases i with ⟨j, b⟩
  rcases k with ⟨l, c⟩
  cases j <;> cases l <;>
    simp only [Prod.fst, Prod.snd, Bool.false_eq_true, ↓reduceIte]
  · rw [ProbabilityTheory.covariance]
    simp only [integral_fun_fst, probReal_univ, one_smul, hmean, sub_zero, hproduct]
    rw [integral_fun_fst (fun z => profileCoordinate b z * profileCoordinate c z),
      probReal_univ, one_smul, hproduct]
    simp [Matrix.one_apply]
  · rw [ProbabilityTheory.covariance_fst_snd_prod (hlp b) (hlp c)]
    simp [Matrix.one_apply]
  · rw [ProbabilityTheory.covariance_comm,
      ProbabilityTheory.covariance_fst_snd_prod (hlp c) (hlp b)]
    simp [Matrix.one_apply]
  · rw [ProbabilityTheory.covariance]
    simp only [integral_fun_snd, probReal_univ, one_smul, hmean, sub_zero, hproduct]
    rw [integral_fun_snd (fun z => profileCoordinate b z * profileCoordinate c z),
      probReal_univ, one_smul, hproduct]
    simp [Matrix.one_apply]

private theorem phase_integral_expand (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (-π)..π, f t * phase4 t) =
      ((3 / 2 : ℝ) * (∫ t in (-π)..π, f t) -
        4 * (∫ t in (-π)..π, f t * cos t ^ 2) +
        4 * (∫ t in (-π)..π, f t * cos t ^ 4)) / (2 * π) := by
  have he : (fun t => f t * phase4 t) = fun t : ℝ =>
      ((3 / 2 : ℝ) * f t - 4 * (f t * cos t ^ 2) + 4 * (f t * cos t ^ 4)) / (2 * π) := by
    funext t
    rw [phase4, fourth_cos]
    ring
  rw [he, intervalIntegral.integral_div,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun t => (3 / 2 : ℝ) * f t - 4 * (f t * cos t ^ 2))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t => 4 * (f t * cos t ^ 4))).intervalIntegrable _ _),
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun t => (3 / 2 : ℝ) * f t)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t => 4 * (f t * cos t ^ 2))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

private theorem cosine_power_integrals :
    (∫ t in (-π)..π, cos t) = 0 ∧
    (∫ t in (-π)..π, cos t ^ 2) = π ∧
    (∫ t in (-π)..π, cos t ^ 3) = 0 ∧
    (∫ t in (-π)..π, cos t ^ 4) = 3 * π / 4 ∧
    (∫ t in (-π)..π, cos t ^ 5) = 0 ∧
    (∫ t in (-π)..π, cos t ^ 6) = 5 * π / 8 := by
  have h1 : (∫ t in (-π)..π, cos t) = 0 := by simp
  have h2 : (∫ t in (-π)..π, cos t ^ 2) = π := by
    simp only [integral_cos_sq, cos_pi, sin_pi, cos_neg, sin_neg, mul_zero,
      sub_zero, neg_zero]
    ring
  have h3 : (∫ t in (-π)..π, cos t ^ 3) = 0 := by simp
  have h4 : (∫ t in (-π)..π, cos t ^ 4) = 3 * π / 4 := by
    have h := integral_cos_pow (a := -π) (b := π) (n := 2)
    norm_num [h2] at h
    exact h.trans (by ring)
  have h5 : (∫ t in (-π)..π, cos t ^ 5) = 0 := by
    simpa [h3] using (integral_cos_pow (a := -π) (b := π) (n := 3))
  have h6 : (∫ t in (-π)..π, cos t ^ 6) = 5 * π / 8 := by
    have h := integral_cos_pow (a := -π) (b := π) (n := 4)
    norm_num [h4] at h
    exact h.trans (by ring)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem sine_cosine_power_integral (k : ℕ) :
    (∫ t in (-π)..π, sin t * cos t ^ k) = 0 := by
  simpa using (integral_sin_pow_odd_mul_cos_pow (a := -π) (b := π) 0 k)

private theorem phase_cosine_power (k : ℕ) :
    (∫ θ : Real.Angle, θ.cos ^ k * quotientPhase4 θ) =
      ((3 / 2 : ℝ) * (∫ t in (-π)..π, cos t ^ k) -
        4 * (∫ t in (-π)..π, cos t ^ (k + 2)) +
        4 * (∫ t in (-π)..π, cos t ^ (k + 4))) / (2 * π) := by
  rw [angle_integral]
  simp only [Real.Angle.cos_coe, quotientPhase4_coe]
  rw [phase_integral_expand _ (by fun_prop)]
  simp only [pow_add]

private theorem phase_sine_cosine_power (k : ℕ) :
    (∫ θ : Real.Angle, (θ.sin * θ.cos ^ k) * quotientPhase4 θ) = 0 := by
  rw [angle_integral]
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe, quotientPhase4_coe]
  rw [phase_integral_expand _ (by fun_prop)]
  have h2 : (fun t : ℝ => sin t * cos t ^ k * cos t ^ 2) =
      (fun t => sin t * cos t ^ (k + 2)) := by funext t; rw [pow_add]; ring
  have h4 : (fun t : ℝ => sin t * cos t ^ k * cos t ^ 4) =
      (fun t => sin t * cos t ^ (k + 4)) := by funext t; rw [pow_add]; ring
  rw [h2, h4, sine_cosine_power_integral, sine_cosine_power_integral,
    sine_cosine_power_integral]
  ring

private theorem phase_angular_moments :
    (∀ b, (∫ θ, angularCoordinate b θ * quotientPhase4 θ) = 0) ∧
    (∀ b c, (∫ θ, (angularCoordinate b θ * angularCoordinate c θ) * quotientPhase4 θ) =
      if b = c then 1 / 2 else 0) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := cosine_power_integrals
  have hcos : (∫ θ : Real.Angle, θ.cos * quotientPhase4 θ) = 0 := by
    have h := phase_cosine_power 1
    simpa [h1,h3,h5] using h
  have hsin : (∫ θ : Real.Angle, θ.sin * quotientPhase4 θ) = 0 := by
    simpa using phase_sine_cosine_power 0
  have hcc : (∫ θ : Real.Angle, θ.cos ^ 2 * quotientPhase4 θ) = 1 / 2 := by
    rw [phase_cosine_power, h2,h4,h6]
    field_simp
    ring
  have hsc : (∫ θ : Real.Angle, (θ.sin * θ.cos) * quotientPhase4 θ) = 0 := by
    simpa using phase_sine_cosine_power 1
  have hss : (∫ θ : Real.Angle, θ.sin ^ 2 * quotientPhase4 θ) = 1 / 2 := by
    have he : (fun θ : Real.Angle => θ.sin ^ 2 * quotientPhase4 θ) =
        (fun θ => quotientPhase4 θ - θ.cos ^ 2 * quotientPhase4 θ) := by
      funext θ
      have h := Real.Angle.cos_sq_add_sin_sq θ
      have hs : θ.sin ^ 2 = 1 - θ.cos ^ 2 := by linarith
      rw [hs]
      ring
    have hi : Integrable (fun θ : Real.Angle => θ.cos ^ 2 * quotientPhase4 θ) volume :=
      compact_profile_integrable ((Real.Angle.continuous_cos.pow 2).mul
        quotientPhase4_continuous)
    rw [he, integral_sub (f := quotientPhase4) (g := fun θ : Real.Angle => θ.cos ^ 2 * quotientPhase4 θ)
      (compact_profile_integrable quotientPhase4_continuous) hi, phase_mass, hcc]
    norm_num
  constructor
  · intro b
    cases b
    · exact hsin
    · exact hcos
  · intro b c
    cases b <;> cases c <;>
      simp only [angularCoordinate, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
    · simpa only [pow_two] using hss
    · exact hsc
    · simpa only [mul_comm] using hsc
    · simpa only [pow_two] using hcc

private theorem uniform_angular_moments :
    (∀ b, (∫ θ, angularCoordinate b θ * uniformProfile θ) = 0) ∧
    (∀ b c, (∫ θ, (angularCoordinate b θ * angularCoordinate c θ) * uniformProfile θ) =
      if b = c then 1 / 2 else 0) := by
  have hcos : (∫ θ : Real.Angle, θ.cos * uniformProfile θ) = 0 := by
    rw [angle_integral]
    simp [uniformProfile, intervalIntegral.integral_mul_const]
  have hsin : (∫ θ : Real.Angle, θ.sin * uniformProfile θ) = 0 := by
    rw [angle_integral]
    simp [uniformProfile, intervalIntegral.integral_mul_const]
  have hcc : (∫ θ : Real.Angle, θ.cos ^ 2 * uniformProfile θ) = 1 / 2 := by
    rw [angle_integral]
    simp only [Real.Angle.cos_coe, uniformProfile, intervalIntegral.integral_mul_const,
      integral_cos_sq, cos_pi, sin_pi, cos_neg, sin_neg]
    field_simp
    ring
  have hss : (∫ θ : Real.Angle, θ.sin ^ 2 * uniformProfile θ) = 1 / 2 := by
    rw [angle_integral]
    simp only [Real.Angle.sin_coe, uniformProfile, intervalIntegral.integral_mul_const,
      integral_sin_sq, cos_pi, sin_pi, cos_neg, sin_neg]
    field_simp
    ring
  have hsc : (∫ θ : Real.Angle, (θ.sin * θ.cos) * uniformProfile θ) = 0 := by
    rw [angle_integral]
    simp [uniformProfile, intervalIntegral.integral_mul_const]
  constructor
  · intro b
    cases b
    · exact hsin
    · exact hcos
  · intro b c
    cases b <;> cases c <;>
      simp only [angularCoordinate, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
    · simpa only [pow_two] using hss
    · exact hsc
    · simpa only [mul_comm] using hsc
    · simpa only [pow_two] using hcc

private theorem uniformProfile_continuous : Continuous uniformProfile := continuous_const

private theorem uniformProfile_pos (θ : Real.Angle) : 0 < uniformProfile θ := by
  unfold uniformProfile
  positivity

private theorem uniformProfile_le_one (θ : Real.Angle) : uniformProfile θ ≤ 1 := by
  unfold uniformProfile
  rw [div_le_iff₀ (by positivity : 0 < 2 * π)]
  linarith [pi_gt_three]

private theorem complete_state (F : CartesianTwo → ℝ) (hF : Measurable F)
    (hpos : ∀ x, 0 ≤ F x) (a : Real.Angle → ℝ) (ha : Continuous a)
    (hapos : ∀ θ, 0 < a θ) (hamass : (∫ θ, a θ) = 1) (hale : ∀ θ, a θ ≤ 1)
    (hpull : sourcePullback F =ᵐ[torusFullBase] profileTwo a)
    (hfirst : ∀ b, (∫ θ, angularCoordinate b θ * a θ) = 0)
    (hsecond : ∀ b c, (∫ θ, (angularCoordinate b θ * angularCoordinate c θ) * a θ) =
      if b = c then 1 / 2 else 0) :
    sourceState F ∧ 0 ≤ sourceEntropy F ∧ actualCovariance (cartesianLaw F) = 1 := by
  obtain ⟨hp, hi, hsi, he, hs⟩ := cartesian_analytics F hF hpos a ha hapos hamass hale hpull
  obtain ⟨hlp, hc⟩ := covariance_certificate F hF a ha hapos hamass hpull hfirst hsecond
  refine ⟨⟨hF, hpos, hp, hi, hlp, ?_, hsi, he, source_weighted_transport F hF⟩, hs, hc⟩
  rw [hc]
  exact Matrix.PosDef.one

private theorem frequencyOne_identity : frequencyOne 1 := by
  refine ⟨by norm_num, 1, ?_, ?_⟩ <;> simp

private theorem uncertainty_identity (F : CartesianTwo → ℝ)
    (hc : actualCovariance (cartesianLaw F) = 1) (j : Bool) : sourceUncertainty F j = 1 := by
  unfold sourceUncertainty actualUncertainty
  rw [hc]
  norm_num [Matrix.one_apply, Matrix.det_fin_two]

set_option maxHeartbeats 4000000 in
theorem result : ¬ claim := by
  obtain ⟨hf1, hf2⟩ := phase_angular_moments
  obtain ⟨hg1, hg2⟩ := uniform_angular_moments
  obtain ⟨hfstate, hfentropy, hfcov⟩ := complete_state F4 F4_measurable F4_nonneg
    quotientPhase4 quotientPhase4_continuous quotientPhase4_pos phase_mass phase_le_one
    source_F4_profile hf1 hf2
  obtain ⟨hgstate, hgentropy, hgcov⟩ := complete_state G G_continuous.measurable
    (fun x => (G_pos x).le) uniformProfile uniformProfile_continuous uniformProfile_pos
    uniform_mass uniformProfile_le_one source_G_profile hg1 hg2
  have hfmap := source_action_map F4 quotientPhase4 quotientPhase4_continuous
    quotientPhase4_pos phase_mass source_F4_profile
  have hgmap := source_action_map G uniformProfile uniformProfile_continuous
    uniformProfile_pos uniform_mass source_G_profile
  have hcommon : commonActionMarginal F4 G r0 := by
    refine ⟨fiber_certificate F4 quotientPhase4 quotientPhase4_continuous phase_mass ?_,
      fiber_certificate G uniformProfile uniformProfile_continuous uniform_mass ?_,
      hfmap, hgmap, radial_action_map F4 F4_measurable hfmap,
      radial_action_map G G_continuous.measurable hgmap⟩
    · intro z hz
      simp only [sourcePullback, PsiA2, Prod.map, F4, profileTwo, profileOne,
        fourthOne_source z.1 hz.1, fourthOne_source z.2 hz.2]
    · intro z hz
      simp only [sourcePullback, PsiA2, Prod.map, G, profileTwo, profileOne,
        uniformOne_source z.1 hz.1.le, uniformOne_source z.2 hz.2.le, uniformProfile]
      ring
  intro h
  apply cartesian_laws_ne
  exact h F4 G r0_normalized hfstate hgstate hcommon comparator_uniform hfentropy hgentropy
    hfcov hgcov (by rw [hfcov]; exact frequencyOne_identity)
    (by rw [hgcov]; exact frequencyOne_identity)
    (uncertainty_identity F4 hfcov) (uncertainty_identity G hgcov)

end D5.S3.Quantum.Information.DinovSaturationUniquenessRefutation
