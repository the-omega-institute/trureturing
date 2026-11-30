/- GID: D5/S3/Quantum/Recovery/DefectMoments/PetzCompactSpectralLaw
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/DefectMoments/PetzCompactSpectralLaw
   mirror-E: none(waiver:finite-matrix-proof)
   anchors: []
   utility: none
   digest: The integrated quadratic form of a positive contraction path defines a finite spectral measure. -/

import D5.S3.Weil.ZetaLinear.Sylvester
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
A compact spectral law for the physical quadratic pairing along a matrix path.
The reference measure on the positive axis is Lebesgue measure. The resulting
measure lives on the closed unit interval, with arbitrary finite mass.

The measure represents the integrated quadratic pairing through the real
Riesz–Markov–Kakutani theorem.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CompactlySupported Topology

-- Use the same operator-norm C-star topology throughout the functional calculus.
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

namespace PetzCompactSpectralLaw

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Continuous extension by the nearest-point projection onto the unit interval. -/
def extendTest (f : C(unitInterval, ℝ)) (x : ℝ) : ℝ :=
  f (Set.projIcc 0 1 zero_le_one x)

private theorem continuous_extendTest (f : C(unitInterval, ℝ)) :
    Continuous (extendTest f) :=
  f.continuous.comp continuous_projIcc

private theorem extendTest_of_mem (f : C(unitInterval, ℝ)) {x : ℝ}
    (hx : x ∈ unitInterval) :
    extendTest f x = f ⟨x, hx⟩ := by
  unfold extendTest
  rw [Set.projIcc_of_mem zero_le_one hx]

/-- Positivity and the Loewner upper bound force a common compact real spectrum. -/
theorem spectrum_subset_unitInterval {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (hle : M ≤ 1) :
    spectrum ℝ M ⊆ unitInterval := by
  have hsa : IsSelfAdjoint M := hM.isHermitian.isSelfAdjoint
  intro x hx
  exact ⟨spectrum_nonneg_of_nonneg hM.nonneg hx,
    (CFC.le_one_iff (R := ℝ) M hsa).mp hle x hx⟩

/-- Real continuous functional calculus on the common compact interval. -/
def testOperator (f : C(unitInterval, ℝ)) (M : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (extendTest f) M

theorem testOperator_isHermitian (f : C(unitInterval, ℝ)) (M : Matrix n n ℂ) :
    (testOperator f M).IsHermitian := by
  exact (cfc_predicate (p := IsSelfAdjoint) (extendTest f) M).isHermitian

private theorem testOperator_eq_hom (f : C(unitInterval, ℝ)) {M : Matrix n n ℂ}
    (hM : IsSelfAdjoint M) (hs : spectrum ℝ M ⊆ unitInterval) :
    testOperator f M = cfcHomSuperset hM hs f := by
  rw [testOperator, cfc_apply _ M hM (continuous_extendTest f).continuousOn,
    cfcHomSuperset_apply]
  congr 1
  ext x
  change extendTest f x.val = f ⟨x.val, hs x.property⟩
  exact extendTest_of_mem f (hs x.property)

private theorem testOperator_add (f g : C(unitInterval, ℝ)) {M : Matrix n n ℂ}
    (hM : IsSelfAdjoint M) (hs : spectrum ℝ M ⊆ unitInterval) :
    testOperator (f + g) M = testOperator f M + testOperator g M := by
  rw [testOperator_eq_hom (f + g) hM hs, testOperator_eq_hom f hM hs,
    testOperator_eq_hom g hM hs, map_add]

private theorem testOperator_smul (r : ℝ) (f : C(unitInterval, ℝ)) {M : Matrix n n ℂ}
    (hM : IsSelfAdjoint M) (hs : spectrum ℝ M ⊆ unitInterval) :
    testOperator (r • f) M = r • testOperator f M := by
  rw [testOperator_eq_hom (r • f) hM hs, testOperator_eq_hom f hM hs, map_smul]

private theorem testOperator_one {M : Matrix n n ℂ}
    (hM : IsSelfAdjoint M) (hs : spectrum ℝ M ⊆ unitInterval) :
    testOperator (1 : C(unitInterval, ℝ)) M = 1 := by
  rw [testOperator_eq_hom _ hM hs, map_one]

private theorem testOperator_nonneg (f : C(unitInterval, ℝ)) (hf : ∀ x, 0 ≤ f x)
    (M : Matrix n n ℂ) :
    (testOperator f M).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  unfold testOperator
  apply cfc_nonneg
  intro x hx
  exact hf (Set.projIcc 0 1 zero_le_one x)

private theorem norm_testOperator_le (f : C(unitInterval, ℝ)) (M : Matrix n n ℂ) :
    ‖testOperator f M‖ ≤ ‖f‖ := by
  apply norm_cfc_le (norm_nonneg f)
  intro x _
  exact f.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one x)

/-- The real Hermitian quadratic pairing, using the Euclidean norm on vectors.
For Hermitian matrices this is the full (real-valued) quadratic form. -/
def quadratic (M : Matrix n n ℂ) (w : EuclideanSpace ℂ n) : ℝ :=
  RHLinalg.hermForm M (WithLp.ofLp w)

theorem quadratic_eq_inner (M : Matrix n n ℂ) (w : EuclideanSpace ℂ n) :
    quadratic M w = (inner ℂ w (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M w)).re := by
  simp only [quadratic, RHLinalg.hermForm, RCLike.re_to_complex,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
    dotProduct_comm (M *ᵥ WithLp.ofLp w) (star (WithLp.ofLp w))]

omit [DecidableEq n] in
private theorem quadratic_add (M N : Matrix n n ℂ) (w : EuclideanSpace ℂ n) :
    quadratic (M + N) w = quadratic M w + quadratic N w :=
  RHLinalg.hermForm_add M N (WithLp.ofLp w)

omit [DecidableEq n] in
private theorem quadratic_smul (r : ℝ) (M : Matrix n n ℂ) (w : EuclideanSpace ℂ n) :
    quadratic (r • M) w = r * quadratic M w := by
  unfold quadratic RHLinalg.hermForm
  rw [Matrix.smul_mulVec, dotProduct_smul, RCLike.smul_re]

omit [DecidableEq n] in
private theorem quadratic_nonneg {M : Matrix n n ℂ} (hM : M.PosSemidef)
    (w : EuclideanSpace ℂ n) : 0 ≤ quadratic M w :=
  RHLinalg.hermForm_nonneg_of_posSemidef hM (WithLp.ofLp w)

theorem quadratic_one (w : EuclideanSpace ℂ n) :
    quadratic (1 : Matrix n n ℂ) w = ‖w‖ ^ 2 := by
  rw [quadratic_eq_inner, map_one]
  change (inner ℂ w w).re = _
  exact inner_self_eq_norm_sq (𝕜 := ℂ) w

/-- Cauchy--Schwarz and the Euclidean operator norm give the physical majorant. -/
theorem norm_quadratic_le (M : Matrix n n ℂ) (w : EuclideanSpace ℂ n) :
    ‖quadratic M w‖ ≤ ‖M‖ * ‖w‖ ^ 2 := by
  calc
    ‖quadratic M w‖ ≤ ‖w‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M w‖ := by
      rw [quadratic_eq_inner, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖w‖ * (‖M‖ * ‖w‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M).le_opNorm w
    _ = _ := by ring

/-- The physical moment integrand for one scalar continuous test function. -/
def moment (U : ℝ → Matrix n n ℂ) (z : ℝ → EuclideanSpace ℂ n)
    (f : C(unitInterval, ℝ)) (v : ℝ) : ℝ :=
  quadratic (testOperator f (U v)) (z v)

theorem norm_moment_le (U : ℝ → Matrix n n ℂ) (z : ℝ → EuclideanSpace ℂ n)
    (f : C(unitInterval, ℝ)) (v : ℝ) :
    ‖moment U z f v‖ ≤ ‖f‖ * ‖z v‖ ^ 2 := by
  exact (norm_quadratic_le (testOperator f (U v)) (z v)).trans
    (mul_le_mul_of_nonneg_right (norm_testOperator_le f (U v)) (sq_nonneg _))

section Path

variable (U : ℝ → Matrix n n ℂ) (z : ℝ → EuclideanSpace ℂ n)

/-- The common-spectrum continuity theorem applies to the clamped test
function on the whole positive-axis path. -/
theorem continuousOn_testOperator
    (hU : ContinuousOn U (Ioi 0))
    (hpos : ∀ v ∈ Ioi (0 : ℝ), (U v).PosSemidef)
    (hle : ∀ v ∈ Ioi (0 : ℝ), U v ≤ 1)
    (f : C(unitInterval, ℝ)) :
    ContinuousOn (fun v => testOperator f (U v)) (Ioi 0) := by
  exact ContinuousOn.cfc' (s := unitInterval) isCompact_Icc (extendTest f) hU
    (fun v hv => spectrum_subset_unitInterval (hpos v hv) (hle v hv))
    (fun v hv => (hpos v hv).isHermitian.isSelfAdjoint)
    (continuous_extendTest f).continuousOn

theorem continuousOn_moment
    (hU : ContinuousOn U (Ioi 0)) (hz : ContinuousOn z (Ioi 0))
    (hpos : ∀ v ∈ Ioi (0 : ℝ), (U v).PosSemidef)
    (hle : ∀ v ∈ Ioi (0 : ℝ), U v ≤ 1)
    (f : C(unitInterval, ℝ)) :
    ContinuousOn (moment U z f) (Ioi 0) := by
  have hM := continuousOn_testOperator U hU hpos hle f
  have hCLM : Continuous (fun M : Matrix n n ℂ => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) :=
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.continuous_of_finiteDimensional
  have hw : ContinuousOn (fun v => Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (testOperator f (U v)) (z v))
      (Ioi 0) :=
    (hCLM.comp_continuousOn hM).clm_apply hz
  have hinner := (hz.inner (𝕜 := ℂ) hw)
  have hq := Complex.continuous_re.comp_continuousOn hinner
  unfold moment
  simp only [quadratic_eq_inner]
  exact hq

/-- Every continuous test is absolutely integrable from the single physical
norm-square hypothesis, including paths with zero mass. -/
theorem integrableOn_moment
    (hU : ContinuousOn U (Ioi 0)) (hz : ContinuousOn z (Ioi 0))
    (hpos : ∀ v ∈ Ioi (0 : ℝ), (U v).PosSemidef)
    (hle : ∀ v ∈ Ioi (0 : ℝ), U v ≤ 1)
    (hmass : IntegrableOn (fun v => ‖z v‖ ^ 2) (Ioi 0))
    (f : C(unitInterval, ℝ)) :
    IntegrableOn (moment U z f) (Ioi 0) := by
  refine (hmass.const_mul ‖f‖).mono'
    ((continuousOn_moment U z hU hz hpos hle f).aestronglyMeasurable measurableSet_Ioi) ?_
  exact ae_of_all _ (norm_moment_le U z f)

private theorem moment_add
    (hpos : ∀ v ∈ Ioi (0 : ℝ), (U v).PosSemidef)
    (hle : ∀ v ∈ Ioi (0 : ℝ), U v ≤ 1)
    (f g : C(unitInterval, ℝ)) {v : ℝ} (hv : v ∈ Ioi (0 : ℝ)) :
    moment U z (f + g) v = moment U z f v + moment U z g v := by
  simp only [moment, testOperator_add f g (hpos v hv).isHermitian.isSelfAdjoint
    (spectrum_subset_unitInterval (hpos v hv) (hle v hv)), quadratic_add]

private theorem moment_smul
    (hpos : ∀ v ∈ Ioi (0 : ℝ), (U v).PosSemidef)
    (hle : ∀ v ∈ Ioi (0 : ℝ), U v ≤ 1)
    (r : ℝ) (f : C(unitInterval, ℝ)) {v : ℝ}
    (hv : v ∈ Ioi (0 : ℝ)) :
    moment U z (r • f) v = r * moment U z f v := by
  simp only [moment, testOperator_smul r f (hpos v hv).isHermitian.isSelfAdjoint
    (spectrum_subset_unitInterval (hpos v hv) (hle v hv)), quadratic_smul]

private theorem moment_one
    (hpos : ∀ v ∈ Ioi (0 : ℝ), (U v).PosSemidef)
    (hle : ∀ v ∈ Ioi (0 : ℝ), U v ≤ 1)
    {v : ℝ} (hv : v ∈ Ioi (0 : ℝ)) :
    moment U z (1 : C(unitInterval, ℝ)) v = ‖z v‖ ^ 2 := by
  simp only [moment, testOperator_one (hpos v hv).isHermitian.isSelfAdjoint
    (spectrum_subset_unitInterval (hpos v hv) (hle v hv)), quadratic_one]

/-- Integrating the physical quadratic pairing defines a positive real linear
functional on compactly supported continuous functions on the unit interval. -/
private def momentFunctional
    (hU : ContinuousOn U (Ioi 0)) (hz : ContinuousOn z (Ioi 0))
    (hpos : ∀ v ∈ Ioi (0 : ℝ), (U v).PosSemidef)
    (hle : ∀ v ∈ Ioi (0 : ℝ), U v ≤ 1)
    (hmass : IntegrableOn (fun v => ‖z v‖ ^ 2) (Ioi 0)) :
    C_c(unitInterval, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun f := ∫ v in Ioi (0 : ℝ), moment U z f.toContinuousMap v
      map_add' f g := by
        change (∫ v in Ioi (0 : ℝ), moment U z (f + g).toContinuousMap v) =
          (∫ v in Ioi (0 : ℝ), moment U z f.toContinuousMap v) +
          (∫ v in Ioi (0 : ℝ), moment U z g.toContinuousMap v)
        rw [← integral_add
          (integrableOn_moment U z hU hz hpos hle hmass f.toContinuousMap)
          (integrableOn_moment U z hU hz hpos hle hmass g.toContinuousMap)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have he : (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := by
          ext x
          rfl
        rw [he]
        exact moment_add U z hpos hle f.toContinuousMap g.toContinuousMap hv
      map_smul' r f := by
        change (∫ v in Ioi (0 : ℝ), moment U z (r • f).toContinuousMap v) =
          r * ∫ v in Ioi (0 : ℝ), moment U z f.toContinuousMap v
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have he : (r • f).toContinuousMap = r • f.toContinuousMap := by
          ext x
          rfl
        rw [he]
        exact moment_smul U z hpos hle r f.toContinuousMap hv }
    (by
      intro f hf
      change 0 ≤ ∫ v in Ioi (0 : ℝ), moment U z f.toContinuousMap v
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact quadratic_nonneg
        (testOperator_nonneg f.toContinuousMap (fun x => hf x) (U v)) (z v))

end Path

/-- The continuous scalar resolvent on the normalized spectrum. -/
def resolventTest (t : ℝ) (ht : 0 ≤ t) : C(unitInterval, ℝ) where
  toFun x := (1 + t * (x : ℝ))⁻¹
  continuous_toFun :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).inv₀
      (fun x => (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht x.property.1)).ne')

/-- Its functional calculus is the actual matrix inverse, with the same
normalization as the scalar resolvent. -/
theorem testOperator_resolvent (t : ℝ) (ht : 0 ≤ t) {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (hle : M ≤ 1) :
    testOperator (resolventTest t ht) M = (1 + t • M)⁻¹ := by
  have hsa : IsSelfAdjoint M := hM.isHermitian.isSelfAdjoint
  have hs := spectrum_subset_unitInterval hM hle
  have hbase : cfc (fun x : ℝ => 1 + t * x) M = 1 + t • M := by
    rw [cfc_const_add 1 (fun x : ℝ => t * x) M (by fun_prop) hsa,
      cfc_const_mul_id t M hsa, map_one]
  have hne : ∀ x ∈ spectrum ℝ M, 1 + t * x ≠ 0 := fun x hx =>
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (hs hx).1)).ne'
  have he : testOperator (resolventTest t ht) M =
      cfc (fun x : ℝ => (1 + t * x)⁻¹) M := by
    unfold testOperator
    apply cfc_congr
    intro x hx
    exact extendTest_of_mem (resolventTest t ht) (hs hx)
  rw [he, cfc_inv (f := fun x : ℝ => 1 + t * x) (a := M) hne (by fun_prop) hsa,
    hbase, ← Matrix.nonsing_inv_eq_ringInverse]

/-- Construct one finite regular Borel measure on the closed unit interval.
It represents every continuous real test of the normalized matrix path.
The mass is the integrated Euclidean norm square, and the resolvent identity
uses the same measure for all nonnegative resolvent parameters. -/
theorem exists_compact_spectral_law
    (U : ℝ → Matrix n n ℂ) (z : ℝ → EuclideanSpace ℂ n)
    (hU : ContinuousOn U (Ioi 0)) (hz : ContinuousOn z (Ioi 0))
    (hpos : ∀ v ∈ Ioi (0 : ℝ), (U v).PosSemidef)
    (hle : ∀ v ∈ Ioi (0 : ℝ), U v ≤ 1)
    (hmass : IntegrableOn (fun v => ‖z v‖ ^ 2) (Ioi 0)) :
    ∃ μ : Measure unitInterval, IsFiniteMeasure μ ∧ μ.Regular ∧
      (∀ f : C(unitInterval, ℝ), IntegrableOn (moment U z f) (Ioi 0) ∧
        (∫ x, f x ∂μ) = ∫ v in Ioi (0 : ℝ), moment U z f v) ∧
      μ univ = ENNReal.ofReal (∫ v in Ioi (0 : ℝ), ‖z v‖ ^ 2) ∧
      (∀ t : ℝ, 0 ≤ t →
        IntegrableOn (fun v => quadratic (1 + t • U v)⁻¹ (z v)) (Ioi 0) ∧
        (∫ x : unitInterval, (1 + t * (x : ℝ))⁻¹ ∂μ) =
          ∫ v in Ioi (0 : ℝ), quadratic (1 + t • U v)⁻¹ (z v)) := by
  let Λ := momentFunctional U z hU hz hpos hle hmass
  let μ : Measure unitInterval := RealRMK.rieszMeasure Λ
  let _ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure Λ))
  let _ : μ.Regular := inferInstanceAs ((RealRMK.rieszMeasure Λ).Regular)
  have hall (f : C(unitInterval, ℝ)) :
      (∫ x, f x ∂μ) = ∫ v in Ioi (0 : ℝ), moment U z f v :=
    RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv f)
  refine ⟨μ, inferInstance, inferInstance,
    fun f => ⟨integrableOn_moment U z hU hz hpos hle hmass f, hall f⟩, ?_, ?_⟩
  · have h := hall (1 : C(unitInterval, ℝ))
    have he : (∫ v in Ioi (0 : ℝ), moment U z (1 : C(unitInterval, ℝ)) v) =
        ∫ v in Ioi (0 : ℝ), ‖z v‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact moment_one U z hpos hle hv
    rw [he] at h
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at h
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans (congrArg ENNReal.ofReal h)
  · intro t ht
    have he : moment U z (resolventTest t ht) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun v => quadratic (1 + t • U v)⁻¹ (z v)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact congrArg (fun M => quadratic M (z v))
        (testOperator_resolvent t ht (hpos v hv) (hle v hv))
    refine ⟨(integrableOn_moment U z hU hz hpos hle hmass (resolventTest t ht)).congr he, ?_⟩
    exact (hall (resolventTest t ht)).trans (integral_congr_ae he)

end PetzCompactSpectralLaw
