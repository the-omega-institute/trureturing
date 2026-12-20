import D5.S3.Analytic.Laplace.ComplexPowerKernel
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source readouts for the holomorphic power kernel and its Abel boundary. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Reg.D5.S3.Analytic.Laplace.ComplexPowerKernel

open _root_.D5.S3.Analytic.Laplace.ComplexPowerKernel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev PositiveRealPart := {z : ℂ // 0 < z.re}
private abbrev RealFrequency := {d : ℝ // d ≠ 0}
private abbrev scaleSignature :=
  _root_.Reg.Support.UniverseSingleReadout.signature PositiveRealPart
    (fun _ => PositiveRealPart) (fun _ => ℂ)
private abbrev boundarySignature :=
  _root_.Reg.Support.UniverseSingleReadout.signature PositiveRealPart
    (fun _ => RealFrequency) (fun _ => ℂ)

private def scaleActual : Realization scaleSignature :=
  realize scaleSignature (fun _ a z => (z : ℂ) ^ (-(a : ℂ)) * Complex.Gamma a)
    (fun e => nomatch e)

private def scaleErased : Realization scaleSignature :=
  realize scaleSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev scaleArena : Arena where
  signature := scaleSignature
  Law R := ∀ a z : PositiveRealPart, (∫ x : ℝ in Ioi 0,
    (x : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-(z : ℂ) * x)) = R.readout () a z

private theorem scale_actual : scaleArena.Law scaleActual :=
  fun a z => integral_cpow_mul_exp_neg_mul_complex_Ioi a.property z.property

private theorem scale_erased_fails : ¬ scaleArena.Law scaleErased := by
  intro law
  let a : PositiveRealPart := ⟨1, by simp⟩
  have h := (scale_actual a a).symm.trans (law a a)
  change (1 : ℂ) ^ (-(1 : ℂ)) * Complex.Gamma 1 = 0 at h
  simp at h

private theorem scale_dependence : ObservationalDependence scaleSignature scaleActual := by
  intro _
  refine ⟨⟨1, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, ?_⟩
  change (1 : ℂ) ^ (-(1 : ℂ)) * Complex.Gamma 1 ≠
    (2 : ℂ) ^ (-(1 : ℂ)) * Complex.Gamma 1
  simp only [Complex.cpow_neg_one, Complex.Gamma_one, mul_one]
  norm_num

private def boundaryActual : Realization boundarySignature :=
  realize boundarySignature (fun _ a d => (((d : ℝ) : ℂ) * I) ^ (-(a : ℂ)) * Complex.Gamma a)
    (fun e => nomatch e)

private def boundaryErased : Realization boundarySignature :=
  realize boundarySignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev boundaryArena : Arena where
  signature := boundarySignature
  Law R := ∀ (a : PositiveRealPart) (d : RealFrequency),
    Tendsto (fun ε : ℝ => ∫ x : ℝ in Ioi 0, (x : ℂ) ^ ((a : ℂ) - 1) *
      Complex.exp (-((ε : ℂ) + ((d : ℝ) : ℂ) * I) * x)) (𝓝[>] 0)
      (𝓝 (R.readout () a d))

private theorem boundary_actual : boundaryArena.Law boundaryActual :=
  fun a d => tendsto_cpow_laplace_imaginary a.property d.property

private theorem boundary_erased_fails : ¬ boundaryArena.Law boundaryErased := by
  intro law
  let a : PositiveRealPart := ⟨1, by simp⟩
  let d : RealFrequency := ⟨1, by simp⟩
  have h := tendsto_nhds_unique (boundary_actual a d) (law a d)
  change (((1 : ℝ) : ℂ) * I) ^ (-(1 : ℂ)) * Complex.Gamma 1 = 0 at h
  simp at h

private theorem boundary_dependence : ObservationalDependence boundarySignature boundaryActual := by
  intro _
  refine ⟨⟨1, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, ?_⟩
  change (((1 : ℝ) : ℂ) * I) ^ (-(1 : ℂ)) * Complex.Gamma 1 ≠
    (((2 : ℝ) : ℂ) * I) ^ (-(1 : ℂ)) * Complex.Gamma 1
  simp only [ofReal_one, one_mul, Complex.cpow_neg_one, Complex.Gamma_one, mul_one]
  intro h
  have him := congrArg Complex.im h
  norm_num [mul_im] at him

private theorem scale_bridge : (type_of% @integral_cpow_mul_exp_neg_mul_complex_Ioi) ↔
    scaleArena.Law scaleActual := by
  constructor
  · exact fun h a z => h a.property z.property
  · exact fun h a z ha hz => h ⟨a, ha⟩ ⟨z, hz⟩

private theorem boundary_bridge : (type_of% @tendsto_cpow_laplace_imaginary) ↔
    boundaryArena.Law boundaryActual := by
  constructor
  · exact fun h a d => h a.property d.property
  · exact fun h a ha d hd => h ⟨a, ha⟩ ⟨d, hd⟩

def scaleSource : Registration scaleArena (type_of% @integral_cpow_mul_exp_neg_mul_complex_Ioi) where
  actual := scaleActual
  bridge := scale_bridge
  variation := ⟨scale_actual, scaleErased, scale_erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    scaleArena.Law scaleActual scaleErased scale_erased_fails
  dependence := scale_dependence

def boundarySource : Registration boundaryArena (type_of% @tendsto_cpow_laplace_imaginary) where
  actual := boundaryActual
  bridge := boundary_bridge
  variation := ⟨boundary_actual, boundaryErased, boundary_erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    boundaryArena.Law boundaryActual boundaryErased boundary_erased_fails
  dependence := boundary_dependence

def scaleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_cpow_mul_exp_neg_mul_complex_Ioi) (Realization scaleSignature) Unit Unit where
  unitName := `D5.S3.Analytic.Laplace.ComplexPowerKernel.integral_cpow_mul_exp_neg_mul_complex_Ioi.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Laplace.ComplexPowerKernel.scaleSource
  realizationSource := none
  generated := false
  arena := .source ⟨scaleArena⟩
  objectArena := .source ⟨scaleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scaleArena ⟨scaleSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some scaleActual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

def boundaryRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tendsto_cpow_laplace_imaginary) (Realization boundarySignature) Unit Unit where
  unitName := `D5.S3.Analytic.Laplace.ComplexPowerKernel.tendsto_cpow_laplace_imaginary.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Laplace.ComplexPowerKernel.boundarySource
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryArena⟩
  objectArena := .source ⟨boundaryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryArena ⟨boundarySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some boundaryActual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Laplace.ComplexPowerKernel
