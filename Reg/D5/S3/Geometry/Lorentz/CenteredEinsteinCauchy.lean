import D5.S3.Geometry.Lorentz.CenteredEinsteinCauchy
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Geometry.Lorentz.CenteredEinsteinCauchy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Lorentz.CenteredEinsteinCauchy

private abbrev Parameters := Σ _D : Fin 3 → ℂ, Σ _n : ℤ, Option (Fin 3)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters
    (fun _ => Tensor (Fin 3) ℂ) (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ p K => spatialDivergence p.1 K p.2.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ (D : Fin 3 → ℂ) (step : ℂ)
      (T K : ℤ → Tensor (Fin 3) ℂ) (n : ℤ) (ν : Option (Fin 3)),
    (∀ (t : ℂ) (H : Tensor (Fin 3) ℂ), (∀ μ j, H μ j = H j μ) →
      einsteinSymbol t D H none none =
        spatialLaplace D * H none none + ∑ j, D j * spatialDivergence D H (some j)) ∧
    ((∀ j : Fin 4, K (j.val : ℤ) = initialImage D step (T 1) (T 2) j) →
      (∀ r μ j, waveResidual (waveCoefficient D step) (fun t => K t μ j) r =
        step ^ 2 * spatialLaplace D * T r μ j) →
      (∀ r j, gaugeNumerator D step T r j = 0) →
      K (n + 1) none ν - K (n - 1) none ν = step * A.readout () ⟨D, n, ν⟩ (K n))

private def testSymbols : Fin 3 → ℂ := ![Complex.I, 0, 0]

private def testComponent : Option (Fin 3) := some 1

private def testSource : Tensor (Fin 3) ℂ
  | none, some j => if j = 1 then 1 else 0
  | some i, none => if i = 1 then 1 else 0
  | _, _ => 0

private theorem laplace_test : spatialLaplace testSymbols = 1 := by
  norm_num [spatialLaplace, testSymbols, Fin.sum_univ_three, Complex.I_sq]

private theorem coefficient_test : waveCoefficient testSymbols 1 = 1 := by
  norm_num [waveCoefficient, laplace_test]

/-- A step-two recurrence with middle coefficient one and constant forcing
repeats the two independent time parities after six steps on each parity. -/
private def periodImage (a b c d f : ℂ) : Fin 12 → ℂ :=
  ![a, b, c, d, c - a + f, d - b + f, -a + 2 * f, -b + 2 * f,
    -c + 2 * f, -d + 2 * f, a - c + f, b - d + f]

private theorem periodImage_residual (a b c d f : ℂ) (j : Fin 12) :
    periodImage a b c d f (j + 2) - periodImage a b c d f j +
      periodImage a b c d f (j + 10) = f := by
  fin_cases j <;> dsimp [periodImage] <;> ring

private def slot (n : ℤ) : Fin 12 := ⟨(n % 12).toNat, by omega⟩

private theorem slot_add_two (n : ℤ) : slot (n + 2) = slot n + 2 := by
  apply Fin.ext
  change ((n + 2) % 12).toNat = ((n % 12).toNat + 2) % 12
  omega

private theorem slot_sub_two (n : ℤ) : slot (n - 2) = slot n + 10 := by
  apply Fin.ext
  change ((n - 2) % 12).toNat = ((n % 12).toNat + 10) % 12
  omega

private def testImage (n : ℤ) (μ ν : Option (Fin 3)) : ℂ :=
  let starts := initialImage testSymbols 1 testSource testSource
  periodImage (starts 0 μ ν) (starts 1 μ ν) (starts 2 μ ν) (starts 3 μ ν)
    (testSource μ ν) (slot n)

private theorem test_initial :
    ∀ j : Fin 4, testImage (j.val : ℤ) = initialImage testSymbols 1 testSource testSource j := by
  intro j
  fin_cases j <;> rfl

private theorem test_wave (n : ℤ) (μ ν : Option (Fin 3)) :
    waveResidual (waveCoefficient testSymbols 1) (fun t => testImage t μ ν) n =
      (1 : ℂ) ^ 2 * spatialLaplace testSymbols * testSource μ ν := by
  rw [coefficient_test, laplace_test]
  simp only [one_pow, one_mul, waveResidual, testImage, slot_add_two, slot_sub_two]
  have h := periodImage_residual
    (initialImage testSymbols 1 testSource testSource 0 μ ν)
    (initialImage testSymbols 1 testSource testSource 1 μ ν)
    (initialImage testSymbols 1 testSource testSource 2 μ ν)
    (initialImage testSymbols 1 testSource testSource 3 μ ν)
    (testSource μ ν) (slot n)
  simpa only [one_mul] using h

private theorem test_conserved (n : ℤ) (ν : Option (Fin 3)) :
    gaugeNumerator testSymbols 1 (fun _ => testSource) n ν = 0 := by
  cases ν with
  | none =>
    norm_num [gaugeNumerator, spatialDivergence, testSymbols, testSource, Fin.sum_univ_three]
  | some j =>
    fin_cases j <;>
      norm_num [gaugeNumerator, spatialDivergence, testSymbols, testSource, Fin.sum_univ_three]

private theorem test_temporal :
    testImage (0 + 1) none testComponent - testImage (0 - 1) none testComponent = -1 := by
  have h₁ : slot 1 = 1 := rfl
  have h₂ : slot (-1) = 11 := rfl
  change testImage 1 none testComponent - testImage (-1) none testComponent = -1
  simp [testImage, h₁, h₂, periodImage, initialImage, testSource, testComponent]
  change (0 : ℂ) - (0 - 0 + 1) = -1
  norm_num

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have he := (h testSymbols 1 (fun _ => testSource) testImage 0 testComponent).2
    test_initial test_wave test_conserved
  change testImage (0 + 1) none testComponent - testImage (0 - 1) none testComponent =
    (1 : ℂ) * 0 at he
  rw [test_temporal] at he
  norm_num at he

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨testSymbols, 0, testComponent⟩, testImage 0, (fun _ _ => 0), ?_⟩
  have h := (centered_einstein_cauchy testSymbols 1 (fun _ => testSource)
    testImage 0 testComponent).2 test_initial test_wave test_conserved
  rw [test_temporal, one_mul] at h
  change spatialDivergence testSymbols (testImage 0) testComponent ≠
    spatialDivergence testSymbols (fun _ _ => 0) testComponent
  rw [← h]
  simp [spatialDivergence]

def source : Registration arena (type_of% @centered_einstein_cauchy) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@centered_einstein_cauchy, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centered_einstein_cauchy) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.CenteredEinsteinCauchy.centered_einstein_cauchy.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.CenteredEinsteinCauchy.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p K => spatialDivergence p.1 K p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.CenteredEinsteinCauchy
    definition := none
    coordinates := #[0, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg",
        "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Lorentz.CenteredEinsteinCauchy
