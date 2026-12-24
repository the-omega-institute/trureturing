import D5.S3.Analytic.GoldenTomography.ShortMomentInvariance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration of the finite truncated moment readout and diagonal shift. -/

set_option autoImplicit false

namespace Reg.D5.S3.Analytic.GoldenTomography.ShortMomentInvariance

open _root_.D5.S3.Analytic.GoldenTomography.ShortMomentInvariance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev signature : Signature.{u+1,u,0,u,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature MomentProblem.{u}
    (fun p => Fin p.n → p.K) (fun p => Fin p.m → p.K)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p x => readout p x) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.field; 0) (fun e => nomatch e)

private abbrev arena : Arena.{u+1,u,0,u,0} where
  signature := signature
  Law R :=
    let observe := R.readout ()
    ∀ p : MomentProblem.{u}, Function.Injective p.nodes → 0 < p.m → p.m < p.n →
      letI := p.field
      ∃ v : Fin p.n → p.K, observe p v = 0 ∧ observe p (rotate p.nodes v) ≠ 0

private abbrev sample : MomentProblem.{u} where
  K := ULift.{u} ℚ
  field := inferInstance
  n := 2
  m := 1
  nodes := ![0, 1]

private theorem sample_injective : Function.Injective sample.{u}.nodes := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [sample] at h ⊢

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  obtain ⟨v, _, hv⟩ := h sample.{u} sample_injective (by decide) (by decide)
  exact hv rfl

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  obtain ⟨v, hv, hr⟩ := short_moment_escape sample.{u} sample_injective (by decide) (by decide)
  refine ⟨sample, v, rotate sample.nodes v, ?_⟩
  intro he
  apply hr
  change readout sample (rotate sample.nodes v) = 0
  rw [← show readout sample v = readout sample (rotate sample.nodes v) from he]
  exact hv

def source : Registration arena.{u} (type_of% @short_moment_escape.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@short_moment_escape.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@short_moment_escape.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Analytic.GoldenTomography.ShortMomentInvariance.short_moment_escape.__information_unit
  realizationName := `Reg.D5.S3.Analytic.GoldenTomography.ShortMomentInvariance.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => readout p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.GoldenTomography.ShortMomentInvariance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.GoldenTomography.ShortMomentInvariance
