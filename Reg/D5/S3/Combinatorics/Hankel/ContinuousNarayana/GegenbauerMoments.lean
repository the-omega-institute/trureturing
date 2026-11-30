import D5.S3.Combinatorics.Hankel.ContinuousNarayana.GegenbauerMoments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound evidence for the unshifted Jacobi moment identity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.GegenbauerMoments

open _root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Polynomial

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ[X])

def actual : Realization signature :=
  realize signature (fun _ θ n => hankelMoment (narayanaTailWeights θ 0) n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {θ : ℝ}, 0 ≤ θ → ∀ n : ℕ, r.readout () θ n = zengRow θ n

private theorem moment_zero (θ : ℝ) : hankelMoment (narayanaTailWeights θ 0) 0 = 1 := by
  simp [hankelMoment]

private theorem moment_one (θ : ℝ) :
    hankelMoment (narayanaTailWeights θ 0) 1 = 1 + Polynomial.X := by
  simp [hankelMoment, jacobiMatrix]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz : (0 : ℝ[X]) = zengRow 0 0 := h (θ := 0) le_rfl 0
  rw [← hankelMoment_eq_zengRow (θ := 0) le_rfl 0, moment_zero] at hz
  exact zero_ne_one hz

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, 0, 1, ?_⟩
  change hankelMoment (narayanaTailWeights 0 0) 0 ≠ hankelMoment (narayanaTailWeights 0 0) 1
  rw [moment_zero, moment_one]
  intro h
  have hc := congrArg (fun p : ℝ[X] => p.coeff 1) h
  simp at hc

def family : Registration arena (type_of% (@hankelMoment_eq_zengRow)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@hankelMoment_eq_zengRow, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@hankelMoment_eq_zengRow) (Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelMoment_eq_zengRow.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.GegenbauerMoments.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ θ n => hankelMoment (narayanaTailWeights θ 0) n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.GegenbauerMoments
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.GegenbauerMoments
