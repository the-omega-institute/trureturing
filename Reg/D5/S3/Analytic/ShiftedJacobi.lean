import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.ShiftedJacobi
import Reg.Support.SingleDependentReadout

/-! # Source-bound readouts for the shifted Jacobi identities -/

namespace Reg.D5.S3.Analytic.ShiftedJacobi

open _root_.D5.S3.Analytic.ShiftedJacobi
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit Polynomial

noncomputable section

namespace Coefficient

abbrev signature : Signature :=
  SingleDependentReadout.signature (ℕ × ℕ) (fun _ => ℕ) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ p i => (shiftedJacobi p.1 p.2).coeff i) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (ell a i : ℕ),
    R.readout () (ell, a) i = (-1 : ℤ) ^ i * ell.choose i * (ell + a + i).choose ell

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h 0 0 0
  norm_num [rejected, realize] at hc

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(0, 0), 0, 1, ?_⟩
  change (shiftedJacobi 0 0).coeff 0 ≠ (shiftedJacobi 0 0).coeff 1
  norm_num [coeff_shiftedJacobi]

def family : Registration arena (type_of% @coeff_shiftedJacobi) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coeff_shiftedJacobi, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@coeff_shiftedJacobi) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Analytic.ShiftedJacobi.Coefficient.unit
  realizationName := `Reg.D5.S3.Analytic.ShiftedJacobi.Coefficient.family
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
    (fun _ p i => (shiftedJacobi p.1 p.2).coeff i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedJacobi
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coefficient

namespace Rodrigues

abbrev signature : Signature :=
  SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℤ[X])

def actual : Realization signature :=
  realize signature
    (fun _ ell a => derivative^[ell] (X ^ (ell + a) * (1 - X) ^ ell)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (ell a : ℕ),
    R.readout () ell a = (ell.factorial : ℤ[X]) * (X ^ a * shiftedJacobi ell a)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h 0 0
  simp [rejected, realize, shiftedJacobi] at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, 0, 1, ?_⟩
  change derivative^[0] (X ^ (0 + 0) * (1 - X : ℤ[X]) ^ 0) ≠
    derivative^[0] (X ^ (0 + 1) * (1 - X) ^ 0)
  intro h
  have hc := congrArg (fun p : ℤ[X] => p.coeff 1) h
  simp [coeff_one] at hc

def family : Registration arena (type_of% @shiftedJacobi_rodrigues) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shiftedJacobi_rodrigues, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@shiftedJacobi_rodrigues) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Analytic.ShiftedJacobi.Rodrigues.unit
  realizationName := `Reg.D5.S3.Analytic.ShiftedJacobi.Rodrigues.family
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
    (fun _ ell a => derivative^[ell] (X ^ (ell + a) * (1 - X) ^ ell)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedJacobi
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rodrigues

namespace Endpoint

abbrev signature : Signature :=
  SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ a ell => (shiftedJacobi ell a).eval 1) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (ell a : ℕ), R.readout () a ell = (-1 : ℤ) ^ ell

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hp := h 0 0
  norm_num [rejected, realize] at hp

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, 0, 1, ?_⟩
  change (shiftedJacobi 0 0).eval 1 ≠ (shiftedJacobi 1 0).eval 1
  norm_num [shiftedJacobi_eval_one]

def family : Registration arena (type_of% @shiftedJacobi_eval_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shiftedJacobi_eval_one, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@shiftedJacobi_eval_one) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Analytic.ShiftedJacobi.Endpoint.unit
  realizationName := `Reg.D5.S3.Analytic.ShiftedJacobi.Endpoint.family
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
    (fun _ a ell => (shiftedJacobi ell a).eval 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedJacobi
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Endpoint

end
end Reg.D5.S3.Analytic.ShiftedJacobi
