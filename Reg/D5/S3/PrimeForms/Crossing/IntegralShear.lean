import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.PrimeForms.Crossing.IntegralShear
import OmegaBuild.Commands

compile_only_with_mathlib

namespace Reg.D5.S3.PrimeForms.Crossing.IntegralShear

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.PrimeForms.Crossing.IntegralShear

noncomputable section

abbrev valueSig := Reg.Support.SingleDependentReadout.signature (Σ _ : ℤ, ℤ) (fun _ => ℤ) (fun _ => ℤ)
def values : Realization valueSig :=
  realize valueSig (fun _ tp q => crossing tp.1 tp.2 q) (fun e => nomatch e)
def zeroValues : Realization valueSig :=
  realize valueSig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem valueDependence : ObservationalDependence valueSig values := by
  intro _
  exact ⟨⟨0,0⟩,0,1,by change crossing 0 0 0 ≠ crossing 0 0 1; decide⟩

abbrev shearArena : Arena where
  signature := valueSig
  Law r := ∀ t p q : ℤ, r.readout () ⟨t,p⟩ q = norm (shear t p q) q
private theorem noZeroShear : ¬ shearArena.Law zeroValues := by
  intro h
  have bad := h 0 1 0
  exact (by decide : (0:ℤ) ≠ 1) bad

def shearFamily : Registration shearArena (type_of% @shear_norm) where
  actual := values
  bridge := Iff.rfl
  variation := ⟨shear_norm, zeroValues, noZeroShear⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ values zeroValues noZeroShear
  dependence := valueDependence

abbrev discSig := Reg.Support.SingleDependentReadout.signature ℤ (fun _ => ℤ) (fun _ => ℤ)
def squares : Realization discSig :=
  realize discSig (fun _ t c => formDiscriminant (mixedMagnitude t) c) (fun e => nomatch e)
def zeroSquares : Realization discSig :=
  realize discSig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev discArena : Arena where
  signature := discSig
  Law r := ∀ t : ℤ, r.readout () t (lastCoefficient t) = eisensteinDiscriminant
private theorem noZeroDisc : ¬ discArena.Law zeroSquares := by
  intro h
  have bad := h 0
  exact (by decide : (0:ℤ) ≠ -3) bad

def discFamily : Registration discArena (type_of% @discriminant) where
  actual := squares
  bridge := Iff.rfl
  variation := ⟨discriminant, zeroSquares, noZeroDisc⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ squares zeroSquares noZeroDisc
  dependence := fun _ => ⟨0,0,1,by change formDiscriminant (mixedMagnitude 0) 0 ≠ formDiscriminant (mixedMagnitude 0) 1; decide⟩

abbrev rangeArena : Arena where
  signature := valueSig
  Law r := ∀ t n : ℤ,
    Omega.Iff (Omega.Exists (fun p : ℤ => Omega.Exists (fun q : ℤ => r.readout () ⟨t,p⟩ q = n)))
      (Omega.Exists (fun x : ℤ => Omega.Exists (fun y : ℤ => norm x y = n)))

private theorem noZeroRange : ¬ rangeArena.Law zeroValues := by
  intro h
  have yes : Omega.Exists (fun x : ℤ => Omega.Exists (fun y : ℤ => norm x y = 1)) :=
    ⟨1,0,by decide⟩
  obtain ⟨p,q,he⟩ := (h 0 1).mpr yes
  exact (by decide : (0:ℤ) ≠ 1) he

def rangeFamily : Registration rangeArena (type_of% @represents_iff) where
  actual := values
  bridge := Iff.rfl
  variation := ⟨represents_iff, zeroValues, noZeroRange⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ values zeroValues noZeroRange
  dependence := valueDependence

def shearAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shear_norm) (Realization valueSig) Type Unit where
  unitName := `D5.S3.PrimeForms.Crossing.IntegralShear.shear_norm.__information_unit
  realizationName := `Reg.D5.S3.PrimeForms.Crossing.IntegralShear.shearFamily
  realizationSource := none
  generated := false
  arena := .source ⟨shearArena⟩
  objectArena := .source ⟨shearArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shearArena ⟨shearFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize valueSig values.readout values.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.PrimeForms.Crossing.IntegralShear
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

def discAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@discriminant) (Realization discSig) Type Unit where
  unitName := `D5.S3.PrimeForms.Crossing.IntegralShear.discriminant.__information_unit
  realizationName := `Reg.D5.S3.PrimeForms.Crossing.IntegralShear.discFamily
  realizationSource := none
  generated := false
  arena := .source ⟨discArena⟩
  objectArena := .source ⟨discArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source discArena ⟨discFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize discSig squares.readout squares.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.PrimeForms.Crossing.IntegralShear
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rangeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@represents_iff) (Realization valueSig) Type Unit where
  unitName := `D5.S3.PrimeForms.Crossing.IntegralShear.represents_iff.__information_unit
  realizationName := `Reg.D5.S3.PrimeForms.Crossing.IntegralShear.rangeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rangeArena⟩
  objectArena := .source ⟨rangeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rangeArena ⟨rangeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize valueSig values.readout values.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.PrimeForms.Crossing.IntegralShear
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.PrimeForms.Crossing.IntegralShear
