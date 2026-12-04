import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HurwitzGateAdditive

/-! Source-bound registration for the two cyclic turn readings. -/

namespace Reg.D5.S3.Quantum.AURICOmega.HurwitzGateAdditive

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HurwitzGateRelation (Gate turns_add)
open _root_.D5.S3.Quantum.AURICOmega.HurwitzGateAdditive
open LeanInformationAudit Module

set_option autoImplicit false

universe u

private abbrev TurnGroup := ZMod 3 × ZMod 3

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Gate) (fun _ => TurnGroup)

private def actual : Realization signature :=
  realize signature (fun _ _ => turnPair) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type u} [AddCommGroup A] (f : Gate → A),
    IsAdditiveReading f ↔ ∃! φ : TurnGroup →+ A, ∀ g, f g = φ (R.readout () () g)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let lift : TurnGroup →+ ULift.{u} TurnGroup := AddEquiv.ulift.symm.toAddMonoidHom
  let f : Gate → ULift.{u} TurnGroup := fun g => lift (turnPair g)
  have hadd : IsAdditiveReading f := by
    intro t b a hrel
    change lift (turnPair t) = lift (turnPair b) + lift (turnPair a)
    rw [← map_add]
    congr 1
    obtain ⟨hl, hr⟩ := turns_add t b a hrel
    exact Prod.ext hl hr
  obtain ⟨φ, hφ, _⟩ := (h f).mp hadd
  have hz := hφ 0
  change lift (turnPair 0) = φ 0 at hz
  rw [map_zero] at hz
  have hz' : turnPair 0 = 0 := congrArg ULift.down hz
  exact (by decide : turnPair 0 ≠ 0) hz'

def family :
    Registration arena.{u} (type_of% @additiveReading_iff_existsUnique_turnFactor.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@additiveReading_iff_existsUnique_turnFactor.{u}, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := fun _ => ⟨(), 0, 1, by change turnPair 0 ≠ turnPair 1; decide⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@additiveReading_iff_existsUnique_turnFactor.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HurwitzGateAdditive.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HurwitzGateAdditive.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => turnPair) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HurwitzGateAdditive
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.HurwitzGateAdditive
