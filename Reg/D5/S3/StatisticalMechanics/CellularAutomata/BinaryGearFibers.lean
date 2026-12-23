import D5.S3.StatisticalMechanics.CellularAutomata.BinaryGearFibers
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The chosen readouts are the actual parity word and the actual depth-indexed parity array. -/

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.BinaryGearFibers

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.StatisticalMechanics.CellularAutomata.BinaryGearFibers
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev Word := Fin 3 → Bool
private abbrev Gear := (Word × Word) × (Word × Word)

private def zeroWord : Word := fun _ => false
private def oneWord : Word := fun _ => true

private def zeroGear : Gear := ((zeroWord, zeroWord), (zeroWord, zeroWord))
private def oddGear : Gear := ((zeroWord, oneWord), (zeroWord, zeroWord))

private abbrev gearSignature : Signature := signature Unit (fun _ => Gear) (fun _ => Word)

private def gearActual : Realization gearSignature :=
  realize gearSignature (fun _ _ gear => coarse gear) (fun e => nomatch e)

private def gearErased : Realization gearSignature :=
  realize gearSignature (fun _ _ _ => zeroWord) (fun e => nomatch e)

private abbrev gearArena : Arena where
  signature := gearSignature
  Law O := ∀ target : Word, Fintype.card {gear : Gear // O.readout () () gear = target} = 512

private theorem gear_rejected : ¬ gearArena.Law gearErased := by
  intro bad
  have h := bad oneWord
  let e : {gear : Gear // gearErased.readout () () gear = oneWord} ≃ Empty :=
    { toFun := fun x => False.elim (Bool.false_ne_true (congrFun x.property 0))
      invFun := Empty.elim
      left_inv := fun x => False.elim (Bool.false_ne_true (congrFun x.property 0))
      right_inv := fun x => nomatch x }
  rw [Fintype.card_congr e, Fintype.card_empty] at h
  exact (by decide : (0 : ℕ) ≠ 512) h

private theorem gear_dependence : ObservationalDependence gearSignature gearActual := by
  intro role
  refine ⟨(), zeroGear, oddGear, ?_⟩
  intro h
  exact Bool.false_ne_true (congrFun h 0)

def gearFamily : Registration gearArena (type_of% @coarse_fiber_card) where
  actual := gearActual
  bridge := Iff.rfl
  variation := ⟨@coarse_fiber_card, gearErased, gear_rejected⟩
  sensitivity := sensitivity gearArena.Law gearActual gearErased gear_rejected
  dependence := gear_dependence

def gearAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coarse_fiber_card) (Realization gearSignature) Unit Unit where
  unitName := `D5.S3.StatisticalMechanics.CellularAutomata.BinaryGearFibers.coarse_fiber_card.audit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.BinaryGearFibers.gearFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gearArena⟩
  objectArena := .source ⟨gearArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source gearArena ⟨gearFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gearSignature (fun _ _ gear => coarse gear) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.BinaryGearFibers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev depthSignature : Signature :=
  signature Nat (fun K => Fin K → Gear) (fun K => Fin K → Word)

private def depthActual : Realization depthSignature :=
  realize depthSignature (fun _ _ gears k => coarse (gears k)) (fun e => nomatch e)

private def depthErased : Realization depthSignature :=
  realize depthSignature (fun _ _ _ _ => zeroWord) (fun e => nomatch e)

private abbrev depthArena : Arena where
  signature := depthSignature
  Law O := ∀ (K : Nat) (target : Fin K → Word),
    Fintype.card {gear : Fin K → Gear // O.readout () K gear = target} = 512 ^ K

private theorem depth_rejected : ¬ depthArena.Law depthErased := by
  intro bad
  let target : Fin 1 → Word := fun _ => oneWord
  have h := bad 1 target
  let e : {gear : Fin 1 → Gear // depthErased.readout () 1 gear = target} ≃ Empty :=
    { toFun := fun x => False.elim (Bool.false_ne_true (congrFun (congrFun x.property 0) 0))
      invFun := Empty.elim
      left_inv := fun x => False.elim (Bool.false_ne_true (congrFun (congrFun x.property 0) 0))
      right_inv := fun x => nomatch x }
  rw [Fintype.card_congr e, Fintype.card_empty] at h
  exact (by decide : (0 : ℕ) ≠ 512 ^ 1) h

private theorem depth_dependence : ObservationalDependence depthSignature depthActual := by
  intro role
  refine ⟨1, (fun _ => zeroGear), (fun _ => oddGear), ?_⟩
  intro h
  exact Bool.false_ne_true (congrFun (congrFun h 0) 0)

def depthFamily : Registration depthArena (type_of% @coarse_depth_fiber_card) where
  actual := depthActual
  bridge := Iff.rfl
  variation := ⟨@coarse_depth_fiber_card, depthErased, depth_rejected⟩
  sensitivity := sensitivity depthArena.Law depthActual depthErased depth_rejected
  dependence := depth_dependence

def depthAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coarse_depth_fiber_card) (Realization depthSignature) Unit Unit where
  unitName := `D5.S3.StatisticalMechanics.CellularAutomata.BinaryGearFibers.coarse_depth_fiber_card.audit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.BinaryGearFibers.depthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨depthArena⟩
  objectArena := .source ⟨depthArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source depthArena ⟨depthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize depthSignature
    (fun _ _ gears k => coarse (gears k)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.BinaryGearFibers
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.StatisticalMechanics.CellularAutomata.BinaryGearFibers
