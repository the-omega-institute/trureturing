import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.BinaryFiberSwitches.Classification
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.BinaryFiberSwitches.Classification

open _root_.D5.S3.Combinatorics.Graph.BinaryFiberSwitches
open _root_.D5.S3.Combinatorics.Transportation.SupportedBooleanCycles
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u v
noncomputable section

abbrev signature : Signature where
  Params := Σ _U : Type u, Type v
  State p := p.1 → p.2 → Prop
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1 → p.2 → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v} :=
  realize signature (fun _ _ E => E) (fun e => Empty.elim e)

def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => fun _ _ => False) (fun e => Empty.elim e)

abbrev arena : Arena where
  signature := signature.{u,v}
  Law Z := ∀ {U : Type u} {V : Type v} [Fintype U] [Fintype V] (E : U → V → Prop),
    AllFibersConnected (Z.readout () ⟨U,V⟩ E) ↔ NoInducedLongCycles E

private theorem empty_chordal (U : Type u) (V : Type v) :
    NoInducedLongCycles (fun (_ : U) (_ : V) => False) := by
  intro k hk r c hr hc h
  let z : Fin k := ⟨0,by omega⟩
  have hh := (h (.inl z) (.inr z)).mpr (Or.inl rfl)
  exact hh

private def threeCycle : Cycle (ULift.{u} (Fin 3)) (ULift.{v} (Fin 3)) where
  k := 3
  minimum := by decide
  row := ULift.up
  col := ULift.up
  row_injective := ULift.up_injective
  col_injective := ULift.up_injective

private def cycleSupport (a : ULift.{u} (Fin 3)) (b : ULift.{v} (Fin 3)) : Prop :=
  b.down = a.down ∨ b.down = finRotate 3 a.down

private theorem cycle_not_chordal : ¬ NoInducedLongCycles cycleSupport.{u,v} := by
  intro h
  apply h 3 (by decide) ULift.up ULift.up ULift.up_injective ULift.up_injective
  intro x y
  cases x <;> cases y <;> exact Iff.rfl

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  have hfalse := (h cycleSupport.{u,v}).mp
    ((binary_fibers_connected_iff (fun (_ : ULift.{u} (Fin 3))
      (_ : ULift.{v} (Fin 3)) => False)).mpr (empty_chordal _ _))
  exact cycle_not_chordal hfalse

def registration : Registration arena.{u,v} (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨by intro U V fu fv E; exact binary_fibers_connected_iff E,
    rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} Unit,ULift.{v} Unit⟩,
      (fun _ _ => False), (fun _ _ => True), ?_⟩
    intro he
    have hp := congrFun (congrFun he ⟨()⟩) ⟨()⟩
    exact (eq_iff_iff.mp hp).mpr trivial

def registration_contract : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Combinatorics.Graph.BinaryFiberSwitches.binary_fibers_connected_iff.{u,v})
    (type_of% (realize signature.{u,v} (fun _ _ E => E) (fun e => Empty.elim e)))
    Unit Unit := {
  unitName := `D5.S3.Combinatorics.Graph.BinaryFiberSwitches.binary_fibers_connected_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.BinaryFiberSwitches.Classification.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨registration.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,v} (fun _ _ E => E) (fun e => Empty.elim e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    definition := none
    owner := `D5.S3.Combinatorics.Graph.BinaryFiberSwitches.Classification
    coordinates := #[0,1]
    readouts := #[{ path := #["body","body","body","body","body","fn","arg","arg"],
      stateBinder := 4, functionOperand := false, stateOperand := none,
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration
end
end Reg.D5.S3.Combinatorics.Graph.BinaryFiberSwitches.Classification
