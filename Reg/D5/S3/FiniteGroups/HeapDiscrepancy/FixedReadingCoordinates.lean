import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.HeapDiscrepancy.FixedReadingCoordinates
import Reg.Support.DependentFamily

/-! Observe the zero-reading representative of an input. Replacing that representative by the
input breaks the coordinate characterization on the regular two-element action. -/

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FixedReadingCoordinates

open LeanInformationAudit
open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.FixedReadingCoordinates
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
noncomputable section
universe u v

private abbrev signature : Signature where
  Params := Σ A : Type u, Σ X : Type v, Σ _ : Omega.AddGroup A,
    Σ _ : X → A → X, X → A
  State p := p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ ⟨_, _, G, move, f⟩ x => origin G move f x) (fun e => nomatch e)

private def unchanged : Realization signature.{u, v} :=
  realize signature (fun _ _ x => x) (fun e => nomatch e)

private abbrev Bit := ULift.{u} Bool
private def bitGroup : Omega.AddGroup Bit.{u} :=
  .ofOperations ⟨false⟩ (fun a b => ⟨a.down.xor b.down⟩) id
private theorem bitLaws : bitGroup.{u}.Laws := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  · intro ⟨a⟩; cases a <;> rfl
  · intro ⟨a⟩; cases a <;> rfl
private def step (x : Bit.{v}) (a : Bit.{u}) : Bit.{v} := ⟨x.down.xor a.down⟩
private def label (x : Bit.{v}) : Bit.{u} := ⟨x.down⟩
private theorem step_comp (x : Bit.{v}) (a b : Bit.{u}) :
    step (step x a) b = step x (bitGroup.add a b) := by
  rcases x with ⟨x⟩; rcases a with ⟨a⟩; rcases b with ⟨b⟩
  cases x <;> cases a <;> cases b <;> rfl
private theorem label_reads (x : Bit.{v}) (a : Bit.{u}) :
    label (step x a) = bitGroup.add (label x) a := by
  cases x; cases a; rfl

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  let movePair (x : Bit.{v} × Bit.{v}) (a : Bit.{u}) := (x.1, step x.2 a)
  let readPair (x : Bit.{v} × Bit.{v}) : Bit.{u} := label x.2
  refine ⟨⟨Bit.{u}, Bit.{v} × Bit.{v}, bitGroup, movePair, readPair⟩,
    (⟨false⟩, ⟨false⟩), (⟨true⟩, ⟨false⟩), ?_⟩
  intro eq
  exact Bool.noConfusion (congrArg (fun x => x.1.down) eq)

private theorem sensitive (law : Realization signature.{u, v} → Prop) (fails : ¬ law unchanged) :
    Sensitivity ⟨signature, law⟩ actual := by
  constructor
  · intro i
    refine ⟨unchanged, ?_, rfl, fails⟩
    intro j distinct
    exact (distinct (Subsingleton.elim _ _)).elim
  · intro e; exact nomatch e

namespace Coordinates

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {A : Type u} {X : Type v} (G : Omega.AddGroup A) (_ : G.Laws)
    (move : X → A → X) (f : X → A)
    (_ : ∀ x a b, move (move x a) b = move x (G.add a b))
    (_ : ∀ x a, f (move x a) = G.add (f x) a) (x z : X) (a : A),
    Omega.Iff (Omega.And (move z G.zero = z) (Omega.And (f z = G.zero) (move z a = move x G.zero)))
      (Omega.And (z = R.readout () ⟨A, X, G, move, f⟩ x) (a = f x))

private theorem fails : ¬ arena.{u, v}.Law unchanged := by
  intro h
  have falseZero := ((h bitGroup.{u} bitLaws step label.{u, v} step_comp label_reads
    ⟨true⟩ ⟨true⟩ ⟨true⟩).mpr ⟨rfl, rfl⟩).2.1
  exact Bool.noConfusion (congrArg ULift.down falseZero)

def family : Registration arena.{u, v} (type_of% @fixed_coordinates_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_coordinates_iff, unchanged, fails⟩
  sensitivity := sensitive arena.Law fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_coordinates_iff.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FixedReadingCoordinates.Coordinates.unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FixedReadingCoordinates.Coordinates.family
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
    (fun _ ⟨_, _, G, move, f⟩ x => origin G move f x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.FixedReadingCoordinates
    definition := none
    coordinates := #[0, 1, 2, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coordinates

end
end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FixedReadingCoordinates
