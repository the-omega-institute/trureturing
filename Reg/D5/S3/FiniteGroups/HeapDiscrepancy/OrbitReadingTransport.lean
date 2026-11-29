import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport
import Reg.Support.DependentFamily

/-! Observe the point reached by a change of readings. In each registration, replacing the
selected occurrence of this observation by the identity map breaks the registered law on the
two-element translation action. -/

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport

open LeanInformationAudit
open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
noncomputable section
universe u v

private abbrev signature : Signature where
  Params := Σ A : Type u, Σ X : Type v, Σ _ : Omega.AddGroup A,
    Σ _ : X → A → X, Σ _ : X → A, X → A
  State p := p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ ⟨_, _, G, move, f, g⟩ x => transfer G move f g x) (fun e => nomatch e)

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
private def flipLabel (x : Bit.{v}) : Bit.{u} := ⟨!x.down⟩
private theorem step_comp (x : Bit.{v}) (a b : Bit.{u}) :
    step (step x a) b = step x (bitGroup.add a b) := by
  rcases x with ⟨x⟩; rcases a with ⟨a⟩; rcases b with ⟨b⟩
  cases x <;> cases a <;> cases b <;> rfl
private theorem label_reads : Reads bitGroup.{u} step label.{u, v} := by
  intro ⟨x⟩ ⟨a⟩; cases x <;> cases a <;> rfl
private theorem flip_reads : Reads bitGroup.{u} step flipLabel.{u, v} := by
  intro ⟨x⟩ ⟨a⟩; cases x <;> cases a <;> rfl

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  refine ⟨⟨Bit.{u}, Bit.{v}, bitGroup, step, label, label⟩, ⟨false⟩, ⟨true⟩, ?_⟩
  intro h
  exact Bool.noConfusion (congrArg ULift.down h)

private theorem sensitive (law : Realization signature.{u, v} → Prop) (fails : ¬ law unchanged) :
    Sensitivity ⟨signature, law⟩ actual := by
  constructor
  · intro i
    refine ⟨unchanged, ?_, rfl, fails⟩
    intro j distinct
    exact (distinct (Subsingleton.elim _ _)).elim
  · intro e; exact nomatch e

namespace Reading

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {A : Type u} {X : Type v} (G : Omega.AddGroup A) (_ : G.Laws)
    (move : X → A → X) (f g : X → A) (_ : Reads G move g) (x : X),
    g (R.readout () ⟨A, X, G, move, f, g⟩ x) = f x

private theorem fails : ¬ arena.{u, v}.Law unchanged := by
  intro h
  have impossible := h bitGroup.{u} bitLaws step label.{u, v} flipLabel flip_reads ⟨false⟩
  exact Bool.noConfusion (congrArg ULift.down impossible)

def family : Registration arena.{u, v} (type_of% @transfer_reads.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transfer_reads, unchanged, fails⟩
  sensitivity := sensitive arena.Law fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transfer_reads.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport.Reading.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport.Reading.family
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
    (fun _ ⟨_, _, G, move, f, g⟩ x => transfer G move f g x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport
    definition := none
    coordinates := #[0, 1, 2, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reading

namespace Displacement

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {A : Type u} {X : Type v} (G : Omega.AddGroup A) (_ : G.Laws)
    (move : X → A → X) (f g : X → A) (_ : Reads G move g) (x : X) (a : A),
    Omega.And (Omega.Iff (g (move x a) = f x) (a = G.add (G.neg (g x)) (f x)))
      (Omega.Iff (move x a = R.readout () ⟨A, X, G, move, f, g⟩ x)
        (a = G.add (G.neg (g x)) (f x)))

private theorem fails : ¬ arena.{u, v}.Law unchanged := by
  intro h
  have impossible := (h bitGroup.{u} bitLaws step label.{u, v} flipLabel flip_reads
    ⟨false⟩ ⟨false⟩).2.mp rfl
  exact Bool.noConfusion (congrArg ULift.down impossible)

def family : Registration arena.{u, v} (type_of% @transfer_unique.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transfer_unique, unchanged, fails⟩
  sensitivity := sensitive arena.Law fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transfer_unique.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport.Displacement.unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport.Displacement.family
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
    (fun _ ⟨_, _, G, move, f, g⟩ x => transfer G move f g x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport
    definition := none
    coordinates := #[0, 1, 2, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Displacement

namespace Composition

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {A : Type u} {X : Type v} (G : Omega.AddGroup A) (_ : G.Laws)
    (move : X → A → X) (_ : ∀ x a b, move (move x a) b = move x (G.add a b))
    (f g h : X → A) (_ : Reads G move g) (_ : Reads G move h) (x : X),
    transfer G move g h (transfer G move f g x) = R.readout () ⟨A, X, G, move, f, h⟩ x

private theorem fails : ¬ arena.{u, v}.Law unchanged := by
  intro h
  have impossible := h bitGroup.{u} bitLaws step step_comp label.{u, v} label flipLabel
    label_reads flip_reads ⟨false⟩
  exact Bool.noConfusion (congrArg ULift.down impossible)

def family : Registration arena.{u, v} (type_of% @transfer_comp.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transfer_comp, unchanged, fails⟩
  sensitivity := sensitive arena.Law fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transfer_comp.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport.Composition.unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport.Composition.family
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
    (fun _ ⟨_, _, G, move, f, g⟩ x => transfer G move f g x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport
    definition := none
    coordinates := #[0, 1, 2, 4, 6, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Composition

namespace Equivariance

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {A : Type u} {X : Type v} (G : Omega.AddGroup A) (_ : G.Laws)
    (move : X → A → X) (_ : ∀ x a b, move (move x a) b = move x (G.add a b))
    (f g : X → A) (_ : Reads G move f) (_ : Reads G move g) (x : X) (a : A),
    move (transfer G move f g x) a = R.readout () ⟨A, X, G, move, f, g⟩ (move x a)

private theorem fails : ¬ arena.{u, v}.Law unchanged := by
  intro h
  have impossible := h bitGroup.{u} bitLaws step step_comp label.{u, v} flipLabel
    label_reads flip_reads ⟨false⟩ ⟨false⟩
  exact Bool.noConfusion (congrArg ULift.down impossible)

def family : Registration arena.{u, v} (type_of% @transfer_equivariant.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transfer_equivariant, unchanged, fails⟩
  sensitivity := sensitive arena.Law fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transfer_equivariant.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport.Equivariance.unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport.Equivariance.family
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
    (fun _ ⟨_, _, G, move, f, g⟩ x => transfer G move f g x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport
    definition := none
    coordinates := #[0, 1, 2, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Equivariance

namespace RoundTrip

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {A : Type u} {X : Type v} (G : Omega.AddGroup A) (_ : G.Laws)
    (move : X → A → X) (_ : ∀ x a b, move (move x a) b = move x (G.add a b))
    (f g : X → A) (_ : Reads G move f) (_ : Reads G move g) (x : X),
    transfer G move g f (R.readout () ⟨A, X, G, move, f, g⟩ x) = move x G.zero

private theorem fails : ¬ arena.{u, v}.Law unchanged := by
  intro h
  have impossible := h bitGroup.{u} bitLaws step step_comp label.{u, v} flipLabel
    label_reads flip_reads ⟨false⟩
  exact Bool.noConfusion (congrArg ULift.down impossible)

def family : Registration arena.{u, v} (type_of% @transfer_reverse.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transfer_reverse, unchanged, fails⟩
  sensitivity := sensitive arena.Law fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transfer_reverse.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport.RoundTrip.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport.RoundTrip.family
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
    (fun _ ⟨_, _, G, move, f, g⟩ x => transfer G move f g x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport
    definition := none
    coordinates := #[0, 1, 2, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RoundTrip

end
end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.OrbitReadingTransport
