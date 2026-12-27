import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S0.Computability.WordNetwork.BiTagSource

namespace Reg.D5.S0.Computability.WordNetwork.BiTagSource

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.BiTagInput
open _root_.D5.S0.Computability.WordNetwork.BiTagSource
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

/-- The source binder order is the letter count followed by the tag count. -/
abbrev AlphabetSizes := Σ _ : Nat, Nat

private def atFront : Input 1 1 where
  productions := fun i _ => i.elim0
  beforeTag := []
  tag := 0
  afterTag := [0]
  hasLetter := Or.inr (by decide)
  spacerBlocks := 0

private def atRear : Input 1 1 :=
  { atFront with
    beforeTag := [0]
    afterTag := []
    hasLetter := Or.inl (by decide) }

private def withRules : Input 1 2 where
  productions := fun _ _ => .one 0 1
  beforeTag := []
  tag := 1
  afterTag := [0]
  hasLetter := Or.inr (by decide)
  spacerBlocks := 0

namespace RightReadout

abbrev signature : Signature where
  Params := AlphabetSizes
  State := fun _ => List Complexity.Symbol
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ sizes => Option (Dataword sizes.1 sizes.2)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ sizes right => decodeRight sizes.1 sizes.2 right) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => none) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ {q h : Nat} (p : Input q h),
    r.readout () ⟨q, h⟩ (load p).tape.right = some (dataword p)

abbrev sourceScope := type_of% (@decode_loaded)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : (none : Option (Dataword 1 1)) = some (dataword atFront) := h atFront
  cases impossible

def family : Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨decode_loaded, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(⟨1, 1⟩ : AlphabetSizes), (load atFront).tape.right, (load atRear).tape.right, ?_⟩
    change decodeRight 1 1 (load atFront).tape.right ≠ decodeRight 1 1 (load atRear).tape.right
    rw [decode_loaded, decode_loaded]
    decide +kernel

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@decode_loaded) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagSource.decode_loaded.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagSource.RightReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ sizes right => decodeRight sizes.1 sizes.2 right)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagSource
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RightReadout

namespace SourceStep

abbrev signature : Signature where
  Params := AlphabetSizes
  State := fun sizes => Input sizes.1 sizes.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ sizes => Dataword sizes.1 sizes.2 ⊕ Input sizes.1 sizes.2
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ p => sourceStep p) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ p => .inl (dataword p)) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ {q h : Nat} (p : Input q h), StepSpec p (r.readout () ⟨q, h⟩ p)

abbrev sourceScope := type_of% (@source_step_spec)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : ([0] : List (Fin 1)) = [] := (h atRear).1
  cases impossible

def family : Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨source_step_spec, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(⟨1, 1⟩ : AlphabetSizes), atFront, atRear, ?_⟩
    change sourceStep atFront ≠ sourceStep atRear
    intro same
    have impossible :
        (Sum.inl (dataword atFront) : Dataword 1 1 ⊕ Input 1 1) =
        Sum.inr atFront := same
    cases impossible

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@source_step_spec) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagSource.source_step_spec.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagSource.SourceStep.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => sourceStep p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagSource
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SourceStep

namespace Initial

abbrev signature : Signature where
  Params := AlphabetSizes
  State := fun sizes => Input sizes.1 sizes.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Option (Complexity.Config biTagReference)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ p => loadInitial p) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => none) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ {q h : Nat} (p : Input q h), InitialSpec p (r.readout () ⟨q, h⟩ p)

abbrev sourceScope := type_of% (@initial_spec)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : ¬ Nonempty (Fin 1 × Fin 1) := h withRules
  exact impossible ⟨(0, 0)⟩

def family : Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨initial_spec, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let spaced : Input 1 2 := { withRules with spacerBlocks := 1 }
    refine ⟨(⟨1, 2⟩ : AlphabetSizes), withRules, spaced, ?_⟩
    change loadInitial withRules ≠ loadInitial spaced
    intro same
    have observed := congrArg (Option.map fun (c : Complexity.Config biTagReference) =>
      c.tape.left.length) same
    have different : (loadInitial withRules).map (fun c => c.tape.left.length) ≠
        (loadInitial spaced).map (fun c => c.tape.left.length) := by decide +kernel
    exact different observed

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@initial_spec) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagSource.initial_spec.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagSource.Initial.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => loadInitial p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagSource
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Initial

end Reg.D5.S0.Computability.WordNetwork.BiTagSource
