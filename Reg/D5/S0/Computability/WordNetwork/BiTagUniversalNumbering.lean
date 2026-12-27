import D5.S0.Computability.WordNetwork.BiTagUniversalNumbering
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagUniversalNumbering

open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalNumbering
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalSource (Alphabet)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Alphabet) (fun _ => Fin 1250)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ a => alphabetIndex a) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := R.readout () () (default : Alphabet) = 0

private theorem rejected : ¬ arena.Law erased := by
  change ¬ (1 : Fin 1250) = 0
  decide

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro r
  cases r
  refine ⟨(), alphabetIndex.symm 0, alphabetIndex.symm 1, ?_⟩
  change alphabetIndex (alphabetIndex.symm 0) ≠ alphabetIndex (alphabetIndex.symm 1)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  decide

def family : Registration arena (type_of% @alphabet_blank) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨alphabet_blank, erased, rejected⟩
  sensitivity := sensitivity arena.Law actual erased rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@alphabet_blank) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalNumbering.alphabet_blank.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalNumbering.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ a => alphabetIndex a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalNumbering
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace Step

open Turing
open _root_.D5.S0.Computability.WordNetwork.BiTagTM0Ring (Source)

private abbrev Parameters :=
  Σ Q : Type, Σ _ : DecidableEq Q, Σ M : Source Alphabet Q, Σ start : Q,
    Σ _ : LabelList M start, Alphabet

private abbrev stepSignature : Signature.{1, 0, 0, 0, 0} where
  Params := Parameters
  State p := Fin p.2.2.2.2.1.states.length
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Option (p.1 × TM0.Stmt (Fin 1250))
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization stepSignature :=
  realize stepSignature (fun _ p i =>
    letI : DecidableEq p.1 := p.2.1
    let S := p.2.2.2.2.1
    (S.numberedMachine i (alphabetIndex p.2.2.2.2.2)).map
      (fun (j, op) => (S.states[j.val], op))) (fun e => nomatch e)

private def erased : Realization stepSignature :=
  realize stepSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := stepSignature
  Law R := ∀ {Q : Type} [d : DecidableEq Q] {M : Source Alphabet Q}
    {start : Q} (S : LabelList M start) (i : Fin S.states.length) (a : Alphabet),
    R.readout () ⟨Q, d, M, start, S, a⟩ i =
      (M S.states[i.val] a).map (fun (q', op) =>
        (q', match op with
          | .move d => .move d
          | .write a => .write (alphabetIndex a)))

private def sampleMachine : Source Alphabet Bool :=
  fun q _ => if q then some (true, .write default) else none

private def sampleLabels : LabelList sampleMachine false where
  states := [false, true]
  starts := by simp
  closed := by
    intro q a q' s _ _
    cases q' <;> simp

private def first : Fin sampleLabels.states.length :=
  ⟨0, by
    change 0 < 2
    decide⟩

private def second : Fin sampleLabels.states.length :=
  ⟨1, by
    change 1 < 2
    decide⟩

private def sample : Parameters :=
  ⟨Bool, inferInstance, sampleMachine, false, sampleLabels, default⟩

private theorem rejected : ¬ arena.Law erased := by
  intro law
  have impossible := law sampleLabels second default
  change none = some (true, TM0.Stmt.write (alphabetIndex (default : Alphabet))) at impossible
  cases impossible

private theorem depends : ObservationalDependence stepSignature actual := by
  intro role
  cases role
  refine ⟨sample, first, second, ?_⟩
  change (sampleLabels.numberedMachine first (alphabetIndex default)).map
      (fun (j, op) => (sampleLabels.states[j.val], op)) ≠
    (sampleLabels.numberedMachine second (alphabetIndex default)).map
      (fun (j, op) => (sampleLabels.states[j.val], op))
  intro same
  have firstRow := LabelList.step_exactly sampleLabels first (default : Alphabet)
  have secondRow := LabelList.step_exactly sampleLabels second (default : Alphabet)
  have impossible : none = some (true, TM0.Stmt.write (alphabetIndex (default : Alphabet))) :=
    (firstRow.symm.trans same).trans secondRow
  cases impossible

def family : Registration arena (type_of% @LabelList.step_exactly) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@LabelList.step_exactly, erased, rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, ?_, rejected⟩
      · intro j h
        exact (h (Subsingleton.elim j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@LabelList.step_exactly) (Realization stepSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalNumbering.LabelList.step_exactly.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalNumbering.Step.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stepSignature (fun _ p i =>
    letI : DecidableEq p.1 := p.2.1
    let S := p.2.2.2.2.1
    (S.numberedMachine i (alphabetIndex p.2.2.2.2.2)).map
      (fun (j, op) => (S.states[j.val], op))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalNumbering
    definition := none
    coordinates := #[0, 2, 3, 4, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Step


namespace Start

open _root_.D5.S0.Computability.WordNetwork.BiTagTM0Ring (Source)

private abbrev Parameters :=
  Σ Q : Type, Σ _ : DecidableEq Q, Σ M : Source Alphabet Q, Σ start : Q,
    LabelList M start

private abbrev startSignature : Signature.{1, 0, 0, 0, 0} where
  Params := Parameters
  State p := Fin p.2.2.2.2.states.length
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization startSignature :=
  realize startSignature (fun _ p i => p.2.2.2.2.states.get i) (fun e => nomatch e)

private def replaced : Realization startSignature :=
  realize startSignature (fun _ p _ =>
    let S := p.2.2.2.2
    S.states.getLast (by
      intro empty
      have member := S.starts
      simp [empty] at member)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := startSignature
  Law R := ∀ {Q : Type} [d : DecidableEq Q] {M : Source Alphabet Q}
    {start : Q} (S : LabelList M start),
    R.readout () ⟨Q, d, M, start, S⟩ S.numberedStart = start

private def sample : Parameters :=
  ⟨Bool, inferInstance, Step.sampleMachine, false, Step.sampleLabels⟩

private theorem rejected : ¬ arena.Law replaced := by
  intro law
  have impossible := law Step.sampleLabels
  change true = false at impossible
  cases impossible

private theorem depends : ObservationalDependence startSignature actual := by
  intro role
  cases role
  refine ⟨sample, Step.first, Step.second, ?_⟩
  change false ≠ true
  decide

def family : Registration arena (type_of% @LabelList.starts_exactly) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@LabelList.starts_exactly, replaced, rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨replaced, ?_, ?_, rejected⟩
      · intro j h
        exact (h (Subsingleton.elim j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@LabelList.starts_exactly) (Realization startSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalNumbering.LabelList.starts_exactly.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalNumbering.Start.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize startSignature (fun _ p i => p.2.2.2.2.states.get i)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalNumbering
    definition := none
    coordinates := #[0, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Start

end

end Reg.D5.S0.Computability.WordNetwork.BiTagUniversalNumbering
