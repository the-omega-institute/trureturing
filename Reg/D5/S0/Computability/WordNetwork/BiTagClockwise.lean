import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S0.Computability.WordNetwork.BiTagClockwise

namespace Reg.D5.S0.Computability.WordNetwork.BiTagClockwise

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.BiTagClockwise
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev Parameters := Σ (q : Nat), Σ (n : Nat), Table q n

abbrev signature := Reg.Support.SingleDependentReadout.signature
  Parameters (fun p => Nat) (fun p => Config p.1 p.2.1 → Option (Config p.1 p.2.1))

def actual : Realization signature :=
  realize signature (fun _ p fuel c => runClockwise p.2.2 fuel c) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => none) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ {q n : Nat} {table : Table q n} {step : SourceStep q n},
    Rules table step → ∀ (fuel : Nat) (c : Config q n),
      runSource step fuel (encode table c) =
        (r.readout () ⟨q, ⟨n, table⟩⟩ fuel c).map haltWord ∧
      (runSource step fuel (encode table c)).bind decodeHalt =
        runClockwise table fuel c

private def singletonTable : Table 1 0 := fun _ a => .one a (terminal 0)

private def terminalConfig : Config 1 0 := ⟨terminal 0, 0, []⟩

private def fixtureStep : SourceStep 1 0 := fun p =>
  match p.beforeTag with
  | a :: pending =>
    .inr (word singletonTable p.tag pending (p.afterTag ++ [a]) (Or.inr (by simp)))
  | [] =>
    if p.tag = terminal 0 then .inl ([], terminal 0, p.afterTag)
    else
      match p.afterTag with
      | [] => .inl ([], p.tag, [])
      | a :: tail => .inr (emitted singletonTable tail (.one a (terminal 0)))

private theorem fixture_rules : Rules singletonTable fixtureStep := by
  constructor
  · intros
    rfl
  · intro state a tail
    have first : state = 0 := by
      apply Fin.ext
      have bound := state.isLt
      change state.val = 0
      omega
    subst state
    simp [fixtureStep, encode, word, Config.ring, singletonTable, terminal] <;> rfl
  · intro a tail
    simp [fixtureStep, encode, word, Config.ring] <;> rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have impossible : (some (haltWord terminalConfig) : Option (TagWord 1 2)) = none :=
    (law fixture_rules 1 terminalConfig).1
  cases impossible

private theorem actual_depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨(⟨1, ⟨0, singletonTable⟩⟩ : Parameters), 0, 1, ?_⟩
  intro same
  have pointwise := congrFun same terminalConfig
  have absent : runClockwise singletonTable 0 terminalConfig = none := by rw [runClockwise]
  have present : runClockwise singletonTable 1 terminalConfig = some terminalConfig := by
    rw [runClockwise] <;> rfl
  change runClockwise singletonTable 0 terminalConfig =
    runClockwise singletonTable 1 terminalConfig at pointwise
  rw [absent, present] at pointwise
  cases pointwise

def family : Registration arena
    (type_of% (@_root_.D5.S0.Computability.WordNetwork.BiTagClockwise.run_encode)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S0.Computability.WordNetwork.BiTagClockwise.run_encode,
    rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@_root_.D5.S0.Computability.WordNetwork.BiTagClockwise.run_encode)
      (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagClockwise.run_encode.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagClockwise.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p fuel c => runClockwise p.2.2 fuel c)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagClockwise
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Macro

abbrev Sizes := Σ _ : Nat, Nat

abbrev signature := Reg.Support.SingleDependentReadout.signature
  Sizes (fun p => SourceStep p.1 p.2)
  (fun p => Nat → BiTagInput.Input p.1 (p.2 + 2) → Option (BiTagInput.Input p.1 (p.2 + 2)))

def actual : Realization signature :=
  realize signature (fun _ _ step => continueFor step) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ _ => none) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ {q n : Nat} {table : Table q n} {step : SourceStep q n},
    Rules table step → ∀ (state : Fin (n + 1)) (head : Fin q) (tail : List (Fin q)),
      r.readout () ⟨q, n⟩ step (charge ⟨state.castSucc, head, tail⟩ (table state head))
        (encode table ⟨state.castSucc, head, tail⟩) =
        some (encode table (execute tail (table state head))) ∧
      charge ⟨state.castSucc, head, tail⟩ (table state head) =
        (execute tail (table state head)).ring.length + 1

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have impossible : (none : Option (BiTagInput.Input 1 2)) =
      some (encode singletonTable (execute [] (singletonTable 0 0))) :=
    (law fixture_rules 0 0 []).1
  cases impossible

private theorem actual_depends : ObservationalDependence signature actual := by
  intro _
  let stop : SourceStep 1 0 := fun p => .inl ([], p.tag, p.afterTag)
  refine ⟨(⟨1, 0⟩ : Sizes), fixtureStep, stop, ?_⟩
  intro same
  let initial := encode singletonTable ⟨(0 : Fin 1).castSucc, 0, []⟩
  have pointwise := congrFun (congrFun same 1) initial
  have continues : continueFor fixtureStep 1 initial =
      some (emitted singletonTable [] (singletonTable 0 0)) := by
    change continueFor fixtureStep 1 (encode singletonTable ⟨(0 : Fin 1).castSucc, 0, []⟩) = _
    rw [continueFor, fixture_rules.produce] <;> rfl
  change continueFor fixtureStep 1 initial = none at pointwise
  rw [continues] at pointwise
  cases pointwise

def family : Registration arena (type_of% (@macro_step)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@macro_step, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@macro_step) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagClockwise.macro_step.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagClockwise.Macro.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ step => continueFor step) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagClockwise
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Macro

end Reg.D5.S0.Computability.WordNetwork.BiTagClockwise
