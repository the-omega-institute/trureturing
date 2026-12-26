import D5.S0.Computability.NandEvalMerge.CutWidth
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Information registrations for the cut-width theorems. -/

set_option autoImplicit false

noncomputable section
namespace Reg.D5.S0.Computability.NandEvalMerge.CutWidth
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S0.Computability.NandEvalMerge.Kernel
open _root_.D5.S0.Computability.NandEvalMerge.CutWidth

/-- A table whose parent link joins the constants. -/
private def joined : State :=
  { size := 2, defs := (State.init 0).defs, parent := (Tree.leaf.set 0 0).set 1 0 }
private theorem joined_not_msound : ¬ MSound joined := by
  intro h
  have := h 1 0 rfl (fun _ => 0)
  revert this
  decide

/-! The initial table, read as a function of the number of inputs. -/

private abbrev initSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Nat) (fun _ => State)
private abbrev initArena : Arena where
  signature := initSignature
  Law r := ∀ n : Nat, MSound (r.readout () () n)
private def initActual : Realization initSignature :=
  realize initSignature (fun _ _ n => State.init n) (fun e => nomatch e)
private def initErased : Realization initSignature :=
  realize initSignature (fun _ _ _ => joined) (fun e => nomatch e)
private theorem init_erased_fails : ¬ initArena.Law initErased :=
  fun h => joined_not_msound (h 0)
private theorem init_dependence : ObservationalDependence initSignature initActual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change State.init 0 ≠ State.init 1
  intro h
  exact absurd (congrArg State.size h) (by decide)

def initSource : Registration initArena (type_of% (@msound_init)) where
  actual := initActual
  bridge := Iff.rfl
  variation := ⟨@msound_init, initErased, init_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity initArena.Law initActual initErased
    init_erased_fails
  dependence := init_dependence

def initRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@msound_init) (Realization initSignature) Unit Unit where
  unitName := `D5.S0.Computability.NandEvalMerge.CutWidth.msound_init.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.CutWidth.initSource
  realizationSource := none
  generated := false
  arena := .source ⟨initArena⟩
  objectArena := .source ⟨initArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source initArena ⟨initSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize initSignature (fun _ _ n => State.init n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.NandEvalMerge.CutWidth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! A certificate run, read for a fixed rule and certificate as a function of the start. -/

private abbrev runSignature := Reg.Support.SingleDependentReadout.signature
  ((_ : Bool) × List Step) (fun _ => State) (fun _ => Option State)
private abbrev runArena : Arena where
  signature := runSignature
  Law r := ∀ (strict : Bool) (steps : List Step) {s s' : State}, WF s → MSound s →
    (∀ t ∈ steps, cutBound 2 t) → r.readout () ⟨strict, steps⟩ s = some s' →
    MSound s' ∧ (∀ u v, s'.find u = s'.find v → ∀ env, semM s' env u = semM s' env v) ∧
      ∀ w, w < s.size → ∀ env, semM s' env w = semM s env w
private def runActual : Realization runSignature :=
  realize runSignature (fun _ p s => run p.1 s p.2) (fun e => nomatch e)
private def runErased : Realization runSignature :=
  realize runSignature (fun _ _ _ => some joined) (fun e => nomatch e)
private theorem run_erased_fails : ¬ runArena.Law runErased := by
  intro h
  exact joined_not_msound
    (h true [] (wf_init 0) (msound_init 0) (fun _ ht => by simp at ht) rfl).1
private theorem run_dependence : ObservationalDependence runSignature runActual := by
  intro role
  refine ⟨⟨true, []⟩, State.init 0, State.init 1, ?_⟩
  change run true (State.init 0) [] ≠ run true (State.init 1) []
  intro h
  exact absurd (congrArg (Option.map State.size) h) (by decide)

def runSource : Registration runArena (type_of% (@run_sound_M)) where
  actual := runActual
  bridge := Iff.rfl
  variation := ⟨@run_sound_M, runErased, run_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity runArena.Law runActual runErased
    run_erased_fails
  dependence := run_dependence

def runRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@run_sound_M) (Realization runSignature) Unit Unit where
  unitName := `D5.S0.Computability.NandEvalMerge.CutWidth.run_sound_M.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.CutWidth.runSource
  realizationSource := none
  generated := false
  arena := .source ⟨runArena⟩
  objectArena := .source ⟨runArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source runArena ⟨runSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize runSignature (fun _ p s => run p.1 s p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.NandEvalMerge.CutWidth
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! A run after the netlist, read for a fixed rule as a function of the continuation. -/

/-- A table whose parent link joins wire `9` to wire `16`. -/
private def linked : State := { size := 17, defs := .leaf, parent := Tree.leaf.set 9 16 }

private abbrev sepSignature := Reg.Support.SingleDependentReadout.signature Bool
  (fun _ => List Step) (fun _ => Option State)
private abbrev sepArena : Arena where
  signature := sepSignature
  Law r := ∀ (strict : Bool) (steps : List Step) (s' : State),
    (∀ t ∈ steps, cutBound 2 t) → r.readout () strict steps = some s' →
    s'.find 9 ≠ s'.find 16 ∧ s'.find 24 ≠ s'.find 1
private def sepActual : Realization sepSignature :=
  realize sepSignature (fun _ strict steps => run strict (State.init 3) (netlist ++ steps))
    (fun e => nomatch e)
private def sepErased : Realization sepSignature :=
  realize sepSignature (fun _ _ _ => some linked) (fun e => nomatch e)
private theorem sep_erased_fails : ¬ sepArena.Law sepErased := by
  intro h
  exact (h true [] linked (fun _ ht => by simp at ht) rfl).1 (by decide)
private theorem sep_dependence : ObservationalDependence sepSignature sepActual := by
  intro role
  cases role
  refine ⟨true, [], [.posit 100 100], ?_⟩
  intro h
  exact absurd (congrArg Option.isSome h) (by decide +kernel)

-- Keep elaboration from evaluating the concrete netlist while it checks the bridge.
attribute [local irreducible] netlist in
def sepSource : Registration sepArena (type_of% (@netlist_separated)) where
  actual := sepActual
  bridge := Iff.rfl
  variation := ⟨@netlist_separated, sepErased, sep_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity sepArena.Law sepActual sepErased
    sep_erased_fails
  dependence := sep_dependence

def sepRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@netlist_separated) (Realization sepSignature) Unit Unit where
  unitName := `D5.S0.Computability.NandEvalMerge.CutWidth.netlist_separated.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.CutWidth.sepSource
  realizationSource := none
  generated := false
  arena := .source ⟨sepArena⟩
  objectArena := .source ⟨sepArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sepArena ⟨sepSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sepSignature
    (fun _ strict steps => run strict (State.init 3) (netlist ++ steps)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.NandEvalMerge.CutWidth
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.NandEvalMerge.CutWidth
