import D5.S0.Computability.NandEvalMerge.Kernel
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Information registrations for the NAND evaluation-merge kernel theorems. -/

set_option autoImplicit false

noncomputable section
namespace Reg.D5.S0.Computability.NandEvalMerge.Kernel
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S0.Computability.NandEvalMerge.Kernel

/-! The conflict-mask step, read at a fixed state as a function of the step. -/

private abbrev monoSignature := Reg.Support.SingleDependentReadout.signature State
  (fun _ => Step) (fun _ => Option State)
private abbrev monoArena : Arena where
  signature := monoSignature
  Law r := ∀ (s : State) (t : Step) (s' : State),
    step true s t = some s' → r.readout () s t = some s'
private def monoActual : Realization monoSignature :=
  realize monoSignature (fun _ s t => step false s t) (fun e => nomatch e)
private def monoErased : Realization monoSignature :=
  realize monoSignature (fun _ _ _ => none) (fun e => nomatch e)
private theorem mono_erased_fails : ¬ monoArena.Law monoErased := by
  intro h
  have := h (State.init 0) (.posit 0 0) _ rfl
  cases this
private theorem mono_dependence : ObservationalDependence monoSignature monoActual := by
  intro role
  refine ⟨State.init 0, .posit 0 0, .posit 5 5, ?_⟩
  change step false (State.init 0) (.posit 0 0) ≠ step false (State.init 0) (.posit 5 5)
  intro h
  exact absurd (congrArg Option.isSome h) (by decide)

def monoSource : Registration monoArena (type_of% (@step_mono)) where
  actual := monoActual
  bridge := Iff.rfl
  variation := ⟨@step_mono, monoErased, mono_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity monoArena.Law monoActual monoErased
    mono_erased_fails
  dependence := mono_dependence

def monoRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@step_mono) (Realization monoSignature) Unit Unit where
  unitName := `D5.S0.Computability.NandEvalMerge.Kernel.step_mono.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.Kernel.monoSource
  realizationSource := none
  generated := false
  arena := .source ⟨monoArena⟩
  objectArena := .source ⟨monoArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source monoArena ⟨monoSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize monoSignature (fun _ s t => step false s t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.NandEvalMerge.Kernel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The initial table, read as a function of the number of inputs. -/

private abbrev initSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Nat) (fun _ => State)
private abbrev initArena : Arena where
  signature := initSignature
  Law r := ∀ n : Nat, WF (r.readout () () n)
private def initActual : Realization initSignature :=
  realize initSignature (fun _ _ n => State.init n) (fun e => nomatch e)
private def emptyState : State := { size := 0, defs := .leaf, parent := .leaf }
private def initErased : Realization initSignature :=
  realize initSignature (fun _ _ _ => emptyState) (fun e => nomatch e)
private theorem init_erased_fails : ¬ initArena.Law initErased := by
  intro h
  have := (h 0).two
  simp [initErased, realize, emptyState] at this
private theorem init_dependence : ObservationalDependence initSignature initActual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change State.init 0 ≠ State.init 1
  intro h
  exact absurd (congrArg State.size h) (by decide)

def initSource : Registration initArena (type_of% (@wf_init)) where
  actual := initActual
  bridge := Iff.rfl
  variation := ⟨@wf_init, initErased, init_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity initArena.Law initActual initErased
    init_erased_fails
  dependence := init_dependence

def initRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@wf_init) (Realization initSignature) Unit Unit where
  unitName := `D5.S0.Computability.NandEvalMerge.Kernel.wf_init.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.Kernel.initSource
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
    owner := `D5.S0.Computability.NandEvalMerge.Kernel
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

/-! The value of a gate wire, read at a fixed state and assignment as a function of the
wire. -/

private abbrev semSignature := Reg.Support.SingleDependentReadout.signature
  ((_ : State) × (Nat → Bool)) (fun _ => Nat) (fun _ => Bool)
private abbrev semArena : Arena where
  signature := semSignature
  Law r := ∀ {s : State}, WF s → ∀ (env : Nat → Bool),
    s.sem env 0 = false ∧ s.sem env 1 = true ∧
    (∀ w i, s.defs.get w = some (.input i) → s.sem env w = env i) ∧
    (∀ g a b, s.defs.get g = some (.nand a b) →
      r.readout () ⟨s, env⟩ g = !(s.sem env a && s.sem env b))
private def semActual : Realization semSignature :=
  realize semSignature (fun _ p g => p.1.sem p.2 g) (fun e => nomatch e)
private def semErased : Realization semSignature :=
  realize semSignature (fun _ _ _ => false) (fun e => nomatch e)
private theorem sem_erased_fails : ¬ semArena.Law semErased := by
  intro h
  obtain ⟨s, hr⟩ : ∃ s, run true (State.init 0) [.posit 0 0] = some s := ⟨_, rfl⟩
  have hs := (run_sound true [.posit 0 0] (wf_init 0) hr).1
  have hg : s.defs.get 2 = some (.nand 0 0) := by
    simp only [run, step, State.positNand] at hr
    cases hr
    rfl
  have h0 := (sem_spec hs (fun _ => false)).1
  have := (h hs (fun _ => false)).2.2.2 2 0 0 hg
  rw [h0] at this
  cases this
private def semProbe : State := { size := 1, defs := Tree.leaf.set 0 (.input 0), parent := .leaf }
private theorem sem_dependence : ObservationalDependence semSignature semActual := by
  intro role
  refine ⟨⟨semProbe, fun i => decide (i = 0)⟩, 0, 1, ?_⟩
  change semProbe.sem (fun i => decide (i = 0)) 0 ≠ semProbe.sem (fun i => decide (i = 0)) 1
  decide

def semSource : Registration semArena (type_of% (@sem_spec)) where
  actual := semActual
  bridge := Iff.rfl
  variation := ⟨@sem_spec, semErased, sem_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity semArena.Law semActual semErased
    sem_erased_fails
  dependence := sem_dependence

def semRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sem_spec) (Realization semSignature) Unit Unit where
  unitName := `D5.S0.Computability.NandEvalMerge.Kernel.sem_spec.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.Kernel.semSource
  realizationSource := none
  generated := false
  arena := .source ⟨semArena⟩
  objectArena := .source ⟨semArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source semArena ⟨semSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize semSignature (fun _ p g => p.1.sem p.2 g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.NandEvalMerge.Kernel
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 3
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
  Law r := ∀ (strict : Bool) (steps : List Step) {s s' : State}, WF s →
    r.readout () ⟨strict, steps⟩ s = some s' →
    WF s' ∧ ∀ u v, s'.find u = s'.find v → ∀ env, s'.sem env u = s'.sem env v
private def runActual : Realization runSignature :=
  realize runSignature (fun _ p s => run p.1 s p.2) (fun e => nomatch e)
private def runErased : Realization runSignature :=
  realize runSignature (fun _ _ _ => some emptyState) (fun e => nomatch e)
private theorem run_erased_fails : ¬ runArena.Law runErased := by
  intro h
  have := (h true [] (wf_init 0) rfl).1.two
  simp [emptyState] at this
private theorem run_dependence : ObservationalDependence runSignature runActual := by
  intro role
  refine ⟨⟨true, []⟩, State.init 0, State.init 1, ?_⟩
  change run true (State.init 0) [] ≠ run true (State.init 1) []
  intro h
  exact absurd (congrArg (Option.map State.size) h) (by decide)

def runSource : Registration runArena (type_of% (@run_sound)) where
  actual := runActual
  bridge := Iff.rfl
  variation := ⟨@run_sound, runErased, run_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity runArena.Law runActual runErased
    run_erased_fails
  dependence := run_dependence

def runRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@run_sound) (Realization runSignature) Unit Unit where
  unitName := `D5.S0.Computability.NandEvalMerge.Kernel.run_sound.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.Kernel.runSource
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
    owner := `D5.S0.Computability.NandEvalMerge.Kernel
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The conflict-mask call, read at a fixed state, pair list and cut as a function of the
cone. -/

private abbrev agreeSignature := Reg.Support.SingleDependentReadout.signature
  ((_ : State) × (_ : List (Nat × Nat)) × List Nat) (fun _ => List Nat) (fun _ => Option State)
private abbrev agreeArena : Arena where
  signature := agreeSignature
  Law r := ∀ {s : State}, WF s → ∀ (pairs : List (Nat × Nat)) (cut cone : List Nat),
    (∀ β : Fin cut.length → Bool, ∃ env, ∀ j : Fin cut.length, s.sem env cut[j] = β j) →
    s.evalMerge true pairs cut cone = r.readout () ⟨s, pairs, cut⟩ cone
private def agreeActual : Realization agreeSignature :=
  realize agreeSignature (fun _ p cone => p.1.evalMerge false p.2.1 p.2.2 cone) (fun e => nomatch e)
private def agreeErased : Realization agreeSignature :=
  realize agreeSignature (fun _ _ _ => none) (fun e => nomatch e)
private theorem agree_erased_fails : ¬ agreeArena.Law agreeErased := by
  intro h
  have := h (wf_init 1) [] [2] [] (fun β => ⟨fun _ => β ⟨0, by decide⟩, fun j => by
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.2; change j.val < 1 at this; change j.val = 0; omega)
    subst hj
    change (State.init 1).sem (fun _ => β ⟨0, by decide⟩) 2 = β ⟨0, by decide⟩
    generalize β ⟨0, by decide⟩ = b
    cases b <;> rfl⟩)
  exact absurd (congrArg Option.isSome this) (by decide)
private theorem agree_dependence : ObservationalDependence agreeSignature agreeActual := by
  intro role
  refine ⟨⟨State.init 1, [], [2]⟩, [], [5], ?_⟩
  change (State.init 1).evalMerge false [] [2] [] ≠ (State.init 1).evalMerge false [] [2] [5]
  intro h
  exact absurd (congrArg Option.isSome h) (by decide)

def agreeSource : Registration agreeArena (type_of% (@evalMerge_agree)) where
  actual := agreeActual
  bridge := Iff.rfl
  variation := ⟨@evalMerge_agree, agreeErased, agree_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity agreeArena.Law agreeActual
    agreeErased agree_erased_fails
  dependence := agree_dependence

def agreeRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@evalMerge_agree) (Realization agreeSignature) Unit Unit where
  unitName := `D5.S0.Computability.NandEvalMerge.Kernel.evalMerge_agree.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.Kernel.agreeSource
  realizationSource := none
  generated := false
  arena := .source ⟨agreeArena⟩
  objectArena := .source ⟨agreeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source agreeArena ⟨agreeSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize agreeSignature (fun _ p cone => p.1.evalMerge false p.2.1 p.2.2 cone)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.NandEvalMerge.Kernel
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.NandEvalMerge.Kernel
