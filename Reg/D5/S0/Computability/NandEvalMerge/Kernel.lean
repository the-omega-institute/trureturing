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


/-! The trie write, read at a fixed type, trie and index as a function of the written
value. -/

private abbrev setSignature : Signature where
  Params := (α : Type) × (_ : Tree α) × Nat
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Tree p.1
  Anchor := Empty
  finiteAnchor := inferInstance
private abbrev setArena : Arena where
  signature := setSignature
  Law r := ∀ {α : Type} (t : Tree α) (i j : Nat) (x : α),
    (r.readout () ⟨α, t, i⟩ x).get j = if i = j then some x else t.get j
private def setActual : Realization setSignature :=
  realize setSignature (fun _ p x => p.2.1.set p.2.2 x) (fun e => nomatch e)
private def setErased : Realization setSignature :=
  realize setSignature (fun _ p _ => p.2.1) (fun e => nomatch e)
private theorem set_erased_fails : ¬ setArena.Law setErased := by
  intro h
  have := h (α := Bool) Tree.leaf 0 0 true
  revert this
  decide
private theorem set_dependence : ObservationalDependence setSignature setActual := by
  intro role
  cases role
  refine ⟨⟨Bool, Tree.leaf, 0⟩, true, false, ?_⟩
  intro h
  have := congrArg (fun t : Tree Bool => t.get 0) h
  revert this
  decide

def setSource : Registration setArena (type_of% (@get_set)) where
  actual := setActual
  bridge := Iff.rfl
  variation := ⟨@get_set, setErased, set_erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨setErased, ?_, rfl, set_erased_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := set_dependence

def setRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@get_set) (Realization setSignature) Unit Unit where
  unitName := `D5.S0.Computability.NandEvalMerge.Kernel.get_set.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.Kernel.setSource
  realizationSource := none
  generated := false
  arena := .source ⟨setArena⟩
  objectArena := .source ⟨setArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source setArena ⟨setSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature (fun _ p x => p.2.1.set p.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.NandEvalMerge.Kernel
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The truth-table row, read at a fixed valuation as a function of the key list. -/

private abbrev rowSignature := Reg.Support.SingleDependentReadout.signature (Nat → Bool)
  (fun _ => List Nat) (fun _ => Nat)
private abbrev rowArena : Arena where
  signature := rowSignature
  Law r := ∀ (S : Nat → Bool) (rs : List Nat), rs.length ≤ 6 →
    r.readout () S rs < @HPow.hPow Nat Nat Nat (@instHPow Nat Nat instPowNat) 2 rs.length ∧
      (∀ (k : Nat) (hk : k < rs.length), (basis k).getLsbD (r.readout () S rs) = S rs[k]) ∧
      ∀ m, m < @HPow.hPow Nat Nat Nat (@instHPow Nat Nat instPowNat) 2 rs.length →
        (∀ (k : Nat) (hk : k < rs.length), (basis k).getLsbD m = S rs[k]) → m = r.readout () S rs
private def rowActual : Realization rowSignature :=
  realize rowSignature (fun _ S rs => mval S rs) (fun e => nomatch e)
private def rowErased : Realization rowSignature :=
  realize rowSignature (fun _ _ _ => 0) (fun e => nomatch e)
private theorem row_erased_fails : ¬ rowArena.Law rowErased := by
  intro h
  have := (h (fun _ => true) [0] (by decide)).2.1 0 (by decide)
  revert this
  decide
private theorem row_dependence : ObservationalDependence rowSignature rowActual := by
  intro role
  cases role
  refine ⟨fun _ => true, [], [0], ?_⟩
  change mval (fun _ => true) [] ≠ mval (fun _ => true) [0]
  decide

def rowSource : Registration rowArena (type_of% (@mval_spec)) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@mval_spec, rowErased, row_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity rowArena.Law rowActual rowErased
    row_erased_fails
  dependence := row_dependence

def rowRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mval_spec) (Realization rowSignature) Unit Unit where
  unitName := `D5.S0.Computability.NandEvalMerge.Kernel.mval_spec.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.Kernel.rowSource
  realizationSource := none
  generated := false
  arena := .source ⟨rowArena⟩
  objectArena := .source ⟨rowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rowArena ⟨rowSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature (fun _ S rs => mval S rs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.NandEvalMerge.Kernel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The seeded cone evaluation, read at a fixed state, rule and cut as a function of the
cone. -/

private abbrev invSignature := Reg.Support.SingleDependentReadout.signature
  ((_ : State) × (_ : Bool) × List Nat) (fun _ => List Nat) (fun _ => Option (Tree Word × Word))
private abbrev invArena : Arena where
  signature := invSignature
  Law r := ∀ {s : State} {strict : Bool} {cut cone : List Nat} {σ : Tree Word} {d : Word}
    (Q : Nat → Word → Prop) (L : Nat → Prop),
    Q (s.find 0) 0#64 → Q (s.find 1) (BitVec.allOnes 64) →
    (∀ (k : Nat) (hk : k < cut.length), Q (s.find cut[k]) (basis k)) →
    (∀ g ∈ cone, ∀ a b wa wb, s.defs.get g = some (.nand a b) →
      Q (s.find a) wa → Q (s.find b) wb → Q (s.find g) (~~~(wa &&& wb))) →
    (∀ x w w', Q x w → Q x w' → ∀ m, L m → w.getLsbD m = w'.getLsbD m) →
    r.readout () ⟨s, strict, cut⟩ cone = some (σ, d) →
    (∀ x w, σ.get x = some w → Q x w) ∧ ∀ m, L m → d.getLsbD m = false
private def invActual : Realization invSignature :=
  realize invSignature (fun _ p cone => evalCone p.1 p.2.1 cone (seed (p.2.2.map p.1.find) 0
    ((Tree.leaf.set (p.1.find 0) 0#64).set (p.1.find 1) (BitVec.allOnes 64))) 0#64)
    (fun e => nomatch e)
private def onesTable : Tree Word := Tree.leaf.set 0 (BitVec.allOnes 64)
private def invErased : Realization invSignature :=
  realize invSignature (fun _ _ _ => some (onesTable, 0#64)) (fun e => nomatch e)
private theorem inv_erased_fails : ¬ invArena.Law invErased := by
  intro h
  have := (@h (State.init 0) true [] [] onesTable 0#64 (fun x w => x = 0 → w = 0#64)
    (fun _ => False) (fun _ => rfl) (fun e => absurd e (by decide)) (fun _ hk => by simp at hk)
    (fun _ hg => by simp at hg) (fun _ _ _ _ _ _ hm => hm.elim) rfl).1 0 _ rfl rfl
  revert this
  decide
private theorem inv_dependence : ObservationalDependence invSignature invActual := by
  intro role
  cases role
  refine ⟨⟨State.init 0, true, []⟩, [], [5], ?_⟩
  intro h
  exact absurd (congrArg Option.isSome h) (by decide)

def invSource : Registration invArena (type_of% (@seeded_cone_invariant)) where
  actual := invActual
  bridge := Iff.rfl
  variation := ⟨@seeded_cone_invariant, invErased, inv_erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity invArena.Law invActual
    invErased inv_erased_fails
  dependence := inv_dependence

def invRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@seeded_cone_invariant) (Realization invSignature) Unit Unit where
  unitName :=
    `D5.S0.Computability.NandEvalMerge.Kernel.seeded_cone_invariant.__information_unit
  realizationName := `Reg.D5.S0.Computability.NandEvalMerge.Kernel.invSource
  realizationSource := none
  generated := false
  arena := .source ⟨invArena⟩
  objectArena := .source ⟨invArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source invArena ⟨invSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize invSignature (fun _ p cone => evalCone p.1 p.2.1 cone
    (seed (p.2.2.map p.1.find) 0
      ((Tree.leaf.set (p.1.find 0) 0#64).set (p.1.find 1) (BitVec.allOnes 64))) 0#64)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.NandEvalMerge.Kernel
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.NandEvalMerge.Kernel
