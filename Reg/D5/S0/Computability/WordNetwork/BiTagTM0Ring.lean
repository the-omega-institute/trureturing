import D5.S0.Computability.WordNetwork.BiTagTM0Ring
import D5.S0.Computability.WordNetwork.BiTagSourceAdapter
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagTM0Ring

open Turing
open _root_.D5.S0.Computability.WordNetwork.BiTagTM0Ring
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

namespace Decode

private abbrev readoutSignature : Signature.{1, 0, 0, 0, 0} where
  Params := Type
  State Γ := List (Letter Γ)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ Γ := Option (TapeLists Γ)
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ ring => decodeOutput ring) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {Γ : Type} (t : TapeLists Γ), R.readout () Γ (haltedRing t) = some t

private def sample : TapeLists Unit := ⟨[], (), []⟩

private theorem rejected : ¬ arena.Law erased := by
  intro law
  have impossible : none = some sample := law sample
  cases impossible

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨Unit, [], haltedRing sample, ?_⟩
  change decodeOutput [] ≠ decodeOutput (haltedRing sample)
  rw [decode_halt]
  intro same
  change none = some sample at same
  cases same

def family : Registration arena (type_of% @decode_halt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decode_halt, erased, rejected⟩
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
    (@decode_halt) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagTM0Ring.decode_halt.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagTM0Ring.Decode.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ ring => decodeOutput ring)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagTM0Ring
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Decode

namespace Resume

private abbrev Parameters := Σ Γ : Type, Σ Q : Type, Σ _ : Γ, Σ _ : Source Γ Q, Nat

private abbrev readoutSignature : Signature.{1, 0, 0, 0, 0} where
  Params := Parameters
  State p := Ring p.1 p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Option (Ring p.1 p.2.1)
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p ring =>
    ticks p.2.2.1 p.2.2.2.1 p.2.2.2.2 ring) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {Γ Q : Type} (blank : Γ) (M : Source Γ Q) (q q' : Q) (t : TapeLists Γ)
    (s : TM0.Stmt Γ) (h : M q t.head = some (q', s)),
    ∃ n, 0 < n ∧ n ≤ 2 * (t.left.length + t.right.length + 3) + 1 ∧
      R.readout () ⟨Γ, Q, blank, M, n⟩ (sync q t) = some (sync q' (t.act blank s))

private def writeRule : Source Unit Unit := fun _ _ => some ((), .write ())

private theorem rejected : ¬ arena.Law erased := by
  intro law
  let tape : TapeLists Unit := ⟨[], (), []⟩
  obtain ⟨_, _, _, impossible⟩ := law () writeRule () () tape (.write ()) rfl
  cases impossible

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  let p : Parameters := ⟨Unit, Unit, (), writeRule, 0⟩
  let empty : Ring Unit Unit := (none, [])
  let scanning : Ring Unit Unit := (some (.scan ()), [])
  refine ⟨p, empty, scanning, ?_⟩
  intro same
  change some empty = some scanning at same
  have equalWorker := congrArg Prod.fst (Option.some.inj same)
  change none = some (Worker.scan () : Worker Unit Unit) at equalWorker
  cases equalWorker

def family : Registration arena (type_of% @resume_step_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@resume_step_budget, erased, rejected⟩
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
    (@resume_step_budget) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagTM0Ring.resume_step_budget.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagTM0Ring.Resume.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p ring =>
    ticks p.2.2.1 p.2.2.2.1 p.2.2.2.2 ring) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagTM0Ring
    definition := none
    coordinates := #[0, 1, 2, 3, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Resume


namespace TableReadout

open _root_.D5.S0.Computability.WordNetwork

private abbrev readoutSignature : Signature where
  Params := Σ _ : Nat, Nat
  State p := BiTagClockwise.Config (letters p.1) (controls p.1 p.2)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Option (TapeLists (Fin p.1))
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ c => decodeClockwise c) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private def haltRule : Source (Fin 1) (Fin 1) := fun _ _ => none

private def sample : TapeLists (Fin 1) := ⟨[], 0, []⟩

private theorem halts : Halts 0 haltRule 0 sample sample :=
  .here rfl

private theorem sample_run : ∃ fuel out,
    BiTagClockwise.runClockwise (table 0 haltRule) fuel (encodeConfig 0 sample) = some out ∧
      decodeClockwise out = some sample :=
  (table_halts_iff 0 haltRule 0 sample sample).mpr halts

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨_, out, _, decoded⟩ := sample_run
  refine ⟨⟨1, 1⟩, encodeConfig 0 sample, out, ?_⟩
  intro same
  change decodeClockwise (encodeConfig (0 : Fin 1) sample) = decodeClockwise out at same
  rw [decoded] at same
  have initial : decodeClockwise (encodeConfig (0 : Fin 1) sample) = none := rfl
  rw [initial] at same
  cases same

namespace Output

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {g k : Nat} (blank : Fin g) (M : Source (Fin g) (Fin k))
    (q : Fin k) (t : TapeLists (Fin g)) (fuel : Nat)
    (out : BiTagClockwise.Config (letters g) (controls g k)),
    BiTagClockwise.runClockwise (table blank M) fuel (encodeConfig q t) = some out →
      ∃ u, Halts blank M q t u ∧ R.readout () ⟨g, k⟩ out = some u

private theorem rejected : ¬ arena.Law erased := by
  intro law
  obtain ⟨fuel, out, run, _⟩ := sample_run
  obtain ⟨u, _, impossible⟩ := law 0 haltRule 0 sample fuel out run
  cases impossible

def family : Registration arena (type_of% @table_halt_output) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@table_halt_output, erased, rejected⟩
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
    (@table_halt_output) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagTM0Ring.table_halt_output.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagTM0Ring.TableReadout.Output.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ c => decodeClockwise c)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagTM0Ring
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Output

namespace Equivalence

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {g k : Nat} (blank : Fin g) (M : Source (Fin g) (Fin k))
    (q : Fin k) (t u : TapeLists (Fin g)),
    (∃ fuel out, BiTagClockwise.runClockwise (table blank M) fuel (encodeConfig q t) = some out ∧
      R.readout () ⟨g, k⟩ out = some u) ↔ Halts blank M q t u

private theorem rejected : ¬ arena.Law erased := by
  intro law
  obtain ⟨fuel, out, _, impossible⟩ := (law 0 haltRule 0 sample sample).mpr halts
  cases impossible

def family : Registration arena (type_of% @table_halts_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@table_halts_iff, erased, rejected⟩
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
    (@table_halts_iff) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagTM0Ring.table_halts_iff.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagTM0Ring.TableReadout.Equivalence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ c => decodeClockwise c)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagTM0Ring
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Equivalence

namespace Budget

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {g k : Nat} (blank : Fin g) (M : Source (Fin g) (Fin k))
    (steps : Nat) (q : Fin k) (t u : TapeLists (Fin g)),
    NativeHalt blank M steps q t u →
    let turns := steps * (2 * (t.cells + steps + 2) + 1) + 1
    ∃ fuel out, fuel ≤ turns * (t.cells + turns + 4) + 1 ∧
      BiTagClockwise.runClockwise (table blank M) fuel (encodeConfig q t) = some out ∧
      R.readout () ⟨g, k⟩ out = some u

private theorem rejected : ¬ arena.Law erased := by
  intro law
  have zero : NativeHalt (0 : Fin 1) haltRule 0 0 sample sample := ⟨rfl, rfl⟩
  obtain ⟨fuel, out, _, _, impossible⟩ := law 0 haltRule 0 0 sample sample zero
  cases impossible

def family : Registration arena (type_of% @table_halt_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@table_halt_budget, erased, rejected⟩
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
    (@table_halt_budget) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagTM0Ring.table_halt_budget.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagTM0Ring.TableReadout.Budget.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ c => decodeClockwise c)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagTM0Ring
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Budget

end TableReadout


namespace SourceEvaluation

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.BiTagSourceAdapter (source_rules)
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

private abbrev Parameters :=
  Σ g : Nat, Σ k : Nat, Σ _ : Inhabited (Fin g), Σ _ : Inhabited (Fin k),
    Source (Fin g) (Fin k)

private abbrev readoutSignature : Signature :=
  signature Parameters (fun p => List (Fin p.1)) (fun p =>
    letI : Inhabited (Fin p.1) := p.2.2.1
    Part (ListBlank (Fin p.1)))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p input =>
    letI : Inhabited (Fin p.1) := p.2.2.1
    letI : Inhabited (Fin p.2.1) := p.2.2.2.1
    TM0.eval p.2.2.2.2 input) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => Part.none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {g k : Nat} [ig : Inhabited (Fin g)] [ik : Inhabited (Fin k)]
    (M : Source (Fin g) (Fin k)) (input : List (Fin g)) (right : ListBlank (Fin g))
    {step : BiTagClockwise.SourceStep (letters g) (controls g k)}
    (rules : BiTagClockwise.Rules (table default M) step),
    right ∈ R.readout () ⟨g, k, ig, ik, M⟩ input ↔ ∃ fuel t,
      ((BiTagClockwise.runSource step fuel
          (BiTagClockwise.encode (table default M) (load default default input))).bind
        BiTagClockwise.decodeHalt).bind decodeClockwise = some t ∧
      right = ListBlank.mk (t.head :: t.right)

private def sampleMachine : Source (Fin 2) (Fin 1) := fun _ _ => none

private theorem sample_value (a : Fin 2) :
    ListBlank.mk [a] ∈ TM0.eval sampleMachine [a] := by
  let initial : TM0.Cfg (Fin 2) (Fin 1) := TM0.init [a]
  change ListBlank.mk [a] ∈ (StateTransition.eval (TM0.step sampleMachine) initial).map
    (fun c => c.Tape.right₀)
  apply (Part.mem_map_iff _).mpr
  refine ⟨initial, StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.refl, rfl⟩, ?_⟩
  exact Turing.Tape.mk'_right₀ (ListBlank.mk []) (ListBlank.mk [a])

private theorem rejected : ¬ arena.Law erased := by
  intro law
  have rules := source_rules (table (default : Fin 2) sampleMachine)
  have observed := (source_eval_iff sampleMachine [0] (ListBlank.mk [0]) rules).mp
    (sample_value 0)
  have impossible := (law sampleMachine [0] (ListBlank.mk [0]) rules).mpr observed
  change ListBlank.mk [0] ∈ (Part.none : Part (ListBlank (Fin 2))) at impossible
  cases impossible with
  | intro h _ => exact h.elim

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  let parameters : Parameters := ⟨2, 1, inferInstance, inferInstance, sampleMachine⟩
  refine ⟨parameters, [0], [1], ?_⟩
  intro same
  change TM0.eval sampleMachine [0] = TM0.eval sampleMachine [1] at same
  have first := sample_value 0
  rw [same] at first
  have impossible := congrArg ListBlank.head (Part.mem_unique first (sample_value 1))
  change (0 : Fin 2) = 1 at impossible
  cases impossible

def family : Registration arena (type_of% @source_eval_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@source_eval_iff, erased, rejected⟩
  sensitivity := sensitivity arena.Law actual erased rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@source_eval_iff) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagTM0Ring.source_eval_iff.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagTM0Ring.SourceEvaluation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p input =>
    letI : Inhabited (Fin p.1) := p.2.2.1
    letI : Inhabited (Fin p.2.1) := p.2.2.2.1
    TM0.eval p.2.2.2.2 input) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagTM0Ring
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SourceEvaluation

end

end Reg.D5.S0.Computability.WordNetwork.BiTagTM0Ring
