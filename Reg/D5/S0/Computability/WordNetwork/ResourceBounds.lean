import D5.S0.Computability.WordNetwork.ResourceBounds
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.ResourceBounds

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.ResourceBounds
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private def halter : Program 1 :=
  ⟨by decide, 0, Vector.replicate 1 (Vector.replicate 4 (.halt true))⟩

namespace Trace

private abbrev Params := Σ states : Nat, Program states × Config

private abbrev port : Signature :=
  signature Params (fun _ => Nat) (fun _ => Option (Fault ⊕ (Bool × Tape)))

private def actual : Realization port :=
  realize port (fun _ param fuel => run param.2.1 fuel param.2.2) (fun e => nomatch e)

private def exhausted : Realization port :=
  realize port (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := port
  Law O := ∀ {states : Nat} (p : Program states) (fuel : Nat) (start : Config),
    start.Valid states → ∀ (answer : Bool) (out : Tape),
    run p fuel start = some (.inr (answer, out)) →
    ∃ writes last, Advances p writes start last ∧ tick p last = .halt answer out ∧
      (∀ budget, O.readout () ⟨states, p, start⟩ budget =
        if writes < budget then some (.inr (answer, out)) else none) ∧
      out.size ≤ start.tape.size + writes +
        (if start.tape.size = 0 ∧ writes ≠ 0 then 1 else 0) ∧
      ∀ k mid, Advances p k start mid → k ≤ writes ∧ mid.tape.size ≤ out.size

private theorem exhausted_fails : ¬ arena.Law exhausted := by
  intro law
  let start := initial halter []
  obtain ⟨writes, _, _, _, profile, _, _⟩ :=
    law halter 1 start (initial_valid halter []).1 true start.tape rfl
  have h := profile (writes + 1)
  rw [ite_eq_left (Nat.lt_succ_self writes)] at h
  cases h

private theorem depends : ObservationalDependence port actual := by
  intro role
  cases role
  refine ⟨⟨1, halter, initial halter []⟩, 0, 1, ?_⟩
  intro h
  change none = some (Sum.inr (α := Fault) (true, (⟨[], []⟩ : Tape))) at h
  cases h

def family : Registration arena (type_of% @halt_cost) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@halt_cost, exhausted, exhausted_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted exhausted_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@halt_cost) (Realization port) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.ResourceBounds.halt_cost.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.ResourceBounds.Trace.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize port (fun _ param fuel => run param.2.1 fuel param.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.ResourceBounds
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Trace

namespace Loaded

private abbrev Params := Nat × Nat

private abbrev port : Signature := signature Params (fun param => BiTagInput.Input param.1 param.2)
  (fun _ => Nat)

private def actual : Realization port :=
  realize port (fun _ _ p => (encodeConfig biTagReference (by decide) (BiTagInput.load p)).tape.left.length)
    (fun e => nomatch e)

private def noLoad : Realization port :=
  realize port (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := port
  Law O := ∀ {q h : Nat} (p : BiTagInput.Input q h),
    (12 * q) * q * (h - 1) ≤ O.readout () (q, h) p

private def oneRule : BiTagInput.Input 1 2 :=
  ⟨fun _ _ => .one 0 1, [], 0, [0], Or.inr (by decide), 0⟩

private theorem noLoad_fails : ¬ arena.Law noLoad := by
  intro law
  have h := law oneRule
  change 12 ≤ 0 at h
  omega

private theorem depends : ObservationalDependence port actual := by
  intro role
  cases role
  refine ⟨(1, 2), oneRule, { oneRule with spacerBlocks := 1 }, ?_⟩
  intro h
  simp only [actual, realize, encodeConfig, encodeTape, BiTagInput.load,
    List.length_map, List.length_reverse, List.length_append, List.length_replicate] at h
  change (BiTagInput.productionTape oneRule).length + 0 =
    (BiTagInput.productionTape oneRule).length + 2 at h
  omega

def family : Registration arena (type_of% @load_program_cells) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@load_program_cells, noLoad, noLoad_fails⟩
  sensitivity := sensitivity arena.Law actual noLoad noLoad_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@load_program_cells) (Realization port) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.ResourceBounds.load_program_cells.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.ResourceBounds.Loaded.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize port
    (fun _ _ p => (encodeConfig biTagReference (by decide) (BiTagInput.load p)).tape.left.length)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.ResourceBounds
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Loaded

namespace LengthBatch

private abbrev Params := Σ states : Nat, Program states × (List Bool → Config) × Nat

private abbrev port : Signature := signature Params (fun _ => List Bool) (fun _ => Bool)

private def actual : Realization port :=
  realize port (fun _ param bits => halted (run param.2.1 param.2.2.2 (param.2.2.1 bits)))
    (fun e => nomatch e)

private def exhausted : Realization port :=
  realize port (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := port
  Law O := ∀ {states : Nat} (p : Program states)
    (load : List Bool → Config) (admitted : List Bool → Bool) (n : Nat)
    (total : ∀ bits, bits.length = n → admitted bits = true →
      ∃ fuel answer out, run p fuel (load bits) = some (.inr (answer, out))) (budget : Nat),
    lengthFuel p load admitted n total ≤ budget ↔
      ∀ bits, bits.length = n → admitted bits = true →
        O.readout () ⟨states, p, load, budget⟩ bits = true

private theorem totalHalter (bits : List Bool) :
    ∃ fuel answer out, run halter fuel (initial halter bits) = some (.inr (answer, out)) :=
  ⟨1, true, (initial halter bits).tape, by cases bits with
    | nil => rfl
    | cons b rest => cases b <;> rfl⟩

private theorem exhausted_fails : ¬ arena.Law exhausted := by
  intro law
  have total : ∀ bits : List Bool, bits.length = 0 → true = true →
      ∃ fuel answer out, run halter fuel (initial halter bits) = some (.inr (answer, out)) :=
    fun bits _ _ => totalHalter bits
  have enough := (length_fuel_iff halter (initial halter) (fun _ => true) 0 total 1).mpr (by
    intro bits length _
    have : bits = [] := List.length_eq_zero_iff.mp length
    subst bits
    rfl)
  have h := (law halter (initial halter) (fun _ => true) 0 total 1).mp enough [] rfl rfl
  change false = true at h
  cases h

private def chooser : Program 1 :=
  ⟨by decide, 0, #v[#v[.move 0 .stay 0, .move 1 .stay 0, .halt true, .move 3 .stay 0]]⟩

private theorem depends : ObservationalDependence port actual := by
  intro role
  cases role
  refine ⟨⟨1, chooser, initial chooser, 1⟩, [false], [true], ?_⟩
  intro h
  change false = true at h
  cases h

def family : Registration arena (type_of% @length_fuel_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@length_fuel_iff, exhausted, exhausted_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted exhausted_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@length_fuel_iff) (Realization port) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.ResourceBounds.length_fuel_iff.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.ResourceBounds.LengthBatch.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize port
    (fun _ param bits => halted (run param.2.1 param.2.2.2 (param.2.2.1 bits))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.ResourceBounds
    definition := none
    coordinates := #[0, 1, 2, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LengthBatch

end
end Reg.D5.S0.Computability.WordNetwork.ResourceBounds
