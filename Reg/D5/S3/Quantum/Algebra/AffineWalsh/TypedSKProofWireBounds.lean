import D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds
import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds

open _root_.D5.S0.Rewriting
open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick (circuitRun)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance (Request table run_correct)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence (firstBudget first_budget_spec)

open TypedSK (Ty Term)
open TypedSKProofAcceptance (Evidence)

namespace Witness

private theorem first_positive (r : Request) : 0 < firstBudget r := by
  apply Nat.pos_of_ne_zero
  intro zero
  obtain ⟨_,out,returned,_,_⟩ := first_budget_spec r
  rw [zero] at returned
  change (none : Option (Fault ⊕ (Bool × Tape))) = some (.inr (true,out)) at returned
  cases returned

theorem actual_circuit_changes (r : Request) :
    circuitRun 0 (_root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance.initial r) ≠
    circuitRun (firstBudget r)
      (_root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance.initial r) := by
  obtain ⟨_,out,_,returned,_⟩ := first_budget_spec r
  rw [(run_correct r).1 0, returned]
  intro same
  cases same

open private field typeField from D5.S0.Rewriting.TypedSKGoalCodec

private theorem goal_positive (Γ : List Ty) (a : Ty) : 0 < TypedSKGoalCodec.encode Γ a := by
  unfold TypedSKGoalCodec.encode typeField TypedSKCodec.encodeResult field TypedSKValueCodec.bitCode
  exact (Nat.succ_pos _).trans_le (Nat.left_le_pair _ _)

private theorem zero_decode (Γ : List Ty) (a : Ty) :
    TypedSKProofWire.decode Γ a 0 = none := by
  cases response : TypedSKProofWire.decode Γ a 0 with
  | none => rfl
  | some pair =>
    obtain ⟨t,e⟩ := pair
    have exactCode := (TypedSKProofWire.decode_exact Γ a 0 t e).mp response
    have positive : 0 < TypedSKProofWire.encode Γ a t e :=
      (goal_positive Γ a).trans_le (Nat.left_le_pair _ _)
    rw [← exactCode] at positive
    exact False.elim (Nat.lt_irrefl _ positive)

theorem zero_bounds (Γ : List Ty) (a : Ty) :
    wireBounds Γ a 0 = (0,0) := by
  change maximum ([0].filterMap fun code => (TypedSKProofWire.decode Γ a code).map
    fun x => measures (request Γ a x)) = (0,0)
  rw [List.filterMap_cons, zero_decode]
  rfl

theorem nonempty_fuel (Γ : List Ty) (a : Ty) (width code : Nat) (t : Term) (e : Evidence)
    (fit : code < 2^width) (decoded : TypedSKProofWire.decode Γ a code = some (t,e)) :
    0 < (wireBounds Γ a width).1 := by
  let bounds := wireBounds Γ a width
  have measured :=
    ((wire_bounds_iff Γ a width bounds.1 bounds.2).mp
      ⟨Nat.le_refl _, Nat.le_refl _⟩ code fit _ _ decoded).1
  have enough : firstBudget (request Γ a (t,e)) ≤ bounds.1 := measured
  exact (first_positive _).trans_le enough

end Witness

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds

open _root_.D5.S0.Rewriting
open TypedSK (Ty Term)
open TypedSKProofAcceptance (Evidence)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev Params := Σ _ : List Ty, Ty
private abbrev port : Signature := signature Params (fun _ => Nat) (fun _ => Nat × Nat)

private def actual : Realization port :=
  realize port (fun _ param width => wireBounds param.1 param.2 width) (fun a => nomatch a)

private def reversed : Realization port :=
  realize port (fun _ _ width => if width = 0 then (1,0) else (0,0)) (fun a => nomatch a)

private theorem depends : ObservationalDependence port actual := by
  intro role
  cases role
  let t : Term := .var 0
  let e : Evidence := ⟨0,0,t⟩
  let a : Ty := .atom 0
  let code := TypedSKProofWire.encode [] a t e
  let width := code.size
  have reads : TypedSKProofWire.decode [] a code = some (t,e) :=
    (TypedSKProofWire.decode_exact _ _ _ _ _).mpr rfl
  have positive := Witness.nonempty_fuel [] a width code t e (Nat.lt_size_self _) reads
  refine ⟨⟨[],a⟩,0,width,?_⟩
  intro same
  have budgets := congrArg Prod.fst same
  change (wireBounds [] a 0).1 = (wireBounds [] a width).1 at budgets
  rw [Witness.zero_bounds] at budgets
  exact (Nat.ne_of_gt positive) budgets.symm

namespace Bounds

private abbrev arena : Arena where
  signature := port
  Law O := ∀ (Γ : List Ty) (a : Ty) (width fuel cells : Nat),
    (O.readout () ⟨Γ,a⟩ width).1 ≤ fuel ∧ (O.readout () ⟨Γ,a⟩ width).2 ≤ cells ↔
      ∀ code < 2^width, ∀ t e, TypedSKProofWire.decode Γ a code = some (t,e) →
        (measures (request Γ a (t,e))).1 ≤ fuel ∧ (measures (request Γ a (t,e))).2 ≤ cells

private theorem reversed_fails : ¬ arena.Law reversed := by
  intro law
  have noInputs : (wireBounds [] (.atom 0) 0).1 ≤ 0 ∧
      (wireBounds [] (.atom 0) 0).2 ≤ 0 := by
    rw [Witness.zero_bounds]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have given := (wire_bounds_iff [] (.atom 0) 0 0 0).mp noInputs
  have wrong := (law [] (.atom 0) 0 0 0).mpr given
  change 1 ≤ 0 ∧ 0 ≤ 0 at wrong
  exact Nat.not_succ_le_zero _ wrong.1

private abbrev sourceScope : Prop := type_of% @wire_bounds_iff

private theorem source_law : sourceScope ↔ arena.Law actual := Iff.rfl

private theorem varies : Variation arena actual :=
  ⟨source_law.mp @wire_bounds_iff, reversed, reversed_fails⟩

def family : Registration arena sourceScope where
  actual := actual
  bridge := source_law
  variation := varies
  sensitivity := sensitivity arena.Law actual reversed reversed_fails
  dependence := depends


def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wire_bounds_iff) (Realization port) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds.wire_bounds_iff.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds.Bounds.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize port (fun _ param width => wireBounds param.1 param.2 width) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Bounds
namespace Width

private abbrev arena : Arena where
  signature := port
  Law O := ∀ (Γ : List Ty) (a : Ty) {lo hi : Nat}, lo ≤ hi →
    (O.readout () ⟨Γ,a⟩ lo).1 ≤ (O.readout () ⟨Γ,a⟩ hi).1 ∧
      (O.readout () ⟨Γ,a⟩ lo).2 ≤ (O.readout () ⟨Γ,a⟩ hi).2

private theorem reversed_fails : ¬ arena.Law reversed := by
  intro law
  have wrong := law [] (.atom 0) (lo := 0) (hi := 1) (Nat.zero_le _)
  change 1 ≤ 0 ∧ 0 ≤ 0 at wrong
  exact Nat.not_succ_le_zero _ wrong.1

private abbrev sourceScope : Prop := type_of% @wire_width_mono

private theorem source_law : sourceScope ↔ arena.Law actual := Iff.rfl

private theorem varies : Variation arena actual :=
  ⟨source_law.mp @wire_width_mono, reversed, reversed_fails⟩

def family : Registration arena sourceScope where
  actual := actual
  bridge := source_law
  variation := varies
  sensitivity := sensitivity arena.Law actual reversed reversed_fails
  dependence := depends


def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wire_width_mono) (Realization port) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds.wire_width_mono.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds.Width.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize port (fun _ param width => wireBounds param.1 param.2 width) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Width
end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds
namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds.Terminal

open _root_.D5.S0.Rewriting
open TypedSK (Ty Term)
open TypedSKProofAcceptance (Evidence)
open TypedSKExecutableAcceptance (accept)
open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.CircuitTick (circuitRun)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance
  (Request table observation)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateEquivalence (firstBudget)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev start := _root_.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance.initial

private abbrev Params := Σ _ : List Ty, Σ _ : Ty, Σ _ : Term, Evidence

private def fromParams (params : Params) : Request :=
  request params.1 params.2.1 (params.2.2.1, params.2.2.2)

private abbrev port : Signature :=
  signature Params (fun _ => Nat) (fun _ => Option (Fault ⊕ (Bool × Tape)))

private def actual : Realization port :=
  realize port (fun _ param fuel => circuitRun fuel (start (fromParams param))) (fun a => nomatch a)

private def exhausted : Realization port :=
  realize port (fun _ _ _ => none) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := port
  Law O := ∀ (Γ : List Ty) (a : Ty) (width code : Nat) (t : Term) (e : Evidence),
    code < 2^width → TypedSKProofWire.decode Γ a code = some (t,e) →
    let r := request Γ a (t,e)
    let bounds := wireBounds Γ a width
    ∃ out, Nonempty (MachinePeak table (start r) (firstBudget r) bounds.1 bounds.2 out) ∧
      O.readout () ⟨Γ,a,t,e⟩ bounds.1 = some (.inr (true,out)) ∧
      observation out = some (accept Γ t a e)

private def sample : Term × Evidence := (.var 0, ⟨0,0,.var 0⟩)

private theorem exhausted_fails : ¬ arena.Law exhausted := by
  intro law
  let a : Ty := .atom 0
  let code := TypedSKProofWire.encode [] a sample.1 sample.2
  have decoded : TypedSKProofWire.decode [] a code = some (sample.1,sample.2) :=
    (TypedSKProofWire.decode_exact _ _ _ _ _).mpr rfl
  obtain ⟨out,_,same,_⟩ := law [] a code.size code sample.1 sample.2 (Nat.lt_size_self _) decoded
  change (none : Option (Fault ⊕ (Bool × Tape))) = some (.inr (true,out)) at same
  cases same

private theorem depends : ObservationalDependence port actual := by
  intro role
  cases role
  let r := request [] (.atom 0) sample
  exact ⟨⟨[],.atom 0,sample.1,sample.2⟩,0,firstBudget r,Witness.actual_circuit_changes r⟩

def family : Registration arena (type_of% @decoded_terminal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decoded_terminal, exhausted, exhausted_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted exhausted_fails
  dependence := depends


def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@decoded_terminal) (Realization port) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds.decoded_terminal.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds.Terminal.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize port (fun _ param fuel => circuitRun fuel (start (fromParams param))) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds
    definition := none
    coordinates := #[0, 1, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.TypedSKProofWireBounds.Terminal
