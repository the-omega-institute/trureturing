import D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
noncomputable section

private inductive StripSide where
  | diagonalTwo | squareTwo | diagonalThree | squareThree
  deriving DecidableEq

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := StripSide
  finiteRole := ⟨⟨([.diagonalTwo, .squareTwo, .diagonalThree, .squareThree] : List StripSide),
    by decide⟩, by intro i; cases i <;> decide⟩
  nonemptyRole := ⟨.diagonalTwo⟩
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ), R.readout .diagonalTwo () n = R.readout .squareTwo () n ∧
    R.readout .diagonalThree () n = R.readout .squareThree () n

private def perturbed (actual : Realization signature) (i : StripSide) : Realization signature :=
  realize signature (fun j _ n =>
    if j = i then actual.readout j () n + 1 else actual.readout j () n) (fun e => nomatch e)

private theorem perturbed_not_law (actual : Realization signature)
    (law : arena.Law actual) (i : StripSide) : ¬ arena.Law (perturbed actual i) := by
  intro h
  rcases law 0 with ⟨left, right⟩
  have changed := h 0
  cases i
  · have bad : actual.readout .diagonalTwo () 0 + 1 = actual.readout .squareTwo () 0 := by
      simpa [perturbed, realize] using changed.1
    exact Nat.succ_ne_self _ (bad.trans left.symm)
  · have bad : actual.readout .diagonalTwo () 0 = actual.readout .squareTwo () 0 + 1 := by
      simpa [perturbed, realize] using changed.1
    exact Nat.succ_ne_self _ (bad.symm.trans left)
  · have bad : actual.readout .diagonalThree () 0 + 1 = actual.readout .squareThree () 0 := by
      simpa [perturbed, realize] using changed.2
    exact Nat.succ_ne_self _ (bad.trans right.symm)
  · have bad : actual.readout .diagonalThree () 0 = actual.readout .squareThree () 0 + 1 := by
      simpa [perturbed, realize] using changed.2
    exact Nat.succ_ne_self _ (bad.symm.trans right)

private theorem sensitivity (actual : Realization signature)
    (law : arena.Law actual) : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨perturbed actual i, ?_, ?_, perturbed_not_law actual law i⟩
    · intro j hj
      funext p n
      cases p
      simp only [perturbed, realize, if_neg hj]
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

private theorem dependence (actual : Realization signature) (law : arena.Law actual)
    (first : actual.readout .diagonalTwo () 0 ≠ actual.readout .diagonalTwo () 1)
    (second : actual.readout .diagonalThree () 0 ≠ actual.readout .diagonalThree () 1) :
    ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  cases i
  · exact first
  · exact fun h => first ((law 0).1.trans (h.trans (law 1).1.symm))
  · exact second
  · exact fun h => second ((law 0).2.trans (h.trans (law 1).2.symm))

private def selection : Contract.SourceSelection where
  owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
  definition := none
  coordinates := #[]
  readouts := #[
    { path := #["body", "fn", "arg", "fn", "arg"], stateBinder := 0, functionOperand := false,
      stateOperand := none, booleanPredicate := false },
    { path := #["body", "fn", "arg", "arg"], stateBinder := 0, functionOperand := false,
      stateOperand := none, booleanPredicate := false },
    { path := #["body", "arg", "fn", "arg"], stateBinder := 0, functionOperand := false,
      stateOperand := none, booleanPredicate := false },
    { path := #["body", "arg", "arg"], stateBinder := 0, functionOperand := false,
      stateOperand := none, booleanPredicate := false }]

private def observe (i : StripSide) (n : ℕ) : ℕ :=
  match i with
  | .diagonalTwo => Nat.card ((stripGraph true n 1).Coloring (Fin 3))
  | .squareTwo => Nat.card ((stripGraph false n 1).Coloring (Fin 3))
  | .diagonalThree => Nat.card ((stripGraph true n 2).Coloring (Fin 3))
  | .squareThree => Nat.card ((stripGraph false n 2).Coloring (Fin 3))

def actual : Realization signature :=
  realize signature (fun i _ n => observe i n) (fun e => nomatch e)

private theorem first_differs :
    actual.readout .diagonalTwo () 0 ≠ actual.readout .diagonalTwo () 1 := by
  change Nat.card ((stripGraph true 0 1).Coloring (Fin 3)) ≠
    Nat.card ((stripGraph true 1 1).Coloring (Fin 3))
  rw [Nat.card_congr (colouringEquiv true 0 1), Nat.card_congr (colouringEquiv true 1 1),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  decide +kernel

private theorem second_differs :
    actual.readout .diagonalThree () 0 ≠ actual.readout .diagonalThree () 1 := by
  change Nat.card ((stripGraph true 0 2).Coloring (Fin 3)) ≠
    Nat.card ((stripGraph true 1 2).Coloring (Fin 3))
  rw [Nat.card_congr (colouringEquiv true 0 2), Nat.card_congr (colouringEquiv true 1 2),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  decide +kernel

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, perturbed actual .diagonalTwo, perturbed_not_law actual result .diagonalTwo⟩
  sensitivity := Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.sensitivity actual result
  dependence := Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.dependence actual result first_differs second_differs

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@result) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.auditUnit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun i _ n => observe i n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some selection
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Normalized

private def observe (i : StripSide) (n : ℕ) : ℕ :=
  match i with
  | .diagonalTwo => Nat.card (literalStrip true n 1)
  | .squareTwo => _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233123SquareStrip.a (n + 1)
  | .diagonalThree => Nat.card (literalStrip true n 2)
  | .squareThree => _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233124SquareStrip.a (n + 1)

def actual : Realization signature :=
  realize signature (fun i _ n => observe i n) (fun e => nomatch e)

private theorem first_differs :
    actual.readout .diagonalTwo () 0 ≠ actual.readout .diagonalTwo () 1 := by
  change Nat.card (literalStrip true 0 1) ≠ Nat.card (literalStrip true 1 1)
  rw [(normalized_result 0).1, (normalized_result 1).1]
  unfold _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233123SquareStrip.a
  decide +kernel

private theorem second_differs :
    actual.readout .diagonalThree () 0 ≠ actual.readout .diagonalThree () 1 := by
  change Nat.card (literalStrip true 0 2) ≠ Nat.card (literalStrip true 1 2)
  rw [(normalized_result 0).2, (normalized_result 1).2]
  unfold _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233124SquareStrip.a
  decide +kernel

def family : Registration arena (type_of% @normalized_result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalized_result, perturbed actual .diagonalTwo, perturbed_not_law actual normalized_result .diagonalTwo⟩
  sensitivity := Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.sensitivity actual normalized_result
  dependence := Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.dependence actual normalized_result first_differs second_differs

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@normalized_result) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.Normalized.auditUnit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.Normalized.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun i _ n => observe i n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some selection
  continuation := .unknown
  familyRecord := none
  options := #[]
end Normalized

end
end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.TransitionCounts
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Row 2) (fun _ => Bool) (fun _ => ℕ)
def actual : Realization signature := realize signature (fun _ p b => K (boundaryClass p) b) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ p b => K (boundaryClass p) b + 1) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ (d : Bool) (p : Row 1), proper p →
      (∑ q : Row 1, if proper q ∧ compatible d p q then 1 else 0) = 3) ∧
    (∀ (d : Bool) (p : Row 2), proper p → ∀ b : Bool,
      (∑ q : Row 2, if proper q ∧ compatible d p q ∧ boundaryClass q = b then 1 else 0)
        = R.readout () p b)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hp : proper (![0, 1, 0] : Row 2) := by decide +kernel
  have hb := h.2 true ![0, 1, 0] hp true
  have ha := transition_counts.2 true ![0, 1, 0] hp true
  change _ = K (boundaryClass ![0, 1, 0]) true + 1 at hb
  omega

def family : Registration arena (type_of% @transition_counts) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨transition_counts, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨![0, 1, 0], true, false, ?_⟩
    change K true true ≠ K true false
    decide +kernel

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@transition_counts) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.TransitionCounts.auditUnit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p b => K (boundaryClass p) b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["arg", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.TransitionCounts

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport

open _root_.D5.S3.ConceptDynamics.InformationEscape
open scoped BigOperators

namespace TailCount

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, Σ _ : Bool, ℕ) (fun kdn => Row kdn.1) (fun _ => Nat)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ kdn p => continuation kdn.2.1 kdn.2.2 p)
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ {k : ℕ} (d : Bool) (n : ℕ) (p : Row k),
    (∑ f : Fin n → Row k, if tailGood d p f then 1 else 0) =
      R.readout () ⟨k, d, n⟩ p

abbrev sourceScope := type_of% (@tail_count)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ => 0)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have eq := h (k := 0) false 0 (fun _ => 0)
  rw [tail_count false 0 (fun _ : Fin 1 => (0 : Fin 3))] at eq
  simp [altered, DependentFamily.realize, continuation] at eq

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨1, false, 1⟩, (fun _ => 0),
    (fun i => if i.val = 0 then 0 else 1), ?_⟩
  change continuation false 1 (fun _ : Fin 2 => (0 : Fin 3)) ≠
    continuation false 1 (fun i : Fin 2 => if i.val = 0 then (0 : Fin 3) else 1)
  decide +kernel

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@tail_count), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@tail_count) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.tail_count.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.TailCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ kdn p => continuation kdn.2.1 kdn.2.2 p)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TailCount

namespace GraphCount

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : Bool, Σ _ : ℕ, ℕ) (fun dnk => Row dnk.2.2) (fun _ => Nat)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ dnk p => continuation dnk.1 dnk.2.1 p)
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ (d : Bool) (n k : ℕ),
    Nat.card ((stripGraph d n k).Coloring (Fin 3)) =
      ∑ p : Row k, if proper p then R.readout () ⟨d, n, k⟩ p else 0

abbrev sourceScope := type_of% (@graph_count)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ => 0)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have eq := (graph_count false 0 0).symm.trans (h false 0 0)
  change (∑ p : Row 0, if proper p then continuation false 0 p else 0) =
    ∑ p : Row 0, if proper p then (0 : ℕ) else 0 at eq
  simp [proper, continuation] at eq

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨false, 1, 1⟩, (fun _ => 0),
    (fun i => if i.val = 0 then 0 else 1), ?_⟩
  change continuation false 1 (fun _ : Fin 2 => (0 : Fin 3)) ≠
    continuation false 1 (fun i : Fin 2 => if i.val = 0 then (0 : Fin 3) else 1)
  decide +kernel

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@graph_count), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@graph_count) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.graph_count.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.GraphCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ dnk p => continuation dnk.1 dnk.2.1 p)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GraphCount

end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
