import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S1.Words.Nyldon.InfiniteUniqueness
import Mathlib.Order.Lattice

namespace Reg.D5.S1.Words.Nyldon.InfiniteUniqueness

open _root_.D5.S1.Words.Nyldon.InfiniteUniqueness
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

universe u

private abbrev FactorStreams : Signature.{u + 1, u, 0, u, 0} where
  Params := Type u
  State α := Nat → List α
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ α := Nat → List α
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization FactorStreams.{u} :=
  realize FactorStreams (fun _ _ factors => factors) (fun e => nomatch e)

private def erased (side : Bool) : Realization FactorStreams.{u} :=
  realize FactorStreams (fun role _ factors =>
    if role = side then (fun _ => []) else factors) (fun e => nomatch e)

private abbrev streamArena : Arena.{u + 1, u, 0, u, 0} where
  signature := FactorStreams
  Law R := ∀ {α : Type u} [LinearOrder α] [Finite α]
    {w : Nat → α} {base : Nat} {f g : Nat → List α},
    TypeOne w base f → TypeOne w base g → R.readout false α f = R.readout true α g

private theorem constantFactors {α : Type u} [LinearOrder α] (a : α) :
    TypeOne (fun _ => a) 0 (fun _ => [a]) := by
  refine ⟨fun _ => ?_, fun _ => le_rfl, fun n => ?_⟩
  · rw [IsNyldon]
    refine ⟨by simp, ?_⟩
    rintro ⟨fs, hflatten, _, hshort⟩
    have empty : fs.flatten = [] := List.flatten_eq_nil_iff.mpr fun x hx => by
      obtain ⟨hlen, _⟩ := hshort x hx
      exact List.length_eq_zero_iff.mp (by simpa using hlen)
    simp [empty] at hflatten
  · have hcuts : cuts 0 (fun _ => [a]) n = n := by
      induction n with
      | zero => rfl
      | succ n ih => simp [cuts, ih]
    simp [hcuts, List.ofFn_const, block]

private theorem erasedFails (side : Bool) : ¬ streamArena.{u}.Law (erased side) := by
  intro law
  let a : ULift.{u} Bool := ⟨false⟩
  have factors := constantFactors a
  have equal := congrFun (law factors factors) 0
  cases side <;> simp [erased, realize, FactorStreams] at equal

private theorem streamSensitivity : Sensitivity streamArena.{u} actual := by
  constructor
  · intro side
    refine ⟨erased side, ?_, rfl, erasedFails side⟩
    intro role other
    funext α factors
    change factors = if role = side then (fun _ => []) else factors
    rw [ite_eq_right other]
  · intro anchor
    exact nomatch anchor

private theorem streamDependence : ObservationalDependence FactorStreams.{u} actual := by
  intro _
  let a : ULift.{u} Bool := ⟨false⟩
  refine ⟨ULift.{u} Bool, fun _ => [], fun _ => [a], ?_⟩
  intro equal
  simpa [actual, realize, FactorStreams] using congrFun equal 0

def streamFamily : Registration streamArena.{u} (type_of% (@typeOne_unique.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨typeOne_unique, erased false, erasedFails false⟩
  sensitivity := streamSensitivity
  dependence := streamDependence

def streamAudit : Contract.Registration.{u + 1, 0, 0, 0, 0, 0, u + 1, u, 0, u, 0, 0}
    (@typeOne_unique.{u}) (Realization FactorStreams.{u}) Unit True where
  unitName := `D5.S1.Words.Nyldon.InfiniteUniqueness.typeOne_unique.__information_unit
  realizationName := `Reg.D5.S1.Words.Nyldon.InfiniteUniqueness.streamFamily
  realizationSource := none
  generated := false
  arena := .source ⟨streamArena⟩
  objectArena := .source ⟨streamArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source streamArena ⟨streamFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FactorStreams (fun _ _ factors => factors) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Nyldon.InfiniteUniqueness
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
        stateBinder := 5, functionOperand := false, stateOperand := none, booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
        stateBinder := 6, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Words.Nyldon.InfiniteUniqueness
