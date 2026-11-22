import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FoldedSingletonParity
import Reg.Support.DependentFamily

/-! Observe the transverse binary sum and the number of singleton fibres. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FoldedSingletonParity

open _root_.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FoldedSingletonParity
open _root_.D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open _root_.D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCriticalSpectrum
  (Q IsBalanced IsSwitching flip)
open _root_.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9PureBoundaryBinaryTransport
  (adjacency boundary indicator)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature (State Output : Type) : Signature where
  Params := Σ _ : Fin 9, Q 9
  State _ := State
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Output
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev binarySignature := signature (Q 9 → ZMod 2) (ZMod 2)

private def binaryActual : Realization binarySignature :=
  realize binarySignature (fun _ p f => foldedNeighborSum p.1 p.2 f) Empty.elim

private def binaryRejected : Realization binarySignature :=
  realize binarySignature (fun _ _ _ => 1) Empty.elim

private abbrev binaryArena : Arena where
  signature := binarySignature
  Law R := ∀ (a : Fin 9) (x : Q 9) (f : Q 9 → ZMod 2)
    (_ : boundary f = 0), R.readout () ⟨a, x⟩ f = 0

private abbrev countSignature := signature (Finset (Q 9)) ℕ

private def countActual : Realization countSignature :=
  realize countSignature (fun _ p S => singletonNeighborCount p.1 p.2 S) Empty.elim

private def countRejected : Realization countSignature :=
  realize countSignature (fun _ _ _ => 1) Empty.elim

open Classical in
private abbrev countArena : Arena where
  signature := countSignature
  Law R := ∀ (a : Fin 9) (x : Q 9) (S : Finset (Q 9))
    (_ : ((hypercube 9).induce (S : Set (Q 9))).IsRegularOfDegree 3)
    (_ : IsBalanced S), Even (R.readout () ⟨a, x⟩ S)

private def origin : Q 9 := fun _ => false

private theorem binary_rejected : ¬ binaryArena.Law binaryRejected := by
  intro h
  have hz : boundary 0 = 0 := by
    funext y
    simp [boundary, adjacency]
  exact one_ne_zero (h 0 origin 0 hz : (1 : ZMod 2) = 0)

open Classical in
private theorem count_rejected : ¬ countArena.Law countRejected := by
  intro h
  have hr : ((hypercube 9).induce ((∅ : Finset (Q 9)) : Set (Q 9))).IsRegularOfDegree 3 := by
    intro v
    exact (Finset.notMem_empty v.1 v.2).elim
  have hb : IsBalanced (∅ : Finset (Q 9)) := ⟨0, by simp [IsSwitching]⟩
  exact (by decide : ¬ Even (1 : ℕ)) (h 0 origin ∅ hr hb)

def binarySource : Registration binaryArena (type_of% (@foldedNeighborSum_eq_zero)) where
  actual := binaryActual
  bridge := Iff.rfl
  variation := ⟨foldedNeighborSum_eq_zero, binaryRejected, binary_rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨binaryRejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, binary_rejected⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨0, origin⟩, 0, indicator {flip origin 1}, ?_⟩
    change foldedNeighborSum 0 origin 0 ≠ foldedNeighborSum 0 origin (indicator {flip origin 1})
    decide

def countSource : Registration countArena (type_of% (@even_singletonNeighborCount)) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨even_singletonNeighborCount, countRejected, count_rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨countRejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, count_rejected⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨0, origin⟩, ∅, {flip origin 1}, ?_⟩
    change singletonNeighborCount 0 origin ∅ ≠ singletonNeighborCount 0 origin {flip origin 1}
    decide

def binaryRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@foldedNeighborSum_eq_zero) (Realization binarySignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FoldedSingletonParity.foldedNeighborSum_eq_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FoldedSingletonParity.binarySource
  realizationSource := none
  generated := false
  arena := .source ⟨binaryArena⟩
  objectArena := .source ⟨binaryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source binaryArena ⟨binarySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize binarySignature binaryActual.readout binaryActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FoldedSingletonParity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def countRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@even_singletonNeighborCount) (Realization countSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FoldedSingletonParity.even_singletonNeighborCount.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FoldedSingletonParity.countSource
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena ⟨countSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature countActual.readout countActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FoldedSingletonParity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FoldedSingletonParity
