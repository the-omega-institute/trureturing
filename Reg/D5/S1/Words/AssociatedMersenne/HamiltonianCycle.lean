import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.Words.AssociatedMersenne.HamiltonianCycle

/-! The cycle predicate on closed walks is the readout in the spanning-cycle obstruction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Words.AssociatedMersenne.HamiltonianCycle

open LeanInformationAudit
open _root_.D5.S1.Words.AssociatedMersenne.CircularWords
open _root_.D5.S1.Words.AssociatedMersenne.HamiltonianCycle
open _root_.D5.S1.Words.AssociatedMersenne.RunTupleBijection (rawWord raw_encoding_admissible_iff)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature := Reg.Support.SingleDependentReadout.signature
  (Σ n : Nat, Vertex n) (fun q => (graph q.1).Walk q.2 q.2) (fun _ => Bool)

private def decideLength : (length : Nat) → Decidable (3 ≤ length)
  | 0 => .isFalse (Nat.not_succ_le_zero 2)
  | 1 => .isFalse fun h => Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ h)
  | 2 => .isFalse fun h =>
      Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))
  | length + 3 => .isTrue
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le length))))

local instance {n : Nat} {v : Vertex n} (p : (graph n).Walk v v) : Decidable p.IsCycle := by
  letI : DecidableEq (Fin n → Bool) := Fintype.decidablePiFintype
  letI : Decidable (3 ≤ p.length) := decideLength p.length
  exact decidable_of_iff (p.tail.IsPath ∧ 3 ≤ p.length)
    (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length (p := p)).symm

def actual : Realization signature := realize signature
  (fun _ _ p => decide p.IsCycle) (fun e => nomatch e)

private def constantTrue : Realization signature :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n : Nat) (v : Vertex n) (p : (graph n).Walk v v),
    R.readout () ⟨n, v⟩ p = true → ¬ p.tail.IsHamiltonian

private def zeroVertex (n : Nat) : Vertex n := ⟨fun _ => false, zero_admissible n⟩

private theorem vertex_one_eq_zero (v : Vertex 1) : v = zeroVertex 1 := by
  obtain ⟨i, hi⟩ := v.property.1.resolve_left (by decide)
  apply Subtype.ext
  funext j
  change v.val j = false
  rw [Subsingleton.elim j i]
  exact hi

private theorem constantTrue_fails : ¬ arena.Law constantTrue := by
  intro h
  let : Subsingleton (Vertex 1) :=
    ⟨fun v w => (vertex_one_eq_zero v).trans (vertex_one_eq_zero w).symm⟩
  let p : (graph 1).Walk (zeroVertex 1) (zeroVertex 1) := .nil
  have ht : p.tail.IsHamiltonian := SimpleGraph.Walk.IsHamiltonian.of_subsingleton
  exact h 1 (zeroVertex 1) p rfl ht

private def singletonWord (i : Fin 5) (j : Fin 5) : Bool := decide (j = i)

private def pairWord (j : Fin 5) : Bool := decide (j.val < 2)

private def firstSingleton : Vertex 5 :=
  ⟨singletonWord 0,
    (raw_encoding_admissible_iff (singletonWord 0) 0 [(1, 4)]
      (by simp) (by simp) (by decide)).mpr (by simp)⟩

private def secondSingleton : Vertex 5 :=
  ⟨singletonWord 1,
    (raw_encoding_admissible_iff (singletonWord 1) 1 [(1, 4)]
      (by simp) (by simp) (by decide)).mpr (by simp)⟩

private def adjacentPair : Vertex 5 :=
  ⟨pairWord,
    (raw_encoding_admissible_iff pairWord 0 [(2, 3)]
      (by simp) (by simp) (by decide)).mpr (by simp)⟩

/-- The four words have supports ∅, {0}, {0,1}, and {1}, in walking order. -/
private def square : (graph 5).Walk (zeroVertex 5) (zeroVertex 5) := by
  have h01 : (graph 5).Adj (zeroVertex 5) firstSingleton :=
    ⟨0, by funext j; fin_cases j <;> decide⟩
  have h12 : (graph 5).Adj firstSingleton adjacentPair :=
    ⟨1, by funext j; fin_cases j <;> decide⟩
  have h23 : (graph 5).Adj adjacentPair secondSingleton :=
    ⟨0, by funext j; fin_cases j <;> decide⟩
  have h30 : (graph 5).Adj secondSingleton (zeroVertex 5) :=
    ⟨1, by funext j; fin_cases j <;> decide⟩
  exact .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))

private theorem square_isCycle : square.IsCycle := by
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · apply SimpleGraph.Walk.IsPath.mk'
    apply List.Nodup.of_map (fun w : Vertex 5 => (w.val 0, w.val 1))
    change [(true, false), (true, true), (false, true), (false, false)].Nodup
    decide
  · decide

private theorem source_bridge :
    (type_of% (@no_hamiltonian_cycle)) ↔ arena.Law actual := by
  simp only [arena, actual, realize, decide_eq_true_eq]

noncomputable def family : Registration arena (type_of% (@no_hamiltonian_cycle)) where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp no_hamiltonian_cycle, constantTrue, constantTrue_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    constantTrue constantTrue_fails
  dependence := by
    intro i
    cases i
    let p : (graph 5).Walk (zeroVertex 5) (zeroVertex 5) := .nil
    refine ⟨⟨5, zeroVertex 5⟩, p, square, ?_⟩
    have hnil : ¬ p.IsCycle := SimpleGraph.Walk.not_isCycle_nil
    have hfalse : decide p.IsCycle = false := decide_eq_false_iff_not.mpr hnil
    have htrue : decide square.IsCycle = true := decide_eq_true_eq.mpr square_isCycle
    change decide p.IsCycle ≠ decide square.IsCycle
    simpa only [hfalse, htrue] using Bool.false_ne_true

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@no_hamiltonian_cycle) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.Words.AssociatedMersenne.HamiltonianCycle.no_hamiltonian_cycle.__information_unit
  realizationName := `Reg.D5.S1.Words.AssociatedMersenne.HamiltonianCycle.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ p => decide p.IsCycle) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.AssociatedMersenne.HamiltonianCycle
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Words.AssociatedMersenne.HamiltonianCycle
