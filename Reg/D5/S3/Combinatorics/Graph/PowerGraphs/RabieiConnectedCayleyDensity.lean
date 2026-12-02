import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity

/-! Source-bound registration of the parameter candidate bound. -/

namespace Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

noncomputable section

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ v a => 2 * (1 + v * (v - 1) * (a + 1))) (fun e => nomatch e)

def zeroBound : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p q u v a : ℕ) [Fact p.Prime] [Fact q.Prime],
    p ≠ q → 1 ≤ u → u ≤ v → ∀ (_ : 2 ≤ v), 1 ≤ a →
    haveI : Fact (1 < p ^ v) := ⟨Nat.one_lt_pow (by omega : v ≠ 0) (Fact.out : p.Prime).one_lt⟩
    connectedDensity (G := Group p q u v a) = closedDensity p q u v a ∧
      (candidateIndices p q u v a).card ≤ R.readout () v a

private theorem zero_bound_fails : ¬ arena.Law zeroBound := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hz := (h 2 3 1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hm : (groupSize 2 3 1 2 1, (4, 4 * primitiveBound 2 3 2 1)) ∈
      candidateIndices 2 3 1 2 1 := by simp [candidateIndices, thresholds, generatorPatterns]
  exact (not_le_of_gt (Finset.card_pos.mpr ⟨_, hm⟩)) hz

def family : Registration arena claim where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, zeroBound, zero_bound_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroBound, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, zero_bound_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    cases i
    exact ⟨2, 1, 2, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@result) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.family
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
    (fun _ v a => 2 * (1 + v * (v - 1) * (a + 1))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity
    definition := some {
      owner := `D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity
      name := `D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.claim
      path := #[] }
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity
