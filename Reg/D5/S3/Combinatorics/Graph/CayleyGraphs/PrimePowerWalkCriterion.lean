import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerWalkCriterion
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.ZMod.Basic

/-! The observed data are the ordered tuple counts at the group elements. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerWalkCriterion

open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerSpectrum
open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerWalkCriterion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

abbrev Params := Σ G : Type u, Σ _ : Group G, Σ _ : Fintype G, Σ _ : DecidableEq G,
    Σ S : Set G, Σ _ : DecidablePred (· ∈ S), ℕ

abbrev signature : Signature where
  Params := Params.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature
    (fun _ ⟨G, group, finite, equality, S, membership, r⟩ g =>
      @tupleCount G group finite equality S membership (r * (Fintype.card G - 1) + 1) g)
    (fun e => nomatch e)

abbrev divisibilityArena : Arena where
  signature := signature.{u}
  Law R := ∀ {G : Type u} [group : Group G] [finite : Fintype G] [equality : DecidableEq G]
    (S : Set G) [membership : DecidablePred (· ∈ S)] (_ : (1 : G) ∉ S)
    (_ : ∀ s ∈ S, s⁻¹ ∈ S) (p r : ℕ) [Fact p.Prime] (_ : 1 ≤ r)
    (_ : IntegralSpectrum (adj S ℂ)),
    let n := Fintype.card G
    let m := r * (n - 1) + 1
    let k := r * (m - n + 1)
    SpectrumDivisible (adj S ℂ) p r ↔
      ∀ g : G, p ^ k ∣ R.readout () ⟨G, group, finite, equality, S, membership, r⟩ g

theorem divisibility_bridge :
    type_of% (@complex_cayley_prime_power_iff.{u}) ↔ divisibilityArena.{u}.Law actual.{u} := Iff.rfl

def constantOne : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem constantOneFails : ¬ divisibilityArena.{u}.Law constantOne.{u} := by
  intro law
  let S : Set (PUnit.{u + 1}) := ∅
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have zeroAdj : adj S ℂ = 0 := by
    ext i j
    simp [adj, SimpleGraph.adjMatrix_apply, S]
  have integral : IntegralSpectrum (adj S ℂ) := by
    rw [zeroAdj]
    intro a ha
    rw [spectrum.zero_eq, Set.mem_singleton_iff] at ha
    exact ⟨0, by simpa using ha⟩
  have divisible : SpectrumDivisible (adj S ℂ) 2 1 := by
    rw [zeroAdj]
    intro a ha
    rw [spectrum.zero_eq, Set.mem_singleton_iff] at ha
    exact ⟨0, dvd_zero _, by simpa using ha⟩
  have impossible := (law S (by simp [S]) (by simp [S]) 2 1 le_rfl integral).mp divisible PUnit.unit
  change 2 ^ (1 * ((1 * (Fintype.card PUnit.{u + 1} - 1) + 1) -
    Fintype.card PUnit.{u + 1} + 1)) ∣ 1 at impossible
  simp at impossible

theorem divisibility_variation : Variation divisibilityArena.{u} actual.{u} :=
  ⟨divisibility_bridge.mp (@complex_cayley_prime_power_iff.{u}), constantOne, constantOneFails⟩

theorem divisibility_sensitivity : Sensitivity divisibilityArena.{u} actual.{u} := by
  constructor
  · intro i
    exact ⟨constantOne, fun j different => (different (Subsingleton.elim j i)).elim,
      rfl, constantOneFails⟩
  · intro i
    exact nomatch i

private abbrev CTwo := ULift.{u} (Multiplicative (ZMod 2))

private def nonidentity : CTwo.{u} := ULift.up (Multiplicative.ofAdd 1)

private def singletonConnection : Set CTwo.{u} := {nonidentity}

private instance : DecidablePred (· ∈ singletonConnection.{u}) :=
  fun x => inferInstanceAs (Decidable (x = nonidentity))

theorem tuple_count_dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  refine ⟨⟨CTwo, inferInstance, inferInstance, inferInstance, singletonConnection,
    inferInstance, 1⟩, 1, nonidentity, ?_⟩
  change tupleCount singletonConnection.{u} (1 * (Fintype.card CTwo.{u} - 1) + 1) 1 ≠
    tupleCount singletonConnection.{u} (1 * (Fintype.card CTwo.{u} - 1) + 1) nonidentity
  have cardTwo : Fintype.card CTwo.{u} = 2 := by
    rw [Fintype.card_ulift]
    exact ZMod.card 2
  rw [cardTwo]
  decide

def divisibilityEvidence :
    Registration divisibilityArena.{u} (type_of% (@complex_cayley_prime_power_iff.{u})) where
  actual := realize signature
    (fun _ ⟨G, group, finite, equality, S, membership, r⟩ g =>
      @tupleCount G group finite equality S membership (r * (Fintype.card G - 1) + 1) g)
    (fun e => nomatch e)
  bridge := divisibility_bridge
  variation := divisibility_variation
  sensitivity := divisibility_sensitivity
  dependence := tuple_count_dependence

def divisibilityRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, 0, 0, 0}
      (@complex_cayley_prime_power_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerWalkCriterion.divisibilityRegistration.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerWalkCriterion.divisibilityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨divisibilityArena⟩
  objectArena := .source ⟨divisibilityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source divisibilityArena ⟨divisibilityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ⟨G, group, finite, equality, S, membership, r⟩ g =>
      @tupleCount G group finite equality S membership (r * (Fintype.card G - 1) + 1) g)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerWalkCriterion
    definition := none
    coordinates := #[0, 4, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.PrimePowerWalkCriterion
