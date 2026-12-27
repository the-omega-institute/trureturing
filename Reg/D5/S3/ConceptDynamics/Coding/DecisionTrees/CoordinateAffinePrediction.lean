import D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffinePrediction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod

/-! Exact source audits for the two sharp prediction laws. -/

set_option autoImplicit false

namespace Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffinePrediction

open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffinePrediction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v

noncomputable section

private abbrev Index := ULift.{u} Unit
private abbrev Scalar := ULift.{v} (ZMod 2)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

set_option linter.checkUnivs false in
private abbrev Params :=
  Σ I : Type u, Σ K : Type v, Field K × Fintype I × Fintype K × (I → K) × (I → K)

set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,v} (fun p => (p.1 → p.2.1) → ℕ) (fun _ => ℕ)

private def actual : Realization sig.{u,v} :=
  realize sig (fun _ ⟨I, K, f, i, k, a, b⟩ w => @bound I K f i k a b w) (fun e => nomatch e)

private def rejectedZero : Realization sig.{u,v} :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private def rejectedOne : Realization sig.{u,v} :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev fixedArena : Arena where
  signature := sig.{u,v}
  Law Q := ∀ {I : Type u} {K : Type v} [f : Field K] [i : Fintype I] [k : Fintype K]
    (u v : I → K) (w : (I → K) → ℕ),
    (∀ decode, score u v w decode ≤ Q.readout () ⟨I, K, f, i, k, u, v⟩ w) ∧
    ∃ decode, score u v w decode = bound u v w ∧ ∀ x, hitCount u v x (decode x) =
      Fintype.card K ^ Fintype.card I * Fintype.card K ^ matchCount u v x

set_option linter.checkUnivs false in
private abbrev globalArena : Arena where
  signature := sig.{u,v}
  Law Q := ∀ {I : Type u} {K : Type v} [f : Field K] [i : Fintype I] [k : Fintype K]
    (w : (I → K) → ℕ),
    (∃ z, (∀ u v, Q.readout () ⟨I, K, f, i, k, u, v⟩ w ≤ bound z (fun _ => 1) w) ∧
      ∃ decode, score z (fun _ => 1) w decode = bound z (fun _ => 1) w) ∧
    ∀ u v, (∀ u' v', bound u' v' w ≤ bound u v w) ↔
      (∀ x, w x = 0) ∨ ((∀ i, v i ≠ 0) ∧
        ∀ z, bound z (fun _ => 1) w ≤ bound (fun i => u i / v i) (fun _ => 1) w)

private theorem positive_bound {I : Type u} {K : Type v} [Field K] [Fintype I] [Fintype K]
    (a b : I → K) :
    0 < bound a b (fun _ => 1) := by
  classical
  unfold bound
  have hq : 0 < Fintype.card K := Fintype.card_pos
  refine Nat.mul_pos (pow_pos hq _) (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ?_)
  exact ⟨fun _ => 0, Finset.mem_univ _, Nat.mul_pos Nat.one_pos (pow_pos hq _)⟩

private theorem fixed_bad : ¬ fixedArena.{u,v}.Law rejectedZero.{u,v} := by
  intro h
  let z : Index.{u} → Scalar.{v} := fun _ => 0
  obtain ⟨d, hd, _⟩ := (optimal_fixed z z (fun _ => 1)).2
  have bad := (h z z (fun _ => 1)).1 d
  change score z z (fun _ => 1) d ≤ 0 at bad
  rw [hd] at bad
  exact (not_lt_of_ge bad) (positive_bound z z)

private theorem global_bad : ¬ globalArena.{u,v}.Law rejectedOne.{u,v} := by
  intro h
  let z : Index.{u} → Scalar.{v} := fun _ => 0
  obtain ⟨query, hle, _⟩ := (@h Index.{u} Scalar.{v} _ _ _ (fun _ => 0)).1
  have bad := hle z z
  change 1 ≤ bound query (fun _ => 1) (fun _ => 0) at bad
  simp [bound] at bad

private theorem depends : ObservationalDependence sig.{u,v} actual.{u,v} := by
  intro _
  let z : Index.{u} → Scalar.{v} := fun _ => 0
  refine ⟨⟨Index.{u}, Scalar.{v}, inferInstance, inferInstance, inferInstance, z, z⟩,
    fun _ => 0, fun _ => 1, ?_⟩
  change bound z z (fun _ => 0) ≠ bound z z (fun _ => 1)
  have hz : bound z z (fun _ => 0) = 0 := by simp [bound]
  exact hz.symm ▸ ne_of_lt (positive_bound z z)

def fixedSource.{U,V} : Registration fixedArena.{U,V} (type_of% @optimal_fixed.{U,V}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@optimal_fixed.{U,V}, rejectedZero, fixed_bad⟩
  sensitivity := sensitivity fixedArena.Law actual rejectedZero fixed_bad
  dependence := depends

def globalSource.{U,V} :
    Registration globalArena.{U,V} (type_of% @optimal_observation.{U,V}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@optimal_observation.{U,V}, rejectedOne, global_bad⟩
  sensitivity := sensitivity globalArena.Law actual rejectedOne global_bad
  dependence := depends

def fixedAudit.{U,V} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@optimal_fixed.{U,V}) (Realization sig.{U,V}) Unit Unit where
  unitName := .str ``optimal_fixed "audit"
  realizationName := ``fixedSource
  realizationSource := none
  generated := false
  arena := .source ⟨fixedArena.{U,V}⟩
  objectArena := .source ⟨fixedArena.{U,V}⟩
  catalog := .anonymous
  localNames := false
  realization := .source fixedArena.{U,V} ⟨fixedSource.{U,V}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{U,V}
    (fun _ ⟨I, K, f, i, k, a, b⟩ w => @bound I K f i k a b w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffinePrediction
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def globalAudit.{U,V} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@optimal_observation.{U,V}) (Realization sig.{U,V}) Unit Unit where
  unitName := .str ``optimal_observation "audit"
  realizationName := ``globalSource
  realizationSource := none
  generated := false
  arena := .source ⟨globalArena.{U,V}⟩
  objectArena := .source ⟨globalArena.{U,V}⟩
  catalog := .anonymous
  localNames := false
  realization := .source globalArena.{U,V} ⟨globalSource.{U,V}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{U,V}
    (fun _ ⟨I, K, f, i, k, a, b⟩ w => @bound I K f i k a b w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffinePrediction
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "body", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms fixedAudit
#print axioms globalAudit

end

end Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffinePrediction
