import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.CoordinateBounds
import D5.S3.Combinatorics.SpectralGraph.PerronDiameter.GraphEstimate

namespace Reg.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.GraphEstimate

open LeanInformationAudit Filter
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.GraphEstimate
open scoped BigOperators Topology

set_option autoImplicit false

noncomputable section

namespace CoordinateSum

open Reg.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.CoordinateBounds
  (signature actual zeroFamily singleRoleSensitivity sumDependence TwoCoordinates unitCoordinate
    unitCoordinate_nonneg unitCoordinate_norm unitMetric unitMetric_row)

universe u

abbrev squaredArena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (_hconn : G.Connected)
    (_hd : 0 < G.diam) (v : V → ℝ) (lam : ℝ) (_hv_nonneg : ∀ i, 0 ≤ v i)
    (_hv_unit : ∑ i, v i ^ 2 = 1)
    (_heigen : ∀ i, (∑ j, (G.dist i j : ℝ) * v j) = lam * v i),
    ((G.diam : ℝ) + 1) * (Fintype.card V : ℝ) + G.diam - 1 ≤
      2 * (G.diam : ℝ) * (R.readout () ⟨V, inferInstance⟩ v) ^ 2

abbrev normalizedArena : Arena where
  signature := signature.{u}
  Law R := (∀ d, 0 < diameterImprovement d) ∧ Tendsto diameterImprovement atTop (𝓝 0) ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (_hconn : G.Connected)
      (v : V → ℝ) (lam : ℝ) (_hv_nonneg : ∀ i, 0 ≤ v i) (_hv_unit : ∑ i, v i ^ 2 = 1)
      (_heigen : ∀ i, (∑ j, (G.dist i j : ℝ) * v j) = lam * v i),
      let S := R.readout () ⟨V, inferInstance⟩ v
      let lower := (1 + diameterImprovement G.diam) / Real.sqrt 2
      let normalized := S / Real.sqrt (Fintype.card V)
      lower ≤ normalized ∧ (G.diam = 0 → lower = normalized)

private abbrev completeGraph : SimpleGraph TwoCoordinates.{u} := ⊤

private theorem completeGraph_eigen (i : TwoCoordinates.{u}) :
    (∑ j, (completeGraph.dist i j : ℝ) * unitCoordinate) = 1 * unitCoordinate := by
  rw [← unitMetric_row i]
  apply Finset.sum_congr rfl
  intro j _
  rw [SimpleGraph.dist_top]
  by_cases hij : i = j <;> simp [unitMetric, hij]

private theorem squared_rejected : ¬ squaredArena.{u}.Law zeroFamily.{u} := by
  intro h
  have bound := h completeGraph SimpleGraph.connected_top
    (by rw [SimpleGraph.diam_top]; exact Nat.zero_lt_one) (fun _ => unitCoordinate) 1
    (fun _ => unitCoordinate_nonneg) unitCoordinate_norm completeGraph_eigen
  change ((completeGraph.diam : ℝ) + 1) * (Fintype.card TwoCoordinates.{u} : ℝ) +
    completeGraph.diam - 1 ≤ 2 * (completeGraph.diam : ℝ) * (0 : ℝ) ^ 2 at bound
  norm_num [SimpleGraph.diam_top] at bound

private theorem normalized_rejected : ¬ normalizedArena.{u}.Law zeroFamily.{u} := by
  intro h
  have bound := (h.2.2 completeGraph SimpleGraph.connected_top (fun _ => unitCoordinate) 1
    (fun _ => unitCoordinate_nonneg) unitCoordinate_norm completeGraph_eigen).1
  have hpos : 0 < (1 + diameterImprovement completeGraph.{u}.diam) / Real.sqrt 2 :=
    div_pos (add_pos zero_lt_one (h.1 _)) (Real.sqrt_pos.mpr (by norm_num))
  exact (not_le_of_gt hpos) (by simpa [zeroFamily, realize] using bound)

def squaredEvidence :
    Registration squaredArena.{u} (type_of% @distance_eigenvector_sq_sum_lower_bound.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@distance_eigenvector_sq_sum_lower_bound.{u}, zeroFamily, squared_rejected⟩
  sensitivity := singleRoleSensitivity squaredArena.Law squared_rejected
  dependence := sumDependence

def normalizedEvidence :
    Registration normalizedArena.{u} (type_of% @distance_eigenvector_positive_vanishing_correction.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@distance_eigenvector_positive_vanishing_correction.{u}, zeroFamily, normalized_rejected⟩
  sensitivity := singleRoleSensitivity normalizedArena.Law normalized_rejected
  dependence := sumDependence

def squaredRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@distance_eigenvector_sq_sum_lower_bound.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.GraphEstimate.CoordinateSum.squaredUnit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.GraphEstimate.CoordinateSum.squaredEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨squaredArena⟩
  objectArena := .source ⟨squaredArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source squaredArena ⟨squaredEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v => letI := p.2; ∑ i, v i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.PerronDiameter.GraphEstimate
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def normalizedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@distance_eigenvector_positive_vanishing_correction.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.GraphEstimate.CoordinateSum.normalizedUnit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.GraphEstimate.CoordinateSum.normalizedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨normalizedArena⟩
  objectArena := .source ⟨normalizedArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source normalizedArena ⟨normalizedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v => letI := p.2; ∑ i, v i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.PerronDiameter.GraphEstimate
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "arg", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms squaredRegistration
#print axioms normalizedRegistration

end CoordinateSum

end

end Reg.D5.S3.Combinatorics.SpectralGraph.PerronDiameter.GraphEstimate
