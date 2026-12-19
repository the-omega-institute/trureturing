import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
import Reg.Support.DependentFamily

/-! Source-bound audits of the tensor reading of several unit-quaternion cells.

The audited observations are the least dimension `1 + 4 ^ N` as a function of the number of
cells, and the overlap table of the unit quaternions `1, i, j, k`. Each rejected law replaces the
observation by a constant. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank

open _root_.D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-! The least feature dimension as a function of the number of cells. -/
namespace Dimension

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ N => 1 + 4 ^ N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N →
    IsLeast {d : ℕ | ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin d),
      ∀ x y, tensorReading N x y = ⟪φ x, φ y⟫_ℝ} (r.readout () () N)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have heq := (tensorReading_least_feature_rank (N := 1) le_rfl).unique (h le_rfl)
  exact (by decide : (1 + 4 ^ 1 : ℕ) ≠ 1) heq

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @tensorReading_least_feature_rank) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tensorReading_least_feature_rank, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Dimension

def tensorReading_least_feature_rank_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@tensorReading_least_feature_rank) (Realization Dimension.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank.tensorReading_least_feature_rank_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank.Dimension.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Dimension.arena⟩
  objectArena := .source ⟨Dimension.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Dimension.arena ⟨Dimension.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Dimension.signature (fun _ _ N => 1 + 4 ^ N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The overlap of two of the unit quaternions `1, i, j, k`. -/
namespace OverlapTable

abbrev signature : Signature where
  Params := Fin 4
  State _ := Fin 4
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ i j => if i = j then (1 : ℝ) else 0) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ i j : Fin 4, ⟪(basis4 i : ℍ[ℝ]), (basis4 j : ℍ[ℝ])⟫_ℝ = r.readout () i j

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (if (0 : Fin 4) = 0 then (1 : ℝ) else 0) = 0 := (inner_basis4 0 0).symm.trans (h 0 0)
  simp at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(0 : Fin 4), 0, 1, fun h => ?_⟩
  have h' : (if (0 : Fin 4) = 0 then (1 : ℝ) else 0) = (if (0 : Fin 4) = 1 then (1 : ℝ) else 0) := h
  simp at h'

def source_registration : Registration arena (type_of% @inner_basis4) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inner_basis4, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end OverlapTable

def inner_basis4_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@inner_basis4) (Realization OverlapTable.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank.inner_basis4_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank.OverlapTable.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨OverlapTable.arena⟩
  objectArena := .source ⟨OverlapTable.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source OverlapTable.arena ⟨OverlapTable.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize OverlapTable.signature (fun _ i j => if i = j then (1 : ℝ) else 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
