import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.TwoCellReadingClassification
import Reg.Support.DependentFamily

/-! Source-bound audit of the classification of the joint readings of two unit-quaternion
cells.

The audited observation is the joint reading, as a function of its parameter. The rejected law
replaces it by zero, which fails for the joint reading with parameter one: it satisfies the four
conditions and is not zero. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingClassification

open _root_.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.Quantum.AURICOmega.Products.TwoCellReading
open _root_.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-! The joint reading, as a function of its parameter. -/
namespace Range

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := unitary ℍ[ℝ] × unitary ℍ[ℝ] → unitary ℍ[ℝ] × unitary ℍ[ℝ] → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ε => reading ε) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (κ : unitary ℍ[ℝ] × unitary ℍ[ℝ] → unitary ℍ[ℝ] × unitary ℍ[ℝ] → ℝ),
    (∃! ε : ℝ, (-1 ≤ ε ∧ ε ≤ 1) ∧ κ = r.readout () () ε) ↔
      (∀ g h x y : unitary ℍ[ℝ] × unitary ℍ[ℝ], κ (g * x * h) (g * y * h) = κ x y) ∧
        (∀ (n : ℕ) (p : Fin n → unitary ℍ[ℝ] × unitary ℍ[ℝ]) (c : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, c i * c j * κ (p i) (p j)) ∧
        (∀ v : unitary ℍ[ℝ], κ 1 (v, 1) = quaternionModel.kappa 1 v) ∧
        ∀ v : unitary ℍ[ℝ], κ 1 (1, v) = quaternionModel.kappa 1 v

/-- A joint reading determines its parameter. -/
private theorem reading_injective {ε δ : ℝ} (h : reading ε = reading δ) : ε = δ := by
  have h1 := congrFun (congrFun h ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]))
    (-((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]).1, -((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]).2)
  rwa [reading_neg_neg, reading_neg_neg] at h1

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hr := (existsUnique_reading_iff (reading 1)).1
    ⟨1, ⟨by norm_num, rfl⟩, fun ε hε => (reading_injective hε.2).symm⟩
  obtain ⟨ε, ⟨-, hε⟩, -⟩ := (h (reading 1)).2 hr
  have h1 := congrFun (congrFun hε ((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]))
    (-((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]).1, -((1, 1) : unitary ℍ[ℝ] × unitary ℍ[ℝ]).2)
  rw [reading_neg_neg] at h1
  exact one_ne_zero h1

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, fun h => ?_⟩
  exact zero_ne_one (reading_injective h)

def source_registration : Registration arena (type_of% @existsUnique_reading_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@existsUnique_reading_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Range

def existsUnique_reading_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@existsUnique_reading_iff) (Realization Range.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingClassification.existsUnique_reading_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingClassification.Range.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Range.arena⟩
  objectArena := .source ⟨Range.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Range.arena ⟨Range.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Range.signature (fun _ _ ε => reading ε) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReadingClassification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


end

end Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingClassification
