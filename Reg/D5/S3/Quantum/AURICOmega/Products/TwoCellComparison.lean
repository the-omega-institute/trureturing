import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.TwoCellComparison
import Reg.Support.DependentFamily

/-! Source-bound audit of the ternary comparison structures on two
unit-quaternion cells.

The audited observation is the range condition `0 ≤ ε ∧ ε < 1` under which the joint reading
with weight `ε` is the reading of a ternary comparison structure. The rejected law replaces it by
`True`, which fails at `ε = 1`. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellComparison

open _root_.D5.S3.Quantum.AURICOmega.Products.TwoCellComparison
open _root_.D5.S3.Quantum.AURICOmega.TernaryComparisonGroup
open _root_.D5.S3.Quantum.AURICOmega.Products.TwoCellReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-! The range of weights realized by a comparison structure. -/
namespace Range

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ε => 0 ≤ ε ∧ ε < 1) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ ε : ℝ,
    (∃ C : TernaryComparison (unitary ℍ[ℝ] × unitary ℍ[ℝ]), C.kappa = reading ε) ↔ r.readout () () ε

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h2 := (exists_ternaryComparison_reading_iff 1).1 ((h 1).2 trivial)
  norm_num at h2

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, fun h => ?_⟩
  have h' : (0 ≤ (0 : ℝ) ∧ (0 : ℝ) < 1) = (0 ≤ (1 : ℝ) ∧ (1 : ℝ) < 1) := h
  have h2 := cast h' (by norm_num)
  norm_num at h2

def source_registration : Registration arena (type_of% @exists_ternaryComparison_reading_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_ternaryComparison_reading_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Range

def exists_ternaryComparison_reading_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_ternaryComparison_reading_iff) (Realization Range.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellComparison.exists_ternaryComparison_reading_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellComparison.Range.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Range.arena⟩
  objectArena := .source ⟨Range.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Range.arena ⟨Range.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Range.signature (fun _ _ ε => 0 ≤ ε ∧ ε < 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellComparison
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellComparison
