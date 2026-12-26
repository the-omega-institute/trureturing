import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapSharpness

/-! Audit of the sharpness theorem: the observed value is the gap of an edge as a function of its
second label. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapSharpness

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
open _root_.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw
open _root_.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapSharpness

noncomputable section
universe u

/-- The index set with two labels. -/
abbrev Two : Type u := ULift.{u} Bool

abbrev Params : Type (u + 1) :=
  Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, Σ _ : ℕ, Σ _ : List (Option ι), ι

abbrev gapSignature : Signature.{u + 1, u, 0, 0, 0} :=
  signature Params.{u} (fun p => p.1) (fun _ => ℝ)

/-- The gap of the vertices with labels `i` and `j`, with `i` and the address in the
parameters. -/
def edgeGap (p : Params.{u}) (j : p.1) : ℝ :=
  letI := p.2.1
  letI := p.2.2.1
  gap p.2.2.2.1 (face standardRoot p.2.2.2.2.1 p.2.2.2.2.2) (face standardRoot p.2.2.2.2.1 j)

def actual : Realization gapSignature.{u} :=
  realize gapSignature (fun _ => edgeGap) (fun e => nomatch e)

/-- The family that reports the gap one for every edge. -/
def bad : Realization gapSignature.{u} :=
  realize gapSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := gapSignature.{u}
  Law r := ∀ {ι : Type u} [f : Fintype ι] [d : DecidableEq ι] (t : ℕ),
    let G : Set ℝ := {δ | ∃ (w : List (Option ι)) (i j : ι),
      form t (face standardRoot w i) (face standardRoot w i) ≠
        form t (face standardRoot w j) (face standardRoot w j) ∧
      δ = r.readout () ⟨ι, f, d, t, w, i⟩ j}
    1 ∉ G ∧ (IsLUB G 1 ↔ 3 ≤ Fintype.card ι) ∧
      (Fintype.card ι = 2 → IsGreatest G (√((1 + t) * (2 + 4 * t)) - (1 + 2 * t)))

theorem unequal : form 0 (face standardRoot [some ⟨true⟩] (⟨false⟩ : Two.{u}))
      (face standardRoot [some ⟨true⟩] ⟨false⟩) ≠
    form 0 (face standardRoot [some ⟨true⟩] (⟨true⟩ : Two.{u}))
      (face standardRoot [some ⟨true⟩] ⟨true⟩) := by
  intro h
  exact ((form_edge_law 0 [some ⟨true⟩] (i := (⟨false⟩ : Two.{u})) (j := ⟨true⟩)
    (by simp)).2.1.mp h).2 (by simp)

theorem badFails : ¬ arena.{u}.Law bad := fun h =>
  (h (ι := Two.{u}) 0).1 ⟨[some ⟨true⟩], ⟨false⟩, ⟨true⟩, unequal, rfl⟩

theorem dependence : ObservationalDependence gapSignature.{u} actual := by
  intro _
  refine ⟨⟨Two.{u}, inferInstance, inferInstance, 0, [], ⟨false⟩⟩, ⟨false⟩, ⟨true⟩, ?_⟩
  change gap 0 (standardRoot (⟨false⟩ : Two.{u})) (standardRoot ⟨false⟩) ≠
    gap 0 (standardRoot (⟨false⟩ : Two.{u})) (standardRoot ⟨true⟩)
  simp [gap, form, standardRoot, Pi.single_apply]

def evidence : Registration arena.{u} (type_of% (@isLUB_gap_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isLUB_gap_iff.{u}, bad, badFails⟩
  sensitivity := sensitivity arena.Law actual bad badFails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isLUB_gap_iff.{u}) (Realization gapSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapSharpness.isLUB_gap_iff.audit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapSharpness.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout :=
    some (realize gapSignature.{u} (fun _ => edgeGap) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapSharpness
    definition := none
    coordinates := #[0, 3, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "value", "arg", "body", "arg", "body", "arg",
        "body", "arg", "body", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapSharpness
