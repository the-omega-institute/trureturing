import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw

/-! Audit of the integral edge law: the observed value is a vertex of the face as a function of
its label. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
open _root_.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw

noncomputable section
universe u

/-- The index set with two labels. -/
abbrev Two : Type u := ULift.{u} Bool

abbrev Params : Type (u + 1) :=
  Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, List (Option ι)

abbrev vertexSignature : Signature.{u + 1, u, 0, u, 0} :=
  signature Params.{u} (fun p => p.1) (fun p => p.1 → ℤ)

/-- The vertex with label `i` of the face at the address in the parameters. -/
def vertex (p : Params.{u}) (i : p.1) : p.1 → ℤ :=
  letI := p.2.1
  letI := p.2.2.1
  face standardRoot p.2.2.2 i

def actual : Realization vertexSignature.{u} :=
  realize vertexSignature (fun _ => vertex) (fun e => nomatch e)

/-- The family that reports the zero vector for every label. -/
def bad : Realization vertexSignature.{u} :=
  realize vertexSignature (fun _ p _ => (0 : p.1 → ℤ)) (fun e => nomatch e)

theorem dependence : ObservationalDependence vertexSignature.{u} actual := by
  intro _
  refine ⟨⟨Two.{u}, inferInstance, inferInstance, []⟩, ⟨false⟩, ⟨true⟩, ?_⟩
  change standardRoot (⟨false⟩ : Two.{u}) ≠ standardRoot ⟨true⟩
  intro h
  have := congrFun h ⟨true⟩
  simp [standardRoot] at this

namespace FormEdgeLaw

abbrev arena : Arena where
  signature := vertexSignature.{u}
  Law r := ∀ {ι : Type u} [f : Fintype ι] [d : DecidableEq ι] (t : ℕ) (w : List (Option ι))
    {i j : ι} (_ : i ≠ j),
    let p := r.readout () ⟨ι, f, d, w⟩ i
    let q := face standardRoot w j
    0 ≤ form t p q ∧
    (form t p p = form t q q ↔ some i ∉ w ∧ some j ∉ w) ∧
    (form t p p = form t q q →
      p - q = (-1 : ℤ) ^ w.count none • (standardRoot i - standardRoot j) ∧
      form t p p * form t q q = (form t p q + 1) ^ 2) ∧
    (form t p p ≠ form t q q →
      form t p q ^ 2 < form t p p * form t q q ∧
      form t p p * form t q q < (form t p q + 1) ^ 2) ∧
    (IsSquare (form t p p * form t q q) ↔ form t p p = form t q q)

theorem badFails : ¬ arena.{u}.Law bad := by
  intro h
  have h0 := (h (ι := Two.{u}) 0 [] (i := ⟨false⟩) (j := ⟨true⟩) (by simp)).2.1.mpr
    ⟨by simp, by simp⟩
  change form 0 (0 : Two.{u} → ℤ) 0 =
    form 0 (standardRoot (⟨true⟩ : Two.{u})) (standardRoot ⟨true⟩) at h0
  simp [form, standardRoot, Pi.single_apply] at h0

def evidence : Registration arena.{u} (type_of% (@form_edge_law.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@form_edge_law.{u}, bad, badFails⟩
  sensitivity := sensitivity arena.Law actual bad badFails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@form_edge_law.{u}) (Realization vertexSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw.form_edge_law.audit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw.FormEdgeLaw.evidence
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
    some (realize vertexSignature.{u} (fun _ => vertex) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FormEdgeLaw

end
end Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw
