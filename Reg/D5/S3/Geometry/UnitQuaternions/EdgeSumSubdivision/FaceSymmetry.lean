import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.FaceSymmetry

/-! Audit of the symmetry theorem: the observed value is the vertex set of the face as a function
of its address. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.FaceSymmetry

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
open _root_.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw
open _root_.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.FaceSymmetry

noncomputable section
universe u

/-- The index set with two labels. -/
abbrev Two : Type u := ULift.{u} Bool

abbrev Params : Type (u + 1) := Σ ι : Type u, Σ _ : Fintype ι, DecidableEq ι

abbrev faceSignature : Signature.{u + 1, u, 0, u, 0} :=
  signature Params.{u} (fun p => List (Option p.1)) (fun p => Set (p.1 → ℤ))

def vertexSet (p : Params.{u}) (w : List (Option p.1)) : Set (p.1 → ℤ) :=
  letI := p.2.1
  letI := p.2.2
  Set.range (face standardRoot w)

def actual : Realization faceSignature.{u} :=
  realize faceSignature (fun _ => vertexSet) (fun e => nomatch e)

/-- The family that reports the empty set at every address. -/
def bad : Realization faceSignature.{u} :=
  realize faceSignature (fun _ p _ => (∅ : Set (p.1 → ℤ))) (fun e => nomatch e)

theorem dependence : ObservationalDependence faceSignature.{u} actual := by
  intro _
  refine ⟨⟨Two.{u}, inferInstance, inferInstance⟩, [], [some ⟨true⟩], ?_⟩
  change Set.range (standardRoot : Two.{u} → Two.{u} → ℤ) ≠
    Set.range (child standardRoot (some ⟨true⟩))
  intro h
  have h0 : standardRoot (⟨false⟩ : Two.{u}) ∈
      Set.range (child (standardRoot : Two.{u} → Two.{u} → ℤ) (some ⟨true⟩)) :=
    h ▸ Set.mem_range_self _
  obtain ⟨k, hk⟩ := h0
  have hc := congrFun hk ⟨true⟩
  rcases k with ⟨_ | _⟩ <;> simp [child, standardRoot] at hc

namespace SymmetryOfFace

abbrev arena : Arena where
  signature := faceSignature.{u}
  Law r := ∀ {ι : Type u} [f : Fintype ι] [d : DecidableEq ι] (w : List (Option ι)),
    let F : Set (ι → ℤ) := r.readout () ⟨ι, f, d⟩ w
    (∀ σ : Equiv.Perm ι, (fun x : ι → ℤ => x ∘ σ.symm) '' F = F ↔ ∀ k, some k ∈ w → σ k = k) ∧
      Nat.card {σ : Equiv.Perm ι // (fun x : ι → ℤ => x ∘ σ.symm) '' F = F} =
        (Fintype.card ι - w.reduceOption.toFinset.card).factorial

theorem badFails : ¬ arena.{u}.Law bad := by
  intro h
  have h0 := ((h (ι := Two.{u}) [some ⟨true⟩]).1 (Equiv.swap ⟨false⟩ ⟨true⟩)).mp
    (Set.image_empty _) ⟨true⟩ (by simp)
  simp at h0

def evidence : Registration arena.{u} (type_of% (@face_symmetry.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@face_symmetry.{u}, bad, badFails⟩
  sensitivity := sensitivity arena.Law actual bad badFails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@face_symmetry.{u}) (Realization faceSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.FaceSymmetry.face_symmetry.audit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.FaceSymmetry.SymmetryOfFace.evidence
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
    some (realize faceSignature.{u} (fun _ => vertexSet) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.FaceSymmetry
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SymmetryOfFace

end
end Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.FaceSymmetry
