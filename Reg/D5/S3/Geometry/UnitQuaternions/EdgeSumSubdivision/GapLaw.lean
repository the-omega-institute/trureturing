import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Audits of the gap law: the observed value is a vertex of the iterated child as a function of
its label, and for the form roots an entry of the Gram matrix. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
open scoped InnerProductSpace

noncomputable section
universe u v

/-- The index set with two labels. -/
abbrev Two : Type u := ULift.{u} Bool

/-- The Euclidean plane. -/
abbrev Plane : Type v := EuclideanSpace ℝ (ULift.{v} Bool)

/-- The standard basis of the plane, labelled by the two labels. -/
def basis (i : Two.{u}) : Plane.{v} := EuclideanSpace.single ⟨i.down⟩ 1

theorem inner_basis (i j : Two.{u}) :
    ⟪basis.{u, v} i, basis.{u, v} j⟫_ℝ = (if i = j then 1 else 0) + 0 := by
  rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩ <;>
    simp [basis, EuclideanSpace.inner_single_left]

theorem basis_tame : LinearIndependent ℝ basis.{u, v} ∧ Tame basis.{u, v} :=
  formRoot_tame le_rfl inner_basis

theorem basis_weaklyTame : WeaklyTame basis.{u, v} := fun i j h =>
  (basis_tame.2.mirror_or_cone i j (by rintro rfl; norm_num at h)).resolve_left fun hm => by
    linarith [hm.1]

theorem norm_basis (i : Two.{u}) : ‖basis.{u, v} i‖ = 1 := by simp [basis]

theorem first_ne_second : (⟨false⟩ : Two.{u}) ≠ ⟨true⟩ := by simp

set_option linter.checkUnivs false in
abbrev Params : Type (max (u + 1) (v + 1)) :=
  Σ ι : Type u, Σ E : Type v, Σ _ : Fintype ι, Σ _ : DecidableEq ι,
    Σ _ : NormedAddCommGroup E, Σ _ : ι → E, List (Option ι)

abbrev vertexSignature : Signature.{max (u + 1) (v + 1), u, 0, v, 0} :=
  signature Params.{u, v} (fun p => p.1) (fun p => p.2.1)

/-- The vertex with label `i` of the iterated child at the address in the parameters. -/
def vertex (p : Params.{u, v}) (i : p.1) : p.2.1 :=
  letI := p.2.2.1
  letI := p.2.2.2.1
  letI := p.2.2.2.2.1
  face p.2.2.2.2.2.1 p.2.2.2.2.2.2 i

def actual : Realization vertexSignature.{u, v} :=
  realize vertexSignature (fun _ => vertex) (fun e => nomatch e)

/-- The family that reports the zero vector for every label. -/
def bad : Realization vertexSignature.{u, v} :=
  realize vertexSignature (fun _ p _ => letI := p.2.2.2.2.1; (0 : p.2.1)) (fun e => nomatch e)

theorem dependence : ObservationalDependence vertexSignature.{u, v} actual := by
  intro _
  refine ⟨⟨Two.{u}, Plane.{v}, inferInstance, inferInstance, inferInstance, basis, []⟩,
    ⟨false⟩, ⟨true⟩, ?_⟩
  change basis.{u, v} ⟨false⟩ ≠ basis.{u, v} ⟨true⟩
  exact fun h => first_ne_second (basis_tame.1.injective h)

namespace WeaklyTameGap

abbrev arena : Arena where
  signature := vertexSignature.{u, v}
  Law r := ∀ {ι : Type u} {E : Type v} [f : Fintype ι] [d : DecidableEq ι]
    [g : NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ι → E} (_ : WeaklyTame v)
    (w : List (Option ι)) (i j : ι),
    let p := r.readout () ⟨ι, E, f, d, g, v, w⟩ i
    let q := face v w j
    ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ ≤ 1 ∧
      (‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ = 1 ↔ ‖p‖ = ‖q‖ ∧ ‖p - q‖ ^ 2 = 2) ∧
      (LinearIndependent ℝ v → i ≠ j → 0 < ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ)

theorem badFails : ¬ arena.{u, v}.Law bad := by
  intro h
  have h0 := (h basis_weaklyTame [] ⟨false⟩ ⟨true⟩).2.2 basis_tame.1 first_ne_second
  change 0 < ‖(0 : Plane.{v})‖ * _ - ⟪(0 : Plane.{v}), _⟫_ℝ at h0
  simp at h0

def evidence : Registration arena.{u, v} (type_of% (@weaklyTame_gap.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weaklyTame_gap.{u, v}, bad, badFails⟩
  sensitivity := sensitivity arena.Law actual bad badFails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weaklyTame_gap.{u, v}) (Realization vertexSignature.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw.weaklyTame_gap.audit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw.WeaklyTameGap.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨evidence.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout :=
    some (realize vertexSignature.{u, v} (fun _ => vertex) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
    definition := none
    coordinates := #[0, 1, 6, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "value"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WeaklyTameGap

namespace WeaklyTameSquareLaw

abbrev arena : Arena where
  signature := vertexSignature.{u, v}
  Law r := ∀ {ι : Type u} {E : Type v} [f : Fintype ι] [d : DecidableEq ι]
    [g : NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ι → E} (_ : LinearIndependent ℝ v)
    (_ : WeaklyTame v) (_ : ∀ i j, ∃ z : ℤ, ⟪v i, v j⟫_ℝ = z) (w : List (Option ι)) {i j : ι}
    (_ : i ≠ j),
    let p := r.readout () ⟨ι, E, f, d, g, v, w⟩ i
    let q := face v w j
    ((∃ z : ℤ, ‖p‖ ^ 2 * ‖q‖ ^ 2 = (z : ℝ) ^ 2) ↔ ‖p‖ = ‖q‖) ∧
      (‖p‖ = ‖q‖ → ‖p - q‖ ^ 2 = 2 ∧ ‖p‖ ^ 2 * ‖q‖ ^ 2 = (⟪p, q⟫_ℝ + 1) ^ 2)

theorem badFails : ¬ arena.{u, v}.Law bad := by
  intro h
  have h0 := (h basis_tame.1 basis_weaklyTame
    (fun i j => ⟨if i = j then 1 else 0, by rw [inner_basis]; split_ifs <;> simp⟩) []
    first_ne_second).1.mp ⟨0, by
      change ‖(0 : Plane.{v})‖ ^ 2 * _ = _
      simp⟩
  change ‖(0 : Plane.{v})‖ = ‖basis.{u, v} ⟨true⟩‖ at h0
  rw [norm_basis, norm_zero] at h0
  exact zero_ne_one h0

def evidence : Registration arena.{u, v} (type_of% (@weaklyTame_square_law.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weaklyTame_square_law.{u, v}, bad, badFails⟩
  sensitivity := sensitivity arena.Law actual bad badFails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weaklyTame_square_law.{u, v}) (Realization vertexSignature.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw.weaklyTame_square_law.audit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw.WeaklyTameSquareLaw.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨evidence.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout :=
    some (realize vertexSignature.{u, v} (fun _ => vertex) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
    definition := none
    coordinates := #[0, 1, 6, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "value"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WeaklyTameSquareLaw

namespace TameGap

abbrev arena : Arena where
  signature := vertexSignature.{u, v}
  Law r := ∀ {ι : Type u} {E : Type v} [f : Fintype ι] [d : DecidableEq ι]
    [g : NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ι → E} (_ : LinearIndependent ℝ v)
    (_ : Tame v) (w : List (Option ι)) {i j : ι} (_ : i ≠ j),
    let p := r.readout () ⟨ι, E, f, d, g, v, w⟩ i
    let q := face v w j
    (‖v i‖ = ‖v j‖ ∧ some i ∉ w ∧ some j ∉ w →
      ‖p‖ = ‖q‖ ∧ p - q = (-1 : ℤ) ^ w.count none • (v i - v j) ∧ ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ = 1) ∧
    (¬(‖v i‖ = ‖v j‖ ∧ some i ∉ w ∧ some j ∉ w) →
      ‖p‖ ≠ ‖q‖ ∧ 0 < ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ ∧ ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ < 1)

theorem badFails : ¬ arena.{u, v}.Law bad := by
  intro h
  have h0 := ((h basis_tame.1 basis_tame.2 [] first_ne_second).1
    ⟨by rw [norm_basis, norm_basis], by simp, by simp⟩).1
  change ‖(0 : Plane.{v})‖ = ‖basis.{u, v} ⟨true⟩‖ at h0
  rw [norm_basis, norm_zero] at h0
  exact zero_ne_one h0

def evidence : Registration arena.{u, v} (type_of% (@tame_gap.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tame_gap.{u, v}, bad, badFails⟩
  sensitivity := sensitivity arena.Law actual bad badFails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tame_gap.{u, v}) (Realization vertexSignature.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw.tame_gap.audit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw.TameGap.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨evidence.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout :=
    some (realize vertexSignature.{u, v} (fun _ => vertex) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
    definition := none
    coordinates := #[0, 1, 6, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "value"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TameGap

/-! The inner product of two vectors of the root, as a function of the second label. -/
namespace FormRootTame

set_option linter.checkUnivs false in
abbrev Params : Type (max (u + 1) (v + 1)) :=
  Σ ι : Type u, Σ E : Type v, Σ g : NormedAddCommGroup E,
    Σ _ : (letI := g; InnerProductSpace ℝ E), Σ _ : ι → E, ι

abbrev gramSignature : Signature.{max (u + 1) (v + 1), u, 0, 0, 0} :=
  signature Params.{u, v} (fun p => p.1) (fun _ => ℝ)

def gram (p : Params.{u, v}) (j : p.1) : ℝ :=
  letI := p.2.2.1
  letI := p.2.2.2.1
  ⟪p.2.2.2.2.1 p.2.2.2.2.2, p.2.2.2.2.1 j⟫_ℝ

def actual : Realization gramSignature.{u, v} :=
  realize gramSignature (fun _ => gram) (fun e => nomatch e)

/-- The family that reports the inner product one for every pair. -/
def bad : Realization gramSignature.{u, v} :=
  realize gramSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := gramSignature.{u, v}
  Law r := ∀ {ι : Type u} {E : Type v} [DecidableEq ι] [g : NormedAddCommGroup E]
    [s : InnerProductSpace ℝ E] {e : ι → E} {t : ℝ} (_ : 0 ≤ t)
    (_ : ∀ i j, r.readout () ⟨ι, E, g, s, e, i⟩ j = (if i = j then 1 else 0) + t),
    LinearIndependent ℝ e ∧ Tame e

theorem badFails : ¬ arena.{u, v}.Law bad := by
  intro h
  have h0 := h (ι := PUnit.{u + 1}) (E := Plane.{v}) (e := fun _ => 0) (t := 0) le_rfl
    (fun i j => by
      change (1 : ℝ) = _
      simp)
  exact h0.1.ne_zero PUnit.unit rfl

theorem dependence : ObservationalDependence gramSignature.{u, v} actual := by
  intro _
  refine ⟨⟨Two.{u}, Plane.{v}, inferInstance, inferInstance, basis, ⟨false⟩⟩,
    ⟨false⟩, ⟨true⟩, ?_⟩
  change ⟪basis.{u, v} ⟨false⟩, basis.{u, v} ⟨false⟩⟫_ℝ ≠
    ⟪basis.{u, v} ⟨false⟩, basis.{u, v} ⟨true⟩⟫_ℝ
  rw [inner_basis, inner_basis]
  simp

def evidence : Registration arena.{u, v} (type_of% (@formRoot_tame.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@formRoot_tame.{u, v}, bad, badFails⟩
  sensitivity := sensitivity arena.Law actual bad badFails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@formRoot_tame.{u, v}) (Realization gramSignature.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw.formRoot_tame.audit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw.FormRootTame.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨evidence.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout :=
    some (realize gramSignature.{u, v} (fun _ => gram) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
    definition := none
    coordinates := #[0, 1, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "body",
        "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FormRootTame

end
end Reg.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
