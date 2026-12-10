import D5.S3.Geometry.Riemannian.SphericalHeightRetraction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The initial height readout in the exact one-step height drop. -/

open LeanInformationAudit
open scoped InnerProductSpace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Riemannian.SphericalHeightRetraction

namespace Reg.D5.S3.Geometry.Riemannian.SphericalHeightRetraction

noncomputable section

universe u

private abbrev Parameters :=
  Σ E : Type u, Σ g : NormedAddCommGroup E,
    Σ _ : @InnerProductSpace ℝ E _ g.toSeminormedAddCommGroup, E

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun q => q.1) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ q x =>
    letI := q.2.1
    letI := q.2.2.1
    ⟪q.2.2.2, x⟫_ℝ) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {E : Type u} [g : NormedAddCommGroup E] [i : InnerProductSpace ℝ E]
    {p x : E}, ‖p‖ = 1 → ‖x‖ = 1 → ∀ η : ℝ,
    let t := R.readout () ⟨E, g, i, p⟩ x
    let d := √(1 + η ^ 2 * (1 - t ^ 2))
    t - ⟪p, step p η x⟫_ℝ = (η * (1 - t ^ 2) / (d * (d + 1))) * (d + 1 + η * t)

private abbrev TestSpace := EuclideanSpace ℝ (ULift.{u} (Fin 1))

private def north : TestSpace.{u} := EuclideanSpace.single ⟨0⟩ 1

private theorem north_unit : ‖north.{u}‖ = 1 := by
  rw [north, EuclideanSpace.single, PiLp.norm_single, norm_one]

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have hdrop := h north_unit north_unit 0
  have hfixed : step north.{u} 0 north = north :=
    (step_fixed_iff north_unit north_unit 0).2 (Or.inl rfl)
  simp [erased, realize, hfixed, real_inner_self_eq_norm_sq, north_unit] at hdrop

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨TestSpace.{u}, inferInstance, inferInstance, north⟩, north, 0, ?_⟩
  change ⟪north.{u}, north⟫_ℝ ≠ ⟪north.{u}, (0 : TestSpace.{u})⟫_ℝ
  simp [north_unit]

def source : Registration arena.{u} (type_of% @height_drop.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@height_drop.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@height_drop.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightRetraction.height_drop.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightRetraction.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ q x =>
    letI := q.2.1
    letI := q.2.2.1
    ⟪q.2.2.2, x⟫_ℝ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightRetraction
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Riemannian.SphericalHeightRetraction
