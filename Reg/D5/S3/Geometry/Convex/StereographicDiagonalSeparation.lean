import D5.S3.Geometry.Convex.StereographicDiagonalSeparation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound audit of the diagonal comparison for stereographic separation. -/

open _root_.D5.S3.Geometry.Convex.StereographicDiagonalSeparation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open scoped InnerProductSpace

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.Convex.StereographicDiagonalSeparation

noncomputable section

universe u

private abbrev Inputs := Σ E : Type u, Σ N : NormedAddCommGroup E,
  letI := N
  Σ P : InnerProductSpace ℝ E, letI := P; Σ v : E, (ℝ ∙ v)ᗮ

private abbrev State (p : Inputs.{u}) : Type u :=
  letI := p.2.1
  letI := p.2.2.1
  (ℝ ∙ p.2.2.2.1)ᗮ

private abbrev sig := signature Inputs.{u} State (fun _ => ℝ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p d =>
    letI := p.2.1
    letI := p.2.2.1
    ‖p.2.2.2.2 - d‖ ^ 2) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {E : Type u} [N : NormedAddCommGroup E] [P : InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) (a b c d : (ℝ ∙ v)ᗮ) (_hmid : a + d = b + c),
    (∃ F : E →ᵃ[ℝ] ℝ,
      0 < F (stereoInvFun hv ((2 : ℝ) • a)) ∧ 0 < F (stereoInvFun hv ((2 : ℝ) • d)) ∧
      F (stereoInvFun hv ((2 : ℝ) • b)) ≤ 0 ∧ F (stereoInvFun hv ((2 : ℝ) • c)) ≤ 0) ↔
      R.readout () ⟨E, N, P, v, a⟩ d ≠ ‖b - c‖ ^ 2

private abbrev Test := EuclideanSpace ℝ (ULift.{u} (Fin 2))
private def pole : Test.{u} := EuclideanSpace.single ⟨0⟩ 1
private def transverse : Test.{u} := EuclideanSpace.single ⟨1⟩ 1

private theorem pole_norm : ‖pole.{u}‖ = 1 := by simp [pole]

private def axis : (ℝ ∙ pole.{u})ᗮ := by
  refine ⟨transverse, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_⟩
  rw [pole, EuclideanSpace.inner_single_left]
  simp [transverse, EuclideanSpace.single, show (⟨0⟩ : ULift.{u} (Fin 2)) ≠ ⟨1⟩ by decide]

private theorem norm_axis : ‖axis.{u}‖ = 1 := by
  change ‖transverse.{u}‖ = 1
  simp [transverse]

private theorem bad : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  let z : (ℝ ∙ pole.{u})ᗮ := 0
  have ha : (1 : ℝ) ≠ ‖z - z‖ ^ 2 := by simp
  have hf := (h pole_norm z z z z rfl).mpr ha
  have hne := (separates_iff_diagonal_sq_ne pole_norm z z z z rfl).mp hf
  exact hne rfl

def source : Registration arena.{u} (type_of% @separates_iff_diagonal_sq_ne.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨separates_iff_diagonal_sq_ne, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨⟨Test.{u}, inferInstance, inferInstance, pole, 0⟩, 0, axis, ?_⟩
    change ‖(0 : (ℝ ∙ pole.{u})ᗮ) - 0‖ ^ 2 ≠ ‖0 - axis.{u}‖ ^ 2
    simp only [zero_sub, norm_neg]
    rw [norm_axis]
    simp

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@separates_iff_diagonal_sq_ne.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``separates_iff_diagonal_sq_ne "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p d =>
    letI := p.2.1
    letI := p.2.2.1
    ‖p.2.2.2.2 - d‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.StereographicDiagonalSeparation
    definition := none
    coordinates := #[0, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Convex.StereographicDiagonalSeparation
