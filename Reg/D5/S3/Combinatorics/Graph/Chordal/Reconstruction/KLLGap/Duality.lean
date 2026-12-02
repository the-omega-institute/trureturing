import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Duality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! A finite-coordinate approximation duality reads the residual norm. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Duality

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit KLLChordalGap
open scoped BigOperators

noncomputable section

universe i u x

private abbrev Params := Σ I : Type i, Σ U : Type u, Σ X : Type x, Σ _ : Fintype I,
  Σ _ : NormedAddCommGroup X, Σ _ : NormedSpace ℝ X,
  Σ gu : AddCommGroup U, @Module ℝ U inferInstance gu.toAddCommMonoid

private abbrev sig : Signature where
  Params := Params.{i, u, x}
  State p := p.1 → p.2.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization sig.{i, u, x} :=
  realize sig (fun _ p z => by
    letI : Fintype p.1 := p.2.2.2.1
    letI : NormedAddCommGroup p.2.2.1 := p.2.2.2.2.1
    exact ‖z‖) (fun e => nomatch e)

private def rejected : Realization sig.{i, u, x} :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev law (R : Realization sig.{i, u, x}) : Prop :=
  ∀ {I : Type i} {U : Type u} {X : Type x} [fi : Fintype I]
    [nx : NormedAddCommGroup X] [sx : NormedSpace ℝ X] [gu : AddCommGroup U] [mu : Module ℝ U]
    [FiniteDimensional ℝ X] (D : U →ₗ[ℝ] (I → X)) (z : I → X),
    ∃ (b : U) (φ : I → X →L[ℝ] ℝ),
      (∑ j, ‖φ j‖) ≤ 1 ∧
      (∀ v : U, ∑ j, φ j (D v j) = 0) ∧
      R.readout () ⟨I, U, X, fi, nx, sx, gu, mu⟩ (z - D b) = ∑ j, φ j (z j)

private abbrev arena : Arena := ⟨sig.{i, u, x}, law.{i, u, x}⟩

private theorem rejected_law : ¬ law.{i, u, x} rejected := by
  intro h
  obtain ⟨_, φ, _, _, hbad⟩ := h (I := ULift.{i} Unit) (U := ULift.{u} ℝ)
    (X := ULift.{x} ℝ) 0 0
  change (-1 : ℝ) = ∑ j : ULift.{i} Unit, φ j 0 at hbad
  norm_num at hbad

def family : Registration arena.{i, u, x}
    (type_of% (@exists_best_approximation_dual.{i, u, x})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_best_approximation_dual.{i, u, x}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro other hne
        exact (hne (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨ULift.{i} Unit, ULift.{u} Unit, ULift.{x} ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩, 0,
      fun _ => ULift.up 1, ?_⟩
    simp [actual, realize, norm_eq_zero]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_best_approximation_dual.{i, u, x}) (Realization sig.{i, u, x}) Unit Unit where
  unitName := `KLLChordalGap.exists_best_approximation_dual.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Duality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{i, u, x}⟩
  objectArena := .source ⟨arena.{i, u, x}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Duality
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Duality
