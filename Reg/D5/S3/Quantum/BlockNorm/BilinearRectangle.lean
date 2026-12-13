import D5.S3.Quantum.BlockNorm.BilinearRectangle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.BilinearMap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

set_option autoImplicit false
-- Preserve three independent source universes even when the signature uses their max.
set_option linter.checkUnivs false

open scoped InnerProductSpace

namespace Reg.D5.S3.Quantum.BlockNorm.BilinearRectangle
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.BlockNorm.BilinearRectangle
noncomputable section

universe h e g

private abbrev Params :=
  (H : Type h) × (nH : NormedAddCommGroup H) × (_ : @InnerProductSpace ℂ H _ nH.toSeminormedAddCommGroup) ×
  (E : Type e) × (G : Type g) × (nE : NormedAddCommGroup E) × (_ : @InnerProductSpace ℂ E _ nE.toSeminormedAddCommGroup) ×
  (nG : NormedAddCommGroup G) × @InnerProductSpace ℂ G _ nG.toSeminormedAddCommGroup

private abbrev State (p : Params.{h,e,g}) := p.1

private abbrev signature : Signature where
  Params := Params.{h,e,g}
  State := State
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe (p : Params.{h,e,g}) (x : State p) : ℝ :=
  letI : NormedAddCommGroup p.1 := p.2.1
  ‖x‖

private def actual : Realization signature.{h,e,g} :=
  realize signature (fun _ => observe) (fun a => nomatch a)

private def law (R : Realization signature.{h,e,g}) : Prop :=
  ∀ {H : Type h} [nH : NormedAddCommGroup H] [iH : InnerProductSpace ℂ H]
    {E : Type e} {G : Type g}
    [nE : NormedAddCommGroup E] [iE : InnerProductSpace ℂ E]
    [nG : NormedAddCommGroup G] [iG : InnerProductSpace ℂ G]
    (F : E →ₗ[ℂ] G →ₗ[ℂ] H) (_hF : ∀ e g, ‖F e g‖ ≤ ‖e‖ * ‖g‖)
    (e : Fin 2 → E) (g : Fin 2 → G) (_he : Orthonormal ℂ e) (_hg : Orthonormal ℂ g),
    let a := F (e 0) (g 0)
    let b := F (e 0) (g 1)
    let c := F (e 1) (g 0)
    let d := F (e 1) (g 1)
    (R.readout () ⟨H,nH,iH,E,G,nE,iE,nG,iG⟩ a ^ 2 +
      ‖b‖ ^ 2 +
      ‖c‖ ^ 2 +
      ‖d‖ ^ 2 +
      2 * (‖⟪a, d⟫_ℂ‖ + ‖⟪b, c⟫_ℂ‖) ≤ 4) ∧
    (‖⟪a, d⟫_ℂ‖ + ‖⟪b, c⟫_ℂ‖ ≤
      Real.sqrt ((1 - ‖a‖ ^ 2) * (1 - ‖d‖ ^ 2)) +
      Real.sqrt ((1 - ‖b‖ ^ 2) * (1 - ‖c‖ ^ 2)))

private abbrev arena : Arena where
  signature := signature.{h,e,g}
  Law := law

private abbrev Site := EuclideanSpace ℂ (ULift (Fin 2))
private abbrev OutputSite := EuclideanSpace ℂ (ULift Unit)
private def frame : Fin 2 → Site.{e} :=
  fun i => EuclideanSpace.basisFun (ULift.{e} (Fin 2)) ℂ (ULift.up i)

private theorem frame_orthonormal : Orthonormal ℂ frame.{e} :=
  (EuclideanSpace.basisFun (ULift.{e} (Fin 2)) ℂ).orthonormal.comp ULift.up ULift.up_injective

private def unitVector : OutputSite.{h} :=
  EuclideanSpace.basisFun (ULift.{h} Unit) ℂ ⟨()⟩

private theorem unitVector_norm : ‖unitVector.{h}‖ = 1 :=
  (EuclideanSpace.basisFun (ULift.{h} Unit) ℂ).orthonormal.norm_eq_one ⟨()⟩

private abbrev siteParam : Params.{h,e,g} :=
  ⟨OutputSite.{h}, inferInstance, inferInstance,
    Site.{e}, Site.{g}, inferInstance, inferInstance, inferInstance, inferInstance⟩

private def rejected : Realization signature.{h,e,g} :=
  realize signature (fun _ _ _ => 3) (fun a => nomatch a)

private theorem rejectedFails : ¬ arena.{h,e,g}.Law rejected := by
  intro claim
  have test := (claim (H := OutputSite.{h}) (E := Site.{e}) (G := Site.{g}) 0
    (fun x y => by simpa using mul_nonneg (norm_nonneg x) (norm_nonneg y))
    frame frame frame_orthonormal frame_orthonormal).1
  norm_num [rejected, realize] at test

private def coord : Site.{e} →ₗ[ℂ] ℂ :=
  PiLp.projₗ (𝕜 := ℂ) 2 (fun _ => ℂ) (ULift.up (0 : Fin 2))

private def rankOne : Site.{e} →ₗ[ℂ] Site.{g} →ₗ[ℂ] OutputSite.{h} :=
  (LinearMap.lsmul ℂ OutputSite).compl₁₂ coord (coord.smulRight unitVector)

private theorem rankOne_contractive (x : Site.{e}) (y : Site.{g}) :
    ‖rankOne.{h,e,g} x y‖ ≤ ‖x‖ * ‖y‖ := by
  change ‖coord x • (coord y • unitVector.{h})‖ ≤ ‖x‖ * ‖y‖
  rw [norm_smul, norm_smul, unitVector_norm, mul_one]
  exact mul_le_mul (PiLp.norm_apply_le x _) (PiLp.norm_apply_le y _)
    (norm_nonneg _) (norm_nonneg _)

private theorem rankOne_corner : rankOne.{h,e,g} (frame 0) (frame 0) = unitVector := by
  have hcoord : coord (frame.{e} 0) = 1 := by
    simp [coord, frame, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hcoord' : coord (frame.{g} 0) = 1 := by
    simp [coord, frame, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  change coord (frame.{e} 0) • (coord (frame.{g} 0) • unitVector) = _
  simp [hcoord, hcoord']

/-- The two states come from actual admissible inputs with the same frames and dictionaries. -/
theorem bilinearReadoutWitness :
    ∃ F₀ F₁ : Site.{e} →ₗ[ℂ] Site.{g} →ₗ[ℂ] OutputSite.{h},
      (∀ x y, ‖F₀ x y‖ ≤ ‖x‖ * ‖y‖) ∧
      (∀ x y, ‖F₁ x y‖ ≤ ‖x‖ * ‖y‖) ∧
      Orthonormal ℂ frame.{e} ∧ Orthonormal ℂ frame.{g} ∧
      actual.readout () siteParam (F₀ (frame 0) (frame 0)) = 0 ∧
      actual.readout () siteParam (F₁ (frame 0) (frame 0)) = 1 := by
  refine ⟨0, rankOne, ?_, rankOne_contractive, frame_orthonormal, frame_orthonormal, ?_, ?_⟩
  · intro x y
    simpa using mul_nonneg (norm_nonneg x) (norm_nonneg y)
  · change ‖(0 : OutputSite.{h})‖ = 0
    exact norm_zero
  · change ‖rankOne.{h,e,g} (frame 0) (frame 0)‖ = 1
    rw [rankOne_corner, unitVector_norm]

private theorem dependence : ObservationalDependence signature.{h,e,g} actual := by
  intro _
  obtain ⟨F₀, F₁, _, _, _, _, hzero, hone⟩ := bilinearReadoutWitness.{h,e,g}
  refine ⟨siteParam, F₀ (frame 0) (frame 0), F₁ (frame 0) (frame 0), ?_⟩
  rw [hzero, hone]
  exact zero_ne_one

private theorem sensitivity : Sensitivity arena.{h,e,g} actual := by
  constructor
  · intro role
    refine ⟨rejected, ?_, rfl, rejectedFails⟩
    intro j hne
    exact (hne (Subsingleton.elim _ _)).elim
  · intro a
    exact nomatch a

def bilinearEvidence : Registration arena.{h,e,g} (type_of% (@bilinear_cap.{h,e,g})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bilinear_cap.{h,e,g}, rejected, rejectedFails⟩
  sensitivity := sensitivity
  dependence := dependence

/-- The scoped norm of the first corner in the balanced conjunct. -/
def bilinearAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bilinear_cap.{h,e,g}) (Realization signature.{h,e,g}) Unit Unit where
  unitName := .str ``bilinearEvidence "unit"
  realizationName := ``bilinearEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{h,e,g}⟩
  objectArena := .source ⟨arena.{h,e,g}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{h,e,g} ⟨bilinearEvidence.{h,e,g}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observe) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.BlockNorm.BilinearRectangle
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "fn", "arg", "fn", "arg", "fn", "arg", "fn", "arg",
          "fn", "arg", "fn", "arg", "fn", "arg"],
        stateBinder := 0, functionOperand := false, stateOperand := some #["arg"],
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S3.Quantum.BlockNorm.BilinearRectangle
