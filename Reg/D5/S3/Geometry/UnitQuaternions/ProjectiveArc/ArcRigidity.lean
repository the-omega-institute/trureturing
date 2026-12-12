import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.UnitQuaternions.ProjectiveArc.ArcRigidity
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.ProjectiveArc.ArcRigidity

open _root_.PositiveWeightComparison
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open scoped RealInnerProductSpace

noncomputable section
universe u

private abbrev Params :=
  Σ V : Type u, Σ group : NormedAddCommGroup V,
    Σ _ : (letI := group; InnerProductSpace ℝ V), Σ _ : V, V

private abbrev arcSignature : Signature.{u+1,u,0,u,0} :=
  signature Params.{u} (fun p => p.1) (fun p => p.1)

private def observe (p : Params.{u}) (z : p.1) : p.1 :=
  letI := p.2.1
  letI := p.2.2.1
  let ⟨e, f⟩ := p.2.2.2
  pinArc e f (projectiveAngle e z)

private def actual : Realization arcSignature.{u} :=
  realize arcSignature (fun _ => observe) (fun e => nomatch e)

private def bad : Realization arcSignature.{u} :=
  realize arcSignature (fun _ p _ => @Zero.zero p.1 p.2.1.toZero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := arcSignature.{u}
  Law R := ∀ {V : Type u} [group : NormedAddCommGroup V] [space : InnerProductSpace ℝ V]
    {e f z : V} (_ : ‖e‖ = 1) (_ : ‖f‖ = 1) (_ : ⟪e, f⟫ = 0) (_ : ‖z‖ = 1)
    {δ : ℝ} (_ : 0 < δ) (_ : δ < Real.pi / 2)
    (_ : projectiveAngle e z + projectiveAngle z (pinArc e f δ) = δ),
    z = R.readout () ⟨V, group, space, e, f⟩ z ∨
      z = -pinArc e f (projectiveAngle e z)

private abbrev Sample := EuclideanSpace ℝ (ULift.{u} (Fin 2))
private def sampleE : Sample.{u} := EuclideanSpace.single (ULift.up 0) 1
private def sampleF : Sample.{u} := EuclideanSpace.single (ULift.up 1) 1

private theorem normE : ‖sampleE.{u}‖ = 1 :=
  EuclideanSpace.orthonormal_single.norm_eq_one (ULift.up (0 : Fin 2))

private theorem normF : ‖sampleF.{u}‖ = 1 :=
  EuclideanSpace.orthonormal_single.norm_eq_one (ULift.up (1 : Fin 2))

private theorem orthogonal : ⟪sampleE.{u}, sampleF.{u}⟫ = 0 := by
  apply EuclideanSpace.orthonormal_single.inner_eq_zero
  exact fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)

private theorem sampleSpan {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ Real.pi / 2) :
    projectiveAngle sampleE.{u} (pinArc sampleE.{u} sampleF.{u} δ) = δ := by
  have h := projectiveAngle_pinArc normE.{u} normF.{u} orthogonal.{u}
    (s := 0) hδ₀ (by simpa using hδ)
  simpa [show pinArc sampleE.{u} sampleF.{u} 0 = sampleE.{u} by simp [pinArc]] using h

private theorem sampleSelf : projectiveAngle sampleE.{u} sampleE.{u} = 0 := by
  simp [projectiveAngle, normE]

private theorem badFails : ¬ arena.{u}.Law bad := by
  intro h
  let δ := Real.pi / 4
  have δpos : 0 < δ := by dsimp [δ]; linarith [Real.pi_pos]
  have δacute : δ < Real.pi / 2 := by dsimp [δ]; linarith [Real.pi_pos]
  have hsum : projectiveAngle sampleE.{u} sampleE.{u} +
      projectiveAngle sampleE.{u} (pinArc sampleE.{u} sampleF.{u} δ) = δ := by
    rw [sampleSelf, sampleSpan δpos.le δacute.le, zero_add]
  have rejected := h normE.{u} normF.{u} orthogonal.{u} normE.{u} δpos δacute hsum
  change sampleE.{u} = 0 ∨ sampleE.{u} = -pinArc sampleE.{u} sampleF.{u}
    (projectiveAngle sampleE.{u} sampleE.{u}) at rejected
  rw [sampleSelf, show pinArc sampleE.{u} sampleF.{u} 0 = sampleE.{u} by simp [pinArc]] at rejected
  have nonzero : sampleE.{u} ≠ 0 := by
    intro e
    have hn := normE.{u}
    rw [e, norm_zero] at hn
    exact zero_ne_one hn
  rcases rejected with hzero | hneg
  · exact nonzero hzero
  · have hcoord := congrArg (fun v : Sample.{u} => v (ULift.up 0)) hneg
    norm_num [sampleE, PiLp.single_apply] at hcoord

private theorem dependence : ObservationalDependence arcSignature.{u} actual := by
  intro _
  let δ := Real.pi / 4
  let endpoint := pinArc sampleE.{u} sampleF.{u} δ
  have δpos : 0 < δ := by dsimp [δ]; linarith [Real.pi_pos]
  have δacute : δ < Real.pi / 2 := by dsimp [δ]; linarith [Real.pi_pos]
  refine ⟨⟨Sample.{u}, inferInstance, inferInstance, sampleE.{u}, sampleF.{u}⟩,
    sampleE.{u}, endpoint, ?_⟩
  change pinArc sampleE.{u} sampleF.{u} (projectiveAngle sampleE.{u} sampleE.{u}) ≠
    pinArc sampleE.{u} sampleF.{u} (projectiveAngle sampleE.{u} endpoint)
  rw [sampleSelf, sampleSpan δpos.le δacute.le]
  intro e
  have h := sampleSpan.{u} δpos.le δacute.le
  rw [← e, show pinArc sampleE.{u} sampleF.{u} 0 = sampleE.{u} by simp [pinArc], sampleSelf] at h
  exact δpos.ne' h.symm

private def arcEvidence : Registration arena.{u} (type_of% @eq_or_eq_neg_pinArc_of_projectiveAngle_add.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eq_or_eq_neg_pinArc_of_projectiveAngle_add.{u}, bad, badFails⟩
  sensitivity := sensitivity arena.Law actual bad badFails
  dependence := dependence

private def arcAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eq_or_eq_neg_pinArc_of_projectiveAngle_add.{u}) (Realization arcSignature.{u}) Unit Unit where
  unitName := `PositiveWeightComparison.eq_or_eq_neg_pinArc_of_projectiveAngle_add.__information_unit
  realizationName := ``arcEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨arcEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arcSignature.{u} (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ProjectiveArc.ArcRigidity
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.ProjectiveArc.ArcRigidity
