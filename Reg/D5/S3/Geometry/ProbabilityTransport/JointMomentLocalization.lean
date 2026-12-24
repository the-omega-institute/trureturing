import D5.S3.Geometry.ProbabilityTransport.JointMomentLocalization
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-! The joint-moment witness detects a change of the loss comparison budget. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointMomentLocalization

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open _root_.CostTransport.JointMomentLocalization

noncomputable section

private theorem dirac_mem_support (x : ℝ) : x ∈ (Measure.dirac x).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
  exact zero_lt_one

private def tripleCarrier : Measure ℝ := Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3


private abbrev RadiusSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ ρ => ρ) (fun a => nomatch a)

private def rejected : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ _ => 5) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RadiusSignature
  Law O := ∀ (Q : Measure ℝ) [IsFiniteMeasure Q] (F : ℝ → ℝ)
    (_hF : Continuous F) {x y z d ρ : ℝ} (_hx : x ∈ Q.support) (_hy : y ∈ Q.support)
    (_hz : z ∈ Q.support) (_hxy : x < y) (_hyz : y < z) (_hρ : 0 < ρ)
    (_hD : 2*d*(z-x) < |(z-y)*F x - (z-x)*F y + (y-x)*F z|),
    ∃ u : ℝ → ℝ, Integrable u Q ∧ Integrable (fun w => u w*w) Q ∧
      Integrable (fun w => u w*F w) Q ∧
      (∫ w, u w ∂Q) = 0 ∧ (∫ w, u w*w ∂Q) = 0 ∧
      (∫ w, |u w| ∂Q) ≤ ρ ∧ O.readout () () ρ*d < ∫ w, u w*F w ∂Q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let : IsFiniteMeasure tripleCarrier := by unfold tripleCarrier; infer_instance
  let F (w : ℝ) := |w-2|
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hs₁ : (1:ℝ) ∈ tripleCarrier.support := by
    simp only [tripleCarrier,Measure.support_add,mem_union]
    exact Or.inl (Or.inl (dirac_mem_support _))
  have hs₂ : (2:ℝ) ∈ tripleCarrier.support := by
    simp only [tripleCarrier,Measure.support_add,mem_union]
    exact Or.inl (Or.inr (dirac_mem_support _))
  have hs₃ : (3:ℝ) ∈ tripleCarrier.support := by
    simp only [tripleCarrier,Measure.support_add,mem_union]
    exact Or.inr (dirac_mem_support _)
  obtain ⟨u,hu,_,huF,_,_,hCost,hLoss⟩ := law tripleCarrier F hF (d := 1/4) (ρ := 1)
    hs₁ hs₂ hs₃ (by norm_num) (by norm_num) zero_lt_one (by norm_num [F])
  have hFBound : ∀ᵐ w ∂tripleCarrier, F w ≤ 1 := by
    norm_num [tripleCarrier,F,ae_add_measure_iff,ae_dirac_eq]
  have hPair : (∫ w, u w * F w ∂tripleCarrier) ≤ 1 := by
    refine (integral_mono_ae huF hu.abs ?_).trans hCost
    filter_upwards [hFBound] with w hw
    calc
      _ ≤ |u w*F w| := le_abs_self _
      _ = |u w| *F w := by rw [abs_mul,abs_of_nonneg (abs_nonneg _)]
      _ ≤ |u w| := by simpa using mul_le_mul_of_nonneg_left hw (abs_nonneg (u w))
  change 5*(1/4) < _ at hLoss
  linarith

def family : Registration arena (type_of% @exists_two_moment_pairing_gt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_two_moment_pairing_gt,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(),0,1,zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_two_moment_pairing_gt) (Realization RadiusSignature) Unit Unit where
  unitName := `CostTransport.JointMomentLocalization.exists_two_moment_pairing_gt.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointMomentLocalization.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RadiusSignature (fun _ _ d => d) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointMomentLocalization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointMomentLocalization
