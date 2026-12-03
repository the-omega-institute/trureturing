import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.BanachGeometry.FiniteCircularConstant
import Reg.Support.SingleDependentReadout

open FiniteCircular LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.BanachGeometry.FiniteCircularConstant

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ m n => circularConstant m n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {m n : ℕ} (_hm : 2 ≤ m) (_hn : 0 < n),
    R.readout () m n =
      1 + ((↑(n - m % n) : ℝ) * Real.sin ((m / n : ℕ) * (Real.pi / m)) +
        ((m % n : ℕ) : ℝ) * Real.sin ((↑(m / n + 1 : ℕ) : ℝ) * (Real.pi / m))) /
        ((m : ℝ) * Real.sin (Real.pi / m))

private theorem constant_two_one : circularConstant 2 1 = 1 := by
  rw [circularConstant_eq (by decide : 2 ≤ 2) (by decide : 0 < 1)]
  have h : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  norm_num [h, Real.sin_pi]

private theorem constant_two_two : circularConstant 2 2 = 2 := by
  rw [circularConstant_eq (by decide : 2 ≤ 2) (by decide : 0 < 2)]
  norm_num [Real.sin_pi_div_two]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h' := h (m := 2) (n := 1) (by decide) (by decide)
  change (0 : ℝ) = _ at h'
  rw [← circularConstant_eq (by decide : 2 ≤ 2) (by decide : 0 < 1),
    constant_two_one] at h'
  exact zero_ne_one h'

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨2, 1, 2, ?_⟩
  change circularConstant 2 1 ≠ circularConstant 2 2
  rw [constant_two_one, constant_two_two]
  norm_num

def family : Registration arena (type_of% (@circularConstant_eq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@circularConstant_eq, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@circularConstant_eq) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.BanachGeometry.FiniteCircularConstant.unit
  realizationName := `Reg.D5.S3.Analytic.BanachGeometry.FiniteCircularConstant.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m n => circularConstant m n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.BanachGeometry.FiniteCircularConstant
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.BanachGeometry.FiniteCircularConstant
