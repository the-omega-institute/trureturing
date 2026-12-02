import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.BanachGeometry.FiniteCircularProfile
import Reg.Support.SingleDependentReadout

open FiniteCircular LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.BanachGeometry.FiniteCircularProfile

noncomputable section

open scoped BigOperators

private abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ m n => balancedTotal m n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {m n : ℕ} (_hm : 2 ≤ m) (_hn : 0 < n)
    (s : Fin n → ℕ) (_hs : ∑ j, s j = m),
    ∑ j, profile m (s j) ≤ R.readout () m n

private theorem profile_two_two : profile 2 2 = 0 := by
  have h : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  norm_num [profile, α, h, Real.sin_pi]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h' := h (m := 2) (n := 1) (by decide) (by decide) (fun _ => 2) (by simp)
  change (∑ j : Fin 1, profile 2 ((fun _ : Fin 1 => 2) j)) ≤ (-1 : ℝ) at h'
  norm_num [profile_two_two] at h'

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨2, 1, 2, ?_⟩
  change balancedTotal 2 1 ≠ balancedTotal 2 2
  have h : profile 2 1 = 1 := by norm_num [profile, α, Real.sin_pi_div_two]
  norm_num [balancedTotal, profile_two_two, h]

def family : Registration arena (type_of% (@profile_sum_le_balanced)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@profile_sum_le_balanced, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@profile_sum_le_balanced) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.BanachGeometry.FiniteCircularProfile.unit
  realizationName := `Reg.D5.S3.Analytic.BanachGeometry.FiniteCircularProfile.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m n => balancedTotal m n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.BanachGeometry.FiniteCircularProfile
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.BanachGeometry.FiniteCircularProfile
