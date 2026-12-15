import D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLowerBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Threshold readouts for the finite and limiting balanced Ramsey lower bounds. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLowerBound

open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev thresholdSignature := signature Unit (fun _ => Nat) (fun _ => Nat)

private def finiteArena : Arena where
  signature := thresholdSignature
  Law R := ∀ a : Nat, 7 ≤ a → 2 * a + 2 + 2 * ((2 * a + 1) / 14) ≤ R.readout () () a

private def limitArena : Arena where
  signature := thresholdSignature
  Law R :=
    (16 : ℝ) / 7 ≤ sSup ((fun m : Nat => (↑(R.readout () () m - 1) : ℝ) / m) '' Set.Ici 2)

private def rejected : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem threshold_dependence : ramsey 7 ≠ ramsey 12 := by
  have h₇ := ramsey_le_linear 7
  have h₁₂ := spanning_order_le_ramsey 12
  omega

private theorem finite_rejects : ¬ finiteArena.Law rejected := by
  intro h
  have h₇ : 2 * 7 + 2 + 2 * ((2 * 7 + 1) / 14) ≤ (0 : Nat) := h 7 le_rfl
  norm_num at h₇

private theorem limit_rejects : ¬ limitArena.Law rejected := by
  intro h
  let S := (fun m : Nat => (↑((0 : Nat) - 1) : ℝ) / m) '' Set.Ici 2
  change (16 : ℝ) / 7 ≤ sSup S at h
  have hS : S = {(0 : ℝ)} := by
    ext r
    simp only [S, Nat.zero_sub, Nat.cast_zero, zero_div, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ => hr.symm, fun hr => ⟨2, by simp, hr.symm⟩⟩
  rw [hS, csSup_singleton] at h
  norm_num at h

private def finiteFamily : Registration finiteArena (type_of% ramsey_ge_sixteen_class) where
  actual := realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨ramsey_ge_sixteen_class, rejected, finite_rejects⟩
  sensitivity := sensitivity finiteArena.Law _ rejected finite_rejects
  dependence := fun _ => ⟨(), (7 : Nat), (12 : Nat), threshold_dependence⟩

private def limitFamily :
    Registration limitArena (type_of% sixteen_sevenths_le_ramsey_ratio_sup) where
  actual := realize thresholdSignature (fun _ _ m => ramsey (m - 1)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨sixteen_sevenths_le_ramsey_ratio_sup, rejected, limit_rejects⟩
  sensitivity := sensitivity limitArena.Law _ rejected limit_rejects
  dependence := fun _ => ⟨(), (8 : Nat), (13 : Nat), threshold_dependence⟩

def finiteRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    ramsey_ge_sixteen_class (Realization thresholdSignature) Unit Unit where
  unitName := Lean.Name.str ``ramsey_ge_sixteen_class "__information_unit"
  realizationName := ``finiteFamily
  realizationSource := none
  generated := false
  arena := .source ⟨finiteArena⟩
  objectArena := .source ⟨finiteArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source finiteArena ⟨finiteFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLowerBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def limitRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    sixteen_sevenths_le_ramsey_ratio_sup (Realization thresholdSignature) Unit Unit where
  unitName := Lean.Name.str ``sixteen_sevenths_le_ramsey_ratio_sup "__information_unit"
  realizationName := ``limitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source limitArena ⟨limitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ m => ramsey (m - 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLowerBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "fn", "arg", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLowerBound
