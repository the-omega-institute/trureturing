import D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyUpperBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readouts for the finite and limiting Ramsey upper bounds. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyUpperBound

open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout

noncomputable section

private abbrev thresholdSignature := signature Unit (fun _ => Nat) (fun _ => Nat)

private def finiteArena : Arena where
  signature := thresholdSignature
  Law R := ∀ a : Nat, 1 ≤ a → R.readout () () a ≤ 5 * a / 2 + 2

private def limitArena : Arena where
  signature := thresholdSignature
  Law R :=
    sSup ((fun m : Nat => (↑(R.readout () () m - 1) : ℝ) / m) '' Set.Ici 2) ≤ (5 : ℝ) / 2

private def rejected : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ _ => 10) (fun e => nomatch e)

private theorem threshold_dependence : ramsey 1 ≠ ramsey 2 := by
  have h₁ := ramsey_le_five_halves 1 (by decide)
  have h₂ := spanning_order_le_ramsey 2
  omega

private theorem finite_rejects : ¬ finiteArena.Law rejected := by
  intro h
  have h₁ : (10 : Nat) ≤ 5 * 1 / 2 + 2 := h 1 (by decide)
  norm_num at h₁

private theorem limit_rejects : ¬ limitArena.Law rejected := by
  intro h
  let S := (fun m : Nat => (9 : ℝ) / m) '' Set.Ici 2
  change sSup S ≤ (5 : ℝ) / 2 at h
  have hb : BddAbove S := by
    refine ⟨9, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    have hm' : 2 ≤ m := hm
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hm₀ : (0 : ℝ) < m := by linarith
    apply (div_le_iff₀ hm₀).mpr
    linarith
  have hmem : (9 : ℝ) / 2 ∈ S := ⟨2, by simp, by norm_num⟩
  have hbound := (le_csSup hb hmem).trans h
  norm_num at hbound

private def finiteFamily : Registration finiteArena (type_of% ramsey_le_five_halves) where
  actual := realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨ramsey_le_five_halves, rejected, finite_rejects⟩
  sensitivity := sensitivity finiteArena.Law _ rejected finite_rejects
  dependence := by
    intro _
    exact ⟨(), (1 : Nat), (2 : Nat), threshold_dependence⟩

private def limitFamily : Registration limitArena (type_of% ramsey_ratio_sup_le_five_halves) where
  actual := realize thresholdSignature (fun _ _ m => ramsey (m - 1)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨ramsey_ratio_sup_le_five_halves, rejected, limit_rejects⟩
  sensitivity := sensitivity limitArena.Law _ rejected limit_rejects
  dependence := by
    intro _
    exact ⟨(), (2 : Nat), (3 : Nat), threshold_dependence⟩

def finiteRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    ramsey_le_five_halves (Realization thresholdSignature) Unit Unit where
  unitName := Lean.Name.str ``ramsey_le_five_halves "__information_unit"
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
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyUpperBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def limitRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    ramsey_ratio_sup_le_five_halves (Realization thresholdSignature) Unit Unit where
  unitName := Lean.Name.str ``ramsey_ratio_sup_le_five_halves "__information_unit"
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
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyUpperBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "fn", "arg", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyUpperBound
