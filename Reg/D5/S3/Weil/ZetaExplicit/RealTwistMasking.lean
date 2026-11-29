import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Weil.ZetaExplicit.RealTwistMasking

/-! Exponential growth is essential to the resonant scalar divergence. -/

namespace Reg.D5.S3.Weil.ZetaExplicit.RealTwistMasking
open _root_.D5.S3.Weil.ZetaExplicit.RealTwistMasking
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit Filter MeasureTheory Set
noncomputable section

abbrev signature := UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)
def actual : Realization signature :=
  realize signature (fun _ _ => Real.exp) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law observation := ∀ k : ℕ, 1 ≤ k →
    let τ := (k:ℝ)*Real.pi/Real.log 2
    (∀ t : ℝ, 0 ≤ t → twistedError τ t ≤ -4*Real.exp (-t/8) ∧
      |twistedError τ t| ≤ 23*Real.exp (-t/8)) ∧
    (∀ φ B T x y : ℝ, 1 ≤ φ → 0 ≤ B → B ≤ T → 0 ≤ x → 0 ≤ y →
      B*(twistedError τ x/φ-twistedError τ y/φ)+T*twistedError τ y ≤ 0) ∧
    (∀ s : ℂ, 7/8 < s.re → s ≠ 1 →
      (∫ t : ℝ in Ioi 0, (twistedError τ t:ℂ)*Complex.exp ((1-s)*t)) =
        (signedLogDerivative τ s/s-signedLogDerivative τ 1)/(s-1)) ∧
    Tendsto (fun j : ℕ =>
      (observation.readout () () (6*j*Real.log 2)*scalarError τ (6*j*Real.log 2)+1)/
        (((2:ℝ)^j)^3)) atTop atTop

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have ht : Tendsto (fun j : ℕ => 1/(((2:ℝ)^j)^3)) atTop atTop := by
    simpa [rejected, realize] using (h 1 (by decide)).2.2.2
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have hd : Tendsto (fun j : ℕ => ((2:ℝ)^j)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp hp
  exact not_tendsto_nhds_of_tendsto_atTop ht 0 (by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hd)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change Real.exp 0 ≠ Real.exp 1
  exact Real.exp_injective.ne (by norm_num)

def evidence : Registration arena (type_of% @real_twist_masking_countermodel) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨real_twist_masking_countermodel, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@real_twist_masking_countermodel) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaExplicit.RealTwistMasking.real_twist_masking_countermodel.audit
  realizationName := `Reg.D5.S3.Weil.ZetaExplicit.RealTwistMasking.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => Real.exp) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaExplicit.RealTwistMasking
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "fn", "fn", "arg", "body",
        "fn", "arg", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end
end Reg.D5.S3.Weil.ZetaExplicit.RealTwistMasking
