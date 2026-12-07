import D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The double integral depends on the observation depth. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition

open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (ℝ → ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ g z => transform (transform g) z) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun i g z => actual.readout i g z + 1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {g : ℝ → ℝ} {z : ℝ}, IntegrableOn g (Ioo 0 z) →
    R.readout () g z = Real.pi * ∫ y in Ioo 0 z, g y

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (g := fun _ => 0) (z := 0) (by simp)
  have hgood := transform_transform (g := fun _ => 0) (z := 0) (by simp)
  change transform (transform (fun _ => 0)) 0 + 1 = _ at hbad
  rw [hgood] at hbad
  simp at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨fun _ => 1, 0, 1, ?_⟩
  have hi (z : ℝ) : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 z) :=
    integrableOn_const measure_Ioo_lt_top.ne
  change transform (transform (fun _ => 1)) 0 ≠ transform (transform (fun _ => 1)) 1
  rw [transform_transform (hi 0), transform_transform (hi 1)]
  simpa using Real.pi_ne_zero.symm

def family : Registration arena (type_of% @transform_transform) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transform_transform, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transform_transform) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition.transform_transform.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev profileSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (ℕ → ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def profileActual : Realization profileSignature :=
  realize profileSignature (fun _ w z =>
    ∫ r in Ioo 0 z, ((∫ u : ℝ, multiplicityProfile w (r / (1 + u ^ 2))) / r) /
      Real.sqrt (z - r)) (fun e => nomatch e)

private def profileRejected : Realization profileSignature :=
  realize profileSignature (fun i w z => profileActual.readout i w z + 1) (fun e => nomatch e)

private def profileArena : Arena where
  signature := profileSignature
  Law R := ∀ (w : ℕ → ℝ), (∀ n, 0 ≤ w n) →
    Summable (fun n : ℕ => (n + 1 : ℝ) * w n) → ∀ {z : ℝ}, 0 < z → z ≤ 1 →
    R.readout () w z = Real.pi * ∫ y in Ioo 0 z, multiplicityProfile w y * y ^ (-3 / 2 : ℝ)

private theorem profile_rejected_law : ¬ profileArena.Law profileRejected := by
  intro h
  have hn (n : ℕ) : 0 ≤ (0 : ℝ) := le_rfl
  have hs : Summable (fun n : ℕ => (n + 1 : ℝ) * 0) := by simp
  have hbad := h (fun _ => 0) hn hs (z := 1) zero_lt_one le_rfl
  have hgood := profile_integral_abel_composition (fun _ => 0) hn hs (z := 1) zero_lt_one le_rfl
  change profileActual.readout () (fun _ => 0) 1 + 1 = _ at hbad
  change profileActual.readout () (fun _ => 0) 1 = _ at hgood
  rw [hgood] at hbad
  linarith

private def unitWeights (n : ℕ) : ℝ := if n = 0 then 1 else 0

private theorem unit_profile_apply (y : ℝ) : multiplicityProfile unitWeights y = y := by
  unfold multiplicityProfile
  rw [tsum_eq_single 0]
  · simp [unitWeights]
  · intro n hn
    simp [unitWeights, hn]

private theorem unit_profile_integral {z : ℝ} (hz : 0 < z) :
    (∫ y in Ioo (0 : ℝ) z, multiplicityProfile unitWeights y * y ^ (-3 / 2 : ℝ)) =
      2 * Real.sqrt z := by
  have hcalc : (∫ y in Ioo (0 : ℝ) z, multiplicityProfile unitWeights y *
      y ^ (-3 / 2 : ℝ)) = ∫ y in Ioo (0 : ℝ) z, y ^ (-1 / 2 : ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    have hy₀ : 0 < y := hy.1
    simp only [unit_profile_apply]
    conv_lhs => arg 1; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy₀]
    norm_num
  rw [hcalc, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hz.le,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)),
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, ← Real.sqrt_eq_rpow]
  ring

private theorem profile_dependence : ObservationalDependence profileSignature profileActual := by
  intro i
  refine ⟨unitWeights, 1 / 4, 1, ?_⟩
  have hn (n : ℕ) : 0 ≤ unitWeights n := by unfold unitWeights; split <;> positivity
  have hs : Summable (fun n : ℕ => (n + 1 : ℝ) * unitWeights n) := by
    have h : (fun n : ℕ => (n + 1 : ℝ) * unitWeights n) = unitWeights := by
      funext n
      by_cases hn₀ : n = 0 <;> simp [unitWeights, hn₀]
    rw [h]
    refine (hasSum_single (f := unitWeights) 0 fun n hn₀ => ?_).summable
    simp [unitWeights, hn₀]
  have hread (z : ℝ) (hz : 0 < z) (hz₁ : z ≤ 1) :
      profileActual.readout i unitWeights z = Real.pi * (2 * Real.sqrt z) := by
    calc
      _ = Real.pi * ∫ y in Ioo 0 z, multiplicityProfile unitWeights y *
          y ^ (-3 / 2 : ℝ) :=
        profile_integral_abel_composition unitWeights hn hs hz hz₁
      _ = _ := by rw [unit_profile_integral hz]
  rw [hread (1 / 4) (by norm_num) (by norm_num), hread 1 one_pos le_rfl]
  exact (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num))
    Real.pi_pos).ne

def profileFamily : Registration profileArena (type_of% @profile_integral_abel_composition) where
  actual := profileActual
  bridge := Iff.rfl
  variation := ⟨@profile_integral_abel_composition, profileRejected, profile_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity profileArena.Law
    profileActual profileRejected profile_rejected_law
  dependence := profile_dependence

def profileAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@profile_integral_abel_composition) (Realization profileSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition.profile_integral_abel_composition.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition.profileFamily
  realizationSource := none
  generated := false
  arena := .source ⟨profileArena⟩
  objectArena := .source ⟨profileArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source profileArena ⟨profileFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize profileSignature profileActual.readout profileActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition
