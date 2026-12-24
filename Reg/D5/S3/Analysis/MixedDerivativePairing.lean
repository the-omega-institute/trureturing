import D5.S3.Analysis.MixedDerivativePairing
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/-! The continuous mixed observation distinguishes kernels that a zero readout conflates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory
open scoped ContDiff

namespace Reg.D5.S3.Analysis.MixedDerivativePairing

open _root_.Omega
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev Input := (ℝ × ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Input) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => zeroMassKernelReadout x) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let observe := R.readout () ()
    ∀ {a b c d : ℝ} {K : ℝ × ℝ → ℝ},
      a < b → c < d → ContinuousOn K (Icc a b ×ˢ Icc c d) →
      (∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        tsupport f ⊆ Ioo a b → tsupport g ⊆ Ioo c d →
        (∫ x, f x) = 0 → (∫ y, g y) = 0 → observe (K, f, g) = 0) →
      ∀ {x x' y y' : ℝ}, x ∈ Icc a b → x' ∈ Icc a b → y ∈ Icc c d → y' ∈ Icc c d →
        K (x, y) - K (x', y) - K (x, y') + K (x', y') = 0

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let K (z : ℝ × ℝ) : ℝ := z.1 * z.2
  have hc : Continuous K := continuous_fst.mul continuous_snd
  have h := @law 0 1 0 1 K (by norm_num) (by norm_num) hc.continuousOn
    (fun _ _ _ _ _ _ _ _ => rfl) 1 0 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [K] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let g : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator fun _ => 1
  have hg : ∫ x, g x = 1 := by
    simp [g, integral_indicator measurableSet_Ioc]
  refine ⟨(), (fun _ => 1, g, g), (fun _ => 0, g, g), ?_⟩
  change zeroMassKernelReadout (fun _ => 1, g, g) ≠ zeroMassKernelReadout (fun _ => 0, g, g)
  simp only [zeroMassKernelReadout, one_mul, zero_mul, integral_zero]
  rw [Measure.volume_eq_prod, integral_prod_mul, hg]
  norm_num

def source : Registration arena (type_of% @mixed_difference_eq_zero_of_zero_mass_pairing) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixed_difference_eq_zero_of_zero_mass_pairing, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mixed_difference_eq_zero_of_zero_mass_pairing) (Realization signature) Unit Unit where
  unitName := `Omega.mixed_difference_eq_zero_of_zero_mass_pairing.__information_unit
  realizationName := `Reg.D5.S3.Analysis.MixedDerivativePairing.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => zeroMassKernelReadout x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.MixedDerivativePairing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analysis.MixedDerivativePairing
