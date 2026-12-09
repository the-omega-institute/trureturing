import D5.S3.Analytic.Asymptotics.MeasurementShellScreens
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Read out the optimal placement of the middle area screen. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.MeasurementShellScreens
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.Asymptotics.MeasurementShellScreens

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ H => H / 2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def rayLaw (R : Realization signature) : Prop :=
  ∀ x H ε : ℝ, 0 < x → x < H → 0 ≤ ε →
    let middle := R.readout () () H
    let B := 2 * H * ε / (x * (H - x))
    (∀ (K : Matrix (Fin 2) (Fin 2) ℝ) (A e0 ex eH : ℝ),
      |e0| ≤ ε → |ex| ≤ ε → |eH| ≤ ε →
      let area := screenArea K A
      HasDerivAt area (A * K.trace) 0 ∧
      |readDerivative x H (area 0 + e0) (area x + ex) (area H + eH) - A * K.trace| ≤ B) ∧
    8 * ε / H ≤ B ∧
    (0 < ε → (B = 8 * ε / H ↔ x = middle)) ∧
    ∃ Kplus Kminus : Matrix (Fin 2) (Fin 2) ℝ, ∃ Aplus Aminus : ℝ,
      0 < Aplus ∧ 0 < Aminus ∧ Kplus.IsSymm ∧ Kminus.IsSymm ∧
      let aplus := screenArea Kplus Aplus
      let aminus := screenArea Kminus Aminus
      (∀ t, 0 ≤ t → t ≤ H → 0 < aplus t ∧ 0 < aminus t) ∧
      (aplus 0 + ε = 1 + ε ∧ aplus x - ε = 1 + 3 * ε ∧ aplus H + ε = 1 + ε) ∧
      (aminus 0 - ε = 1 + ε ∧ aminus x + ε = 1 + 3 * ε ∧ aminus H - ε = 1 + ε) ∧
      Aplus * Kplus.trace - Aminus * Kminus.trace = 2 * B ∧
      ∀ estimate : ℝ → ℝ → ℝ → ℝ,
        let value := estimate (1 + ε) (1 + 3 * ε) (1 + ε)
        B ≤ max |value - Aplus * Kplus.trace| |value - Aminus * Kminus.trace|

private abbrev arena : Arena := ⟨signature, rayLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law 1 2 1 (by norm_num) (by norm_num) (by norm_num)).2.2.1 (by norm_num)
  have eq := h.mp (by norm_num)
  norm_num [erased, realize] at eq

def source : Registration arena (type_of% @sharp_three_screen_calibration) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_three_screen_calibration, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℝ) / 2 ≠ 1 / 2
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_three_screen_calibration) (Realization signature) Unit Unit where
  unitName := `MeasurementShellScreens.sharp_three_screen_calibration.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.MeasurementShellScreens.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => c / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.MeasurementShellScreens
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.MeasurementShellScreens
