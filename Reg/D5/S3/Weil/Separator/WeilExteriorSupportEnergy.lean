import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.D5.S3.Weil.Separator.WeilSmallSupportCoercive
import D5.S3.Weil.Separator.WeilExteriorSupportEnergy

/-! The selected source readout is its literal squared L² mass. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Separator.WeilExteriorSupportEnergy

open LeanInformationAudit MeasureTheory Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.TestFunctions
open _root_.D5.S3.Weil.Separator.WeilExteriorSupportEnergy
open _root_.D5.S3.Weil.ZetaGamma.ArchimedeanJumpDecomposition
open scoped NNReal ENNReal

abbrev signature := Reg.D5.S3.Weil.Separator.WeilSmallSupportCoercive.signature

open private mass rejected zeroTest zeroTest_apply mass_dependence sensitive from
  Reg.D5.S3.Weil.Separator.WeilSmallSupportCoercive

abbrev supportArena : Arena where
  signature := signature
  Law R := ∀ (f : WeilTestFunction)
    (S : Set ℝ) (_hS : MeasurableSet S) (_hsupp : ∀ x ∉ S, f x = 0)
    (r : ℝ≥0) (_hr : 0 < r)
    (_hvol : volume S ≤ ENNReal.ofReal (2 * (r : ℝ))),
    (∫⁻ y : ℝ in (Ioo (-(r : ℝ)) r)ᶜ,
        ENNReal.ofReal (archimedeanJumpDensity |y|)) *
          ENNReal.ofReal (R.readout () () f) ≤
      ENNReal.ofReal (archimedeanJumpEnergy f)

private theorem native_tail_one_pos :
    0 < (∫⁻ y : ℝ in (Ioo (-1 : ℝ) 1)ᶜ,
      ENNReal.ofReal (archimedeanJumpDensity |y|)) := by
  have hg : Measurable (fun y : ℝ =>
      ENNReal.ofReal (archimedeanJumpDensity |y|)) := by
    unfold archimedeanJumpDensity
    fun_prop
  apply (setLIntegral_pos_iff hg).2
  have hSub : Ioi (1 : ℝ) ⊆
      Function.support (fun y : ℝ => ENNReal.ofReal (archimedeanJumpDensity |y|)) ∩
        (Ioo (-1 : ℝ) 1)ᶜ := by
    intro y hy
    have hyR : 0 < y := by linarith [show (1 : ℝ) < y from hy]
    constructor
    · change ENNReal.ofReal (archimedeanJumpDensity |y|) ≠ 0
      apply ne_of_gt
      apply ENNReal.ofReal_pos.mpr
      rw [abs_of_pos hyR]
      unfold archimedeanJumpDensity
      apply div_pos (Real.exp_pos _)
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    · intro hI
      have hy1 : (1 : ℝ) < y := hy
      exact (not_lt_of_ge hy1.le) hI.2
  have hPos : 0 < volume (Ioi (1 : ℝ)) := by simp
  exact hPos.trans_le (measure_mono hSub)

private theorem support_rejected : ¬ supportArena.Law rejected := by
  intro h
  have hZero := h zeroTest ∅ MeasurableSet.empty
    (fun x _ => zeroTest_apply x) (1 : ℝ≥0) (by norm_num) (by simp)
  have hFalse : (∫⁻ y : ℝ in (Ioo (-1 : ℝ) 1)ᶜ,
      ENNReal.ofReal (archimedeanJumpDensity |y|)) ≤ 0 := by
    simpa [rejected, realize, archimedeanJumpEnergy, translationEnergy,
      zeroTest_apply] using hZero
  exact (not_le_of_gt native_tail_one_pos) hFalse

def supportFamily :
    Registration supportArena (type_of% @support_volume_jump_energy_lower) where
  actual := mass
  bridge := Iff.rfl
  variation := ⟨support_volume_jump_energy_lower, rejected, support_rejected⟩
  sensitivity := sensitive supportArena.Law support_rejected
  dependence := mass_dependence

def supportAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@support_volume_jump_energy_lower) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Weil.Separator.WeilExteriorSupportEnergy.support_volume_jump_energy_lower
    "__information_unit"
  realizationName := `Reg.D5.S3.Weil.Separator.WeilExteriorSupportEnergy.supportFamily
  realizationSource := none
  generated := false
  arena := .source ⟨supportArena⟩
  objectArena := .source ⟨supportArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source supportArena ⟨supportFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => l2Mass f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Separator.WeilExteriorSupportEnergy
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body",
          "fn", "arg", "arg", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Separator.WeilExteriorSupportEnergy
