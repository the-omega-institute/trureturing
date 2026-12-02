import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.D5.S3.Weil.Separator.WeilSmallSupportCoercive
import D5.S3.Weil.Separator.WeilSeparatedSupportGamma

/-! The literal squared source mass is the selected readout in the gamma floor. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Separator.WeilSeparatedSupportGamma

open LeanInformationAudit MeasureTheory Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.TestFunctions
open _root_.D5.S3.Weil.Separator.WeilSeparatedSupportGamma
open _root_.D5.S3.Weil.ZetaGamma.ArchimedeanJumpDecomposition

abbrev signature := Reg.D5.S3.Weil.Separator.WeilSmallSupportCoercive.signature

open private mass rejected zeroTest zeroTest_apply mass_dependence sensitive from
  Reg.D5.S3.Weil.Separator.WeilSmallSupportCoercive

abbrev gammaArena : Arena where
  signature := signature
  Law R := ∀ (f : WeilTestFunction) (C : Finset ℝ) (h e : ℝ)
    (_hh : 0 < h) (_he : 0 ≤ e) (_heh : 2 * e ≤ h)
    (_hsep : (C : Set ℝ).Pairwise (fun c d => h ≤ |c - d|))
    (_hsupp : ∀ x ∉ (⋃ c ∈ C, Icc (c - e) (c + e)), f x = 0),
    ((1 - 2 * e / h) * (192 / 25 - 64 * e) - 549 / 100) * R.readout () () f ≤
      archimedeanConstant * l2Mass f + archimedeanJumpEnergy f

private theorem gamma_rejected : ¬ gammaArena.Law rejected := by
  intro h
  have hZero := h zeroTest ∅ 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by simp) (fun x _ => zeroTest_apply x)
  norm_num [rejected, realize, l2Mass, archimedeanJumpEnergy, translationEnergy,
    zeroTest_apply] at hZero

def gammaFamily : Registration gammaArena (type_of% @separated_support_gamma_lower) where
  actual := mass
  bridge := Iff.rfl
  variation := ⟨separated_support_gamma_lower, rejected, gamma_rejected⟩
  sensitivity := sensitive gammaArena.Law gamma_rejected
  dependence := mass_dependence

def gammaAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@separated_support_gamma_lower) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.Separator.WeilSeparatedSupportGamma.separated_support_gamma_lower.__information_unit
  realizationName := `Reg.D5.S3.Weil.Separator.WeilSeparatedSupportGamma.gammaFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gammaArena⟩
  objectArena := .source ⟨gammaArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source gammaArena ⟨gammaFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => l2Mass f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Separator.WeilSeparatedSupportGamma
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
          "fn", "arg", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Separator.WeilSeparatedSupportGamma
