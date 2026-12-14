import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.ChammamHermiteIndex
import Reg.Support.SingleDependentReadout

/-! Escape registration for the Hermite Cauchy positivity index in Chammam Q7.2. -/

namespace Reg.D5.S3.Analytic.ChammamHermiteIndex

open _root_.D5.S3.Analytic.ChammamCauchyPositivity
open _root_.D5.S3.Analytic.ChammamHermiteIndex (chammam_q7_2 hermiteFunctional)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Polynomial (X)
open Reg.Support.SingleDependentReadout (signature sensitivity)
open Set
open scoped Nat

noncomputable section

abbrev indexSignature := signature Unit (fun _ => Functional) (fun _ => EReal)

private def actualIndex : Realization indexSignature :=
  realize indexSignature (fun _ _ w => J w) (fun i => nomatch i)

private def diracIntervention : Realization indexSignature :=
  realize indexSignature (fun _ _ _ => J (cauchyPower (dirac 1) 1)) (fun i => nomatch i)

abbrev hermiteArena : Arena where
  signature := indexSignature
  Law R :=
    (∀ k : ℕ, hermiteFunctional (X ^ (2 * k)) = ((2 * k)! : ℝ) / (4 ^ k * (k ! : ℝ))) ∧
    (∀ k : ℕ, hermiteFunctional (X ^ (2 * k + 1)) = 0) ∧
    Ip hermiteFunctional = Icc 0 2 ∧
    R.readout () () hermiteFunctional = (2 : EReal) ∧
    {s : ℝ | 0 < s ∧ ∀ p : Polynomial ℝ, p ≠ 0 →
      0 < cauchyPower hermiteFunctional s (p ^ 2)} = Ioc 0 2

private theorem diracIndex : J (cauchyPower (dirac 1) 1) = (1 : EReal) := by
  obtain ⟨hIndex, hExponent, _⟩ := dirac_power_parameters 1 1 one_ne_zero zero_lt_one
  have hBound : bound1 (cauchyPower (dirac 1) 1) = 1 := by
    simpa only [inv_inv, inv_one] using (congrArg Inv.inv hExponent).symm
  simpa only [hBound, EReal.coe_one] using hIndex

private theorem one_ne_two_ereal : (1 : EReal) ≠ 2 := by
  exact (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2)).ne

private theorem diracRejected : ¬ hermiteArena.Law diracIntervention := by
  intro h
  have hIndex := h.2.2.2.1
  change J (cauchyPower (dirac 1) 1) = (2 : EReal) at hIndex
  exact one_ne_two_ereal (diracIndex.symm.trans hIndex)

private theorem indexDepends : ObservationalDependence indexSignature actualIndex := by
  intro i
  cases i
  refine ⟨(), hermiteFunctional, cauchyPower (dirac 1) 1, ?_⟩
  change J hermiteFunctional ≠ J (cauchyPower (dirac 1) 1)
  rw [chammam_q7_2.2.2.2.1, diracIndex]
  exact one_ne_two_ereal.symm

def hermiteFamily : Registration hermiteArena (type_of% @chammam_q7_2) where
  actual := actualIndex
  bridge := Iff.rfl
  variation := ⟨chammam_q7_2, diracIntervention, diracRejected⟩
  sensitivity := sensitivity hermiteArena.Law actualIndex diracIntervention diracRejected
  dependence := indexDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chammam_q7_2) (Realization indexSignature) Unit Unit where
  unitName := .str `D5.S3.Analytic.ChammamHermiteIndex.chammam_q7_2 "__information_unit"
  realizationName := `Reg.D5.S3.Analytic.ChammamHermiteIndex.hermiteFamily
  realizationSource := none
  generated := false
  arena := .source ⟨hermiteArena⟩
  objectArena := .source ⟨hermiteArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source hermiteArena ⟨hermiteFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize indexSignature (fun _ _ w => J w) (fun i => nomatch i))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ChammamHermiteIndex
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.ChammamHermiteIndex
