import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.ChammamCauchyPositivity
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Analytic.ChammamCauchyPositivity

open _root_.D5.S3.Analytic.ChammamCauchyPositivity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

abbrev indexSignature := signature Unit (fun _ => Functional) (fun _ => EReal)

private def actualIndex : Realization indexSignature :=
  realize indexSignature (fun _ _ w => J w) (fun i => nomatch i)

private def infiniteIndex : Realization indexSignature :=
  realize indexSignature (fun _ _ _ => ⊤) (fun i => nomatch i)

abbrev diracArena : Arena where
  signature := indexSignature
  Law R := ∀ w : Functional, moment w 1 ≠ 0 → 0 < bound1 w →
    (R.readout () () w = (bound1 w : EReal) ↔
      ∃ c α : ℝ, c ≠ 0 ∧ 0 < α ∧ w = cauchyPower (dirac c) α)

abbrev twoPointArena : Arena where
  signature := indexSignature
  Law R := ∀ w : Functional, moment w 1 = 0 → 0 < moment w 2 → 0 < bound2 w →
    (R.readout () () w = (bound2 w : EReal) ↔
      ∃ (a b α : ℝ) (hb : 0 < b), 0 < α ∧ w = cauchyPower (twoPoint a b hb) α)

private theorem diracRejected : ¬ diracArena.Law infiniteIndex := by
  intro h
  let w := cauchyPower (dirac 1) 1
  obtain ⟨_, hα, hc⟩ := dirac_power_parameters 1 1 one_ne_zero zero_lt_one
  change (1 : ℝ) = (bound1 w)⁻¹ at hα
  change (1 : ℝ) = bound1 w * moment w 1 at hc
  have hB : 0 < bound1 w := inv_pos.mp (hα ▸ zero_lt_one)
  have hm : moment w 1 ≠ 0 := by
    intro hz
    simp [hz] at hc
  exact (EReal.coe_lt_top (bound1 w)).ne' ((h w hm hB).mpr
    ⟨1, 1, one_ne_zero, zero_lt_one, rfl⟩)

private theorem twoPointRejected : ¬ twoPointArena.Law infiniteIndex := by
  intro h
  let w := cauchyPower (twoPoint 1 2 (by norm_num)) 1
  obtain ⟨_, hα, _, _, h₁, h₂⟩ := twoPoint_power_parameters 1 2 1 (by norm_num) zero_lt_one
  change (1 : ℝ) = (bound2 w)⁻¹ at hα
  have hB : 0 < bound2 w := inv_pos.mp (hα ▸ zero_lt_one)
  exact (EReal.coe_lt_top (bound2 w)).ne' ((h w h₁ h₂ hB).mpr
    ⟨1, 2, 1, by norm_num, zero_lt_one, rfl⟩)

private theorem indexDepends : ObservationalDependence indexSignature actualIndex := by
  intro i
  cases i
  let onePower := cauchyPower (dirac 1) 1
  let twoPower := cauchyPower (dirac 1) 2
  refine ⟨(), onePower, twoPower, fun he => ?_⟩
  change J onePower = J twoPower at he
  obtain ⟨oneIndex, oneExponent, _⟩ := dirac_power_parameters 1 1 one_ne_zero zero_lt_one
  obtain ⟨twoIndex, twoExponent, _⟩ := dirac_power_parameters 1 2 one_ne_zero (by norm_num)
  have sameBound : bound1 onePower = bound1 twoPower :=
    EReal.coe_injective (oneIndex.symm.trans (he.trans twoIndex))
  have sameExponent : (1 : ℝ) = 2 := calc
    1 = (bound1 onePower)⁻¹ := oneExponent
    _ = (bound1 twoPower)⁻¹ := congrArg Inv.inv sameBound
    _ = 2 := twoExponent.symm
  norm_num at sameExponent

def diracFamily : Registration diracArena (type_of% @attains_bound1_iff) where
  actual := actualIndex
  bridge := Iff.rfl
  variation := ⟨attains_bound1_iff, infiniteIndex, diracRejected⟩
  sensitivity := sensitivity diracArena.Law actualIndex infiniteIndex diracRejected
  dependence := indexDepends

def twoPointFamily : Registration twoPointArena (type_of% @attains_bound2_iff) where
  actual := actualIndex
  bridge := Iff.rfl
  variation := ⟨attains_bound2_iff, infiniteIndex, twoPointRejected⟩
  sensitivity := sensitivity twoPointArena.Law actualIndex infiniteIndex twoPointRejected
  dependence := indexDepends

def diracRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attains_bound1_iff) (Realization indexSignature) Unit Unit where
  unitName := .str `D5.S3.Analytic.ChammamCauchyPositivity.attains_bound1_iff "__information_unit"
  realizationName := `Reg.D5.S3.Analytic.ChammamCauchyPositivity.diracFamily
  realizationSource := none
  generated := false
  arena := .source ⟨diracArena⟩
  objectArena := .source ⟨diracArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source diracArena ⟨diracFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize indexSignature (fun _ _ w => J w) (fun i => nomatch i))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ChammamCauchyPositivity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def twoPointRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attains_bound2_iff) (Realization indexSignature) Unit Unit where
  unitName := .str `D5.S3.Analytic.ChammamCauchyPositivity.attains_bound2_iff "__information_unit"
  realizationName := `Reg.D5.S3.Analytic.ChammamCauchyPositivity.twoPointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨twoPointArena⟩
  objectArena := .source ⟨twoPointArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source twoPointArena ⟨twoPointFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize indexSignature (fun _ _ w => J w) (fun i => nomatch i))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ChammamCauchyPositivity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.ChammamCauchyPositivity
