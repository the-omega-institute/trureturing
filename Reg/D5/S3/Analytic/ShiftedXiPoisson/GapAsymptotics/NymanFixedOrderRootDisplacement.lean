import D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source observations for the two-gap moment formulas. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement

open _root_.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
  (gapMoment gapHalfIntegerMass)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

private abbrev momentSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => (Fin 2 → ℝ) → ℝ)

private def constantZero : Realization momentSignature :=
  realize momentSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def actualInteger : Realization momentSignature :=
  realize momentSignature (fun _ _ r => gapMoment r 1) (fun e => nomatch e)

private def integerArena : Arena where
  signature := momentSignature
  Law R := ∀ {p q : ℝ}, 0 ≤ p → p < q → ∀ r : ℕ,
    R.readout () () r (![p,q] : Fin 2 → ℝ) = (q^(2*r+2) - p^(2*r+2)) / (q^2-p^2)

private theorem integerZeroRejected : ¬ integerArena.Law constantZero := by
  intro h
  have he := h (p := 0) (q := 1) le_rfl zero_lt_one 0
  norm_num [constantZero, realize] at he

private theorem integerDependence : ObservationalDependence momentSignature actualInteger := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he := congrFun h (![0,2] : Fin 2 → ℝ)
  change gapMoment 0 1 (![0,2] : Fin 2 → ℝ) = gapMoment 1 1 (![0,2] : Fin 2 → ℝ) at he
  rw [pairMoment_formula le_rfl (by norm_num : (0 : ℝ) < 2) 0,
    pairMoment_formula le_rfl (by norm_num : (0 : ℝ) < 2) 1] at he
  norm_num at he

def integerFamily : Registration integerArena (type_of% @pairMoment_formula) where
  actual := actualInteger
  bridge := Iff.rfl
  variation := ⟨@pairMoment_formula, constantZero, integerZeroRejected⟩
  sensitivity := sensitivity integerArena.Law actualInteger constantZero integerZeroRejected
  dependence := integerDependence

def integerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pairMoment_formula) (Realization momentSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.integerAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.integerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨integerArena⟩
  objectArena := .source ⟨integerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source integerArena ⟨integerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize momentSignature actualInteger.readout actualInteger.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def actualHalfInteger : Realization momentSignature :=
  realize momentSignature (fun _ _ r => gapHalfIntegerMass r 1) (fun e => nomatch e)

private def halfIntegerArena : Arena where
  signature := momentSignature
  Law R := ∀ {p q : ℝ}, 0 ≤ p → p < q → ∀ r : ℕ,
    R.readout () () r (![p,q] : Fin 2 → ℝ) = 2 * (q^(2*r+3) - p^(2*r+3)) / (q^2-p^2)

private theorem halfIntegerZeroRejected : ¬ halfIntegerArena.Law constantZero := by
  intro h
  have he := h (p := 0) (q := 1) le_rfl zero_lt_one 0
  norm_num [constantZero, realize] at he

private theorem halfIntegerDependence : ObservationalDependence momentSignature actualHalfInteger := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he := congrFun h (![0,2] : Fin 2 → ℝ)
  change gapHalfIntegerMass 0 1 (![0,2] : Fin 2 → ℝ) = gapHalfIntegerMass 1 1 (![0,2] : Fin 2 → ℝ) at he
  rw [pairHalfIntegerMass_formula le_rfl (by norm_num : (0 : ℝ) < 2) 0,
    pairHalfIntegerMass_formula le_rfl (by norm_num : (0 : ℝ) < 2) 1] at he
  norm_num at he

def halfIntegerFamily : Registration halfIntegerArena (type_of% @pairHalfIntegerMass_formula) where
  actual := actualHalfInteger
  bridge := Iff.rfl
  variation := ⟨@pairHalfIntegerMass_formula, constantZero, halfIntegerZeroRejected⟩
  sensitivity := sensitivity halfIntegerArena.Law actualHalfInteger constantZero halfIntegerZeroRejected
  dependence := halfIntegerDependence

def halfIntegerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pairHalfIntegerMass_formula) (Realization momentSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.halfIntegerAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement.halfIntegerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨halfIntegerArena⟩
  objectArena := .source ⟨halfIntegerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source halfIntegerArena ⟨halfIntegerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize momentSignature actualHalfInteger.readout actualHalfInteger.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanFixedOrderRootDisplacement
