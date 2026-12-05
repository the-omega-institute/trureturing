import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder
import Reg.Support.SingleDependentReadout

/-! Source-faithful dependent-family audits of the exact long-division periods. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder
open _root_.D5.S3.Arith.RepeatingDecimal.RepeatingDecimalQuotient
open _root_.D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature := Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, Σ _ : ℕ, ℕ)
  (fun _ => ℕ) (fun _ => ℕ)

def remainderActual : Realization signature :=
  realize signature (fun _ p n => remainder p.1 p.2.1 p.2.2 n) (fun e => nomatch e)

def digitActual : Realization signature :=
  realize signature (fun _ p n => digit p.1 p.2.1 p.2.2 n) (fun e => nomatch e)

/-- The constant stream is periodic for every shift. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem two_not_dvd_one : ¬ orderOf ((2 : ℕ) : ZMod (3 / Nat.gcd 1 3)) ∣ 1 := by
  rw [show 3 / Nat.gcd 1 3 = 3 by norm_num, orderOf_dvd_iff_pow_eq_one]
  decide

abbrev remainderArena : Arena where
  signature := signature
  Law R := ∀ {b p q : ℕ}, p < q → ∀ k : ℕ,
    (∀ n, R.readout () ⟨b,p,q⟩ (n + k) = R.readout () ⟨b,p,q⟩ n) ↔
      orderOf (b : ZMod (q / Nat.gcd p q)) ∣ k

private theorem remainder_rejected_law : ¬ remainderArena.Law rejected := by
  intro h
  exact two_not_dvd_one ((h (b := 2) (p := 1) (q := 3) (by decide) 1).mp fun _ => rfl)

private theorem remainder_dependence : ObservationalDependence signature remainderActual := by
  intro i
  refine ⟨⟨10,1,7⟩, 0, 1, ?_⟩
  change remainder 10 1 7 0 ≠ remainder 10 1 7 1
  decide

def remainderFamily : Registration remainderArena (type_of% (@remainder_periodic_iff)) where
  actual := remainderActual
  bridge := Iff.rfl
  variation := ⟨@remainder_periodic_iff, rejected, remainder_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    remainderArena.Law remainderActual rejected remainder_rejected_law
  dependence := remainder_dependence

def remainderRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@remainder_periodic_iff) (Realization signature) Type Unit := {
  unitName :=
    `D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder.remainder_periodic_iff.__information_unit
  realizationName := `Reg.D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder.remainderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨remainderArena⟩
  objectArena := .source ⟨remainderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source remainderArena ⟨remainderFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p n => remainder p.1 p.2.1 p.2.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg", "fn"]
        stateBinder := 5
        functionOperand := true
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "arg", "fn"]
        stateBinder := 5
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }]}
  continuation := .unknown
  familyRecord := none
  options := #[] }

abbrev digitArena : Arena where
  signature := signature
  Law R := ∀ {b p q : ℕ}, 0 < b → p < q → ∀ k : ℕ,
    (∀ n, R.readout () ⟨b,p,q⟩ (n + k) = R.readout () ⟨b,p,q⟩ n) ↔
      orderOf (b : ZMod (q / Nat.gcd p q)) ∣ k

private theorem digit_rejected_law : ¬ digitArena.Law rejected := by
  intro h
  exact two_not_dvd_one ((h (b := 2) (p := 1) (q := 3) (by decide) (by decide) 1).mp fun _ => rfl)

private theorem digit_dependence : ObservationalDependence signature digitActual := by
  intro i
  refine ⟨⟨10,1,7⟩, 0, 1, ?_⟩
  change digit 10 1 7 0 ≠ digit 10 1 7 1
  decide

def digitFamily : Registration digitArena (type_of% (@digit_periodic_iff)) where
  actual := digitActual
  bridge := Iff.rfl
  variation := ⟨@digit_periodic_iff, rejected, digit_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    digitArena.Law digitActual rejected digit_rejected_law
  dependence := digit_dependence

def digitRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@digit_periodic_iff) (Realization signature) Type Unit := {
  unitName :=
    `D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder.digit_periodic_iff.__information_unit
  realizationName := `Reg.D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder.digitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨digitArena⟩
  objectArena := .source ⟨digitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source digitArena ⟨digitFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p n => digit p.1 p.2.1 p.2.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg",
          "fn"]
        stateBinder := 6
        functionOperand := true
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "arg", "fn"]
        stateBinder := 6
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }]}
  continuation := .unknown
  familyRecord := none
  options := #[] }

abbrev windowArena : Arena where
  signature := signature
  Law R := ∀ {b p q m : ℕ}, p < q → q ≤ b ^ m → ∀ k : ℕ,
    (∀ i < m, R.readout () ⟨b,p,q⟩ (i + k) = R.readout () ⟨b,p,q⟩ i) ↔
      orderOf (b : ZMod (q / Nat.gcd p q)) ∣ k

private theorem window_rejected_law : ¬ windowArena.Law rejected := by
  intro h
  exact two_not_dvd_one
    ((h (b := 2) (p := 1) (q := 3) (m := 2) (by decide) (by decide) 1).mp fun _ _ => rfl)

def windowFamily : Registration windowArena (type_of% (@digit_window_iff)) where
  actual := digitActual
  bridge := Iff.rfl
  variation := ⟨@digit_window_iff, rejected, window_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    windowArena.Law digitActual rejected window_rejected_law
  dependence := digit_dependence

def windowRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@digit_window_iff) (Realization signature) Type Unit := {
  unitName :=
    `D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder.digit_window_iff.__information_unit
  realizationName := `Reg.D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder.windowFamily
  realizationSource := none
  generated := false
  arena := .source ⟨windowArena⟩
  objectArena := .source ⟨windowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source windowArena ⟨windowFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p n => digit p.1 p.2.1 p.2.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
          "body", "fn", "arg", "fn"]
        stateBinder := 7
        functionOperand := true
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
          "body", "arg", "fn"]
        stateBinder := 7
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }]}
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms remainderFamily
#print axioms remainderRegistration
#print axioms digitFamily
#print axioms digitRegistration
#print axioms windowFamily
#print axioms windowRegistration

end Reg.D5.S3.Arith.RepeatingDecimal.RepeatingDecimalPeriodOrder
