import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo

/-! Source-bound observations of the determinant constant term and of the current multiset counts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo

open _root_.D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

noncomputable section

private abbrev signature (State : Type) : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => State) (fun _ => ℤ)

private theorem single_sensitivity {State : Type}
    (actual rejected : Realization (signature State))
    (law : Realization (signature State) → Prop)
    (h : ¬ law rejected) :
    Sensitivity ⟨signature State, law⟩ actual :=
  _root_.Reg.Support.SingleDependentReadout.sensitivity law actual rejected h

private def determinantActual : Realization (signature ℤ[X]) :=
  realize (signature ℤ[X]) (fun _ _ P => P.coeff 0) (fun e => nomatch e)

private def determinantRejected : Realization (signature ℤ[X]) :=
  realize (signature ℤ[X]) (fun _ _ _ => 0) (fun e => nomatch e)

/-- The constant-term observation in the complete determinant and sampling law. -/
private abbrev determinantArena : Arena where
  signature := signature ℤ[X]
  Law R := ∀ (s p q : ℕ) (_hs : 0 < s) (_hp : 0 < p) (hq : 0 < q),
    let d := order s p q
    let P := D s p q
    P = Matrix.det (1 - (X : ℤ[X]) • ((companion s p q) ^ q).map Polynomial.C) ∧
    R.readout () () P = 1 ∧ P.natDegree ≤ d ∧
    (∀ n : ℕ, d < n →
      ((family s p q n).card : ℤ) =
        -∑ i ∈ Finset.Icc 1 d, P.coeff i * ((family s p q (n - i)).card : ℤ)) ∧
    a s p q 0 = 0 ∧
    ((a s p q d : ℤ) = -∑ i ∈ Finset.Icc 1 d, P.coeff i * (a s p q (d - i) : ℤ)) ∧
    (∀ n : ℕ, a s p q n = ∑ r : Fin q, c s p q hq ((q : ℤ) * n - p - r.val)) ∧
    c s p q hq 0 = 1 ∧
    (∀ m : ℤ, m < 0 → c s p q hq m = 0) ∧
    (∀ m : ℕ, 0 < m →
      c s p q hq (m : ℤ) = ∑ j : Fin (s + 1), c s p q hq ((m : ℤ) - weight p q j))

private theorem determinantRejectedFails : ¬ determinantArena.Law determinantRejected := by
  intro h
  have h0 : (0 : ℤ) = 1 := (h 1 1 1 (by decide) (by decide) (by decide)).2.1
  exact zero_ne_one h0

def determinantRegistration :
    Registration determinantArena (type_of% (@problem2_positive)) where
  actual := determinantActual
  bridge := Iff.rfl
  variation := ⟨@problem2_positive, determinantRejected, determinantRejectedFails⟩
  sensitivity := single_sensitivity _ _ _ determinantRejectedFails
  dependence := by
    intro i
    cases i
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℤ[X]).coeff 0 ≠ (1 : ℤ[X]).coeff 0
    simp

def determinantAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@problem2_positive) (Realization (signature ℤ[X])) Unit Unit where
  unitName := `D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo.problem2_positive.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo.determinantRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨determinantArena⟩
  objectArena := .source ⟨determinantArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source determinantArena ⟨determinantRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℤ[X]) (fun _ _ P => P.coeff 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def countActual (p q : ℕ) : Realization (signature ℕ) :=
  realize (signature ℕ) (fun _ _ n => ((family 2 p q n).card : ℤ)) (fun e => nomatch e)

/-- Raise the count at the current index while keeping all lagged terms as source counts. -/
private def countRejected (p q : ℕ) : Realization (signature ℕ) :=
  realize (signature ℕ) (fun _ _ n => ((family 2 p q n).card : ℤ) + 1) (fun e => nomatch e)

private theorem countDependence (p q : ℕ)
    (distinct : (family 2 p q 1).card ≠ (family 2 p q 2).card) :
    ObservationalDependence (signature ℕ) (countActual p q) := by
  intro i
  cases i
  refine ⟨(), 1, 2, ?_⟩
  exact fun h => distinct (Int.ofNat_inj.mp h)

private abbrev item2Arena : Arena where
  signature := signature ℕ
  Law R := ∀ (n : ℕ) (_hn : 6 ≤ n),
    let A (m : ℕ) := ((family 2 1 3 m).card : ℤ)
    R.readout () () n = 3 * A (n - 1) - 3 * A (n - 2) + 4 * A (n - 3) - 2 * A (n - 4) + A (n - 5)

private theorem item2RejectedFails : ¬ item2Arena.Law (countRejected 1 3) := by
  intro h
  have bad := h 6 le_rfl
  have good := item2_positive 6 le_rfl
  dsimp [countRejected, realize] at bad
  simp only [Nat.reduceSub] at good
  omega

def item2Registration :
    Registration item2Arena (type_of% (@item2_positive)) where
  actual := countActual 1 3
  bridge := Iff.rfl
  variation := ⟨@item2_positive, countRejected 1 3, item2RejectedFails⟩
  sensitivity := single_sensitivity _ _ _ item2RejectedFails
  dependence := countDependence 1 3 (by decide +kernel)

def item2Audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@item2_positive) (Realization (signature ℕ)) Unit Unit where
  unitName := `D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo.item2_positive.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo.item2Registration
  realizationSource := none
  generated := false
  arena := .source ⟨item2Arena⟩
  objectArena := .source ⟨item2Arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source item2Arena ⟨item2Registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℕ) (fun _ _ n => ((family 2 1 3 n).card : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev item3Arena : Arena where
  signature := signature ℕ
  Law R := ∀ (n : ℕ) (_hn : 6 ≤ n),
    let A (m : ℕ) := ((family 2 1 4 m).card : ℤ)
    R.readout () () n = 3 * A (n - 1) - 3 * A (n - 2) + 3 * A (n - 3) + 2 * A (n - 4) + A (n - 5)

private theorem item3RejectedFails : ¬ item3Arena.Law (countRejected 1 4) := by
  intro h
  have bad := h 6 le_rfl
  have good := item3_positive 6 le_rfl
  dsimp [countRejected, realize] at bad
  simp only [Nat.reduceSub] at good
  omega

def item3Registration :
    Registration item3Arena (type_of% (@item3_positive)) where
  actual := countActual 1 4
  bridge := Iff.rfl
  variation := ⟨@item3_positive, countRejected 1 4, item3RejectedFails⟩
  sensitivity := single_sensitivity _ _ _ item3RejectedFails
  dependence := countDependence 1 4 (by decide +kernel)

def item3Audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@item3_positive) (Realization (signature ℕ)) Unit Unit where
  unitName := `D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo.item3_positive.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo.item3Registration
  realizationSource := none
  generated := false
  arena := .source ⟨item3Arena⟩
  objectArena := .source ⟨item3Arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source item3Arena ⟨item3Registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℕ) (fun _ _ n => ((family 2 1 4 n).card : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev item4Arena : Arena where
  signature := signature ℕ
  Law R := ∀ (n : ℕ) (_hn : 8 ≤ n),
    let A (m : ℕ) := ((family 2 1 5 m).card : ℤ)
    R.readout () () n = 5 * A (n - 1) - 10 * A (n - 2) + 10 * A (n - 3) - 4 * A (n - 5) +
      A (n - 6) + A (n - 7)

private theorem item4RejectedFails : ¬ item4Arena.Law (countRejected 1 5) := by
  intro h
  have bad := h 8 le_rfl
  have good := item4_positive 8 le_rfl
  dsimp [countRejected, realize] at bad
  simp only [Nat.reduceSub] at good
  omega

def item4Registration :
    Registration item4Arena (type_of% (@item4_positive)) where
  actual := countActual 1 5
  bridge := Iff.rfl
  variation := ⟨@item4_positive, countRejected 1 5, item4RejectedFails⟩
  sensitivity := single_sensitivity _ _ _ item4RejectedFails
  dependence := countDependence 1 5 (by decide +kernel)

def item4Audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@item4_positive) (Realization (signature ℕ)) Unit Unit where
  unitName := `D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo.item4_positive.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo.item4Registration
  realizationSource := none
  generated := false
  arena := .source ⟨item4Arena⟩
  objectArena := .source ⟨item4Arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source item4Arena ⟨item4Registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℕ) (fun _ _ n => ((family 2 1 5 n).card : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev item5Arena : Arena where
  signature := signature ℕ
  Law R := ∀ (n : ℕ) (_hn : 8 ≤ n),
    let A (m : ℕ) := ((family 2 3 2 m).card : ℤ)
    R.readout () () n = A (n - 1) + 2 * A (n - 4) + A (n - 5) + A (n - 6) + A (n - 7)

private theorem item5RejectedFails : ¬ item5Arena.Law (countRejected 3 2) := by
  intro h
  have bad := h 8 le_rfl
  have good := item5_positive 8 le_rfl
  dsimp [countRejected, realize] at bad
  simp only [Nat.reduceSub] at good
  omega

def item5Registration :
    Registration item5Arena (type_of% (@item5_positive)) where
  actual := countActual 3 2
  bridge := Iff.rfl
  variation := ⟨@item5_positive, countRejected 3 2, item5RejectedFails⟩
  sensitivity := single_sensitivity _ _ _ item5RejectedFails
  dependence := countDependence 3 2 (by decide +kernel)

def item5Audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@item5_positive) (Realization (signature ℕ)) Unit Unit where
  unitName := `D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo.item5_positive.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo.item5Registration
  realizationSource := none
  generated := false
  arena := .source ⟨item5Arena⟩
  objectArena := .source ⟨item5Arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source item5Arena ⟨item5Registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℕ) (fun _ _ n => ((family 2 3 2 n).card : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S1.Recurrence.SchreierMultisets.ChuSchreierMultisetProblemTwo
