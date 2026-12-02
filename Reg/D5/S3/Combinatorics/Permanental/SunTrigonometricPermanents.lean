import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents

/-! The two normalized permanents as real observations of the order. -/

namespace Reg.D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents

noncomputable section

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def observed (i : Bool) (_ : Unit) (n : ℕ) : ℝ :=
  Bool.rec (s n) (t n) i

private def actual : Realization signature :=
  realize signature observed (fun e => nomatch e)

private def varied (i : Bool) : Realization signature :=
  realize signature (fun j p n => if j = i then 1 / 2 else observed j p n)
    (fun e => nomatch e)

abbrev divisibilityArena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 1 < n → Odd n → ¬Nat.Prime n →
    (∃ S : ℤ, R.readout false () n = (S : ℝ) ∧ (n : ℤ) ∣ S) ∧
    (∃ T : ℤ, R.readout true () n = (T : ℝ) ∧ (n : ℤ) ∣ T)

abbrev factorialArena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 1 < n → Odd n →
    ∃ S T : ℤ, R.readout false () n = (S : ℝ) ∧ R.readout true () n = (T : ℝ) ∧
      (n : ℤ) ∣ S - (((n - 1) / 2).factorial : ℤ) ^ 2 ∧
      (n : ℤ) ∣ T - (((n - 1) / 2).factorial : ℤ) ^ 2

private theorem half_ne_int (z : ℤ) : (1 / 2 : ℝ) ≠ (z : ℝ) := by
  intro h
  have h' : (1 : ℝ) = (z : ℝ) * 2 := (div_eq_iff (by norm_num)).mp h
  have hi : (1 : ℤ) = z * 2 := by exact_mod_cast h'
  omega

private theorem varied_divisibility (i : Bool) : ¬divisibilityArena.Law (varied i) := by
  intro h
  have h9 := h 9 (by decide) (by decide) (by decide)
  cases i
  · obtain ⟨S, hs, _⟩ := h9.1
    exact half_ne_int S (by simpa [varied, realize] using hs)
  · obtain ⟨T, ht, _⟩ := h9.2
    exact half_ne_int T (by simpa [varied, realize] using ht)

private theorem varied_factorial (i : Bool) : ¬factorialArena.Law (varied i) := by
  intro h
  obtain ⟨S, T, hs, ht, _⟩ := h 3 (by decide) (by decide)
  cases i
  · exact half_ne_int S (by simpa [varied, realize] using hs)
  · exact half_ne_int T (by simpa [varied, realize] using ht)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  cases i <;> norm_num [actual, realize, observed, s, t, Matrix.permanent_isEmpty]

def divisibilityFamily : Registration divisibilityArena claim where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, varied false, varied_divisibility false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨varied i, ?_, rfl, varied_divisibility i⟩
      intro j hj
      funext p n
      simp [actual, varied, realize, hj]
    · intro e
      exact nomatch e
  dependence := dependence

def factorialFamily : Registration factorialArena (type_of% (@factorialSquare)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨factorialSquare, varied false, varied_factorial false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨varied i, ?_, rfl, varied_factorial i⟩
      intro j hj
      funext p n
      simp [actual, varied, realize, hj]
    · intro e
      exact nomatch e
  dependence := dependence

def divisibilityRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result) (Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents.divisibilityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨divisibilityArena⟩
  objectArena := .source ⟨divisibilityArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source divisibilityArena ⟨divisibilityFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature observed (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents
    definition := some {
      owner := `D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents
      name := `D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents.claim
      path := #[] }
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","arg","arg","body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body","body","body","body","fn","arg","arg","body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def factorialRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@factorialSquare) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents.factorialSquare.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents.factorialFamily
  realizationSource := none
  generated := false
  arena := .source ⟨factorialArena⟩
  objectArena := .source ⟨factorialArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source factorialArena ⟨factorialFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature observed (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","arg","body","arg","body","arg","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body","body","body","arg","body","arg","body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents
