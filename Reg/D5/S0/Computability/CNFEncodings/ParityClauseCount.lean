import D5.S0.Computability.CNFEncodings.ParityClauseCount
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S0.Computability.CNFEncodings.ParityClauseCount

open _root_.D5.S0.Computability.CNFEncodings.ParityClauseCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Complexity.SAT
open LeanInformationAudit

noncomputable section

private abbrev formulaSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => CNF) (fun _ => CNF)

private def formula : Realization formulaSignature :=
  realize formulaSignature (fun _ _ F => F) (fun e => nomatch e)

/-- The constant formula with the single clause `x₀`. -/
private def unitFormula : Realization formulaSignature :=
  realize formulaSignature (fun _ _ _ => [[⟨0, true⟩]]) (fun e => nomatch e)

private theorem formula_depends : ObservationalDependence formulaSignature formula := by
  intro i
  refine ⟨(), [], [[]], ?_⟩
  change ([] : CNF) ≠ [[]]
  simp

private abbrev sizeSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def size : Realization sizeSignature :=
  realize sizeSignature (fun _ _ n => n) (fun e => nomatch e)

private def three : Realization sizeSignature :=
  realize sizeSignature (fun _ _ _ => 3) (fun e => nomatch e)

private def one : Realization sizeSignature :=
  realize sizeSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem size_depends : ObservationalDependence sizeSignature size := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  exact zero_ne_one

private abbrev flipArena : Arena where
  signature := formulaSignature
  Law R := ∀ {n : ℕ} {f : (Fin n → Bool) → Bool} {F : CNF},
    Encodes (R.readout () () F) f → ∀ {x : Fin n → Bool} {i : Fin n}, f x = false →
    f (Function.update x i (!x i)) = true →
    ∃ C ∈ F, (∃ l ∈ C, l.var = i) ∧
      ∀ l ∈ C, ∀ h : l.var < n, x ⟨l.var, h⟩ = !l.positive

private theorem unit_encodes : Encodes [[⟨0, true⟩]] (fun x : Fin 1 → Bool => x 0) := by
  intro x
  constructor
  · intro h
    exact ⟨fun _ => x 0, fun i => by rw [Subsingleton.elim i 0], by simpa using h⟩
  · rintro ⟨a, ha, hs⟩
    simpa [← ha 0] using hs

/-- The empty formula has no clause to offer. -/
private theorem flip_rejected : ¬ flipArena.Law unitFormula := by
  intro h
  obtain ⟨C, hC, -⟩ := h (F := []) unit_encodes (x := fun _ => false) (i := 0) rfl (by simp)
  simp at hC

private abbrev boundArena : Arena where
  signature := formulaSignature
  Law R := ∀ {n : ℕ} {f : (Fin n → Bool) → Bool},
    (f = parity n ∨ f = fun x => !parity n x) → ∀ {F : CNF}, Encodes (R.readout () () F) f →
    n * 2 ^ (n - 1) ≤ F.length * max n (2 ^ (n - 2))

private theorem bound_rejected : ¬ boundArena.Law unitFormula := by
  intro h
  have := h (n := 1) (f := fun x => x 0) (Or.inr (by decide)) (F := []) unit_encodes
  simp at this

private abbrev chainArena : Arena where
  signature := sizeSignature
  Law R := ∀ {n : ℕ}, 3 ≤ R.readout () () n → ∀ {f : (Fin n → Bool) → Bool},
    (f = parity n ∨ f = fun x => !parity n x) →
    ∃ F : CNF, Encodes F f ∧ F.length = 4 * (n - 2) ∧
      ∀ C ∈ F, C.length = 3 ∧ ∀ l ∈ C, l.var < 2 * n - 3

/-- For two bits the count `4 (n - 2)` is zero, and the empty formula does not encode the parity. -/
private theorem chain_rejected : ¬ chainArena.Law three := by
  intro h
  obtain ⟨F, hF, hl, -⟩ := h (n := 2) (le_refl 3) (Or.inl rfl)
  have := mul_two_pow_le_length_mul_max (Or.inl rfl) hF
  rw [hl] at this
  norm_num at this

private abbrev thresholdArena : Arena where
  signature := sizeSignature
  Law R := ∀ {n : ℕ}, 1 ≤ R.readout () () n → ∀ {f : (Fin n → Bool) → Bool},
    (f = parity n ∨ f = fun x => !parity n x) →
    ((∀ F : CNF, Encodes F f → 2 ^ (n - 1) ≤ F.length) ↔ n ≤ 4)

/-- For zero bits the empty formula encodes the parity. -/
private theorem threshold_rejected : ¬ thresholdArena.Law one := by
  intro h
  have := (h (n := 0) (le_refl 1) (Or.inl rfl)).2 (by norm_num) []
    (fun x => ⟨fun _ => ⟨fun _ => false, fun i => i.elim0, rfl⟩, fun _ => by simp [parity]⟩)
  simp at this

def flipFamily : Registration flipArena
    (type_of% @exists_clause_of_flip) where
  actual := formula
  bridge := Iff.rfl
  variation := ⟨@exists_clause_of_flip, unitFormula, flip_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ flip_rejected
  dependence := formula_depends

def flipRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_clause_of_flip) (Realization formulaSignature) Unit Unit where
  unitName := `D5.S0.Computability.CNFEncodings.ParityClauseCount.exists_clause_of_flip.__information_unit
  realizationName := `Reg.D5.S0.Computability.CNFEncodings.ParityClauseCount.flipFamily
  realizationSource := none
  generated := false
  arena := .source ⟨flipArena⟩
  objectArena := .source ⟨flipArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source flipArena ⟨flipFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize formulaSignature (fun _ _ F => F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.CNFEncodings.ParityClauseCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def boundFamily : Registration boundArena
    (type_of% @mul_two_pow_le_length_mul_max) where
  actual := formula
  bridge := Iff.rfl
  variation := ⟨@mul_two_pow_le_length_mul_max, unitFormula, bound_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ bound_rejected
  dependence := formula_depends

def boundRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mul_two_pow_le_length_mul_max) (Realization formulaSignature) Unit Unit where
  unitName := `D5.S0.Computability.CNFEncodings.ParityClauseCount.mul_two_pow_le_length_mul_max.__information_unit
  realizationName := `Reg.D5.S0.Computability.CNFEncodings.ParityClauseCount.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena⟩
  objectArena := .source ⟨boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize formulaSignature (fun _ _ F => F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.CNFEncodings.ParityClauseCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def chainFamily : Registration chainArena
    (type_of% @exists_encodes_length_eq) where
  actual := size
  bridge := Iff.rfl
  variation := ⟨@exists_encodes_length_eq, three, chain_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ chain_rejected
  dependence := size_depends

def chainRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_encodes_length_eq) (Realization sizeSignature) Unit Unit where
  unitName := `D5.S0.Computability.CNFEncodings.ParityClauseCount.exists_encodes_length_eq.__information_unit
  realizationName := `Reg.D5.S0.Computability.CNFEncodings.ParityClauseCount.chainFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chainArena⟩
  objectArena := .source ⟨chainArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chainArena ⟨chainFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sizeSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.CNFEncodings.ParityClauseCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def thresholdFamily : Registration thresholdArena
    (type_of% @two_pow_le_length_iff) where
  actual := size
  bridge := Iff.rfl
  variation := ⟨@two_pow_le_length_iff, one, threshold_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ threshold_rejected
  dependence := size_depends

def thresholdRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_pow_le_length_iff) (Realization sizeSignature) Unit Unit where
  unitName := `D5.S0.Computability.CNFEncodings.ParityClauseCount.two_pow_le_length_iff.__information_unit
  realizationName := `Reg.D5.S0.Computability.CNFEncodings.ParityClauseCount.thresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨thresholdArena⟩
  objectArena := .source ⟨thresholdArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source thresholdArena ⟨thresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sizeSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.CNFEncodings.ParityClauseCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Computability.CNFEncodings.ParityClauseCount
