import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.Recurrence.Algebraic.SvininPowerSums.Original

/-! Source-bound declarations for the Svinin power sum proof. -/

set_option autoImplicit false

namespace Reg.D5.S1.Recurrence.Algebraic.SvininPowerSums.Original

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S1.Recurrence.Algebraic.SvininPowerSums
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open Finset
open LaurentPolynomial (T invert)

noncomputable section

private theorem sourceS_two (k : ℕ) :
    sourceS 2 1 k = 1 + (2 : ℤ) ^ (2 * k + 1) := by
  norm_num [sourceS, sourceLittleS, sourceC, orderedGenerator, Fin.sum_univ_two,
    Finset.sum_range_succ, Polynomial.coeff_X_pow, Polynomial.coeff_X]

namespace conjecture_3_1

private abbrev sig : Signature := signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℤ)

def arena : Arena where
  signature := sig
  Law R := ∀ (n j k : ℕ), 1 ≤ n → 1 ≤ j → sourceTildeS n j k = R.readout () ⟨n, j⟩ k

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h 2 1 0 (by decide) (by decide)
  change sourceTildeS 2 1 0 = 0 at hzero
  rw [conjecture_3_1 2 1 0 (by decide) (by decide), sourceS_two] at hzero
  norm_num at hzero

def sourceRegistration : Registration arena (type_of% (@conjecture_3_1)) where
  actual := realize sig (fun _ p s => sourceS p.1 p.2 s) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@conjecture_3_1, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law _ rejected rejected_law
  dependence := by
    intro _
    refine ⟨⟨2, 1⟩, (0 : ℕ), (1 : ℕ), ?_⟩
    change sourceS 2 1 0 ≠ sourceS 2 1 1
    rw [sourceS_two, sourceS_two]
    norm_num

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@conjecture_3_1) (Realization sig) Unit Unit where
  unitName := `D5.S1.Recurrence.Algebraic.SvininPowerSums.conjecture_3_1.__information_unit
  realizationName :=
    `Reg.D5.S1.Recurrence.Algebraic.SvininPowerSums.Original.conjecture_3_1.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p s => sourceS p.1 p.2 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Algebraic.SvininPowerSums.Original
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end conjecture_3_1

end

end Reg.D5.S1.Recurrence.Algebraic.SvininPowerSums.Original
