import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.Recurrence.Algebraic.SvininPowerSums.Marked

/-! Source-bound declarations for the Svinin power sum proof. -/

set_option autoImplicit false

namespace Reg.D5.S1.Recurrence.Algebraic.SvininPowerSums.Marked

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S1.Recurrence.Algebraic.SvininPowerSums
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open Finset
open LaurentPolynomial (T invert)

noncomputable section

private theorem t_one_ne_zero : (T 1 : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 1) h
  change (Finsupp.single 1 (1 : ℤ)) 1 = 0 at hc
  simp at hc

private theorem markedLaurent_one : markedLaurent 1 1 = T 1 := by
  rw [markedLaurent_eq_sum]
  have h (b : ↥(Icc 1 (lastPoint 1 1))) : b.val = 1 := by
    have hb := Finset.mem_Icc.mp b.property
    have hp : lastPoint 1 1 = 1 := rfl
    omega
  let b : ↥(Icc 1 (lastPoint 1 1)) := ⟨1, by decide⟩
  let : Unique ↥(Icc 1 (lastPoint 1 1)) :=
    ⟨⟨b⟩, fun x => Subtype.ext (h x)⟩
  simp [h, show lastPoint 1 1 = 1 from rfl]

namespace markedLaurent_eq_sum

private abbrev sig : Signature := signature ℕ (fun _ => ℕ) (fun _ => LaurentPolynomial ℤ)

def arena : Arena where
  signature := sig
  Law R := ∀ n j : ℕ, R.readout () n j =
      ∑ b : ↥(Icc 1 (lastPoint n j)), ∑ a : Fin j,
        (((b.val - 1).choose a.val * (lastPoint n j - b.val).choose (j - 1 - a.val) : ℕ) :
          LaurentPolynomial ℤ) *
          T ((b.val : ℤ) - (n + 1 : ℤ) * (a.val : ℤ))

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h 1 1
  change (0 : LaurentPolynomial ℤ) = _ at hzero
  have hmark := markedLaurent_eq_sum 1 1
  rw [markedLaurent_one] at hmark
  exact t_one_ne_zero (hmark.trans hzero.symm)

def sourceRegistration : Registration arena (type_of% (@markedLaurent_eq_sum)) where
  actual := realize sig (fun _ p s => markedLaurent p s) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@markedLaurent_eq_sum, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law _ rejected rejected_law
  dependence := by
    intro _
    refine ⟨(1 : ℕ), (0 : ℕ), (1 : ℕ), ?_⟩
    change markedLaurent 1 0 ≠ markedLaurent 1 1
    rw [markedLaurent_one]
    simpa [markedLaurent] using Ne.symm t_one_ne_zero

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@markedLaurent_eq_sum) (Realization sig) Unit Unit where
  unitName := `D5.S1.Recurrence.Algebraic.SvininPowerSums.markedLaurent_eq_sum.__information_unit
  realizationName :=
    `Reg.D5.S1.Recurrence.Algebraic.SvininPowerSums.Marked.markedLaurent_eq_sum.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p s => markedLaurent p s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Algebraic.SvininPowerSums.Marked
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end markedLaurent_eq_sum

namespace coeff_orderedGenerator_pow

private abbrev sig : Signature := signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℕ)

def arena : Arena where
  signature := sig
  Law R := ∀ n r q : ℕ, R.readout () ⟨n, r⟩ q = orderedCoefficient n r q

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h 1 1 0
  change 0 = orderedCoefficient 1 1 0 at hzero
  exact (by decide : orderedCoefficient 1 1 0 ≠ 0) hzero.symm

def sourceRegistration : Registration arena (type_of% (@coeff_orderedGenerator_pow)) where
  actual := realize sig (fun _ p s => (orderedGenerator p.1 ^ p.2).coeff (p.2 + s)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@coeff_orderedGenerator_pow, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law _ rejected rejected_law
  dependence := by
    intro _
    refine ⟨⟨1, 1⟩, (0 : ℕ), (1 : ℕ), ?_⟩
    change (orderedGenerator 1 ^ 1).coeff (1 + 0) ≠
      (orderedGenerator 1 ^ 1).coeff (1 + 1)
    rw [coeff_orderedGenerator_pow, coeff_orderedGenerator_pow]
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@coeff_orderedGenerator_pow) (Realization sig) Unit Unit where
  unitName := `D5.S1.Recurrence.Algebraic.SvininPowerSums.coeff_orderedGenerator_pow.__information_unit
  realizationName :=
    `Reg.D5.S1.Recurrence.Algebraic.SvininPowerSums.Marked.coeff_orderedGenerator_pow.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p s => (orderedGenerator p.1 ^ p.2).coeff (p.2 + s)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Algebraic.SvininPowerSums.Marked
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end coeff_orderedGenerator_pow

namespace orderedGenerator_pow_eq_sum_coefficients

private abbrev sig : Signature := signature Unit (fun _ => ℕ) (fun _ => Polynomial ℕ)

def arena : Arena where
  signature := sig
  Law R := ∀ n r : ℕ, R.readout () () n ^ r =
      ∑ q ∈ range (r * (n - 1) + 1), (orderedCoefficient n r q : Polynomial ℕ) *
        Polynomial.X ^ (r + q)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h 1 1
  change (0 : Polynomial ℕ) ^ 1 = _ at hzero
  rw [← orderedGenerator_pow_eq_sum_coefficients] at hzero
  exact (Polynomial.X_ne_zero (R := ℕ)) (by simpa [orderedGenerator] using hzero.symm)

def sourceRegistration : Registration arena (type_of% (@orderedGenerator_pow_eq_sum_coefficients)) where
  actual := realize sig (fun _ _ s => orderedGenerator s) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@orderedGenerator_pow_eq_sum_coefficients, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law _ rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change orderedGenerator 0 ≠ orderedGenerator 1
    simpa [orderedGenerator] using (Ne.symm Polynomial.X_ne_zero :
      (0 : Polynomial ℕ) ≠ Polynomial.X)

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@orderedGenerator_pow_eq_sum_coefficients) (Realization sig) Unit Unit where
  unitName := `D5.S1.Recurrence.Algebraic.SvininPowerSums.orderedGenerator_pow_eq_sum_coefficients.__information_unit
  realizationName :=
    `Reg.D5.S1.Recurrence.Algebraic.SvininPowerSums.Marked.orderedGenerator_pow_eq_sum_coefficients.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => orderedGenerator s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Algebraic.SvininPowerSums.Marked
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end orderedGenerator_pow_eq_sum_coefficients

end

end Reg.D5.S1.Recurrence.Algebraic.SvininPowerSums.Marked
