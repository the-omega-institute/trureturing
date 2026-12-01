import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235270DiagonalMinimality
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Register the sequence readout in the rational annihilator law. -/

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235270DiagonalMinimality

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235270DiagonalMinimality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Polynomial
open scoped BigOperators

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => diagonal n) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := diagonalPolynomial.Monic ∧ diagonalPolynomial.natDegree = 11 ∧
    ∀ Q : ℚ[X], (∀ n : ℕ, ∑ j ∈ Q.support, Q.coeff j * R.readout () () (n + j) = 0) ↔
      diagonalPolynomial ∣ Q

private theorem zeroReadout_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hd := (h.2.2 1).mp (by simp [zeroReadout, realize])
  have hdeg := natDegree_le_of_dvd hd (one_ne_zero : (1 : ℚ[X]) ≠ 0)
  rw [h.2.1, natDegree_one] at hdeg
  omega

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  by_contra! h
  let Q : ℚ[X] := X - C 1
  have hdeg : Q.natDegree = 1 := natDegree_X_sub_C _
  have hann (n : ℕ) : ∑ j ∈ Q.support, Q.coeff j * diagonal (n + j) = 0 := by
    change Q.sum (fun j c => c * diagonal (n + j)) = 0
    rw [Q.sum_over_range' (f := fun j c => c * diagonal (n + j)) (fun _ => zero_mul _) 2 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have heq : diagonal n = diagonal (n + 1) := h () n (n + 1)
    simp [Q, coeff_sub, coeff_one, heq]
  have hd := (a235270_annihilates_iff_dvd.2.2 Q).mp hann
  have hle := natDegree_le_of_dvd hd (monic_X_sub_C (1 : ℚ)).ne_zero
  rw [a235270_annihilates_iff_dvd.2.1, hdeg] at hle
  omega

def family : Registration arena (type_of% @a235270_annihilates_iff_dvd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨a235270_annihilates_iff_dvd, zeroReadout, zeroReadout_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroReadout zeroReadout_rejected
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@a235270_annihilates_iff_dvd) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235270DiagonalMinimality.auditUnit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235270DiagonalMinimality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => diagonal n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235270DiagonalMinimality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "fn", "arg", "body", "fn", "arg", "arg", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms a235270_annihilates_iff_dvd
#print axioms audit

end
end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235270DiagonalMinimality
