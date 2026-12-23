import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.Recurrence.Algebraic.SvininPowerSums.Laurent

/-! Source-bound declarations for the Svinin power sum proof. -/

set_option autoImplicit false

namespace Reg.D5.S1.Recurrence.Algebraic.SvininPowerSums.Laurent

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S1.Recurrence.Algebraic.SvininPowerSums
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open Finset
open LaurentPolynomial (T invert)

noncomputable section

private theorem t_one_ne_zero : (T 1 : Laurent) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : Laurent => f.coeff 1) h
  change (Finsupp.single 1 (1 : ℤ)) 1 = 0 at hc
  simp at hc

namespace marked_eq_sum_range

private abbrev sig : Signature := signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => Laurent)

def arena : Arena where
  signature := sig
  Law R := ∀ n L m : ℕ, R.readout () ⟨n, m⟩ L = ∑ b ∈ range L, ∑ a ∈ range (m + 1),
      (b.choose a : Laurent) * ((L - 1 - b).choose (m - a) : Laurent) *
        T ((b : ℤ) + 1 - ((n : ℤ) + 1) * a)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h 1 1 0
  change (0 : Laurent) = _ at hzero
  exact t_one_ne_zero (by simpa using hzero.symm)

def sourceRegistration : Registration arena (type_of% (@marked_eq_sum_range)) where
  actual := realize sig (fun _ p s => marked p.1 s p.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@marked_eq_sum_range, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law _ rejected rejected_law
  dependence := by
    intro _
    refine ⟨⟨1, 0⟩, (0 : ℕ), (1 : ℕ), ?_⟩
    change marked 1 0 0 ≠ marked 1 1 0
    rw [marked_eq_sum_range, marked_eq_sum_range]
    simpa using Ne.symm t_one_ne_zero

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@marked_eq_sum_range) (Realization sig) Unit Unit where
  unitName := `D5.S1.Recurrence.Algebraic.SvininPowerSums.marked_eq_sum_range.__information_unit
  realizationName :=
    `Reg.D5.S1.Recurrence.Algebraic.SvininPowerSums.Laurent.marked_eq_sum_range.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p s => marked p.1 s p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Algebraic.SvininPowerSums.Laurent
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end marked_eq_sum_range

namespace signed_marked

private abbrev sig : Signature := signature ℕ (fun _ => ℕ) (fun _ => Laurent)

def arena : Arena where
  signature := sig
  Law F := ∀ n m : ℕ,
      F.readout () n m - invert (marked n ((m + 1) * n + m) m) =
        H (((m + 1) * n + m) + 1) m (Q n) - H (((m + 1) * n + m) + 1) m (R n)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h 1 0
  change (0 : Laurent) - invert (marked 1 ((0 + 1) * 1 + 0) 0) = _ at hzero
  rw [← signed_marked 1 0] at hzero
  have hm : (0 : Laurent) = marked 1 1 0 := sub_left_inj.mp hzero
  rw [marked_eq_sum_range] at hm
  exact t_one_ne_zero (by simpa using hm.symm)

def sourceRegistration : Registration arena (type_of% (@signed_marked)) where
  actual := realize sig (fun _ p s => marked p ((s + 1) * p + s) s) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@signed_marked, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law _ rejected rejected_law
  dependence := by
    intro _
    refine ⟨(1 : ℕ), (0 : ℕ), (1 : ℕ), ?_⟩
    change marked 1 1 0 ≠ marked 1 3 1
    rw [marked_eq_sum_range, marked_eq_sum_range]
    intro h
    have hc := congrArg (fun f : Laurent => f.coeff 2) h
    norm_num [Finset.sum_range_succ] at hc
    have hone : (1 : Laurent).coeff 2 = 0 := by
      rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
      decide
    norm_num [two_mul, AddMonoidAlgebra.coeff_add, hone] at hc

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@signed_marked) (Realization sig) Unit Unit where
  unitName := `D5.S1.Recurrence.Algebraic.SvininPowerSums.signed_marked.__information_unit
  realizationName :=
    `Reg.D5.S1.Recurrence.Algebraic.SvininPowerSums.Laurent.signed_marked.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p s => marked p ((s + 1) * p + s) s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Algebraic.SvininPowerSums.Laurent
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end signed_marked

end

end Reg.D5.S1.Recurrence.Algebraic.SvininPowerSums.Laurent
