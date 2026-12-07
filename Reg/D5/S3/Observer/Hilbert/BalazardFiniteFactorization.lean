import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.BalazardFiniteFactorization

/-! Dependent-readout registration for the exact finite Gram factorization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.BalazardFiniteFactorization
open LeanInformationAudit
open scoped BigOperators

namespace Reg.D5.S3.Observer.Hilbert.BalazardFiniteFactorization

abbrev Params := ℕ × (ℕ → ℝ) × (ℕ → ℝ)
abbrev signature := Reg.Support.SingleDependentReadout.signature Params
  (fun _ => ℕ → ℂ) (fun _ => ℝ)

def quadratic (M : ℕ) (e : ℕ → ℝ) (z : ℕ → ℂ) : ℝ :=
  (∑ j ∈ Finset.range (M + 1), ‖z (j + 1) - z j‖ ^ 2) +
    ‖∑ j ∈ Finset.range M, (e (j + 1) : ℂ) * z (j + 1)‖ ^ 2

def actual : Realization signature :=
  realize signature (fun _ p z => quadratic p.1 p.2.1 z) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (M : ℕ) (e a : ℕ → ℝ),
    (∀ j ∈ Finset.range M, a (j + 1) + (3 / 5 : ℝ) * a (j + 2) = e (j + 1)) →
    (3 / 5 : ℝ) * (∑ j ∈ Finset.range (M + 1), a (j + 1) ^ 2) ≤ 1 →
    ∀ z : ℕ → ℂ, z 0 = 0 → z (M + 1) = 0 →
    R.readout () (M,e,a) z ≤ (64 / 15 : ℝ) * ∑ j ∈ Finset.range M, ‖z (j + 1)‖ ^ 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 0 (fun _ => 0) (fun _ => 0) (by simp) (by norm_num)
    (fun _ => 0) rfl rfl
  norm_num [rejected, realize] at hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let peak : ℕ → ℂ := fun j => if j = 1 then 1 else 0
  refine ⟨(1,(fun _ => 0),(fun _ => 0)), (fun _ => 0), peak, ?_⟩
  change quadratic 1 (fun _ => 0) (fun _ => 0) ≠ quadratic 1 (fun _ => 0) peak
  norm_num [quadratic, peak, Finset.sum_range_succ, Complex.sq_norm,
    Complex.normSq_apply]

def family : Registration arena (type_of% @gram_le_sixtyfour_fifteenths_of_recurrence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨gram_le_sixtyfour_fifteenths_of_recurrence, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gram_le_sixtyfour_fifteenths_of_recurrence) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Observer.Hilbert.BalazardFiniteFactorization.gram_le_sixtyfour_fifteenths_of_recurrence.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.BalazardFiniteFactorization.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p z => quadratic p.1 p.2.1 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.BalazardFiniteFactorization
    definition := none
    coordinates := #[0,1,2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family

end Reg.D5.S3.Observer.Hilbert.BalazardFiniteFactorization
