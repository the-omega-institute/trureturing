import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.SquareResonanceTail
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the cutoff factor in the square resonance tail bound. -/

namespace Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.SquareResonanceTail

open Finset LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ γ Y => Y ^ (-γ)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {σ γ : ℝ}, 0 ≤ γ → γ < 2 * σ - 1 →
    ∃ C > (0 : ℝ), ∀ Y : ℝ, 0 < Y → ∀ S : Finset ℕ, (∀ n ∈ S, Y ≤ (n : ℝ)) →
      (∑ p ∈ (S ×ˢ S).filter
        (fun p ↦ IsSquare (p.1 * p.2) ∨ IsSquare (2 * (p.1 * p.2))),
        (↑(p.1 * p.2) : ℝ) ^ (-σ)) ≤ C * R.readout () γ Y

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨C, _, hC⟩ := h (σ := 1) (γ := 1 / 2) (by norm_num) (by norm_num)
  have hS : ∀ n ∈ ({2} : Finset ℕ), (1 : ℝ) ≤ (n : ℝ) := by
    intro n hn
    rw [mem_singleton] at hn
    subst n
    norm_num
  have resonant : IsSquare (2 * 2 : ℕ) ∨ IsSquare (2 * (2 * 2) : ℕ) :=
    Or.inl ⟨2, rfl⟩
  have hweight := hC 1 zero_lt_one {2} hS
  simp only [singleton_product_singleton, filter_singleton, ite_eq_left resonant,
    sum_singleton, rejected, realize, mul_zero] at hweight
  exact (not_le_of_gt (Real.rpow_pos_of_pos (by norm_num) _)) hweight

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1 / 2, 1, 4, ?_⟩
  change (1 : ℝ) ^ (-(1 / 2 : ℝ)) ≠ (4 : ℝ) ^ (-(1 / 2 : ℝ))
  exact ne_of_gt (Real.rpow_lt_rpow_of_neg zero_lt_one (by norm_num) (by norm_num))

def source_registration :
    Registration arena (type_of% @_root_.sum_squareResonance_rpow_tail_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.sum_squareResonance_rpow_tail_le, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.sum_squareResonance_rpow_tail_le) (Realization signature) Unit Unit where
  unitName := `sum_squareResonance_rpow_tail_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.SquareResonanceTail.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ γ Y => Y ^ (-γ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.SquareResonanceTail
    definition := none
    coordinates := #[1]
    readouts := #[{
      -- Enter the Exists predicate for C, then the right conjunct and the RHS factor.
      path := #["body", "body", "body", "body", "arg", "body", "arg",
        "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms _root_.sum_squareResonance_rpow_tail_le
#print axioms source_registration
#print axioms registration

end
end Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.SquareResonanceTail
