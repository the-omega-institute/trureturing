import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DirichletPolynomialMoment
import Mathlib.Tactic.NormNum.IsSquare
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the square-root factor on the nonresonant ordered pairs. -/

namespace Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DirichletPolynomialMoment

open Finset NumberTheorySymbols LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ × ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ p => Real.sqrt (↑(p.1 * p.2) : ℝ)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (S : Finset ℕ) (_hS : ∀ n ∈ S, 0 < n) (u : ℕ → ℂ) (X : ℕ),
    ∑ d ∈ Ioc X (2 * X), ‖∑ n ∈ S, u n * (J(-(d : ℤ) | n) : ℂ)‖ ^ 2 ≤
      (X : ℝ) * ∑ p ∈ (S ×ˢ S).filter (fun p ↦ IsSquare (p.1 * p.2) ∨ IsSquare (2 * (p.1 * p.2))),
        ‖u p.1 * u p.2‖ +
      4 * ∑ p ∈ (S ×ˢ S).filter (fun p ↦ ¬ (IsSquare (p.1 * p.2) ∨ IsSquare (2 * (p.1 * p.2)))),
        R.readout () () p * (1 + Real.log (↑(p.1 * p.2) : ℝ)) * ‖u p.1 * u p.2‖

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have positive : ∀ n ∈ ({1, 3} : Finset ℕ), 0 < n := by
    intro n hn
    simp only [mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl <;> decide
  have interval : Ioc (1 : ℕ) (2 * 1) = {2} := by decide
  have resonant : (({1, 3} : Finset ℕ) ×ˢ {1, 3}).filter
      (fun p ↦ IsSquare (p.1 * p.2) ∨ IsSquare (2 * (p.1 * p.2))) =
      {(1, 1), (3, 3)} := by
    have cross : ¬ (IsSquare (3 : ℕ) ∨ IsSquare (6 : ℕ)) := by
      rintro (hs | hs) <;> norm_num at hs
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hs⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact (cross hs).elim
      · exact (cross hs).elim
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨Or.inl rfl, Or.inl rfl⟩, Or.inl ⟨1, rfl⟩⟩
      · exact ⟨⟨Or.inr rfl, Or.inr rfl⟩, Or.inl ⟨3, rfl⟩⟩
  have jacobi : J((-2 : ℤ) | 3) = 1 :=
    (jacobiSym.mod_left' (a₂ := 1) (by decide)).trans (jacobiSym.one_left 3)
  have bad := h {1, 3} positive (fun _ => 1) 1
  norm_num [rejected, realize, interval, resonant, sum_insert, jacobi, Complex.norm_two] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (1, 3), (3, 4), ?_⟩
  change Real.sqrt (3 : ℝ) ≠ Real.sqrt (12 : ℝ)
  exact ne_of_lt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

def source_registration : Registration arena (type_of% @_root_.sum_sq_jacobiPolynomial_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.sum_sq_jacobiPolynomial_le, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.sum_sq_jacobiPolynomial_le) (Realization signature) Unit Unit where
  unitName := `sum_sq_jacobiPolynomial_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DirichletPolynomialMoment.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ p => Real.sqrt (↑(p.1 * p.2) : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DirichletPolynomialMoment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source_registration
#print axioms registration

end
end Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DirichletPolynomialMoment
