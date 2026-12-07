import D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound observations of the domination polynomial, its cardinality and its values. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots

open _root_.D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

private abbrev singleSignature := _root_.Reg.Support.SingleDependentReadout.signature

local macro "friendshipBind% " scope:str law:term:max family:term:max
    observation:term:max coordinates:term:max selector:term:max : term =>
  `({ unitName := .str (.str `Reg.D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots
        $scope) "unit"
      realizationName := .str (.str `Reg.D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots
        $scope) "source"
      realizationSource := none
      generated := false
      arena := .source ⟨$law⟩
      objectArena := .source ⟨$law⟩
      catalog := Lean.Name.anonymous
      localNames := false
      realization := .source $law ⟨$family⟩
      correspondence := {stage := .evidence, objectStage := .evidence}
      bundleNonempty := .absent
      readout := some $observation
      variation := .absent
      sensitivity := .absent
      partialSensitivity := none
      escapeFrom := none
      sourceSelection := some {
        owner := `D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots
        definition := none
        coordinates := $coordinates
        readouts := #[$selector] }
      continuation := .unknown
      familyRecord := none
      options := #[] })

namespace Enumerator

abbrev signature.{u} : Signature where
  Params := Σ R : Type u, CommRing R
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ p => letI : CommRing p.1 := p.2; Polynomial p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual.{u} : Realization signature.{u} :=
  realize signature (fun _ p n => letI : CommRing p.1 := p.2
    dominationPolynomial (R := p.1) (squareFriendship n)) (fun e => nomatch e)

private def rejected.{u} : Realization signature.{u} :=
  realize signature (fun _ p _ => letI : CommRing p.1 := p.2; 0) (fun e => nomatch e)

abbrev arena.{u} : Arena where
  signature := signature.{u}
  Law r := ∀ {R : Type u} [inst : CommRing R] (n : ℕ),
    r.readout () ⟨R, inst⟩ n =
      Polynomial.X ^ n * (Polynomial.X * (A Polynomial.X) ^ n + (A Polynomial.X - 2) ^ n - 1)

private theorem rejected_fails.{u} : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have h0 := h (R := ULift.{u} ℤ) 0
  change (0 : Polynomial (ULift.{u} ℤ)) =
    Polynomial.X ^ 0 * (Polynomial.X * (A Polynomial.X) ^ 0 + (A Polynomial.X - 2) ^ 0 - 1)
    at h0
  exact Polynomial.X_ne_zero (R := ULift.{u} ℤ) (by simpa using h0.symm)

private theorem actual_depends.{u} : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  cases role
  refine ⟨⟨ULift.{u} ℤ, inferInstance⟩, 0, 1, ?_⟩
  change (dominationPolynomial (R := ULift.{u} ℤ) (squareFriendship 0)) ≠
    dominationPolynomial (squareFriendship 1)
  rw [squareFriendship_polynomial, squareFriendship_polynomial]
  intro h
  have h' := congrArg (Polynomial.eval (1 : ULift.{u} ℤ)) h
  norm_num [A] at h'
  have hInt : (1 : ℤ) = 11 := congrArg ULift.down h'
  norm_num at hInt

def source.{u} : Registration arena.{u} (type_of% (@squareFriendship_polynomial.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@squareFriendship_polynomial, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      cases role
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j ())).elim,
        funext (fun e => nomatch e), rejected_fails⟩
    · intro e
      exact nomatch e
  dependence := actual_depends

def registration.{u} :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@squareFriendship_polynomial.{u}) (Realization signature.{u}) Unit Unit :=
  friendshipBind% "Enumerator" arena source
    (realize signature (fun _ p n => letI : CommRing p.1 := p.2
      dominationPolynomial (R := p.1) (squareFriendship n)) (fun e => nomatch e))
    #[0] {
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2, functionOperand := false, stateOperand := none, booleanPredicate := false }

end Enumerator

namespace Cardinality

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => (dominatingSets (squareFriendship n)).card) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ, r.readout () () n = 7 ^ n + 5 ^ n - 1

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have h0 : (0 : ℕ) = 7 ^ 0 + 5 ^ 0 - 1 := h 0
  norm_num at h0

def source : Registration arena (type_of% (@squareFriendship_dominationCount)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@squareFriendship_dominationCount, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro role
    cases role
    refine ⟨(), 0, 1, ?_⟩
    change (dominatingSets (squareFriendship 0)).card ≠ (dominatingSets (squareFriendship 1)).card
    rw [squareFriendship_dominationCount, squareFriendship_dominationCount]
    norm_num

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@squareFriendship_dominationCount) (Realization signature) Unit Unit :=
  friendshipBind% "Cardinality" arena source
    (realize signature (fun _ _ n => (dominatingSets (squareFriendship n)).card) (fun e => nomatch e))
    #[] {
      path := #["body", "fn", "arg"]
      stateBinder := 0, functionOperand := false, stateOperand := none, booleanPredicate := false }

end Cardinality

namespace OddRoots

abbrev signature : Signature :=
  singleSignature ℕ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ n x => (dominationPolynomial (squareFriendship n)).eval x)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ, Odd n → ∀ x : ℝ,
    (r.readout () n x = 0 ↔ x = 0) ∧ (x ≠ 0 → 0 < r.readout () n x)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact (lt_irrefl (0 : ℝ)) ((h 1 (by decide) 1).2 one_ne_zero)

def source : Registration arena (type_of% (@odd_real_root_iff_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@odd_real_root_iff_zero, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro role
    cases role
    refine ⟨1, 0, 1, ?_⟩
    change (dominationPolynomial (squareFriendship 1)).eval (0 : ℝ) ≠
      (dominationPolynomial (squareFriendship 1)).eval (1 : ℝ)
    rw [(odd_real_root_iff_zero 1 (by decide) 0).1.mpr rfl]
    exact ne_of_lt ((odd_real_root_iff_zero 1 (by decide) 1).2 one_ne_zero)

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@odd_real_root_iff_zero) (Realization signature) Unit Unit :=
  friendshipBind% "OddRoots" arena source
    (realize signature (fun _ n x => (dominationPolynomial (squareFriendship n)).eval x)
      (fun e => nomatch e))
    #[0] {
      path := #["body", "body", "body", "arg", "body", "arg"]
      stateBinder := 2, functionOperand := false, stateOperand := none, booleanPredicate := false }

end OddRoots

namespace ComplexBounds

abbrev signature : Signature :=
  singleSignature ℕ (fun _ => ℂ) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ n z => (dominationPolynomial (squareFriendship n)).eval z)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (n : ℕ) (z : ℂ), r.readout () n z = 0 →
    ∀ (t : ℝ), 0 < t →
      ‖z‖ ≤ max 4 (max (1 + Real.exp t) ((3 + Real.sqrt (21 + 8 * (n : ℝ) / t)) / 2))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  let B : ℝ := max 4 (max (1 + Real.exp 1) ((3 + Real.sqrt (21 + 8 * ((0 : ℕ) : ℝ) / 1)) / 2))
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  have h' : ‖((B + 1 : ℝ) : ℂ)‖ ≤ B := h 0 ((B + 1 : ℝ) : ℂ) rfl 1 zero_lt_one
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h'
  linarith

def source : Registration arena (type_of% (@complex_root_modulus_bound)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@complex_root_modulus_bound, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro role
    cases role
    refine ⟨0, 0, 1, ?_⟩
    change (dominationPolynomial (squareFriendship 0)).eval (0 : ℂ) ≠
      (dominationPolynomial (squareFriendship 0)).eval (1 : ℂ)
    rw [squareFriendship_polynomial]
    simp

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@complex_root_modulus_bound) (Realization signature) Unit Unit :=
  friendshipBind% "ComplexBounds" arena source
    (realize signature (fun _ n z => (dominationPolynomial (squareFriendship n)).eval z)
      (fun e => nomatch e))
    #[0] {
      path := #["body", "body", "domain", "fn", "arg"]
      stateBinder := 1, functionOperand := false, stateOperand := none, booleanPredicate := false }

end ComplexBounds

end Reg.D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots
