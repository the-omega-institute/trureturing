import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Permutation.GravelPanarioThomsonEvenComposition
import Reg.Support.SingleDependentReadout
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! Source-bound audit of the coefficient-vector composition. -/

namespace Reg.D5.S3.Combinatorics.Permutation.GravelPanarioThomsonEvenComposition

open _root_.D5.S3.Combinatorics.Permutation.GravelPanarioThomsonEvenComposition
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial
open scoped Polynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false

abbrev Parameters := Σ Q : (ZMod 2)[X], Fin Q.natDegree → ZMod 2

abbrev Vectors (p : Parameters) := Fin p.1.natDegree → ZMod 2

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Parameters Vectors Vectors

noncomputable def actual : Realization signature :=
  realize signature (fun _ p => polynomialComposition p.1 p.2 p.1.natDegree)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (Q : (ZMod 2)[X]), Irreducible Q → Even Q.natDegree →
    ∀ b : Fin Q.natDegree → ZMod 2, IsNonUnicyclicPermutation (R.readout () ⟨Q, b⟩)

private noncomputable def quadratic : (ZMod 2)[X] := X ^ 2 - X - C 1

private theorem quadratic_degree : quadratic.natDegree = 2 := by
  simpa only [quadratic, C_1, C_neg, one_mul, neg_one_mul, neg_mul, sub_eq_add_neg] using
    (natDegree_quadratic (a := (1 : ZMod 2)) (b := -1) (c := -1) one_ne_zero)

private theorem quadratic_irreducible : Irreducible quadratic := by
  apply irreducible_of_degree_le_three_of_not_isRoot
    (by rw [Finset.mem_Icc, quadratic_degree]; decide)
  intro x hx
  have hx' : x ^ 2 - x - 1 = 0 := by
    simpa only [quadratic, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_C] using hx
  have hsq : ∀ y : ZMod 2, y ^ 2 = y := by decide
  rw [hsq, sub_self, zero_sub, neg_eq_zero] at hx'
  exact one_ne_zero hx'

private theorem quadratic_even : Even quadratic.natDegree :=
  quadratic_degree.symm ▸ even_two

private theorem distinct_vectors :
    (0 : Fin quadratic.natDegree → ZMod 2) ≠ 1 := by
  intro h
  exact zero_ne_one (congrFun h ⟨0, by rw [quadratic_degree]; decide⟩)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact distinct_vectors ((h quadratic quadratic_irreducible quadratic_even 0).1.1 rfl)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨quadratic, 0⟩, 0, 1, ?_⟩
  exact fun he => distinct_vectors ((result quadratic quadratic_irreducible quadratic_even 0).1.1 he)

noncomputable def sourceRegistration : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.GravelPanarioThomsonEvenComposition.result.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Permutation.GravelPanarioThomsonEvenComposition.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p => polynomialComposition p.1 p.2 p.1.natDegree) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.GravelPanarioThomsonEvenComposition
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Permutation.GravelPanarioThomsonEvenComposition
