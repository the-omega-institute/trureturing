module

public import LeanInformationAuditInterface.Contract.Registration
public import D5.S3.Analytic.Probability.ManoleHoFiniteSum
public import Reg.Support.DependentFamily
public import Reg.Support.SingleDependentReadout

/-! # Source realization for the original finite Gaussian moment equations -/

open _root_.D5.S3.Analytic.Probability.ManoleHoFiniteSum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

@[expose] public noncomputable section
namespace Reg.D5.S3.Analytic.Probability.ManoleHoFiniteSum

private abbrev signature : Signature where
  Params := ℝ
  State _ := Coordinates
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ → ℕ → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ p x r ell => F r ell p x) (fun e => nomatch e)

private def constant : Realization signature :=
  realize signature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ p : ℝ, 0 < p → p < 1 / 2 →
    (∃ x : Coordinates, Nontrivial x ∧
      ∀ ell : ℕ, 1 ≤ ell → ell ≤ 5 → f.readout () p x 5 ell = 0) ∧
    (∀ x : Coordinates,
      (∀ ell : ℕ, 1 ≤ ell → ell ≤ 6 → f.readout () p x 6 ell = 0) →
      x.1 = 0 ∧ x.2.2.1 = 0 ∧ x.2.2.2.1 = 0)

theorem source_bridge :
    (type_of% @D5.S3.Analytic.Probability.ManoleHoFiniteSum.original_order_exactly_six) ↔
      arena.Law actual := Iff.rfl

theorem actual_law : arena.Law actual := by
  apply source_bridge.mp
  exact original_order_exactly_six

private theorem constant_fails : ¬ arena.Law constant := by
  intro h
  have hupper := (h (1 / 4) (by norm_num) (by norm_num)).2
  have hz := hupper (1, 0, 0, 0, 0) (by
    intro ell _ _
    rfl)
  norm_num at hz

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(1 / 4 : ℝ), (0, 0, 0, 0, 0), (0, 0, 1, 0, 0), ?_⟩
  intro heq
  have h2 := congrFun (congrFun heq 6) 2
  norm_num [actual, realize, F, A, B, Finset.sum_filter, Finset.sum_product,
    Finset.sum_range_succ, Nat.factorial] at h2

def source_registration : Registration arena
    (type_of% @D5.S3.Analytic.Probability.ManoleHoFiniteSum.original_order_exactly_six) where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_law, constant, constant_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constant constant_fails
  dependence := dependence

/- The complete-family mathematical proof record above is an audit source attempt,
not a Contract.Registration or declared_validated evidence. The readout returns
the whole function (r,ell) ↦ F r ell p x. The original raw theorem type contains
scalar applications F 5 ell p x and F 6 ell p x under separate existential and
universal coordinate scopes. This attempt supplies no lawful raw source selector
reconstructing that function-valued observation from those occurrences. Selecting
the two scalar applications as two Unit roles, or identifying their separately
scoped ell binders, would not match this signature. Exact source selection and a
current compiled binding assessment remain outstanding under
https://github.com/the-omega-institute/trureturing/issues/38745. -/

end Reg.D5.S3.Analytic.Probability.ManoleHoFiniteSum

end
