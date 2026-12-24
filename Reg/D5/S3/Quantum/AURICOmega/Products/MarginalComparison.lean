import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalComparison
import Reg.Support.DependentFamily

/-! Source-bound audits of the ternary comparison structures whose reading is a mixture of cell
overlaps.

The audited observations are the combination of the flip values with the product weights of the
single-cell readings, as a function of the second configuration; and the flip value
`mixture c 1 (signFlip A)`, as a function of the set `A`, in the description of the pairs of
configurations that read one and in the condition on the weights under which the mixture is the
reading of a ternary comparison structure. Each rejected law replaces the observation by the
constant zero, which fails for zero cells and the weight one on the empty set. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalComparison

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalComparison
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.TernaryComparisonGroup
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- For zero cells the mixture is the weight of the empty set. -/
private theorem mixture_zero (c : Finset (Fin 0) → ℝ) (x y : Fin 0 → unitary ℍ[ℝ]) :
    mixture c x y = c ∅ := by
  rw [mixture, Fintype.sum_subsingleton _ ∅, Finset.prod_empty, mul_one]

/-! The combination of the flip values, as a function of the second configuration. -/
namespace FlipExpansion

abbrev signature : Signature where
  Params := Σ N : ℕ, Σ _ : Finset (Fin N) → ℝ, Fin N → unitary ℍ[ℝ]
  State p := Fin p.1 → unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p y => ∑ A : Finset (Fin p.1), mixture p.2.1 1 (signFlip A) *
    ∏ a, if a ∈ A then 1 - quaternionModel.kappa (p.2.2 a) (y a)
      else quaternionModel.kappa (p.2.2 a) (y a)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ) (x y : Fin N → unitary ℍ[ℝ]),
    mixture c x y = r.readout () ⟨N, c, x⟩ y

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h (N := 0) (fun _ => 1) 1 1
  rw [mixture_zero] at h0
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, fun S => if S = {0} then 1 else 0, 1⟩, signFlip ∅, signFlip {0}, fun h => ?_⟩
  have h' := ((mixture_eq_sum_flip (fun S : Finset (Fin 1) => if S = {0} then (1 : ℝ) else 0) 1 (signFlip ∅)).trans h).trans
    (mixture_eq_sum_flip (fun S : Finset (Fin 1) => if S = {0} then (1 : ℝ) else 0) 1 (signFlip {0})).symm
  rw [mixture_one_flip, mixture_one_flip] at h'
  norm_num at h'

def source_registration : Registration arena (type_of% @mixture_eq_sum_flip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixture_eq_sum_flip, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FlipExpansion

def mixture_eq_sum_flip_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mixture_eq_sum_flip) (Realization FlipExpansion.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalComparison.mixture_eq_sum_flip_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalComparison.FlipExpansion.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FlipExpansion.arena⟩
  objectArena := .source ⟨FlipExpansion.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FlipExpansion.arena ⟨FlipExpansion.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FlipExpansion.signature (fun _ p y => ∑ A : Finset (Fin p.1), mixture p.2.1 1 (signFlip A) *
    ∏ a, if a ∈ A then 1 - quaternionModel.kappa (p.2.2 a) (y a)
      else quaternionModel.kappa (p.2.2 a) (y a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalComparison
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


/-! The flip values in the description of the pairs that read one, as a function of the set. -/
namespace ReadOne

abbrev signature : Signature where
  Params := Σ N : ℕ, (Finset (Fin N) → ℝ)
  State p := Finset (Fin p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p A => mixture p.2 1 (signFlip A)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ S, 0 ≤ c S) → ∑ S, c S = 1 →
    ∀ x y : Fin N → unitary ℍ[ℝ], mixture c x y = 1 ↔ ∃ A, r.readout () ⟨N, c⟩ A = 1 ∧
      ∀ a, (∃ S, a ∈ S ∧ 0 < c S) → y a = x a * signFlip A a

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨A, hA, -⟩ := (h (N := 0) (c := fun _ => 1) (fun _ => zero_le_one) (by simp) 1 1).1
    (mixture_zero _ _ _)
  have h0 : (0 : ℝ) = 1 := hA
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, fun S => if S = {0} then 1 else 0⟩, ∅, {0}, fun h => ?_⟩
  have h' : mixture (fun S : Finset (Fin 1) => if S = {0} then (1 : ℝ) else 0) 1 (signFlip ∅) = mixture (fun S : Finset (Fin 1) => if S = {0} then (1 : ℝ) else 0) 1 (signFlip {0}) := h
  rw [mixture_one_flip, mixture_one_flip] at h'
  norm_num at h'

def source_registration : Registration arena (type_of% @mixture_eq_one_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixture_eq_one_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end ReadOne

def mixture_eq_one_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mixture_eq_one_iff) (Realization ReadOne.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalComparison.mixture_eq_one_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalComparison.ReadOne.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨ReadOne.arena⟩
  objectArena := .source ⟨ReadOne.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ReadOne.arena ⟨ReadOne.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ReadOne.signature (fun _ p A => mixture p.2 1 (signFlip A)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalComparison
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


/-! The flip values in the condition realized by a comparison structure, as a function of the set. -/
namespace Criterion

abbrev signature : Signature where
  Params := Σ N : ℕ, (Finset (Fin N) → ℝ)
  State p := Finset (Fin p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p A => mixture p.2 1 (signFlip A)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ),
    (∃ C : TernaryComparison (Fin N → unitary ℍ[ℝ]), C.kappa = mixture c) ↔
      (∀ S, 0 ≤ c S) ∧ (∀ A, 0 ≤ mixture c 1 (signFlip A)) ∧
        ∀ A, r.readout () ⟨N, c⟩ A = 1 ↔ A = ∅

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h1 := (exists_ternaryComparison_mixture_iff (N := 0) fun _ => 1).2 ⟨fun _ => zero_le_one,
    fun A => by rw [mixture_zero]; norm_num,
    fun A => by simp only [mixture_zero, Subsingleton.elim A ∅]⟩
  have h2 : (0 : ℝ) = 1 := (((h (N := 0) fun _ => 1).1 h1).2.2 ∅).2 rfl
  norm_num at h2

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, fun S => if S = {0} then 1 else 0⟩, ∅, {0}, fun h => ?_⟩
  have h' : mixture (fun S : Finset (Fin 1) => if S = {0} then (1 : ℝ) else 0) 1 (signFlip ∅) = mixture (fun S : Finset (Fin 1) => if S = {0} then (1 : ℝ) else 0) 1 (signFlip {0}) := h
  rw [mixture_one_flip, mixture_one_flip] at h'
  norm_num at h'

def source_registration : Registration arena (type_of% @exists_ternaryComparison_mixture_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_ternaryComparison_mixture_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Criterion

def exists_ternaryComparison_mixture_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_ternaryComparison_mixture_iff) (Realization Criterion.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalComparison.exists_ternaryComparison_mixture_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalComparison.Criterion.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Criterion.arena⟩
  objectArena := .source ⟨Criterion.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Criterion.arena ⟨Criterion.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Criterion.signature (fun _ p A => mixture p.2 1 (signFlip A)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalComparison
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalComparison
