import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalComparison
import Reg.Support.DependentFamily

/-! Source-bound audits of the ternary comparison structures whose reading is a mixture of cell
overlaps.

The audited observations are the combination of the flip values with the product weights of the
single-cell readings, as a function of the weights; the description of the pairs of
configurations that read one, as a function of the weights; and the condition on the weights
under which the mixture is the reading of a ternary comparison structure. Each rejected law
replaces the observation by a constant, which fails for zero cells: the weight one on the empty
set gives the reading one, and the weight zero gives no comparison structure. -/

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

/-! The combination of the flip values, as a function of the weights. -/
namespace FlipExpansion

/-- The number of cells and the two configurations. -/
abbrev Params := Σ N : ℕ, Σ _ : Fin N → unitary ℍ[ℝ], Fin N → unitary ℍ[ℝ]

abbrev signature : Signature where
  Params := Params
  State p := Finset (Fin p.1) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p c => ∑ A : Finset (Fin p.1), mixture c 1 (signFlip A) *
    ∏ a, if a ∈ A then 1 - quaternionModel.kappa (p.2.1 a) (p.2.2 a)
      else quaternionModel.kappa (p.2.1 a) (p.2.2 a)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ) (x y : Fin N → unitary ℍ[ℝ]),
    mixture c x y = r.readout () ⟨N, x, y⟩ c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h (N := 0) (fun _ => 1) 1 1
  rw [mixture_zero] at h0
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨0, 1, 1⟩, fun _ => 0, fun _ => 1, fun h => ?_⟩
  simp only [actual, realize, mixture_zero, Fintype.sum_subsingleton _ (∅ : Finset (Fin 0))] at h
  simp at h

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
  readout := some (realize FlipExpansion.signature (fun _ p c => ∑ A : Finset (Fin p.1), mixture c 1 (signFlip A) *
    ∏ a, if a ∈ A then 1 - quaternionModel.kappa (p.2.1 a) (p.2.2 a)
      else quaternionModel.kappa (p.2.1 a) (p.2.2 a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalComparison
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The pairs of configurations that read one, as a function of the weights. -/
namespace ReadOne

/-- The number of cells and the two configurations. -/
abbrev Params := Σ N : ℕ, Σ _ : Fin N → unitary ℍ[ℝ], Fin N → unitary ℍ[ℝ]

abbrev signature : Signature where
  Params := Params
  State p := Finset (Fin p.1) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p c => ∃ A : Finset (Fin p.1), mixture c 1 (signFlip A) = 1 ∧
    ∀ a, (∃ S, a ∈ S ∧ 0 < c S) → p.2.2 a = p.2.1 a * signFlip A a) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ S, 0 ≤ c S) → ∑ S, c S = 1 →
    ∀ x y : Fin N → unitary ℍ[ℝ], mixture c x y = 1 ↔ r.readout () ⟨N, x, y⟩ c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h (N := 0) (c := fun _ => 1) (fun _ => zero_le_one) (by simp) 1 1
  rw [mixture_zero] at h0
  simp [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨0, 1, 1⟩, fun _ => 1, fun _ => 0, fun h => ?_⟩
  have h' : (∃ A : Finset (Fin 0), mixture (fun _ => 1) 1 (signFlip A) = 1 ∧
      ∀ a, (∃ S, a ∈ S ∧ (0 : ℝ) < 1) → (1 : Fin 0 → unitary ℍ[ℝ]) a = (1 : Fin 0 → unitary ℍ[ℝ]) a * signFlip A a) =
      (∃ A : Finset (Fin 0), mixture (fun _ => 0) 1 (signFlip A) = 1 ∧
      ∀ a, (∃ S, a ∈ S ∧ (0 : ℝ) < 0) → (1 : Fin 0 → unitary ℍ[ℝ]) a = (1 : Fin 0 → unitary ℍ[ℝ]) a * signFlip A a) := h
  obtain ⟨A, hA, -⟩ := cast h' ⟨∅, mixture_zero _ _ _, fun a => a.elim0⟩
  rw [mixture_zero] at hA
  norm_num at hA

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
  readout := some (realize ReadOne.signature (fun _ p c => ∃ A : Finset (Fin p.1), mixture c 1 (signFlip A) = 1 ∧
    ∀ a, (∃ S, a ∈ S ∧ 0 < c S) → p.2.2 a = p.2.1 a * signFlip A a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalComparison
    definition := none
    coordinates := #[0, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The condition on the weights realized by a comparison structure. -/
namespace Criterion

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Fin N) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ c => (∀ S, 0 ≤ c S) ∧ (∀ A, 0 ≤ mixture c 1 (signFlip A)) ∧
    ∀ A, mixture c 1 (signFlip A) = 1 ↔ A = ∅) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ),
    (∃ C : TernaryComparison (Fin N → unitary ℍ[ℝ]), C.kappa = mixture c) ↔ r.readout () N c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h2 := ((exists_ternaryComparison_mixture_iff (N := 0) fun _ => 0).1
    ((h fun _ => 0).2 trivial)).2.2 ∅
  rw [mixture_zero] at h2
  norm_num at h2

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ => 1, fun _ => 0, fun h => ?_⟩
  have h' : ((∀ S : Finset (Fin 0), (0 : ℝ) ≤ 1) ∧
      (∀ A, 0 ≤ mixture (fun _ => 1) 1 (signFlip A)) ∧
        ∀ A, mixture (fun _ => 1) 1 (signFlip A) = 1 ↔ A = ∅) =
      ((∀ S : Finset (Fin 0), (0 : ℝ) ≤ 0) ∧
      (∀ A, 0 ≤ mixture (fun _ => 0) 1 (signFlip A)) ∧
        ∀ A, mixture (fun _ => 0) 1 (signFlip A) = 1 ↔ A = ∅) := h
  have h1 := (cast h' ⟨fun _ => zero_le_one, fun A => by rw [mixture_zero]; norm_num,
    fun A => by simp only [mixture_zero, Subsingleton.elim A ∅]⟩).2.2 ∅
  rw [mixture_zero] at h1
  norm_num at h1

def source_registration :
    Registration arena (type_of% @exists_ternaryComparison_mixture_iff) where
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
  readout := some (realize Criterion.signature (fun _ _ c => (∀ S, 0 ≤ c S) ∧ (∀ A, 0 ≤ mixture c 1 (signFlip A)) ∧
    ∀ A, mixture c 1 (signFlip A) = 1 ↔ A = ∅) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalComparison
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalComparison
