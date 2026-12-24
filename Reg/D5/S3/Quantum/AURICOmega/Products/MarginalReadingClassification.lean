import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
import Reg.Support.DependentFamily

/-! Source-bound audits of the classification of the marginal readings of several
unit-quaternion cells.

The audited observations are the Gram form of a product of cell overlaps, as a function of its
coefficients; the signed sum of the weights at a flip configuration and the recovered weights
`4 ^ N * c T` and `2 ^ N * c T`, as functions of the weights; the injectivity of the mixture map,
as a property of the map; the marginal-reading property of the mixture of a fair law; the
fair-law condition on the weights of a marginal reading; the value of the mixture at two
configurations, as a function of the weights; the nonnegativity of all weights, as a property of
the weights; and the emptiness of a flipped set, as a property of the set. Each rejected law
replaces the observation by a constant. The constant one reading of zero cells is a marginal
reading and supplies the counterexample of the classification. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- The constant reading one of zero cells is a marginal reading. -/
private theorem isMarginalReading_one :
    IsMarginalReading (N := 0) fun _ _ => (1 : ℝ) where
  translate _ _ _ _ := rfl
  gram n p c := by
    simp only [mul_one]
    rw [← Finset.sum_mul_sum]
    exact mul_self_nonneg _
  marginal a := a.elim0

/-! The Gram form of a product of cell overlaps, as a function of its coefficients. -/
namespace ProductGram

/-- The number of cells, the set of cells, the number of points and the points. -/
abbrev Params :=
  Σ N : ℕ, Σ _ : Finset (Fin N), Σ n : ℕ, Fin n → Fin N → unitary ℍ[ℝ]

abbrev signature : Signature where
  Params := Params
  State p := Fin p.2.2.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p c => ∑ i, ∑ j, c i * c j *
    ∏ a ∈ p.2.1, ⟪(p.2.2.2 i a : ℍ[ℝ]), (p.2.2.2 j a : ℍ[ℝ])⟫_ℝ) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (S : Finset (Fin N)) (n : ℕ) (p : Fin n → Fin N → unitary ℍ[ℝ])
    (c : Fin n → ℝ), 0 ≤ r.readout () ⟨N, S, n, p⟩ c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) ≤ -1 := h (N := 0) ∅ 0 (fun i => i.elim0) (fun i => i.elim0)
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨0, ∅, 1, fun _ => 1⟩, fun _ => 0, fun _ => 1, fun h => ?_⟩
  simp only [actual, realize, Finset.prod_empty] at h
  simp at h

def source_registration : Registration arena (type_of% @gram_prod_inner_nonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gram_prod_inner_nonneg, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end ProductGram

def gram_prod_inner_nonneg_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@gram_prod_inner_nonneg) (Realization ProductGram.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.gram_prod_inner_nonneg_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.ProductGram.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨ProductGram.arena⟩
  objectArena := .source ⟨ProductGram.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ProductGram.arena ⟨ProductGram.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ProductGram.signature (fun _ p c => ∑ i, ∑ j, c i * c j *
    ∏ a ∈ p.2.1, ⟪(p.2.2.2 i a : ℍ[ℝ]), (p.2.2.2 j a : ℍ[ℝ])⟫_ℝ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The value at a flip configuration, as a function of the weights. -/
namespace FlipValue

/-- The number of cells and the flipped set. -/
abbrev Params := Σ N : ℕ, Finset (Fin N)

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
  realize signature (fun _ p c => ∑ S, c S * (-1) ^ (S ∩ p.2).card) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ) (A : Finset (Fin N)),
    mixture c 1 (signFlip A) = r.readout () ⟨N, A⟩ c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := (mixture_one_flip (N := 0) (fun _ => 1) ∅).symm.trans (h (fun _ => 1) ∅)
  simp [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨0, ∅⟩, fun _ => 0, fun _ => 1, fun h => ?_⟩
  simp only [actual, realize] at h
  simp at h

def source_registration : Registration arena (type_of% @mixture_one_flip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixture_one_flip, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FlipValue

def mixture_one_flip_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mixture_one_flip) (Realization FlipValue.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.mixture_one_flip_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.FlipValue.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FlipValue.arena⟩
  objectArena := .source ⟨FlipValue.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FlipValue.arena ⟨FlipValue.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FlipValue.signature (fun _ p c => ∑ S, c S * (-1) ^ (S ∩ p.2).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The weight recovered by the signed double sum, as a function of the weights. -/
namespace Recovery

/-- The number of cells and the recovered set. -/
abbrev Params := Σ N : ℕ, Finset (Fin N)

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
  realize signature (fun _ p c => 4 ^ p.1 * c p.2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ) (T : Finset (Fin N)),
    ∑ A : Finset (Fin N), ∑ B : Finset (Fin N),
        (-1) ^ (T ∩ A).card * (-1) ^ (T ∩ B).card * mixture c (signFlip A) (signFlip B) =
      r.readout () ⟨N, T⟩ c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := (sum_flip_mixture (N := 0) (fun _ => 1) ∅).symm.trans (h (fun _ => 1) ∅)
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨0, ∅⟩, fun _ => 0, fun _ => 1, fun h => ?_⟩
  have h' : (4 : ℝ) ^ 0 * 0 = 4 ^ 0 * 1 := h
  norm_num at h'

def source_registration : Registration arena (type_of% @sum_flip_mixture) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_flip_mixture, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Recovery

def sum_flip_mixture_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_flip_mixture) (Realization Recovery.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.sum_flip_mixture_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.Recovery.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Recovery.arena⟩
  objectArena := .source ⟨Recovery.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Recovery.arena ⟨Recovery.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Recovery.signature (fun _ p c => 4 ^ p.1 * c p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The injectivity of the mixture map, as a property of the map. -/
namespace Injectivity

abbrev signature : Signature where
  Params := ℕ
  State N := (Finset (Fin N) → ℝ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ f => Function.Injective f) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, r.readout () N (mixture (N := N))

theorem rejected : ¬ arena.Law constant := fun h => h (N := 0)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, mixture, fun _ _ _ => 0, fun h => ?_⟩
  have h' : Function.Injective (mixture (N := 0)) =
      Function.Injective fun (_ : Finset (Fin 0) → ℝ) (_ _ : Fin 0 → unitary ℍ[ℝ]) => (0 : ℝ) := h
  have hz := cast h' mixture_injective (a₁ := fun _ => 0) (a₂ := fun _ => 1) rfl
  have h01 := congrFun hz ∅
  norm_num at h01

def source_registration : Registration arena (type_of% @mixture_injective) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixture_injective, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Injectivity

def mixture_injective_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mixture_injective) (Realization Injectivity.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.mixture_injective_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.Injectivity.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Injectivity.arena⟩
  objectArena := .source ⟨Injectivity.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Injectivity.arena ⟨Injectivity.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Injectivity.signature (fun _ _ f => Function.Injective f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The fair-law condition on the weights of a marginal reading. -/
namespace FairLaw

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
  realize signature (fun _ _ c => IsFairLaw c) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ),
    IsMarginalReading κ ↔ ∃! c : Finset (Fin N) → ℝ, r.readout () N c ∧ κ = mixture c

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, ⟨hc, _⟩, _⟩ := (h (N := 0) fun _ _ => 1).1 isMarginalReading_one
  exact hc

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ => 0, fun _ => -1, fun h => ?_⟩
  have h' : IsFairLaw (fun _ : Finset (Fin 0) => (0 : ℝ)) =
      IsFairLaw (fun _ : Finset (Fin 0) => (-1 : ℝ)) := h
  have hf := cast h' ⟨fun _ => le_rfl, fun a => a.elim0, fun a => a.elim0⟩
  have h0 := hf.nonneg ∅
  norm_num at h0

def source_registration : Registration arena (type_of% @isMarginalReading_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isMarginalReading_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FairLaw

def isMarginalReading_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isMarginalReading_iff) (Realization FairLaw.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.isMarginalReading_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.FairLaw.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FairLaw.arena⟩
  objectArena := .source ⟨FairLaw.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FairLaw.arena ⟨FairLaw.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FairLaw.signature (fun _ _ c => IsFairLaw c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The weight recovered by the signed sum of the flip values, as a function of the weights. -/
namespace SingleRecovery

/-- The number of cells and the recovered set. -/
abbrev Params := Σ N : ℕ, Finset (Fin N)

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
  realize signature (fun _ p c => 2 ^ p.1 * c p.2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ) (T : Finset (Fin N)),
    ∑ A : Finset (Fin N), (-1) ^ (T ∩ A).card * mixture c 1 (signFlip A) =
      r.readout () ⟨N, T⟩ c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := (sum_mixture_one_flip (N := 0) (fun _ => 1) ∅).symm.trans (h (fun _ => 1) ∅)
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨0, ∅⟩, fun _ => 0, fun _ => 1, fun h => ?_⟩
  have h' : (2 : ℝ) ^ 0 * 0 = 2 ^ 0 * 1 := h
  norm_num at h'

def source_registration : Registration arena (type_of% @sum_mixture_one_flip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_mixture_one_flip, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SingleRecovery

def sum_mixture_one_flip_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_mixture_one_flip) (Realization SingleRecovery.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.sum_mixture_one_flip_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.SingleRecovery.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨SingleRecovery.arena⟩
  objectArena := .source ⟨SingleRecovery.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source SingleRecovery.arena ⟨SingleRecovery.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SingleRecovery.signature (fun _ p c => 2 ^ p.1 * c p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The marginal-reading property of the mixture of a fair law, as a function of the weights. -/
namespace FairMixture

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
  realize signature (fun _ _ c => IsMarginalReading (mixture c)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, IsFairLaw c → r.readout () N c

theorem rejected : ¬ arena.Law constant := fun h =>
  h (N := 0) (c := fun _ => 0) ⟨fun _ => le_rfl, fun a => a.elim0, fun a => a.elim0⟩

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ => 0, fun _ => -1, fun h => ?_⟩
  have h' : IsMarginalReading (mixture (N := 0) fun _ => 0) =
      IsMarginalReading (mixture (N := 0) fun _ => -1) := h
  have hm := cast h' (IsFairLaw.isMarginalReading_mixture
    ⟨fun _ => le_rfl, fun a => a.elim0, fun a => a.elim0⟩)
  have hg := hm.gram 1 (fun _ => 1) (fun _ => 1)
  have hv : mixture (N := 0) (fun _ => -1) 1 1 = -1 := by
    have := mixture_one_flip (N := 0) (fun _ => -1) ∅
    simp only [Finset.inter_empty, Finset.card_empty, pow_zero, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
    have hf : signFlip (N := 0) ∅ = 1 := funext fun a => a.elim0
    rw [hf] at this
    rw [this]
    norm_num
  simp only [hv] at hg
  norm_num at hg

def source_registration :
    Registration arena (type_of% @IsFairLaw.isMarginalReading_mixture) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsFairLaw.isMarginalReading_mixture, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FairMixture

def IsFairLaw.isMarginalReading_mixture_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsFairLaw.isMarginalReading_mixture) (Realization FairMixture.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.IsFairLaw.isMarginalReading_mixture_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.FairMixture.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FairMixture.arena⟩
  objectArena := .source ⟨FairMixture.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FairMixture.arena ⟨FairMixture.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FairMixture.signature (fun _ _ c => IsMarginalReading (mixture c)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-- Every mixture of zero cells is the weight of the empty set. -/
private theorem mixture_zero (c : Finset (Fin 0) → ℝ) (x y : Fin 0 → unitary ℍ[ℝ]) :
    mixture c x y = c ∅ := by
  have hx : x = 1 := funext fun a => a.elim0
  have hy : y = signFlip ∅ := funext fun a => a.elim0
  rw [hx, hy, mixture_one_flip]
  simp only [Finset.inter_empty, Finset.card_empty, pow_zero, mul_one]
  exact Fintype.sum_eq_single ∅ fun S hS => (hS (Subsingleton.elim S ∅)).elim

/-! The value of the mixture at two configurations, as a function of the weights. -/
namespace Translate

/-- The number of cells, the two translating configurations and the two configurations. -/
abbrev Params :=
  Σ N : ℕ, Σ _ : Fin N → unitary ℍ[ℝ], Σ _ : Fin N → unitary ℍ[ℝ], Σ _ : Fin N → unitary ℍ[ℝ],
    Fin N → unitary ℍ[ℝ]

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
  realize signature (fun _ p c => mixture c p.2.2.2.1 p.2.2.2.2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ) (g h x y : Fin N → unitary ℍ[ℝ]),
    mixture c (g * x * h) (g * y * h) = r.readout () ⟨N, g, h, x, y⟩ c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h (N := 0) (fun _ => 1) 1 1 1 1
  rw [mixture_zero] at h0
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨0, 1, 1, 1, 1⟩, fun _ => 0, fun _ => 1, fun h => ?_⟩
  have h' : mixture (N := 0) (fun _ => 0) 1 1 = mixture (N := 0) (fun _ => 1) 1 1 := h
  rw [mixture_zero, mixture_zero] at h'
  norm_num at h'

def source_registration : Registration arena (type_of% @mixture_translate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixture_translate, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Translate

def mixture_translate_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mixture_translate) (Realization Translate.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.mixture_translate_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.Translate.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Translate.arena⟩
  objectArena := .source ⟨Translate.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Translate.arena ⟨Translate.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Translate.signature (fun _ p c => mixture c p.2.2.2.1 p.2.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
    definition := none
    coordinates := #[0, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The nonnegativity of all weights, as a property of the weights. -/
namespace MixtureGram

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
  realize signature (fun _ _ c => ∀ S, 0 ≤ c S) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ),
    (∀ (n : ℕ) (p : Fin n → Fin N → unitary ℍ[ℝ]) (c' : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, c' i * c' j * mixture c (p i) (p j)) ↔ r.readout () N c

theorem rejected : ¬ arena.Law constant := by
  intro h
  refine (h (N := 0) fun _ => 0).1 fun n p c' => ?_
  simp only [mixture_zero, mul_zero, Finset.sum_const_zero, le_refl]

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ => 0, fun _ => -1, fun h => ?_⟩
  have h' : (∀ S : Finset (Fin 0), (0 : ℝ) ≤ 0) = (∀ S : Finset (Fin 0), (0 : ℝ) ≤ -1) := h
  have h0 := cast h' (fun _ => le_rfl) ∅
  norm_num at h0

def source_registration : Registration arena (type_of% @gram_nonneg_mixture_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gram_nonneg_mixture_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end MixtureGram

def gram_nonneg_mixture_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@gram_nonneg_mixture_iff) (Realization MixtureGram.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.gram_nonneg_mixture_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.MixtureGram.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨MixtureGram.arena⟩
  objectArena := .source ⟨MixtureGram.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source MixtureGram.arena ⟨MixtureGram.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MixtureGram.signature (fun _ _ c => ∀ S, 0 ≤ c S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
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

/-! The emptiness of the flipped set, as a property of the set. -/
namespace FlipOne

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Fin N)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ A => A = ∅) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (A : Finset (Fin N)), signFlip A = 1 ↔ r.readout () N A

theorem rejected : ¬ arena.Law constant := fun h =>
  (h (N := 1) ∅).1 (funext fun a => by simp [signFlip])

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, ∅, Finset.univ, fun h => ?_⟩
  have h' : ((∅ : Finset (Fin 1)) = ∅) = ((Finset.univ : Finset (Fin 1)) = ∅) := h
  exact Finset.univ_nonempty.ne_empty (cast h' rfl)

def source_registration : Registration arena (type_of% @signFlip_eq_one_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signFlip_eq_one_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FlipOne

def signFlip_eq_one_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@signFlip_eq_one_iff) (Realization FlipOne.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.signFlip_eq_one_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification.FlipOne.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FlipOne.arena⟩
  objectArena := .source ⟨FlipOne.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FlipOne.arena ⟨FlipOne.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FlipOne.signature (fun _ _ A => A = ∅) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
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

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
