import D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Field.ULift
import Mathlib.Order.ULift
import Mathlib.Tactic.NormNum

/-! Complete source-law reconstruction for finite coupling observations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v

namespace Reg.D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling

open scoped BigOperators
open _root_.D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private instance couplingDecidable {I : Type u} {K : Type v}
    [Fintype I] [Field K] [LinearOrder K] (p q : I → K) (π : I → I → K) :
    Decidable (IsCoupling p q π) :=
  decidable_of_iff
    ((∀ j k, 0 ≤ π j k) ∧ (∀ j, ∑ k, π j k = p j) ∧ (∀ k, ∑ j, π j k = q k))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.nonneg, h.row, h.col⟩⟩

abbrev Parameters := Σ I : Type u, Σ K : Type v, Σ _ : Fintype I,
  Σ _ : Field K, Σ _ : LinearOrder K, Σ _ : I → K, I → K

abbrev Parameters.I (P : Parameters.{u, v}) := P.1
abbrev Parameters.K (P : Parameters.{u, v}) := P.2.1
abbrev Parameters.finite (P : Parameters.{u, v}) : Fintype P.I := P.2.2.1
abbrev Parameters.field (P : Parameters.{u, v}) : Field P.K := P.2.2.2.1
abbrev Parameters.order (P : Parameters.{u, v}) : LinearOrder P.K := P.2.2.2.2.1
abbrev Parameters.p (P : Parameters.{u, v}) : P.I → P.K := P.2.2.2.2.2.1
abbrev Parameters.q (P : Parameters.{u, v}) : P.I → P.K := P.2.2.2.2.2.2

attribute [instance] Parameters.finite Parameters.field Parameters.order

abbrev signature : Signature where
  Params := Parameters.{u, v}
  State P := P.I → P.I → P.K
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u, v} :=
  realize signature.{u, v} (fun _ P π => decide (IsCoupling P.p P.q π)) (fun e => nomatch e)

def observed (r : Realization signature.{u, v})
    {I : Type u} {K : Type v} [Fintype I] [Field K] [LinearOrder K]
    (p q : I → K) (π : I → I → K) : Prop :=
  r.readout () ⟨I, K, inferInstance, inferInstance, inferInstance, p, q⟩ π = true

abbrev lowerArena : Arena where
  signature := signature.{u, v}
  Law r := ∀ {I : Type u} {K : Type v} [Fintype I] [Field K] [LinearOrder K]
      [IsStrictOrderedRing K] {p q : I → K} {π : I → I → K},
    observed r p q π → (∑ j, p j = 1) → ∀ i, max 0 (p i + q i - 1) ≤ π i i

abbrev repairArena : Arena where
  signature := signature.{u, v}
  Law r := ∀ {I : Type u} {K : Type v} [Fintype I] [Field K] [LinearOrder K]
      [IsStrictOrderedRing K] {p q : I → K} {π : I → I → K},
    observed r p q π → (∑ j, p j = 1) → ∀ i,
    ∃ ρ, IsCoupling p q ρ ∧ ρ i i = max 0 (p i + q i - 1) ∧
      ∀ j, j ≠ i → ρ j j ≤ π j j

abbrev simultaneousArena : Arena where
  signature := signature.{u, v}
  Law r := ∀ {I : Type u} {K : Type v} [Fintype I] [Field K] [LinearOrder K]
      [IsStrictOrderedRing K] (p q : I → K),
    (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) → (∑ j, p j = 1) → (∑ j, q j = 1) →
    ∃ π, observed r p q π ∧ ∀ i, π i i = max 0 (p i + q i - 1)

abbrev matchingArena : Arena where
  signature := signature.{u, v}
  Law r := ∀ {I : Type u} {K : Type v} [Fintype I] [Field K] [LinearOrder K]
      [IsStrictOrderedRing K] (p q : I → K),
    (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) → (∑ j, p j = 1) → (∑ j, q j = 1) →
    ∀ e : I ≃ I, (∃ π, observed r p q π ∧ ∀ i, π i (e i) = 0) ↔
      ∀ i, p i + q (e i) ≤ 1

theorem lower_bridge : (type_of% @diagonal_lower_bound.{u, v}) ↔
    lowerArena.{u, v}.Law actual.{u, v} := by
  simp only [lowerArena, observed, actual, realize, decide_eq_true_eq]
theorem repair_bridge : (type_of% @repair_diagonal.{u, v}) ↔
    repairArena.{u, v}.Law actual.{u, v} := by
  simp only [repairArena, observed, actual, realize, decide_eq_true_eq]
theorem simultaneous_bridge : (type_of% @exists_minimal_diagonal.{u, v}) ↔
    simultaneousArena.{u, v}.Law actual.{u, v} := by
  simp only [simultaneousArena, observed, actual, realize, decide_eq_true_eq]
theorem matching_bridge : (type_of% @zero_forbidden_matching_iff.{u, v}) ↔
    matchingArena.{u, v}.Law actual.{u, v} := by
  simp only [matchingArena, observed, actual, realize, decide_eq_true_eq]

theorem lower_actual : lowerArena.{u, v}.Law actual.{u, v} := lower_bridge.{u, v}.mp @diagonal_lower_bound.{u, v}
theorem repair_actual : repairArena.{u, v}.Law actual.{u, v} := repair_bridge.{u, v}.mp @repair_diagonal.{u, v}
theorem simultaneous_actual : simultaneousArena.{u, v}.Law actual.{u, v} :=
  simultaneous_bridge.{u, v}.mp @exists_minimal_diagonal.{u, v}
theorem matching_actual : matchingArena.{u, v}.Law actual.{u, v} :=
  matching_bridge.{u, v}.mp @zero_forbidden_matching_iff.{u, v}

abbrev BooleanParameters := Σ K : Type v, Σ _ : Field K, Σ _ : LinearOrder K,
  Σ _ : (Bool × Bool) → K, (Bool × Bool) → K

abbrev BooleanParameters.K (P : BooleanParameters.{v}) := P.1
abbrev BooleanParameters.field (P : BooleanParameters.{v}) : Field P.K := P.2.1
abbrev BooleanParameters.order (P : BooleanParameters.{v}) : LinearOrder P.K := P.2.2.1
abbrev BooleanParameters.p (P : BooleanParameters.{v}) : (Bool × Bool) → P.K := P.2.2.2.1
abbrev BooleanParameters.q (P : BooleanParameters.{v}) : (Bool × Bool) → P.K := P.2.2.2.2
attribute [instance] BooleanParameters.field BooleanParameters.order

abbrev booleanSignature : Signature where
  Params := BooleanParameters.{v}
  State P := (Bool × Bool) → (Bool × Bool) → P.K
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def booleanActual : Realization booleanSignature.{v} :=
  realize booleanSignature.{v} (fun _ P π => decide (IsCoupling P.p P.q π)) (fun e => nomatch e)

def booleanObserved (r : Realization booleanSignature.{v})
    {K : Type v} [Field K] [LinearOrder K]
    (p q : (Bool × Bool) → K) (π : (Bool × Bool) → (Bool × Bool) → K) : Prop :=
  r.readout () ⟨K, inferInstance, inferInstance, p, q⟩ π = true

def booleanRejected : Realization booleanSignature.{v} :=
  realize booleanSignature.{v} (fun _ _ _ => false) (fun e => nomatch e)

abbrev booleanArena : Arena where
  signature := booleanSignature.{v}
  Law obs := ∀ {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q₀ q₁ : (Bool × Bool) → K) (r : Bool → K)
    (_h₀ : ∀ x, 0 ≤ q₀ x) (_h₁ : ∀ y, 0 ≤ q₁ y) (_hr : ∀ c, 0 ≤ r c)
    (_t₀ : ∑ x, q₀ x = 1) (_t₁ : ∑ y, q₁ y = 1) (_tr : ∑ c, r c = 1)
    (_capacity : ∀ x, q₀ x + q₁ (x.1, !x.2) ≤ 1),
    ∃ π : (Bool × Bool) → (Bool × Bool) → K,
      booleanObserved obs q₀ q₁ π ∧
      (∀ x y c, 0 ≤ π x y * r c) ∧
      (∑ x, ∑ y, ∑ c, π x y * r c) = 1 ∧
      (∀ x y, π x y ≠ 0 → ∀ c,
        (bobResponse x y c, aliceResponse x y (bobResponse x y c)) =
          if c then y else x) ∧
      (∀ c z, (∑ x, ∑ y, if (bobResponse x y c,
        aliceResponse x y (bobResponse x y c)) = z then π x y else 0) =
          if c then q₁ z else q₀ z) ∧
      (∀ a b c, (∑ x, ∑ y, if bobResponse x y c = b ∧ aliceResponse x y b = a
        then π x y * r c else 0) = r c * (if c then q₁ (b, a) else q₀ (b, a)))

theorem boolean_bridge : (type_of% @boolean_uc_model.{v}) ↔ booleanArena.{v}.Law booleanActual.{v} := by
  simp only [booleanArena, booleanObserved, booleanActual, realize, decide_eq_true_eq]
theorem boolean_actual : booleanArena.{v}.Law booleanActual.{v} := boolean_bridge.{v}.mp @boolean_uc_model.{v}

local instance : IsStrictOrderedRing (ULift.{v} ℚ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) .rfl .rfl

def rejectedAll : Realization signature.{u, v} :=
  realize signature.{u, v} (fun _ _ _ => false) (fun e => nomatch e)

def acceptedAll : Realization signature.{u, v} :=
  realize signature.{u, v} (fun _ _ _ => true) (fun e => nomatch e)

private theorem actual_dependence : ObservationalDependence signature.{u, v} actual.{u, v} := by
  intro role
  let P : Parameters.{u, v} := ⟨ULift.{u} Unit, ULift.{v} ℚ,
    inferInstance, inferInstance, inferInstance, fun _ => 0, fun _ => 0⟩
  refine ⟨P, (fun _ _ => 0), (fun _ _ => 1), ?_⟩
  have hz : actual.{u, v}.readout role P (fun _ _ => 0) = true := by
    simp only [actual, realize, decide_eq_true_eq]
    exact ⟨fun _ _ => le_rfl, by intro j; simp [P], by intro k; simp [P]⟩
  have hn : actual.{u, v}.readout role P (fun _ _ => 1) ≠ true := by
    intro h
    have hcoupling : IsCoupling P.p P.q (fun _ _ => 1) := of_decide_eq_true h
    have he := hcoupling.row (ULift.up ())
    norm_num [P] at he
  intro he
  exact hn (he ▸ hz)

private theorem lower_rejected : ¬ lowerArena.{u, v}.Law acceptedAll := by
  intro h
  have he := @h (ULift.{u} Unit) (ULift.{v} ℚ) inferInstance inferInstance
    inferInstance inferInstance (fun _ => 1) (fun _ => 1) (fun _ _ => 0)
    (by trivial) (by simp) (ULift.up ())
  norm_num at he

private theorem repair_rejected : ¬ repairArena.{u, v}.Law acceptedAll := by
  intro h
  let p : ULift.{u} Bool → ULift.{v} ℚ := fun _ => 1 / 2
  have ht : ∑ i, p i = 1 := by
    norm_num [p, Finset.sum_const, nsmul_eq_mul, Fintype.card_ulift]
  obtain ⟨ρ, hρ, _, other⟩ := @h (ULift.{u} Bool) (ULift.{v} ℚ)
    inferInstance inferInstance inferInstance inferInstance p p (fun _ _ => -1)
    (by trivial) ht (ULift.up false)
  have hbound := other (ULift.up true) (by decide)
  have hnonneg := hρ.nonneg (ULift.up true) (ULift.up true)
  norm_num at hbound
  linarith

private theorem simultaneous_rejected : ¬ simultaneousArena.{u, v}.Law rejectedAll := by
  intro h
  obtain ⟨π, impossible, _⟩ := @h (ULift.{u} Unit) (ULift.{v} ℚ) inferInstance inferInstance
    inferInstance inferInstance (fun _ => 1) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num) (by simp) (by simp)
  exact Bool.false_ne_true impossible

private theorem matching_rejected : ¬ matchingArena.{u, v}.Law rejectedAll := by
  intro h
  let p : ULift.{u} Bool → ULift.{v} ℚ := fun _ => 1 / 2
  have h0 : ∀ i, 0 ≤ p i := by intro i; norm_num [p]
  have ht : ∑ i, p i = 1 := by
    norm_num [p, Finset.sum_const, nsmul_eq_mul, Fintype.card_ulift]
  have he := @h (ULift.{u} Bool) (ULift.{v} ℚ) inferInstance inferInstance
    inferInstance inferInstance p p h0 h0 ht ht (Equiv.refl _)
  obtain ⟨π, impossible, _⟩ := he.mpr (by intro i; norm_num [p])
  exact Bool.false_ne_true impossible

private theorem boolean_rejected : ¬ booleanArena.{v}.Law booleanRejected := by
  intro h
  have ht : (∑ _ : Bool × Bool, (1 / 4 : ULift.{v} ℚ)) = 1 := by
    norm_num [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
  have hr : (∑ _ : Bool, (1 / 2 : ULift.{v} ℚ)) = 1 := by
    norm_num [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨π, impossible, _⟩ := @h (ULift.{v} ℚ) inferInstance inferInstance inferInstance
    (fun _ => 1 / 4) (fun _ => 1 / 4) (fun _ => 1 / 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    ht ht hr (by intro x; norm_num)
  exact Bool.false_ne_true impossible

def lowerSource : Registration lowerArena.{u, v}
    (type_of% @diagonal_lower_bound.{u, v}) where
  actual := actual.{u, v}
  bridge := lower_bridge.{u, v}
  variation := ⟨lower_actual, acceptedAll, lower_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨acceptedAll, ?_, rfl, lower_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := actual_dependence.{u, v}

def repairSource : Registration repairArena.{u, v}
    (type_of% @repair_diagonal.{u, v}) where
  actual := actual.{u, v}
  bridge := repair_bridge.{u, v}
  variation := ⟨repair_actual, acceptedAll, repair_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨acceptedAll, ?_, rfl, repair_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := actual_dependence.{u, v}

def simultaneousSource : Registration simultaneousArena.{u, v}
    (type_of% @exists_minimal_diagonal.{u, v}) where
  actual := actual.{u, v}
  bridge := simultaneous_bridge.{u, v}
  variation := ⟨simultaneous_actual, rejectedAll, simultaneous_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejectedAll, ?_, rfl, simultaneous_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := actual_dependence.{u, v}

def matchingSource : Registration matchingArena.{u, v}
    (type_of% @zero_forbidden_matching_iff.{u, v}) where
  actual := actual.{u, v}
  bridge := matching_bridge.{u, v}
  variation := ⟨matching_actual, rejectedAll, matching_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejectedAll, ?_, rfl, matching_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := actual_dependence.{u, v}

private theorem boolean_dependence : ObservationalDependence booleanSignature.{v} booleanActual.{v} := by
  intro role
  let P : BooleanParameters.{v} := ⟨ULift.{v} ℚ, inferInstance, inferInstance,
    fun _ => 0, fun _ => 0⟩
  refine ⟨P, (fun _ _ => 0), (fun _ _ => 1), ?_⟩
  have hz : booleanActual.{v}.readout role P (fun _ _ => 0) = true := by
    simp only [booleanActual, realize, decide_eq_true_eq]
    exact ⟨fun _ _ => le_rfl, by intro j; simp [P], by intro k; simp [P]⟩
  have hn : booleanActual.{v}.readout role P (fun _ _ => 1) ≠ true := by
    intro h
    have hcoupling : IsCoupling P.p P.q (fun _ _ => 1) := of_decide_eq_true h
    have he := hcoupling.row (false, false)
    norm_num [P, Finset.sum_const, nsmul_eq_mul, Fintype.card_prod] at he
  intro he
  exact hn (he ▸ hz)

def booleanSource : Registration booleanArena.{v} (type_of% @boolean_uc_model.{v}) where
  actual := booleanActual.{v}
  bridge := boolean_bridge.{v}
  variation := ⟨boolean_actual, booleanRejected, boolean_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨booleanRejected, ?_, rfl, boolean_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := boolean_dependence.{v}

def lowerRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@diagonal_lower_bound.{u, v}) (Realization signature.{u, v}) Unit Unit := {
  unitName :=
    `Reg.D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling.lowerUnit
  realizationName :=
    `Reg.D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling.lowerSource
  realizationSource := none
  generated := false
  arena := .source ⟨lowerArena.{u, v}⟩
  objectArena := .source ⟨lowerArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lowerArena.{u, v} ⟨lowerSource.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u, v}
    (fun _ P π => decide (IsCoupling P.p P.q π)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling
    definition := none
    coordinates := #[0, 1, 6, 7]
    readouts := #[{
      path := #["body", "body",
        "body", "body", "body", "body",
        "body", "body", "body", "domain"],
      stateBinder := 0, functionOperand := false, stateOperand := some #["arg"], booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def repairRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@repair_diagonal.{u, v}) (Realization signature.{u, v}) Unit Unit := {
  unitName :=
    `Reg.D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling.repairUnit
  realizationName :=
    `Reg.D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling.repairSource
  realizationSource := none
  generated := false
  arena := .source ⟨repairArena.{u, v}⟩
  objectArena := .source ⟨repairArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source repairArena.{u, v} ⟨repairSource.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u, v}
    (fun _ P π => decide (IsCoupling P.p P.q π)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling
    definition := none
    coordinates := #[0, 1, 6, 7]
    readouts := #[{
      path := #["body", "body",
        "body", "body", "body", "body",
        "body", "body", "body", "domain"],
      stateBinder := 0, functionOperand := false, stateOperand := some #["arg"], booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def simultaneousRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_minimal_diagonal.{u, v}) (Realization signature.{u, v}) Unit Unit := {
  unitName :=
    `Reg.D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling.simultaneousUnit
  realizationName :=
    `Reg.D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling.simultaneousSource
  realizationSource := none
  generated := false
  arena := .source ⟨simultaneousArena.{u, v}⟩
  objectArena := .source ⟨simultaneousArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source simultaneousArena.{u, v} ⟨simultaneousSource.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u, v}
    (fun _ P π => decide (IsCoupling P.p P.q π)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling
    definition := none
    coordinates := #[0, 1, 6, 7]
    readouts := #[{
      path := #["body", "body",
        "body", "body", "body", "body",
        "body", "body", "body", "body",
        "body", "body", "arg", "body", "fn", "arg"],
      stateBinder := 0, functionOperand := false, stateOperand := some #["arg"], booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def matchingRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@zero_forbidden_matching_iff.{u, v}) (Realization signature.{u, v}) Unit Unit := {
  unitName :=
    `Reg.D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling.matchingUnit
  realizationName :=
    `Reg.D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling.matchingSource
  realizationSource := none
  generated := false
  arena := .source ⟨matchingArena.{u, v}⟩
  objectArena := .source ⟨matchingArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source matchingArena.{u, v} ⟨matchingSource.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u, v}
    (fun _ P π => decide (IsCoupling P.p P.q π)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling
    definition := none
    coordinates := #[0, 1, 6, 7]
    readouts := #[{
      path := #["body", "body",
        "body", "body", "body", "body",
        "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg"],
      stateBinder := 0, functionOperand := false, stateOperand := some #["arg"], booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def booleanRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@boolean_uc_model.{v}) (Realization booleanSignature.{v}) Unit Unit := {
  unitName :=
    `Reg.D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling.booleanUnit
  realizationName :=
    `Reg.D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling.booleanSource
  realizationSource := none
  generated := false
  arena := .source ⟨booleanArena.{v}⟩
  objectArena := .source ⟨booleanArena.{v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source booleanArena.{v} ⟨booleanSource.{v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize booleanSignature.{v}
    (fun _ P π => decide (IsCoupling P.p P.q π)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling
    definition := none
    coordinates := #[0, 4, 5]
    readouts := #[{
      path := #["body", "body",
        "body", "body", "body", "body",
        "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "fn", "arg"],
      stateBinder := 0, functionOperand := false, stateOperand := some #["arg"], booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling
