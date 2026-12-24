import D5.S3.Algebra.QuadraticAlgebraTorsion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Observations of the order and the norm of an element of a quadratic algebra, and of the
discriminant. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Algebra.QuadraticAlgebraTorsion

open _root_.D5.S3.Algebra.QuadraticAlgebraTorsion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit QuadraticAlgebra

universe u

private abbrev Q := ULift.{u} ℚ

private instance : IsIntegrallyClosedIn ℤ Q.{u} where
  algebraMap_injective := fun m n h => by
    have h1 := congrArg ULift.down h
    simpa using h1
  isIntegral_iff := by
    intro x
    constructor
    · intro hx
      have h1 : IsIntegral ℤ x.down :=
        hx.map (ULift.ringEquiv (R := ℚ)).toRingHom.toIntAlgHom
      obtain ⟨m, hm⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral h1
      refine ⟨m, ULift.down_injective ?_⟩
      simpa using hm
    · rintro ⟨m, rfl⟩
      exact isIntegral_algebraMap

private instance : CharZero Q.{u} :=
  charZero_of_injective_algebraMap (IsIntegralClosure.algebraMap_injective ℤ ℤ Q.{u})

private instance : IsAddTorsionFree Q.{u} where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn x y _ h := by
    apply ULift.down_injective
    have h1 := congrArg ULift.down h
    change n • x.down = n • y.down at h1
    simpa [hn] using h1

private theorem two_ne : (2 : Q.{u}) ≠ 0 := by
  intro h
  have h1 := congrArg ULift.down h
  change (2 : ℚ) = 0 at h1
  norm_num at h1

private theorem three_ne : (3 : Q.{u}) ≠ 0 := by
  intro h
  have h1 := congrArg ULift.down h
  change (3 : ℚ) = 0 at h1
  norm_num at h1

private abbrev RingParams := Σ R : Type u, Σ _ : CommRing R, Σ _ : R, R
private abbrev FieldParams := Σ K : Type u, Σ _ : Field K, Σ _ : K, K

private theorem omega_not_finite (b : Q.{u}) :
    ¬ IsOfFinOrder (⟨0, 1⟩ : QuadraticAlgebra Q.{u} 0 b) := by
  intro h
  obtain ⟨n, hn, h1⟩ := h.exists_pow_eq_one
  have h2 := congrArg norm h1
  rw [map_pow, map_one, norm_def] at h2
  simp [hn.ne'] at h2

private theorem omega_finite : IsOfFinOrder (⟨0, 1⟩ : QuadraticAlgebra Q.{u} 1 0) :=
  (isOfFinOrder_iff _).2 (.inr (.inr (.inl ⟨by simp [norm_def], by simp [trace_def]⟩)))

private theorem omega_ne_one : (⟨0, 1⟩ : QuadraticAlgebra Q.{u} 1 0) ≠ 1 := fun h =>
  zero_ne_one (congrArg re h)

private theorem omega_ne_neg_one : (⟨0, 1⟩ : QuadraticAlgebra Q.{u} 1 0) ≠ -1 := fun h =>
  one_ne_zero (α := Q.{u}) (by simpa using congrArg im h)

private abbrev DiscrParams := Σ K : Type u, Σ _ : Field K, K

private abbrev sigRingNorm := signature RingParams.{u}
  (fun p => letI := p.2.1; QuadraticAlgebra p.1 p.2.2.1 p.2.2.2) (fun p => p.1)

private def actualRingNorm : Realization sigRingNorm.{u} :=
  realize sigRingNorm (fun _ p z => letI := p.2.1; norm z) (fun e => nomatch e)

private def erasedRingNorm : Realization sigRingNorm.{u} :=
  realize sigRingNorm (fun _ p _ => letI := p.2.1; 0) (fun e => nomatch e)

private theorem dependenceRingNorm : ObservationalDependence sigRingNorm.{u} actualRingNorm := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, 0, 0⟩, (1 : QuadraticAlgebra Q.{u} 0 0),
    (0 : QuadraticAlgebra Q.{u} 0 0), fun h => ?_⟩
  change norm (1 : QuadraticAlgebra Q.{u} 0 0) = norm 0 at h
  simp at h

private abbrev sigRingOrder := signature RingParams.{u}
  (fun p => letI := p.2.1; QuadraticAlgebra p.1 p.2.2.1 p.2.2.2) (fun _ => ℕ)

private def actualRingOrder : Realization sigRingOrder.{u} :=
  realize sigRingOrder (fun _ p z => letI := p.2.1; orderOf z) (fun e => nomatch e)

private def erasedRingOrder : Realization sigRingOrder.{u} :=
  realize sigRingOrder (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependenceRingOrder : ObservationalDependence sigRingOrder.{u} actualRingOrder := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, 0, 0⟩, (1 : QuadraticAlgebra Q.{u} 0 0),
    (0 : QuadraticAlgebra Q.{u} 0 0), fun h => ?_⟩
  change orderOf (1 : QuadraticAlgebra Q.{u} 0 0) = orderOf 0 at h
  rw [orderOf_one, orderOf_zero] at h
  exact one_ne_zero h

private abbrev sigFieldOrder := signature FieldParams.{u}
  (fun p => letI := p.2.1; QuadraticAlgebra p.1 p.2.2.1 p.2.2.2) (fun _ => ℕ)

private def actualFieldOrder : Realization sigFieldOrder.{u} :=
  realize sigFieldOrder (fun _ p z => letI := p.2.1; orderOf z) (fun e => nomatch e)

private def erasedFieldOrder : Realization sigFieldOrder.{u} :=
  realize sigFieldOrder (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependenceFieldOrder :
    ObservationalDependence sigFieldOrder.{u} actualFieldOrder := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, 0, 0⟩, (1 : QuadraticAlgebra Q.{u} 0 0),
    (0 : QuadraticAlgebra Q.{u} 0 0), fun h => ?_⟩
  change orderOf (1 : QuadraticAlgebra Q.{u} 0 0) = orderOf 0 at h
  rw [orderOf_one, orderOf_zero] at h
  exact one_ne_zero h

private abbrev sigNegativeDiscr := signature DiscrParams.{u}
  (fun p => letI := p.2.1; p.1) (fun p => p.1)

private def actualNegativeDiscr : Realization sigNegativeDiscr.{u} :=
  realize sigNegativeDiscr (fun _ p z => letI := p.2.1; discr p.2.2 z) (fun e => nomatch e)

private def erasedNegativeDiscr : Realization sigNegativeDiscr.{u} :=
  realize sigNegativeDiscr (fun _ p _ => letI := p.2.1; -4) (fun e => nomatch e)

private theorem dependenceNegativeDiscr : ObservationalDependence sigNegativeDiscr.{u}
  actualNegativeDiscr := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, 0⟩, (1 : Q.{u}), (0 : Q.{u}), fun h => ?_⟩
  change discr (0 : Q.{u}) 1 = discr 0 0 at h
  simp [discr_def] at h

private abbrev sigNegativeThreeDiscr := signature DiscrParams.{u}
  (fun p => letI := p.2.1; p.1) (fun p => p.1)

private def actualNegativeThreeDiscr : Realization sigNegativeThreeDiscr.{u} :=
  realize sigNegativeThreeDiscr (fun _ p z => letI := p.2.1; discr p.2.2 z) (fun e => nomatch e)

private def erasedNegativeThreeDiscr : Realization sigNegativeThreeDiscr.{u} :=
  realize sigNegativeThreeDiscr (fun _ p _ => letI := p.2.1; -3) (fun e => nomatch e)

private theorem dependenceNegativeThreeDiscr : ObservationalDependence sigNegativeThreeDiscr.{u}
  actualNegativeThreeDiscr := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, 0⟩, (1 : Q.{u}), (0 : Q.{u}), fun h => ?_⟩
  change discr (0 : Q.{u}) 1 = discr 0 0 at h
  simp [discr_def] at h

private abbrev sigSplitDiscr := signature DiscrParams.{u}
  (fun p => letI := p.2.1; p.1) (fun p => p.1)

private def actualSplitDiscr : Realization sigSplitDiscr.{u} :=
  realize sigSplitDiscr (fun _ p z => letI := p.2.1; discr p.2.2 z) (fun e => nomatch e)

private def erasedSplitDiscr : Realization sigSplitDiscr.{u} :=
  realize sigSplitDiscr (fun _ p _ => letI := p.2.1; 4) (fun e => nomatch e)

private theorem dependenceSplitDiscr :
    ObservationalDependence sigSplitDiscr.{u} actualSplitDiscr := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, 0⟩, (1 : Q.{u}), (0 : Q.{u}), fun h => ?_⟩
  change discr (0 : Q.{u}) 1 = discr 0 0 at h
  simp [discr_def] at h

/-- The norm of `z` in the hypothesis `norm z = n`. -/
private abbrev traceNormArena : Arena where
  signature := sigRingNorm.{u}
  Law Obs := ∀ {R : Type u} [CommRing R] {a b : R} [IsAddTorsionFree R]
    {z : QuadraticAlgebra R a b} {t n : ℤ},
    trace z = t → Obs.readout () ⟨R, inferInstance, a, b⟩ z = n →
    (IsOfFinOrder z ↔ z = 1 ∨ z = -1 ∨ (n = -1 ∧ t = 0) ∨
      (n = 1 ∧ (t = -1 ∨ t = 0 ∨ t = 1)))

private theorem traceNorm_rejected : ¬ traceNormArena.{u}.Law erasedRingNorm := by
  intro h
  have h1 := (h (R := Q.{u}) (a := 1) (b := 0) (z := ⟨0, 1⟩) (t := 0) (n := 0)
    (by simp [trace_def]) (Int.cast_zero (R := Q.{u})).symm).1 omega_finite
  rcases h1 with h1 | h1 | h1 | h1
  · exact omega_ne_one h1
  · exact omega_ne_neg_one h1
  · exact absurd h1.1 (by decide)
  · exact absurd h1.1 (by decide)

def traceNormSource : Registration traceNormArena.{u} (type_of%
  @isOfFinOrder_iff_of_trace_norm.{u}) where
  actual := actualRingNorm
  bridge := Iff.rfl
  variation := ⟨@isOfFinOrder_iff_of_trace_norm, erasedRingNorm, traceNorm_rejected⟩
  sensitivity := sensitivity traceNormArena.Law actualRingNorm erasedRingNorm traceNorm_rejected
  dependence := dependenceRingNorm

def traceNormAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isOfFinOrder_iff_of_trace_norm.{u}) (Realization sigRingNorm.{u}) Unit Unit where
  unitName := .str ``isOfFinOrder_iff_of_trace_norm "audit"
  realizationName := ``traceNormSource
  realizationSource := none
  generated := false
  arena := .source ⟨traceNormArena⟩
  objectArena := .source ⟨traceNormArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceNormArena ⟨traceNormSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigRingNorm (fun _ p z => letI := p.2.1; norm z)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticAlgebraTorsion
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "domain",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-- The norm of `z` in the alternative of norm `-1`. -/
private abbrev finiteOrderArena : Arena where
  signature := sigRingNorm.{u}
  Law Obs := ∀ {R : Type u} [CommRing R] {a b : R} [IsAddTorsionFree R] [IsIntegrallyClosedIn ℤ R]
    (z : QuadraticAlgebra R a b),
    (IsOfFinOrder z ↔ z = 1 ∨ z = -1 ∨
      (Obs.readout () ⟨R, inferInstance, a, b⟩ z = -1 ∧ trace z = 0) ∨
      (norm z = 1 ∧ (trace z = -1 ∨ trace z = 0 ∨ trace z = 1)))

private theorem finiteOrder_rejected : ¬ finiteOrderArena.{u}.Law erasedRingNorm := by
  intro h
  rcases (h (R := Q.{u}) (a := 1) (b := 0) ⟨0, 1⟩).1 omega_finite with h1 | h1 | h1 | h1
  · exact omega_ne_one h1
  · exact omega_ne_neg_one h1
  · have h2 : (0 : Q.{u}) = -1 := h1.1
    simp at h2
  · have h2 := h1.1
    rw [norm_def] at h2
    have h3 := congrArg ULift.down h2
    norm_num at h3

def finiteOrderSource : Registration finiteOrderArena.{u} (type_of% @isOfFinOrder_iff.{u}) where
  actual := actualRingNorm
  bridge := Iff.rfl
  variation := ⟨@isOfFinOrder_iff, erasedRingNorm, finiteOrder_rejected⟩
  sensitivity := sensitivity finiteOrderArena.Law actualRingNorm erasedRingNorm finiteOrder_rejected
  dependence := dependenceRingNorm

def finiteOrderAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isOfFinOrder_iff.{u}) (Realization sigRingNorm.{u}) Unit Unit where
  unitName := .str ``isOfFinOrder_iff "audit"
  realizationName := ``finiteOrderSource
  realizationSource := none
  generated := false
  arena := .source ⟨finiteOrderArena⟩
  objectArena := .source ⟨finiteOrderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source finiteOrderArena ⟨finiteOrderSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigRingNorm (fun _ p z => letI := p.2.1; norm z)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticAlgebraTorsion
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "fn",
        "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-- The order of `z` in the clause for order two. -/
private abbrev ordersArena : Arena where
  signature := sigRingOrder.{u}
  Law Obs := ∀ {R : Type u} [CommRing R] {a b : R} [IsAddTorsionFree R] [IsIntegrallyClosedIn ℤ R]
    (z : QuadraticAlgebra R a b),
    (Obs.readout () ⟨R, inferInstance, a, b⟩ z = 2 ↔ z = -1 ∨ (norm z = -1 ∧ trace z = 0)) ∧
    (orderOf z = 3 ↔ norm z = 1 ∧ trace z = -1) ∧
    (orderOf z = 4 ↔ norm z = 1 ∧ trace z = 0) ∧
    (orderOf z = 6 ↔ norm z = 1 ∧ trace z = 1) ∧
    (orderOf z = 0 ∨ orderOf z = 1 ∨ orderOf z = 2 ∨ orderOf z = 3 ∨ orderOf z = 4 ∨
      orderOf z = 6)

private theorem orders_rejected : ¬ ordersArena.{u}.Law erasedRingOrder := by
  intro h
  have h1 : (0 : ℕ) = 2 := (h (R := Q.{u}) (a := 0) (b := 0) (-1)).1.2 (.inl rfl)
  exact absurd h1 (by decide)

def ordersSource : Registration ordersArena.{u} (type_of% @orderOf_classification.{u}) where
  actual := actualRingOrder
  bridge := Iff.rfl
  variation := ⟨@orderOf_classification, erasedRingOrder, orders_rejected⟩
  sensitivity := sensitivity ordersArena.Law actualRingOrder erasedRingOrder orders_rejected
  dependence := dependenceRingOrder

def ordersAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orderOf_classification.{u}) (Realization sigRingOrder.{u}) Unit Unit where
  unitName := .str ``orderOf_classification "audit"
  realizationName := ``ordersSource
  realizationSource := none
  generated := false
  arena := .source ⟨ordersArena⟩
  objectArena := .source ⟨ordersArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ordersArena ⟨ordersSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigRingOrder (fun _ p z => letI := p.2.1; orderOf z)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticAlgebraTorsion
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg",
        "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-- The order of `z` in the clause for order four. -/
private abbrev existenceArena : Arena where
  signature := sigFieldOrder.{u}
  Law Obs := ∀ {K : Type u} [Field K] [IsIntegrallyClosedIn ℤ K] (a b : K),
    ((∃ z : QuadraticAlgebra K a b, Obs.readout () ⟨K, inferInstance, a, b⟩ z = 4) ↔
      ∃ s : K, s ≠ 0 ∧ s ^ 2 = -discr a b) ∧
    ((∃ z : QuadraticAlgebra K a b, orderOf z = 3) ↔ ∃ s : K, s ≠ 0 ∧ s ^ 2 = -3 * discr a b) ∧
    ((∃ z : QuadraticAlgebra K a b, orderOf z = 6) ↔ ∃ s : K, s ≠ 0 ∧ s ^ 2 = -3 * discr a b) ∧
    ((∃ z : QuadraticAlgebra K a b, orderOf z = 2 ∧ z ≠ -1) ↔
      ∃ s : K, s ≠ 0 ∧ s ^ 2 = discr a b)

private theorem existence_rejected : ¬ existenceArena.{u}.Law erasedFieldOrder := by
  intro h
  obtain ⟨_, h1⟩ := (h (K := Q.{u}) (-1) 0).1.2 ⟨2, two_ne, by rw [discr_def]; norm_num⟩
  exact absurd (show (0 : ℕ) = 4 from h1) (by decide)

def existenceSource : Registration existenceArena.{u} (type_of% @exists_orderOf_iff.{u}) where
  actual := actualFieldOrder
  bridge := Iff.rfl
  variation := ⟨@exists_orderOf_iff, erasedFieldOrder, existence_rejected⟩
  sensitivity := sensitivity existenceArena.Law actualFieldOrder erasedFieldOrder existence_rejected
  dependence := dependenceFieldOrder

def existenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_orderOf_iff.{u}) (Realization sigFieldOrder.{u}) Unit Unit where
  unitName := .str ``exists_orderOf_iff "audit"
  realizationName := ``existenceSource
  realizationSource := none
  generated := false
  arena := .source ⟨existenceArena⟩
  objectArena := .source ⟨existenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source existenceArena ⟨existenceSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigFieldOrder (fun _ p z => letI := p.2.1; orderOf z)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticAlgebraTorsion
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "body",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-- The discriminant in `s ^ 2 = -discr a b`. -/
private abbrev negativeArena : Arena where
  signature := sigNegativeDiscr.{u}
  Law Obs := ∀ {K : Type u} [Field K] [IsIntegrallyClosedIn ℤ K] {a b s : K}, s ≠ 0 →
    s ^ 2 = -Obs.readout () ⟨K, inferInstance, a⟩ b →
    ∀ z : QuadraticAlgebra K a b, (IsOfFinOrder z ↔ z = 1 ∨ z = -1 ∨ z = ⟨-b / s, 2 / s⟩ ∨
      z = -⟨-b / s, 2 / s⟩)

private theorem negative_rejected : ¬ negativeArena.{u}.Law erasedNegativeDiscr := by
  intro h
  have hs : (2 : Q.{u}) ^ 2 = -(-4) := by norm_num
  exact omega_not_finite 0 ((h (K := Q.{u}) (a := 0) (b := 0) (s := 2) two_ne hs ⟨0, 1⟩).2
    (.inr (.inr (.inl (QuadraticAlgebra.ext (by simp) (div_self two_ne).symm)))))

def negativeSource : Registration negativeArena.{u} (type_of%
  @isOfFinOrder_iff_of_sq_eq_neg_discr.{u}) where
  actual := actualNegativeDiscr
  bridge := Iff.rfl
  variation := ⟨@isOfFinOrder_iff_of_sq_eq_neg_discr, erasedNegativeDiscr, negative_rejected⟩
  sensitivity := sensitivity negativeArena.Law actualNegativeDiscr erasedNegativeDiscr
    negative_rejected
  dependence := dependenceNegativeDiscr

def negativeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isOfFinOrder_iff_of_sq_eq_neg_discr.{u}) (Realization sigNegativeDiscr.{u}) Unit Unit where
  unitName := .str ``isOfFinOrder_iff_of_sq_eq_neg_discr "audit"
  realizationName := ``negativeSource
  realizationSource := none
  generated := false
  arena := .source ⟨negativeArena⟩
  objectArena := .source ⟨negativeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source negativeArena ⟨negativeSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigNegativeDiscr (fun _ p z => letI := p.2.1; discr p.2.2 z)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticAlgebraTorsion
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-- The discriminant in `s ^ 2 = -3 * discr a b`. -/
private abbrev negativeThreeArena : Arena where
  signature := sigNegativeThreeDiscr.{u}
  Law Obs := ∀ {K : Type u} [Field K] [IsIntegrallyClosedIn ℤ K] {a b s : K}, s ≠ 0 →
    s ^ 2 = -3 * Obs.readout () ⟨K, inferInstance, a⟩ b →
    ∀ z : QuadraticAlgebra K a b, (IsOfFinOrder z ↔ z = 1 ∨ z = -1 ∨
      ((trace z = 1 ∨ trace z = -1) ∧ (z.im = 3 / s ∨ z.im = -(3 / s))))

private theorem negativeThree_rejected : ¬ negativeThreeArena.{u}.Law erasedNegativeThreeDiscr := by
  intro h
  have hs : (3 : Q.{u}) ^ 2 = -3 * -3 := by norm_num
  exact omega_not_finite 1 ((h (K := Q.{u}) (a := 0) (b := 1) (s := 3) three_ne hs ⟨0, 1⟩).2
    (.inr (.inr ⟨.inl (by simp [trace_def]), .inl (div_self three_ne).symm⟩)))

def negativeThreeSource : Registration negativeThreeArena.{u} (type_of%
  @isOfFinOrder_iff_of_sq_eq_neg_three_mul_discr.{u}) where
  actual := actualNegativeThreeDiscr
  bridge := Iff.rfl
  variation := ⟨@isOfFinOrder_iff_of_sq_eq_neg_three_mul_discr, erasedNegativeThreeDiscr,
    negativeThree_rejected⟩
  sensitivity := sensitivity negativeThreeArena.Law actualNegativeThreeDiscr
    erasedNegativeThreeDiscr negativeThree_rejected
  dependence := dependenceNegativeThreeDiscr

def negativeThreeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isOfFinOrder_iff_of_sq_eq_neg_three_mul_discr.{u}) (Realization sigNegativeThreeDiscr.{u})
      Unit Unit where
  unitName := .str ``isOfFinOrder_iff_of_sq_eq_neg_three_mul_discr "audit"
  realizationName := ``negativeThreeSource
  realizationSource := none
  generated := false
  arena := .source ⟨negativeThreeArena⟩
  objectArena := .source ⟨negativeThreeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source negativeThreeArena ⟨negativeThreeSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigNegativeThreeDiscr (fun _ p z => letI := p.2.1; discr p.2.2 z)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticAlgebraTorsion
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-- The discriminant in `s ^ 2 = discr a b`. -/
private abbrev splitArena : Arena where
  signature := sigSplitDiscr.{u}
  Law Obs := ∀ {K : Type u} [Field K] {a b s : K}, (2 : K) ≠ 0 → s ≠ 0 →
    s ^ 2 = Obs.readout () ⟨K, inferInstance, a⟩ b →
    ((∀ z : QuadraticAlgebra K a b,
      IsOfFinOrder z ↔ z = 1 ∨ z = -1 ∨ z = ⟨-b / s, 2 / s⟩ ∨ z = -⟨-b / s, 2 / s⟩) ↔
    ∀ x : K, IsOfFinOrder x → x = 1 ∨ x = -1)

private theorem roots_of_unity (x : Q.{u}) (hx : IsOfFinOrder x) : x = 1 ∨ x = -1 := by
  obtain ⟨n, hn, h1⟩ := hx.exists_pow_eq_one
  have h2 : x.down ^ n = 1 := congrArg ULift.down h1
  have h3 : |x.down| ^ n = 1 := by rw [← abs_pow, h2, abs_one]
  have h4 := eq_or_eq_neg_of_abs_eq ((pow_eq_one_iff_of_nonneg (abs_nonneg _) hn.ne').mp h3)
  exact h4.imp (fun h => ULift.down_injective h) (fun h => ULift.down_injective h)

private theorem split_rejected : ¬ splitArena.{u}.Law erasedSplitDiscr := by
  intro h
  have hs : (2 : Q.{u}) ^ 2 = 4 := by norm_num
  exact omega_not_finite 0
    (((h (K := Q.{u}) (a := 0) (b := 0) (s := 2) two_ne two_ne hs).2 roots_of_unity ⟨0, 1⟩).2
      (.inr (.inr (.inl (QuadraticAlgebra.ext (by simp) (div_self two_ne).symm)))))

def splitSource : Registration splitArena.{u} (type_of% @isOfFinOrder_iff_of_sq_eq_discr.{u}) where
  actual := actualSplitDiscr
  bridge := Iff.rfl
  variation := ⟨@isOfFinOrder_iff_of_sq_eq_discr, erasedSplitDiscr, split_rejected⟩
  sensitivity := sensitivity splitArena.Law actualSplitDiscr erasedSplitDiscr split_rejected
  dependence := dependenceSplitDiscr

def splitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isOfFinOrder_iff_of_sq_eq_discr.{u}) (Realization sigSplitDiscr.{u}) Unit Unit where
  unitName := .str ``isOfFinOrder_iff_of_sq_eq_discr "audit"
  realizationName := ``splitSource
  realizationSource := none
  generated := false
  arena := .source ⟨splitArena⟩
  objectArena := .source ⟨splitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source splitArena ⟨splitSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigSplitDiscr (fun _ p z => letI := p.2.1; discr p.2.2 z)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticAlgebraTorsion
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Algebra.QuadraticAlgebraTorsion
