import D5.S3.Algebra.AxiswiseAffineIdempotents
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.ZMod.Basic
import Reg.Support.UniverseSingleReadout

/-! Observations of the action, range, square and fixing family of an axiswise affine operator. -/

namespace Reg.D5.S3.Algebra.AxiswiseAffineIdempotents

open _root_.D5.S3.Algebra.AxiswiseAffineIdempotents
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

universe u v

private abbrev Scalars := ULift.{v} ℤ
private abbrev Axes := PUnit.{u + 1}

private abbrev ActParams := Σ ι : Type u, Σ K : Type v, Σ _ : Ring K, ι → K × K

private abbrev actSignature := signature ActParams.{u, v} (fun p => p.1 → p.2.1)
  (fun p => p.1 → p.2.1)

private def actActual : Realization actSignature.{u, v} :=
  realize actSignature (fun _ p x => @act p.1 p.2.1 p.2.2.1 p.2.2.2 x) (fun e => nomatch e)

private def actZero : Realization actSignature.{u, v} :=
  realize actSignature (fun _ p _ => letI := p.2.2.1; 0) (fun e => nomatch e)

private theorem one_idempotent : comp (fun _ : Axes.{u} => ((1 : Scalars.{v}), 0))
    (fun _ => (1, 0)) = fun _ => (1, 0) :=
  (idempotent_iff _).2 fun _ => ⟨IsIdempotentElem.one, mul_zero _⟩

private theorem act_one (x : Axes.{u} → Scalars.{v}) : act (fun _ => (1, 0)) x = x := by
  funext i
  simp [act]

private theorem one_ne : (1 : Axes.{u} → Scalars.{v}) ≠ 0 := fun h =>
  one_ne_zero (congrFun h PUnit.unit)

private theorem act_dependence : ObservationalDependence actSignature.{u, v} actActual := by
  intro _
  refine ⟨⟨Axes, Scalars, inferInstance, fun _ => (1, 0)⟩, 1, 0, ?_⟩
  change act (fun _ : Axes.{u} => ((1 : Scalars.{v}), 0)) 1 ≠ act (fun _ => (1, 0)) 0
  rw [act_one, act_one]
  exact one_ne

private abbrev compositionArena : Arena where
  signature := actSignature.{u, v}
  Law R := ∀ {ι : Type u} {K : Type v} [ring : Ring K] (P Q : ι → K × K) (x : ι → K),
    act (comp P Q) x = act P (R.readout () ⟨ι, K, ring, Q⟩ x)

private theorem composition_rejected : ¬ compositionArena.{u, v}.Law actZero := by
  intro h
  have h1 := h (fun _ : Axes.{u} => ((1 : Scalars.{v}), 0)) (fun _ => (1, 0)) 1
  change _ = act (fun _ : Axes.{u} => ((1 : Scalars.{v}), 0)) 0 at h1
  rw [act_comp, act_one, act_one, act_one] at h1
  exact one_ne h1

def compositionSource :
    Registration compositionArena.{u, v} (type_of% @act_comp.{u, v}) where
  actual := actActual
  bridge := Iff.rfl
  variation := ⟨act_comp, actZero, composition_rejected⟩
  sensitivity := sensitivity compositionArena.Law actActual actZero composition_rejected
  dependence := act_dependence

def compositionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@act_comp.{u, v}) (Realization actSignature.{u, v}) Unit Unit where
  unitName := .str ``act_comp "audit"
  realizationName := ``compositionSource
  realizationSource := none
  generated := false
  arena := .source ⟨compositionArena⟩
  objectArena := .source ⟨compositionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source compositionArena ⟨compositionSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize actSignature (fun _ p x => @act p.1 p.2.1 p.2.2.1 p.2.2.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxiswiseAffineIdempotents
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev fixedArena : Arena where
  signature := actSignature.{u, v}
  Law R := ∀ {ι : Type u} {K : Type v} [ring : Ring K] {P : ι → K × K},
    comp P P = P → ∀ x : ι → K, x ∈ Set.range (act P) ↔ R.readout () ⟨ι, K, ring, P⟩ x = x

private theorem fixed_rejected : ¬ fixedArena.{u, v}.Law actZero := by
  intro h
  exact one_ne ((h one_idempotent 1).1 ⟨1, act_one 1⟩).symm

def fixedSource :
    Registration fixedArena.{u, v} (type_of% @mem_range_act_iff.{u, v}) where
  actual := actActual
  bridge := Iff.rfl
  variation := ⟨mem_range_act_iff, actZero, fixed_rejected⟩
  sensitivity := sensitivity fixedArena.Law actActual actZero fixed_rejected
  dependence := act_dependence

def fixedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_range_act_iff.{u, v}) (Realization actSignature.{u, v}) Unit Unit where
  unitName := .str ``mem_range_act_iff "audit"
  realizationName := ``fixedSource
  realizationSource := none
  generated := false
  arena := .source ⟨fixedArena⟩
  objectArena := .source ⟨fixedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fixedArena ⟨fixedSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize actSignature (fun _ p x => @act p.1 p.2.1 p.2.2.1 p.2.2.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxiswiseAffineIdempotents
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev RangeParams := Σ ι : Type u, Σ K : Type v, Ring K

private abbrev rangeSignature := signature RangeParams.{u, v} (fun p => p.1 → p.2.1 × p.2.1)
  (fun p => Set (p.1 → p.2.1))

private def rangeActual : Realization rangeSignature.{u, v} :=
  realize rangeSignature (fun _ p P =>
    @Set.range (p.1 → p.2.1) (p.1 → p.2.1) (@act p.1 p.2.1 p.2.2 P)) (fun e => nomatch e)

private def rangeEmpty : Realization rangeSignature.{u, v} :=
  realize rangeSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem range_dependence : ObservationalDependence rangeSignature.{u, v} rangeActual := by
  intro _
  refine ⟨⟨Axes, Scalars, inferInstance⟩, fun _ => (1, 0), fun _ => (0, 0), ?_⟩
  change Set.range (act fun _ : Axes.{u} => ((1 : Scalars.{v}), 0)) ≠
    Set.range (act fun _ => (0, 0))
  intro h
  obtain ⟨y, hy⟩ := h.subset ⟨1, act_one 1⟩
  exact one_ne (hy.symm.trans (funext fun i => by simp [act]))

private abbrev inclusionArena : Arena where
  signature := rangeSignature.{u, v}
  Law R := ∀ {ι : Type u} {K : Type v} [ring : Ring K] (P : ι → K × K) {Q : ι → K × K},
    comp Q Q = Q → (R.readout () ⟨ι, K, ring⟩ P ⊆ Set.range (act Q) ↔ comp Q P = P)

private theorem inclusion_rejected : ¬ inclusionArena.{u, v}.Law rangeEmpty := by
  intro h
  have h0 : comp (fun _ : Axes.{u} => ((0 : Scalars.{v}), 0)) (fun _ => (0, 0)) =
      fun _ => (0, 0) := (idempotent_iff _).2 fun _ => ⟨IsIdempotentElem.zero, mul_zero _⟩
  have h1 := (h (fun _ => (1, 0)) h0).1 (Set.empty_subset _)
  have h2 := congrArg Prod.fst (congrFun h1 PUnit.unit)
  simp [comp] at h2

def inclusionSource :
    Registration inclusionArena.{u, v} (type_of% @range_subset_iff.{u, v}) where
  actual := rangeActual
  bridge := Iff.rfl
  variation := ⟨range_subset_iff, rangeEmpty, inclusion_rejected⟩
  sensitivity := sensitivity inclusionArena.Law rangeActual rangeEmpty inclusion_rejected
  dependence := range_dependence

def inclusionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@range_subset_iff.{u, v}) (Realization rangeSignature.{u, v}) Unit Unit where
  unitName := .str ``range_subset_iff "audit"
  realizationName := ``inclusionSource
  realizationSource := none
  generated := false
  arena := .source ⟨inclusionArena⟩
  objectArena := .source ⟨inclusionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source inclusionArena ⟨inclusionSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rangeSignature (fun _ p P =>
    @Set.range (p.1 → p.2.1) (p.1 → p.2.1) (@act p.1 p.2.1 p.2.2 P)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxiswiseAffineIdempotents
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev regularArena : Arena where
  signature := rangeSignature.{u, v}
  Law R := ∀ {ι : Type u} {K : Type v} [ring : Ring K] (P : ι → K × K),
    (∃ E : ι → K × K, comp E E = E ∧ Set.range (act E) = R.readout () ⟨ι, K, ring⟩ P) ↔
      ∀ i, ∃ x, (P i).1 * x * (P i).1 = (P i).1

private theorem regular_rejected : ¬ regularArena.{u, v}.Law rangeEmpty := by
  intro h
  obtain ⟨E, -, hE⟩ := (h (fun _ : Axes.{u} => ((1 : Scalars.{v}), 0))).2
    fun _ => ⟨1, by simp⟩
  exact (Set.range_nonempty (act E)).ne_empty hE

def regularSource :
    Registration regularArena.{u, v} (type_of% @exists_idempotent_range_iff.{u, v}) where
  actual := rangeActual
  bridge := Iff.rfl
  variation := ⟨exists_idempotent_range_iff, rangeEmpty, regular_rejected⟩
  sensitivity := sensitivity regularArena.Law rangeActual rangeEmpty regular_rejected
  dependence := range_dependence

def regularAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_idempotent_range_iff.{u, v}) (Realization rangeSignature.{u, v}) Unit Unit where
  unitName := .str ``exists_idempotent_range_iff "audit"
  realizationName := ``regularSource
  realizationSource := none
  generated := false
  arena := .source ⟨regularArena⟩
  objectArena := .source ⟨regularArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source regularArena ⟨regularSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rangeSignature (fun _ p P =>
    @Set.range (p.1 → p.2.1) (p.1 → p.2.1) (@act p.1 p.2.1 p.2.2 P)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxiswiseAffineIdempotents
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private theorem scalar_idempotents (e : Scalars.{v}) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  have h : e.down * e.down = e.down := congrArg ULift.down he
  rcases (IsIdempotentElem.iff_eq_zero_or_one (p := e.down)).1 h with h | h
  · exact Or.inl (ULift.down_injective h)
  · exact Or.inr (ULift.down_injective h)

private theorem scalar_central (e : Scalars.{v}) (_ : IsIdempotentElem e) (x : Scalars.{v}) :
    Commute e x := Commute.all e x

private theorem pair_ne :
    (0 : Axes.{u} → Scalars.{v} × Scalars.{v}) ≠ fun _ => (1, 0) := fun h =>
  zero_ne_one (congrArg Prod.fst (congrFun h PUnit.unit))

private theorem act_zero (x : Axes.{u} → Scalars.{v}) : act 0 x = 0 := by
  funext i
  simp [act]

private abbrev squareSignature := signature RangeParams.{u, v} (fun p => p.1 → p.2.1 × p.2.1)
  (fun p => p.1 → p.2.1 × p.2.1)

private def squareActual : Realization squareSignature.{u, v} :=
  realize squareSignature (fun _ p P => @comp p.1 p.2.1 p.2.2 P P) (fun e => nomatch e)

private def squareZero : Realization squareSignature.{u, v} :=
  realize squareSignature (fun _ p _ => letI := p.2.2; 0) (fun e => nomatch e)

private theorem square_dependence :
    ObservationalDependence squareSignature.{u, v} squareActual := by
  intro _
  refine ⟨⟨Axes, Scalars, inferInstance⟩, 0, fun _ => (1, 0), ?_⟩
  change comp (0 : Axes.{u} → Scalars.{v} × Scalars.{v}) 0 ≠
    comp (fun _ => (1, 0)) fun _ => (1, 0)
  rw [one_idempotent, (idempotent_iff 0).2 fun _ => ⟨IsIdempotentElem.zero, mul_zero _⟩]
  exact pair_ne

private abbrev criterionArena : Arena where
  signature := squareSignature.{u, v}
  Law R := ∀ {ι : Type u} {K : Type v} [ring : Ring K] (P : ι → K × K),
    R.readout () ⟨ι, K, ring⟩ P = P ↔ ∀ i, IsIdempotentElem (P i).1 ∧ (P i).1 * (P i).2 = 0

private theorem criterion_rejected : ¬ criterionArena.{u, v}.Law squareZero := by
  intro h
  exact pair_ne ((h fun _ : Axes.{u} => ((1 : Scalars.{v}), 0)).2
    fun _ => ⟨IsIdempotentElem.one, mul_zero _⟩)

def criterionSource :
    Registration criterionArena.{u, v} (type_of% @idempotent_iff.{u, v}) where
  actual := squareActual
  bridge := Iff.rfl
  variation := ⟨idempotent_iff, squareZero, criterion_rejected⟩
  sensitivity := sensitivity criterionArena.Law squareActual squareZero criterion_rejected
  dependence := square_dependence

def criterionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@idempotent_iff.{u, v}) (Realization squareSignature.{u, v}) Unit Unit where
  unitName := .str ``idempotent_iff "audit"
  realizationName := ``criterionSource
  realizationSource := none
  generated := false
  arena := .source ⟨criterionArena⟩
  objectArena := .source ⟨criterionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source criterionArena ⟨criterionSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize squareSignature (fun _ p P => @comp p.1 p.2.1 p.2.2 P P)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxiswiseAffineIdempotents
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev keepArena : Arena where
  signature := squareSignature.{u, v}
  Law R := ∀ {ι : Type u} {K : Type v} [ring : Ring K] [Nonempty ι],
    (∀ P : ι → K × K, R.readout () ⟨ι, K, ring⟩ P = P ↔ ∀ i, P i = (1, 0) ∨ (P i).1 = 0) ↔
      ∀ e : K, IsIdempotentElem e → e = 0 ∨ e = 1

private theorem keep_rejected : ¬ keepArena.{u, v}.Law squareZero := by
  intro h
  exact pair_ne (((h (ι := Axes.{u}) (K := Scalars.{v})).2 scalar_idempotents
    fun _ => (1, 0)).2 fun _ => Or.inl rfl)

def keepSource :
    Registration keepArena.{u, v} (type_of% @keep_or_pin_iff.{u, v}) where
  actual := squareActual
  bridge := Iff.rfl
  variation := ⟨keep_or_pin_iff, squareZero, keep_rejected⟩
  sensitivity := sensitivity keepArena.Law squareActual squareZero keep_rejected
  dependence := square_dependence

def keepAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@keep_or_pin_iff.{u, v}) (Realization squareSignature.{u, v}) Unit Unit where
  unitName := .str ``keep_or_pin_iff "audit"
  realizationName := ``keepSource
  realizationSource := none
  generated := false
  arena := .source ⟨keepArena⟩
  objectArena := .source ⟨keepArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source keepArena ⟨keepSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize squareSignature (fun _ p P => @comp p.1 p.2.1 p.2.2 P P)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxiswiseAffineIdempotents
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev rankArena : Arena where
  signature := squareSignature.{u, v}
  Law R := ∀ {ι : Type u} {K : Type v} [ring : Ring K] [Fintype ι] [Nontrivial K],
    (∀ e : K, IsIdempotentElem e → e = 0 ∨ e = 1) → ∀ r : ℕ,
      Nat.card {P : ι → K × K // R.readout () ⟨ι, K, ring⟩ P = P ∧ {i | (P i).1 = 1}.ncard = r} =
        (Fintype.card ι).choose r * Nat.card K ^ (Fintype.card ι - r)

private theorem rank_rejected : ¬ rankArena.{u, v}.Law squareZero := by
  intro h
  have h1 := h (ι := Axes.{u}) (K := Scalars.{v}) scalar_idempotents 1
  have : IsEmpty {P : Axes.{u} → Scalars.{v} × Scalars.{v} //
      0 = P ∧ {i | (P i).1 = 1}.ncard = 1} := by
    refine ⟨?_⟩
    rintro ⟨P, rfl, hP⟩
    simp at hP
  change Nat.card {P : Axes.{u} → Scalars.{v} × Scalars.{v} //
      0 = P ∧ {i | (P i).1 = 1}.ncard = 1} = _ at h1
  rw [Nat.card_of_isEmpty] at h1
  simp at h1

def rankSource :
    Registration rankArena.{u, v} (type_of% @card_idempotents_of_rank.{u, v}) where
  actual := squareActual
  bridge := Iff.rfl
  variation := ⟨card_idempotents_of_rank, squareZero, rank_rejected⟩
  sensitivity := sensitivity rankArena.Law squareActual squareZero rank_rejected
  dependence := square_dependence

def rankAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_idempotents_of_rank.{u, v}) (Realization squareSignature.{u, v}) Unit Unit where
  unitName := .str ``card_idempotents_of_rank "audit"
  realizationName := ``rankSource
  realizationSource := none
  generated := false
  arena := .source ⟨rankArena⟩
  objectArena := .source ⟨rankArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rankArena ⟨rankSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize squareSignature (fun _ p P => @comp p.1 p.2.1 p.2.2 P P)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxiswiseAffineIdempotents
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg",
        "body", "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev totalArena : Arena where
  signature := squareSignature.{u, v}
  Law R := ∀ {ι : Type u} {K : Type v} [ring : Ring K] [Fintype ι] [Nonempty ι] [Finite K],
    Nat.card {P : ι → K × K // R.readout () ⟨ι, K, ring⟩ P = P} =
        (1 + Nat.card K) ^ Fintype.card ι ↔
      Nontrivial K ∧ ∀ e : K, IsIdempotentElem e → e = 0 ∨ e = 1

private theorem total_rejected : ¬ totalArena.{u, v}.Law squareZero := by
  intro h
  have : Finite (ULift.{v} (ZMod 2)) := Finite.of_equiv _ Equiv.ulift.symm
  have h1 := (h (ι := Axes.{u}) (K := ULift.{v} (ZMod 2))).2 ⟨inferInstance, fun ⟨e⟩ _ => by
    have he : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases he e with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩
  change Nat.card {P : Axes.{u} → ULift.{v} (ZMod 2) × ULift.{v} (ZMod 2) // 0 = P} = _ at h1
  have : Unique {P : Axes.{u} → ULift.{v} (ZMod 2) × ULift.{v} (ZMod 2) // 0 = P} :=
    { default := ⟨0, rfl⟩, uniq := fun P => Subtype.ext P.2.symm }
  rw [Nat.card_unique, Nat.card_congr Equiv.ulift, Nat.card_zmod, Fintype.card_punit] at h1
  exact absurd h1 (by decide)

def totalSource :
    Registration totalArena.{u, v} (type_of% @card_idempotents_eq_iff.{u, v}) where
  actual := squareActual
  bridge := Iff.rfl
  variation := ⟨card_idempotents_eq_iff, squareZero, total_rejected⟩
  sensitivity := sensitivity totalArena.Law squareActual squareZero total_rejected
  dependence := square_dependence

def totalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_idempotents_eq_iff.{u, v}) (Realization squareSignature.{u, v}) Unit Unit where
  unitName := .str ``card_idempotents_eq_iff "audit"
  realizationName := ``totalSource
  realizationSource := none
  generated := false
  arena := .source ⟨totalArena⟩
  objectArena := .source ⟨totalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source totalArena ⟨totalSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize squareSignature (fun _ p P => @comp p.1 p.2.1 p.2.2 P P)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxiswiseAffineIdempotents
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg",
        "arg", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev commuteArena : Arena where
  signature := rangeSignature.{u, v}
  Law R := ∀ {ι : Type u} {K : Type v} [ring : Ring K] {P Q : ι → K × K},
    comp P P = P → comp Q Q = Q →
    (∀ i, Commute (P i).1 (Q i).1) → List.TFAE [comp P Q = comp Q P,
      (R.readout () ⟨ι, K, ring⟩ P ∩ Set.range (act Q)).Nonempty,
      Set.range (act (comp P Q)) = Set.range (act P) ∩ Set.range (act Q)]

private theorem commute_rejected : ¬ commuteArena.{u, v}.Law rangeEmpty := by
  intro h
  have h1 := h one_idempotent.{u, v} one_idempotent fun _ => Commute.all _ _
  obtain ⟨x, hx, -⟩ := (h1.out 1 2).1 rfl
  exact hx

def commuteSource :
    Registration commuteArena.{u, v} (type_of% @commute_tfae.{u, v}) where
  actual := rangeActual
  bridge := Iff.rfl
  variation := ⟨commute_tfae, rangeEmpty, commute_rejected⟩
  sensitivity := sensitivity commuteArena.Law rangeActual rangeEmpty commute_rejected
  dependence := range_dependence

def commuteAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@commute_tfae.{u, v}) (Realization rangeSignature.{u, v}) Unit Unit where
  unitName := .str ``commute_tfae "audit"
  realizationName := ``commuteSource
  realizationSource := none
  generated := false
  arena := .source ⟨commuteArena⟩
  objectArena := .source ⟨commuteArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source commuteArena ⟨commuteSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rangeSignature (fun _ p P =>
    @Set.range (p.1 → p.2.1) (p.1 → p.2.1) (@act p.1 p.2.1 p.2.2 P)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxiswiseAffineIdempotents
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn",
        "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev centralArena : Arena where
  signature := rangeSignature.{u, v}
  Law R := ∀ {ι : Type u} {K : Type v} [ring : Ring K] [Nonempty ι], List.TFAE [
    ∀ e : K, IsIdempotentElem e → ∀ x, Commute e x,
    Set.InjOn (fun P : ι → K × K => R.readout () ⟨ι, K, ring⟩ P) {P | comp P P = P},
    ∀ P Q : ι → K × K, comp P P = P → comp Q Q = Q →
      (Set.range (act P) ∩ Set.range (act Q)).Nonempty → comp P Q = comp Q P,
    ∀ P Q : ι → K × K, comp P P = P → comp Q Q = Q →
      comp (comp P Q) (comp P Q) = comp P Q,
    ∀ P Q : ι → K × K, comp P P = P → comp Q Q = Q →
      comp (comp P Q) P = comp P Q]

private theorem central_rejected : ¬ centralArena.{u, v}.Law rangeEmpty := by
  intro h
  have h1 := ((h (ι := Axes.{u}) (K := Scalars.{v})).out 1 2).1 scalar_central
  exact pair_ne (h1 ((idempotent_iff 0).2 fun _ => ⟨IsIdempotentElem.zero, mul_zero _⟩)
    one_idempotent rfl)

def centralSource :
    Registration centralArena.{u, v} (type_of% @central_idempotents_tfae.{u, v}) where
  actual := rangeActual
  bridge := Iff.rfl
  variation := ⟨central_idempotents_tfae, rangeEmpty, central_rejected⟩
  sensitivity := sensitivity centralArena.Law rangeActual rangeEmpty central_rejected
  dependence := range_dependence

def centralAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@central_idempotents_tfae.{u, v}) (Realization rangeSignature.{u, v}) Unit Unit where
  unitName := .str ``central_idempotents_tfae "audit"
  realizationName := ``centralSource
  realizationSource := none
  generated := false
  arena := .source ⟨centralArena⟩
  objectArena := .source ⟨centralArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source centralArena ⟨centralSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rangeSignature (fun _ p P =>
    @Set.range (p.1 → p.2.1) (p.1 → p.2.1) (@act p.1 p.2.1 p.2.2 P)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxiswiseAffineIdempotents
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "fn", "arg", "fn", "arg", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev flatsArena : Arena where
  signature := rangeSignature.{u, v}
  Law R := ∀ {ι : Type u} {K : Type v} [ring : Ring K] [Nonempty ι],
    Set.BijOn (fun P : ι → K × K => R.readout () ⟨ι, K, ring⟩ P) {P | comp P P = P}
      {S | ∃ (J : Set ι) (c : ι → K), S = {x | ∀ i ∈ J, x i = c i}} ↔
    ∀ e : K, IsIdempotentElem e → e = 0 ∨ e = 1

private theorem flats_rejected : ¬ flatsArena.{u, v}.Law rangeEmpty := by
  intro h
  have h1 := ((h (ι := Axes.{u}) (K := Scalars.{v})).2 scalar_idempotents).injOn
  exact pair_ne (h1 ((idempotent_iff 0).2 fun _ => ⟨IsIdempotentElem.zero, mul_zero _⟩)
    one_idempotent rfl)

def flatsSource :
    Registration flatsArena.{u, v} (type_of% @range_bijOn_axis_flats_iff.{u, v}) where
  actual := rangeActual
  bridge := Iff.rfl
  variation := ⟨range_bijOn_axis_flats_iff, rangeEmpty, flats_rejected⟩
  sensitivity := sensitivity flatsArena.Law rangeActual rangeEmpty flats_rejected
  dependence := range_dependence

def flatsAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@range_bijOn_axis_flats_iff.{u, v}) (Realization rangeSignature.{u, v}) Unit Unit where
  unitName := .str ``range_bijOn_axis_flats_iff "audit"
  realizationName := ``flatsSource
  realizationSource := none
  generated := false
  arena := .source ⟨flatsArena⟩
  objectArena := .source ⟨flatsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source flatsArena ⟨flatsSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rangeSignature (fun _ p P =>
    @Set.range (p.1 → p.2.1) (p.1 → p.2.1) (@act p.1 p.2.1 p.2.2 P)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxiswiseAffineIdempotents
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "fn", "arg", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev kernelSignature := signature RangeParams.{u, v} (fun p => p.1 → p.2.1)
  (fun p => Set (p.1 → p.2.1 × p.2.1))

private def kernelActual : Realization kernelSignature.{u, v} :=
  realize kernelSignature (fun _ p c =>
    {P : p.1 → p.2.1 × p.2.1 | @comp p.1 p.2.1 p.2.2 P P = P ∧ @act p.1 p.2.1 p.2.2 P c = c})
    (fun e => nomatch e)

private def kernelEmpty : Realization kernelSignature.{u, v} :=
  realize kernelSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem kernel_dependence :
    ObservationalDependence kernelSignature.{u, v} kernelActual := by
  intro _
  refine ⟨⟨Axes, Scalars, inferInstance⟩, 1, 0, ?_⟩
  change {P : Axes.{u} → Scalars.{v} × Scalars.{v} | comp P P = P ∧ act P 1 = 1} ≠
    {P | comp P P = P ∧ act P 0 = 0}
  intro h
  have h1 := (h.symm.subset ⟨(idempotent_iff 0).2 fun _ => ⟨IsIdempotentElem.zero, mul_zero _⟩,
    act_zero 0⟩).2
  exact one_ne (h1.symm.trans (act_zero 1))

private abbrev maximalArena : Arena where
  signature := kernelSignature.{u, v}
  Law R := ∀ {ι : Type u} {K : Type v} [ring : Ring K] [Nonempty ι]
    [Finite {e : K // IsIdempotentElem e}],
    Set.BijOn (fun c : ι → K => R.readout () ⟨ι, K, ring⟩ c) Set.univ
      {C | Maximal (fun C : Set (ι → K × K) =>
        (∀ P ∈ C, comp P P = P) ∧ ∀ P ∈ C, ∀ Q ∈ C, comp P Q = comp Q P) C} ↔
    ∀ e : K, IsIdempotentElem e → ∀ x, Commute e x

private theorem maximal_rejected : ¬ maximalArena.{u, v}.Law kernelEmpty := by
  intro h
  have : Finite {e : Scalars.{v} // IsIdempotentElem e} :=
    ((Set.toFinite {(0 : Scalars.{v}), 1}).subset fun e he => scalar_idempotents e he).to_subtype
  have h1 := ((h (ι := Axes.{u}) (K := Scalars.{v})).2 scalar_central).injOn
  exact one_ne (h1 (Set.mem_univ 1) (Set.mem_univ 0) rfl)

def maximalSource :
    Registration maximalArena.{u, v} (type_of% @maximal_commuting_bijOn_iff.{u, v}) where
  actual := kernelActual
  bridge := Iff.rfl
  variation := ⟨maximal_commuting_bijOn_iff, kernelEmpty, maximal_rejected⟩
  sensitivity := sensitivity maximalArena.Law kernelActual kernelEmpty maximal_rejected
  dependence := kernel_dependence

def maximalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@maximal_commuting_bijOn_iff.{u, v}) (Realization kernelSignature.{u, v}) Unit Unit where
  unitName := .str ``maximal_commuting_bijOn_iff "audit"
  realizationName := ``maximalSource
  realizationSource := none
  generated := false
  arena := .source ⟨maximalArena⟩
  objectArena := .source ⟨maximalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source maximalArena ⟨maximalSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize kernelSignature (fun _ p c =>
    {P : p.1 → p.2.1 × p.2.1 | @comp p.1 p.2.1 p.2.2 P P = P ∧ @act p.1 p.2.1 p.2.2 P c = c})
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxiswiseAffineIdempotents
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "fn", "arg", "body"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev pointSignature :=
  signature (Σ ι : Type u, Σ K : Type v, CommRing K) (fun p => p.1 → p.2.1 × p.2.1)
    (fun p => p.1 → p.2.1 × p.2.1)

private def pointActual : Realization pointSignature.{u, v} :=
  realize pointSignature (fun _ p P => @comp p.1 p.2.1 p.2.2.toRing P P) (fun e => nomatch e)

private def pointZero : Realization pointSignature.{u, v} :=
  realize pointSignature (fun _ p _ => letI := p.2.2; 0) (fun e => nomatch e)

private theorem point_dependence : ObservationalDependence pointSignature.{u, v} pointActual := by
  intro _
  refine ⟨⟨Axes, Scalars, inferInstance⟩, 0, fun _ => (1, 0), ?_⟩
  change comp (0 : Axes.{u} → Scalars.{v} × Scalars.{v}) 0 ≠
    comp (fun _ => (1, 0)) fun _ => (1, 0)
  rw [one_idempotent, (idempotent_iff 0).2 fun _ => ⟨IsIdempotentElem.zero, mul_zero _⟩]
  exact pair_ne

private abbrev booleanArena : Arena where
  signature := pointSignature.{u, v}
  Law R := ∀ {ι : Type u} {K : Type v} [ring : CommRing K] (c : ι → K),
    Set.BijOn (through c) Set.univ
      {P : ι → K × K | R.readout () ⟨ι, K, ring⟩ P = P ∧ act P c = c} ∧
      (∀ e f, through c (e ⊓ f) = comp (through c e) (through c f)) ∧
      (∀ e, through c eᶜ = fun i => (1 - (through c e i).1, (through c e i).1 * c i)) ∧
      (∀ e f, e ≤ f ↔ Set.range (act (through c e)) ⊆ Set.range (act (through c f))) ∧
      (∀ e f, Set.range (act (through c (e ⊓ f))) =
        Set.range (act (through c e)) ∩ Set.range (act (through c f))) ∧
      (∀ e f, Set.range (act (through c (e ⊔ f))) =
        Set.image2 (fun x y => x + y - c)
          (Set.range (act (through c e))) (Set.range (act (through c f))))

private theorem boolean_rejected : ¬ booleanArena.{u, v}.Law pointZero := by
  intro h
  have h1 := (h (1 : Axes.{u} → Scalars.{v})).1.mapsTo
    (Set.mem_univ fun _ => ⟨0, IsIdempotentElem.zero⟩)
  obtain ⟨h2, h3⟩ := h1
  change (0 : Axes.{u} → Scalars.{v} × Scalars.{v}) = _ at h2
  rw [← h2, act_zero] at h3
  exact one_ne h3.symm

def booleanSource :
    Registration booleanArena.{u, v} (type_of% @through_boolean.{u, v}) where
  actual := pointActual
  bridge := Iff.rfl
  variation := ⟨through_boolean, pointZero, boolean_rejected⟩
  sensitivity := sensitivity booleanArena.Law pointActual pointZero boolean_rejected
  dependence := point_dependence

def booleanAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@through_boolean.{u, v}) (Realization pointSignature.{u, v}) Unit Unit where
  unitName := .str ``through_boolean "audit"
  realizationName := ``booleanSource
  realizationSource := none
  generated := false
  arena := .source ⟨booleanArena⟩
  objectArena := .source ⟨booleanArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source booleanArena ⟨booleanSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pointSignature (fun _ p P => @comp p.1 p.2.1 p.2.2.toRing P P)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxiswiseAffineIdempotents
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg", "body", "fn", "arg",
        "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.AxiswiseAffineIdempotents
