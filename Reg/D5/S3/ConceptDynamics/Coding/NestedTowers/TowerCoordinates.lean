import D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.D5.S1.Dynamics.Symbolic.SkewProductOrbits

/-! Observations of the alphabet size, of the fibre count over a body sequence, of the composite
map of a body word, and of the shift on the coordinate sequences. -/

namespace Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates

open _root_.D5.S1.Dynamics.Symbolic.SkewProductOrbits
open _root_.D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.D5.S1.Dynamics.Symbolic.SkewProductOrbits
open LeanInformationAudit
open Set SymbolicDynamics SymbolicDynamics.FullShift

noncomputable section

universe u v

set_option linter.checkUnivs false

/-! ### Shared examples -/

/-- The letter sequence `true, false, true, …` with `true` at the even times. -/
def alternate (k : ℤ) : ULift.{u} Bool := ⟨decide (k % 2 = 0)⟩

theorem alternate_succ (k : ℤ) : alternate.{u} (k + 1) = ⟨!(alternate.{u} k).down⟩ := by
  show (⟨decide ((k + 1) % 2 = 0)⟩ : ULift.{u} Bool) = ⟨!decide (k % 2 = 0)⟩
  rw [← decide_not]
  exact congrArg ULift.up (decide_eq_decide.2 (by omega))

/-- The conjunction of the two entries of a word over the index set `ULift Bool`. -/
def andLetter : (ULift.{v} Bool → ULift.{u} Bool) → ULift.{u} Bool :=
  fun t => ⟨(t ⟨false⟩).down && (t ⟨true⟩).down⟩

/-- The body with every entry equal to `c`. -/
def constBody (c : Bool) : Body (ULift.{u} Bool) (⟨false⟩ : ULift.{v} Bool) := fun _ _ => ⟨c⟩

theorem feed_andLetter_true_bijective :
    Function.Bijective (feed ⟨false⟩ andLetter.{u, v} (constBody true)) := by
  have : feed ⟨false⟩ andLetter.{u, v} (constBody true) = id := funext fun a => by
    rcases a with ⟨_ | _⟩ <;> rfl
  rw [this]
  exact Function.bijective_id

theorem feed_andLetter_false_not_bijective :
    ¬ Function.Bijective (feed ⟨false⟩ andLetter.{u, v} (constBody false)) := fun h =>
  absurd (h.1 (show feed ⟨false⟩ andLetter.{u, v} (constBody false) ⟨true⟩ =
    feed ⟨false⟩ andLetter (constBody false) ⟨false⟩ from rfl)) (by decide)

/-! ### The alphabet size -/

private abbrev cardSignature := signature Unit (fun _ => Type u) (fun _ => ℕ)

private def cardActual : Realization cardSignature.{u} :=
  realize cardSignature (fun _ _ A => Nat.card A) (fun e => nomatch e)

private theorem cardDependence : ObservationalDependence cardSignature.{u} cardActual := by
  rintro ⟨⟩
  refine ⟨(), PUnit.{u + 1}, ULift.{u} Bool, ?_⟩
  change Nat.card PUnit.{u + 1} ≠ Nat.card (ULift.{u} Bool)
  rw [card_ulift_bool, Nat.card_unique]
  decide

private def cardErased : Realization cardSignature.{u} :=
  realize cardSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev cardArena : Arena where
  signature := cardSignature.{u}
  Law R := ∀ {A : Type u} {I : Type v} [Finite I] (i₀ : I),
    Nat.card (Body A i₀) = R.readout () () A ^ (Nat.card I * (Nat.card I - 1))

private theorem cardErased_rejected : ¬ cardArena.{u, v}.Law cardErased := by
  intro h
  have h1 := h (A := PUnit.{u + 1}) (I := ULift.{v} Bool) ⟨false⟩
  rw [card_body] at h1
  change Nat.card PUnit.{u + 1} ^ _ = 0 ^ _ at h1
  rw [card_ulift_bool, Nat.card_unique] at h1
  exact absurd h1 (by decide)

def cardSource : Registration cardArena.{u, v} (type_of% @card_body.{u, v}) where
  actual := cardActual
  bridge := Iff.rfl
  variation := ⟨@card_body, cardErased, cardErased_rejected⟩
  sensitivity := sensitivity cardArena.Law cardActual cardErased cardErased_rejected
  dependence := cardDependence

def cardAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_body.{u, v}) (Realization cardSignature.{u}) Unit Unit where
  unitName := .str ``card_body "audit"
  realizationName := ``cardSource
  realizationSource := none
  generated := false
  arena := .source ⟨cardArena⟩
  objectArena := .source ⟨cardArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cardArena ⟨cardSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cardSignature (fun _ _ A => Nat.card A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The length of the shortest non-constant word -/

private def lengthErased : Realization cardSignature.{u} :=
  realize cardSignature (fun _ _ A => Nat.card A + 3) (fun e => nomatch e)

private abbrev lengthArena : Arena where
  signature := cardSignature.{u}
  Law R := ∀ {A : Type u} {I : Type v} [DecidableEq I], 2 ≤ Nat.card A → ∀ (i₀ : I),
    ∃ q : (I → A) → A,
      InjOn (fun (w : ℤ → I → I → A) k => body i₀ (w k)) {w | IsTower i₀ q w} ∧
      ∃ u : List (Body A i₀), u.length = R.readout () () A - 2 ∧
        ∃ a a', wordMap (feed i₀ q) u a ≠ wordMap (feed i₀ q) u a'

private theorem lengthErased_rejected : ¬ lengthArena.{u, v}.Law lengthErased := by
  intro h
  have h2 : 2 ≤ Nat.card (ULift.{u} Bool) := by rw [card_ulift_bool]
  obtain ⟨q, hinj, u, hu, a, a', hne⟩ := h (I := PUnit.{v + 1}) h2 PUnit.unit
  have hn : Nat.card (ULift.{u} Bool) - 1 ≤ Nat.card (ULift.{u} Bool) + 3 - 2 := by omega
  exact hne (((injOn_body_iff PUnit.unit q hn).1).1 hinj u hu a a')

def lengthSource : Registration lengthArena.{u, v}
    (type_of% @exists_injOn_body_and_nonconstant.{u, v}) where
  actual := cardActual
  bridge := Iff.rfl
  variation := ⟨@exists_injOn_body_and_nonconstant, lengthErased, lengthErased_rejected⟩
  sensitivity := sensitivity lengthArena.Law cardActual lengthErased lengthErased_rejected
  dependence := cardDependence

def lengthAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_injOn_body_and_nonconstant.{u, v}) (Realization cardSignature.{u}) Unit Unit where
  unitName := .str ``exists_injOn_body_and_nonconstant "audit"
  realizationName := ``lengthSource
  realizationSource := none
  generated := false
  arena := .source ⟨lengthArena⟩
  objectArena := .source ⟨lengthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lengthArena ⟨lengthSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cardSignature (fun _ _ A => Nat.card A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "body", "fn",
        "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The fibre count over a body sequence -/

/-- Parameters of a tower system: alphabet, index set, hidden index and readout. -/
abbrev TowerParams := Σ A : Type u, Σ I : Type v, Σ _ : I, (I → A) → A

private abbrev fibreSignature :=
  signature TowerParams.{u, v} (fun p => ℤ → Body p.1 p.2.2.1) (fun _ => ℕ)

private def fibreActual : Realization fibreSignature.{u, v} :=
  realize fibreSignature (fun _ p b => (bodyFibre p.2.2.1 p.2.2.2 b).ncard) (fun e => nomatch e)

private def fibreErased : Realization fibreSignature.{u, v} :=
  realize fibreSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev fibreArena : Arena where
  signature := fibreSignature.{u, v}
  Law R := ∀ {A : Type u} {I : Type v} [DecidableEq I] (i₀ : I) (q : (I → A) → A),
    BijOn (fun w : ℤ → I → I → A => ((fun k => body i₀ (w k)), fun k => q (w k i₀)))
        {w | IsTower i₀ q w} {p | p.2 ∈ orbits (feed i₀ q) p.1} ∧
      InvOn (fun p : (ℤ → Body A i₀) × (ℤ → A) => assemble i₀ q p.1 p.2)
        (fun w : ℤ → I → I → A => ((fun k => body i₀ (w k)), fun k => q (w k i₀)))
        {w | IsTower i₀ q w} {p | p.2 ∈ orbits (feed i₀ q) p.1} ∧
      ∀ b : ℤ → Body A i₀, bodyFibre i₀ q b = assemble i₀ q b '' orbits (feed i₀ q) b ∧
        R.readout () ⟨A, I, i₀, q⟩ b = (orbits (feed i₀ q) b).ncard

private theorem fibreErased_rejected : ¬ fibreArena.{u, v}.Law fibreErased := by
  intro h
  let q : (PUnit.{v + 1} → PUnit.{u + 1}) → PUnit.{u + 1} := fun _ => PUnit.unit
  let b : ℤ → Body PUnit.{u + 1} PUnit.unit.{v + 1} := fun _ _ _ => PUnit.unit
  have h0 : 0 = (orbits (feed PUnit.unit q) b).ncard := ((h PUnit.unit q).2.2 b).2
  have hA := ncard_orbits (feed PUnit.unit q) b
  have := le_trans (hA.2.2.2.1.2 ⟨PUnit.unit⟩) hA.2.2.2.2.1
  omega

private theorem fibreDependence : ObservationalDependence fibreSignature.{u, v} fibreActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, ULift.{v} Bool, ⟨false⟩, andLetter⟩, fun _ => constBody true,
    fun _ => constBody false, ?_⟩
  change (bodyFibre _ andLetter _).ncard ≠ (bodyFibre _ andLetter _).ncard
  rw [((invOn_assemble _ andLetter).2.2 _).2, ((invOn_assemble _ andLetter).2.2 _).2]
  exact ncard_orbits_const_ne _ feed_andLetter_true_bijective feed_andLetter_false_not_bijective

def fibreSource : Registration fibreArena.{u, v} (type_of% @invOn_assemble.{u, v}) where
  actual := fibreActual
  bridge := Iff.rfl
  variation := ⟨@invOn_assemble, fibreErased, fibreErased_rejected⟩
  sensitivity := sensitivity fibreArena.Law fibreActual fibreErased fibreErased_rejected
  dependence := fibreDependence

def fibreAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@invOn_assemble.{u, v}) (Realization fibreSignature.{u, v}) Unit Unit where
  unitName := .str ``invOn_assemble "audit"
  realizationName := ``fibreSource
  realizationSource := none
  generated := false
  arena := .source ⟨fibreArena⟩
  objectArena := .source ⟨fibreArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fibreArena ⟨fibreSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fibreSignature (fun _ p b => (bodyFibre p.2.2.1 p.2.2.2 b).ncard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The composite map of a body word -/

/-- Parameters of a tower system together with the equality test on the index set. -/
abbrev FeedParams := Σ A : Type u, Σ I : Type v, Σ _ : DecidableEq I, Σ _ : I, (I → A) → A

private abbrev feedSignature :=
  signature FeedParams.{u, v} (fun p => List (Body p.1 p.2.2.2.1)) (fun p => p.1 → p.1)

private def feedActual : Realization feedSignature.{u, v} :=
  realize feedSignature
    (fun _ p u => wordMap (@feed p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) u) (fun e => nomatch e)

private def feedErased : Realization feedSignature.{u, v} :=
  realize feedSignature (fun _ _ _ => id) (fun e => nomatch e)

private abbrev feedArena : Arena where
  signature := feedSignature.{u, v}
  Law R := ∀ {A : Type u} {I : Type v} [dI : DecidableEq I] [Finite A] (i₀ : I)
    (q : (I → A) → A) {n : ℕ}, Nat.card A - 1 ≤ n →
    (InjOn (fun (w : ℤ → I → I → A) k => body i₀ (w k)) {w | IsTower i₀ q w} ↔
      ∀ u : List (Body A i₀), u.length = n →
        ∀ a a', R.readout () ⟨A, I, dI, i₀, q⟩ u a = wordMap (feed i₀ q) u a') ∧
    (InjOn (fun (w : ℤ → I → I → A) k => body i₀ (w k)) {w | IsTower i₀ q w} ↔
      ∀ w w' : ℤ → I → I → A, IsTower i₀ q w → IsTower i₀ q w' → ∀ k : ℤ,
        (∀ j ∈ Icc (k - Nat.card A) k, body i₀ (w j) = body i₀ (w' j)) → w k = w' k)

/-- The readout that is constantly `false`. -/
private def falseLetter : (PUnit.{v + 1} → ULift.{u} Bool) → ULift.{u} Bool := fun _ => ⟨false⟩

private theorem feedErased_rejected : ¬ feedArena.{u, v}.Law feedErased := by
  intro h
  have hn : Nat.card (ULift.{u} Bool) - 1 ≤ 1 := by rw [card_ulift_bool]
  have hconst : ∀ u : List (Body (ULift.{u} Bool) PUnit.unit.{v + 1}), u.length = 1 →
      ∀ a a', wordMap (feed PUnit.unit falseLetter) u a =
        wordMap (feed PUnit.unit falseLetter) u a' := by
    intro u hu a a'
    match u, hu with
    | [_], _ => rfl
  have hinj := ((injOn_body_iff PUnit.unit falseLetter hn).1).2 hconst
  have := ((h PUnit.unit falseLetter hn).1).1 hinj [fun _ _ => ⟨false⟩] rfl ⟨true⟩ ⟨true⟩
  exact absurd this (by decide)

private theorem feedDependence : ObservationalDependence feedSignature.{u, v} feedActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, PUnit.{v + 1}, inferInstance, PUnit.unit, falseLetter⟩, [],
    [fun _ _ => ⟨false⟩], fun h => ?_⟩
  exact absurd (congrFun h ⟨true⟩) (by decide)

def feedSource : Registration feedArena.{u, v} (type_of% @injOn_body_iff.{u, v}) where
  actual := feedActual
  bridge := Iff.rfl
  variation := ⟨@injOn_body_iff, feedErased, feedErased_rejected⟩
  sensitivity := sensitivity feedArena.Law feedActual feedErased feedErased_rejected
  dependence := feedDependence

def feedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@injOn_body_iff.{u, v}) (Realization feedSignature.{u, v}) Unit Unit where
  unitName := .str ``injOn_body_iff "audit"
  realizationName := ``feedSource
  realizationSource := none
  generated := false
  arena := .source ⟨feedArena⟩
  objectArena := .source ⟨feedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source feedArena ⟨feedSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize feedSignature
    (fun _ p u => wordMap (@feed p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
    definition := none
    coordinates := #[0, 1, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The shift on coordinate sequences -/

/-- Parameters of a shift on body sequences: alphabet, index set and hidden index. -/
abbrev IndexParams := Σ _ : Type u, Σ I : Type v, I

private abbrev pairShiftSignature := signature IndexParams.{u, v}
  (fun p => ℤ → Body p.1 p.2.2 × p.1) (fun p => ℤ → Body p.1 p.2.2 × p.1)

private def pairShiftActual : Realization pairShiftSignature.{u, v} :=
  realize pairShiftSignature (fun _ _ x => shift 1 x) (fun e => nomatch e)

private def pairShiftErased : Realization pairShiftSignature.{u, v} :=
  realize pairShiftSignature (fun _ _ x => x) (fun e => nomatch e)

private abbrev pairShiftArena : Arena where
  signature := pairShiftSignature.{u, v}
  Law R := ∀ {A : Type u} {I : Type v} [TopologicalSpace A] [DiscreteTopology A] [Finite I]
    [DecidableEq I] (i₀ : I) (q : (I → A) → A),
    ∃ e : (towerShift i₀ q).carrier ≃ₜ (orbitShift (feed i₀ q)).carrier,
      (∀ w k, (e w : ℤ → Body A i₀ × A) k =
        (body i₀ ((w : ℤ → I → I → A) k), q ((w : ℤ → I → I → A) k i₀))) ∧
      (∀ p k i j, (e.symm p : ℤ → I → I → A) k i j =
        if hi : i = i₀ then
          if hj : j = i₀ then ((p : ℤ → Body A i₀ × A) (k - 1)).2
          else q (((p : ℤ → Body A i₀ × A) (k - 1)).1 ⟨j, hj⟩)
        else ((p : ℤ → Body A i₀ × A) k).1 ⟨i, hi⟩ j) ∧
      ∀ w : (towerShift i₀ q).carrier,
        (e ⟨shift 1 (w : ℤ → I → I → A), (towerShift i₀ q).mapsTo 1 w.2⟩ : ℤ → Body A i₀ × A) =
          R.readout () ⟨A, I, i₀⟩ (e w : ℤ → Body A i₀ × A)

/-- The negation readout over a one-point index set. -/
def notLetter : (PUnit.{v + 1} → ULift.{u} Bool) → ULift.{u} Bool :=
  fun t => ⟨!(t PUnit.unit).down⟩

theorem isTower_notLetter :
    IsTower PUnit.unit notLetter.{u, v} fun k _ _ => alternate k := fun k _ => alternate_succ k

private theorem pairShiftErased_rejected : ¬ pairShiftArena.{u, v}.Law pairShiftErased := by
  intro h
  obtain ⟨e, -, -, he⟩ := h PUnit.unit notLetter
  have h1 := e.injective (Subtype.ext (he ⟨fun k _ _ => alternate k, isTower_notLetter⟩))
  have h2 := congrFun (congrFun (congrFun (congrArg Subtype.val h1) 0) PUnit.unit) PUnit.unit
  exact absurd h2 (by decide)

private theorem pairShiftDependence : ObservationalDependence pairShiftSignature.{u, v}
    pairShiftActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, PUnit.{v + 1}, PUnit.unit⟩, fun _ => (fun _ _ => ⟨true⟩, ⟨true⟩),
    fun _ => (fun _ _ => ⟨true⟩, ⟨false⟩), fun h => ?_⟩
  exact absurd (congrArg Prod.snd (congrFun h 0)) (by decide)

def pairShiftSource : Registration pairShiftArena.{u, v} (type_of% @tower_coordinates.{u, v}) where
  actual := pairShiftActual
  bridge := Iff.rfl
  variation := ⟨@tower_coordinates, pairShiftErased, pairShiftErased_rejected⟩
  sensitivity := sensitivity pairShiftArena.Law pairShiftActual pairShiftErased
    pairShiftErased_rejected
  dependence := pairShiftDependence

def pairShiftAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tower_coordinates.{u, v}) (Realization pairShiftSignature.{u, v}) Unit Unit where
  unitName := .str ``tower_coordinates "audit"
  realizationName := ``pairShiftSource
  realizationSource := none
  generated := false
  arena := .source ⟨pairShiftArena⟩
  objectArena := .source ⟨pairShiftArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairShiftArena ⟨pairShiftSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairShiftSignature (fun _ _ x => shift 1 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "arg", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The shift on body sequences -/

private abbrev bodyShiftSignature := signature IndexParams.{u, v}
  (fun p => ℤ → Body p.1 p.2.2) (fun p => ℤ → Body p.1 p.2.2)

private def bodyShiftActual : Realization bodyShiftSignature.{u, v} :=
  realize bodyShiftSignature (fun _ _ x => shift 1 x) (fun e => nomatch e)

private def bodyShiftErased : Realization bodyShiftSignature.{u, v} :=
  realize bodyShiftSignature (fun _ _ x => x) (fun e => nomatch e)

private abbrev bodyShiftArena : Arena where
  signature := bodyShiftSignature.{u, v}
  Law R := ∀ {A : Type u} {I : Type v} [TopologicalSpace A] [DiscreteTopology A] [Finite I]
    [Finite A] [Nonempty A] {i₀ : I} {q : (I → A) → A},
    InjOn (fun (w : ℤ → I → I → A) k => body i₀ (w k)) {w | IsTower i₀ q w} →
    ∃ e : (towerShift i₀ q).carrier ≃ₜ (fullShift (Body A i₀) ℤ).carrier,
      (∀ w k, (e w : ℤ → Body A i₀) k = body i₀ ((w : ℤ → I → I → A) k)) ∧
      ∀ w : (towerShift i₀ q).carrier,
        (e ⟨shift 1 (w : ℤ → I → I → A), (towerShift i₀ q).mapsTo 1 w.2⟩ : ℤ → Body A i₀) =
          R.readout () ⟨A, I, i₀⟩ (e w : ℤ → Body A i₀)

/-- The readout of the entry at `true`. -/
private def readTrue : (ULift.{v} Bool → ULift.{u} Bool) → ULift.{u} Bool := fun t => t ⟨true⟩

/-- How many layers back the entry `(i, j)` of a tower over `readTrue` was written. -/
private def lag (i j : ULift.{v} Bool) : ℤ := if i.down then 0 else if j.down then 1 else 2

/-- A tower over `readTrue` whose body alternates. -/
private def lagTower : ℤ → ULift.{v} Bool → ULift.{v} Bool → ULift.{u} Bool :=
  fun k i j => alternate (k - lag i j)

private theorem isTower_lagTower : IsTower ⟨false⟩ readTrue.{u, v} lagTower.{u, v} := by
  intro k j
  rcases j with ⟨_ | _⟩
  · show alternate (k + 1 - 2) = alternate (k - 1)
    congr 1
    omega
  · show alternate (k + 1 - 1) = alternate (k - 0)
    congr 1
    omega

private theorem injOn_readTrue : InjOn (fun (w : ℤ → ULift.{v} Bool → ULift.{v} Bool →
    ULift.{u} Bool) k => body ⟨false⟩ (w k)) {w | IsTower ⟨false⟩ readTrue w} := by
  have hn : Nat.card (ULift.{u} Bool) - 1 ≤ 1 := by rw [card_ulift_bool]
  refine ((injOn_body_iff ⟨false⟩ readTrue hn).1).2 fun u hu a a' => ?_
  match u, hu with
  | [_], _ => rfl

private theorem bodyShiftErased_rejected : ¬ bodyShiftArena.{u, v}.Law bodyShiftErased := by
  intro h
  obtain ⟨e, -, he⟩ := h injOn_readTrue
  have h1 := e.injective (Subtype.ext (he ⟨lagTower, isTower_lagTower⟩))
  have h2 := congrFun (congrFun (congrFun (congrArg Subtype.val h1) 0) ⟨true⟩) ⟨true⟩
  exact absurd h2 (by decide)

private theorem bodyShiftDependence : ObservationalDependence bodyShiftSignature.{u, v}
    bodyShiftActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Bool, ULift.{v} Bool, ⟨false⟩⟩, fun k _ _ => alternate k,
    fun _ _ _ => ⟨true⟩, fun h => ?_⟩
  exact absurd (congrFun (congrFun (congrFun h 0) ⟨⟨true⟩, by decide⟩) ⟨true⟩) (by decide)

def bodyShiftSource : Registration bodyShiftArena.{u, v}
    (type_of% @exists_homeomorph_of_injOn_body.{u, v}) where
  actual := bodyShiftActual
  bridge := Iff.rfl
  variation := ⟨@exists_homeomorph_of_injOn_body, bodyShiftErased, bodyShiftErased_rejected⟩
  sensitivity := sensitivity bodyShiftArena.Law bodyShiftActual bodyShiftErased
    bodyShiftErased_rejected
  dependence := bodyShiftDependence

def bodyShiftAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_homeomorph_of_injOn_body.{u, v}) (Realization bodyShiftSignature.{u, v}) Unit Unit where
  unitName := .str ``exists_homeomorph_of_injOn_body "audit"
  realizationName := ``bodyShiftSource
  realizationSource := none
  generated := false
  arena := .source ⟨bodyShiftArena⟩
  objectArena := .source ⟨bodyShiftArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source bodyShiftArena ⟨bodyShiftSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize bodyShiftSignature (fun _ _ x => shift 1 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
    definition := none
    coordinates := #[0, 1, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
