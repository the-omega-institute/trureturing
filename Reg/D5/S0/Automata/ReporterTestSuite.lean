import D5.S0.Automata.ReporterTestSuite
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.TypedSK.FuelDecision

/-! Observe each forced prefix and the cardinality of the test suite. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Automata.ReporterTestSuite

open _root_.D5.S0.Automata.PeriodicReport
open _root_.D5.S0.Automata.ReporterTestSuite
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Forced

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => Word) (fun _ => Word)

private def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ([] : Word), [false], ?_⟩
  change ([] : Word) ≠ [false]
  simp

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {Y : Type} (w : Word) (A0 : ℕ → Y)
    (blank : Y) (y : Word) (_hs : y <:+ w.tail) (_hy : y ≠ []),
    Forces w A0 blank (R.readout () () y) ↔
      ∃ n, w.length ≤ n ∧ A0 n ≠ blank

/-- No pair can be distinguished by the empty continuation. -/
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad : Forces [false, false] (fun _ => true) false [] :=
    (@h Bool [false, false] (fun _ => true) false
      [false] ⟨[], rfl⟩ (by simp)).mpr ⟨2, by decide, by decide⟩
  obtain ⟨u, v, huv⟩ := bad
  exact ((huv []).mpr ⟨[], rfl⟩) rfl

def sourceRegistration : Registration arena (type_of% @forced_iff_active) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@forced_iff_active, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@forced_iff_active) (Realization signature) Unit Unit where
  unitName := .str ``forced_iff_active "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ y => y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.ReporterTestSuite
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Forced

open _root_.Reg.Support.TypedSK.FuelDecision (fuelDecision)

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => Finset Word) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ S => S.card) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (∅ : Finset Word), {([] : Word)}, ?_⟩
  change (∅ : Finset Word).card ≠ ({([] : Word)} : Finset Word).card
  simp

open Classical in
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {Y : Type} (q : ℕ) (_hq : 0 < q)
    (w : Word) (A0 : ℕ → Y) (blank : Y)
    (_hp : ∀ n, A0 (n + q) = A0 n)
    (_hl : ∀ k, 0 < k → (∀ n, A0 (n + k) = A0 n) → q ≤ k),
    IsLeast
      {n : ℕ | ∃ S : Finset Word,
        TestSuite w A0 blank S ∧ R.readout () () S = n}
      (if ∀ n, A0 n = blank then 0 else
         max (@ite ℕ (1 < q) (fuelDecision 2 q) 1 0)
           (w.tail.length - SuffixCount.L w.tail))

open Classical in
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have per : ∀ n : ℕ,
      (fun _ : ℕ => false) (n + 1) = (fun _ : ℕ => false) n :=
    fun _ => rfl
  have least : ∀ k : ℕ, 0 < k →
      (∀ n : ℕ, (fun _ : ℕ => false) (n + k) =
        (fun _ : ℕ => false) n) → 1 ≤ k :=
    fun _ hk _ => hk
  have bad :=
    @h Bool 1 Nat.one_pos [] (fun _ => false) false per least
  have hblank : ∀ n : ℕ, (fun _ : ℕ => false) n = false :=
    fun _ => rfl
  rw [ite_eq_left hblank] at bad
  obtain ⟨S, _, hcard⟩ := bad.1
  change (1 : ℕ) = 0 at hcard
  exact Nat.one_ne_zero hcard

-- The source uses the built-in comparison. Compute the same test by recursion
-- in the arena, so the readout does not depend on an external primitive.
private theorem source_bridge : (type_of% @minimum_tests) ↔ arena.Law actual := by
  have cmp (q : ℕ) : @ite ℕ (1 < q) (fuelDecision 2 q) 1 0 =
      (if 1 < q then (1 : ℕ) else 0) := by
    exact congrArg (fun h : Decidable (1 < q) => @ite ℕ (1 < q) h 1 0)
      (Subsingleton.elim (fuelDecision 2 q) (Nat.decLt 1 q))
  dsimp only [arena, actual, realize]
  constructor
  · intro h Y q hq w A0 blank hp hl
    rw [cmp q]
    exact @h Y q hq w A0 blank hp hl
  · intro h Y q hq w A0 blank hp hl
    have hv := @h Y q hq w A0 blank hp hl
    rw [cmp q] at hv
    exact hv

def sourceRegistration : Registration arena (type_of% @minimum_tests) where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@minimum_tests), erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@minimum_tests) (Realization signature) Unit Unit where
  unitName := .str ``minimum_tests "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ S => S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.ReporterTestSuite
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body",
        "body", "body", "body", "body",
        "fn", "arg",
        "arg", "body",
        "arg", "body",
        "arg",
        "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Automata.ReporterTestSuite
