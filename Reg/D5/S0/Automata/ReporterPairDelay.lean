import D5.S0.Automata.ReporterPairDelay
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Automata.ReporterPairDelay

open _root_.D5.S0.Automata.PeriodicReport
open _root_.D5.S0.Automata.ReporterPairDelay
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace ConstantDelay

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => Word) (fun _ => Word)

private def actual : Realization signature :=
  realize signature (fun _ _ w => w) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ([] : Word), [false], ?_⟩
  change ([] : Word) ≠ [false]
  simp

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {Y : Type} (w : Word) (A : ℕ → Y) (blank : Y)
    (_hp : ∀ i, A (i + 1) = A i)
    (_ha : ∃ n, A n ≠ blank),
    IsGreatest (Delays w A blank)
      ((R.readout () () w).length - 1)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hactual :=
    constant_delay
      [false, true, false] (fun _ : ℕ => true) false
      (fun _ => rfl) ⟨0, by decide⟩
  have herased :=
    @h Bool [false, true, false]
      (fun _ : ℕ => true) false (fun _ => rfl) ⟨0, by decide⟩
  have hmem : 2 ∈ Delays [false, true, false] (fun _ : ℕ => true) false :=
    hactual.1
  have hle : (2 : ℕ) ≤ 0 := herased.2 hmem
  omega

def sourceRegistration :
    Registration arena (type_of% @constant_delay) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@constant_delay, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@constant_delay) (Realization signature) Unit Unit where
  unitName := .str ``constant_delay "__information_unit"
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
    (realize signature (fun _ _ w => w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.ReporterPairDelay
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ConstantDelay

namespace PeriodicDelay

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => Word) (fun _ => Word)

private def actual : Realization signature :=
  realize signature (fun _ _ w => w) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ([] : Word), [false], ?_⟩
  change ([] : Word) ≠ [false]
  simp

/-- Observe only the occurrence of `w` inside the maximum. -/
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {Y : Type} (w : Word) (A : ℕ → Y) (blank : Y)
    (q : ℕ) (_hq : 2 ≤ q) (_hp : ∀ n, A (n + q) = A n)
    (_hnc : ∃ a b, A a ≠ A b),
    ∃ C, IsGreatest (RotationLengths A) C ∧ C ≤ q - 2 ∧
      IsGreatest (Delays w A blank)
        (max 1 (R.readout () () w).length + C)

/-- For an alternating table and a two-letter word, uniqueness of
the rotation maximum fixes the same offset in both laws.
Uniqueness of the delay maximum then contradicts erasure. -/
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let w : Word := [false, true]
  let A : ℕ → ℕ := fun n => n % 2
  have hp : ∀ n, A (n + 2) = A n := by
    intro n
    change (n + 2) % 2 = n % 2
    exact Nat.add_mod_right n 2
  have hnc : ∃ a b, A a ≠ A b := by
    refine ⟨0, 1, ?_⟩
    change (0 : ℕ) % 2 ≠ 1 % 2
    decide
  obtain ⟨C, hc, _, hd⟩ :=
    @periodic_delay ℕ w A 0 2 (by decide) hp hnc
  obtain ⟨D, hdrot, _, hderased⟩ :=
    @h ℕ w A 0 2 (by decide) hp hnc
  have hCD : C = D := hc.unique hdrot
  have he :
      max 1 w.length + C =
        max 1 (erased.readout () () w).length + D :=
    hd.unique hderased
  change 2 + C = 1 + D at he
  subst D
  exact (by decide : (2 : ℕ) ≠ 1) (Nat.add_right_cancel he)

def sourceRegistration :
    Registration arena (type_of% @periodic_delay) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@periodic_delay, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@periodic_delay) (Realization signature) Unit Unit where
  unitName := .str ``periodic_delay "__information_unit"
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
    (realize signature (fun _ _ w => w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.ReporterPairDelay
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg",
        "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PeriodicDelay

namespace SingleMarkerDelay

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => Word) (fun _ => Word)

private def actual : Realization signature :=
  realize signature (fun _ _ w => w) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ([] : Word), [false], ?_⟩
  change ([] : Word) ≠ [false]
  simp

/-- Observe only the word contributing its length to the maximum. -/
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {Y : Type} (w : Word) (A : ℕ → Y) (blank : Y)
    (q r : ℕ) (_hq : 2 ≤ q) (_hr : r < q)
    (_hp : ∀ n, A (n + q) = A n)
    (_hA : ∀ n, A n ≠ blank ↔ n % q = r),
    IsGreatest (RotationLengths A) (q - 2) ∧
      IsGreatest (Delays w A blank)
        (max 1 (R.readout () () w).length + (q - 2))

/-- The alternating clock gives delay three for 010.
Erasing the word in the maximum would give delay one. -/
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let A : ℕ → ℕ := fun n => n % 2
  have hp : ∀ n, A (n + 2) = A n := by
    intro n
    change (n + 2) % 2 = n % 2
    omega
  have hA : ∀ n, A n ≠ 0 ↔ n % 2 = 1 := by
    intro n
    change n % 2 ≠ 0 ↔ n % 2 = 1
    omega
  have hactual : IsGreatest (Delays [false, true, false] A 0) 3 :=
    (@single_marker_delay ℕ [false, true, false] A 0
      2 1 (by decide) (by decide) hp hA).2
  have herased : IsGreatest (Delays [false, true, false] A 0) 1 :=
    (@h ℕ [false, true, false] A 0
      2 1 (by decide) (by decide) hp hA).2
  have hle : (3 : ℕ) ≤ 1 := herased.2 hactual.1
  exact (by decide : ¬ (3 : ℕ) ≤ 1) hle

def sourceRegistration :
    Registration arena (type_of% @single_marker_delay) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@single_marker_delay, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@single_marker_delay) (Realization signature) Unit Unit where
  unitName := .str ``single_marker_delay "__information_unit"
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
    (realize signature (fun _ _ w => w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.ReporterPairDelay
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "arg",
        "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SingleMarkerDelay

end Reg.D5.S0.Automata.ReporterPairDelay
