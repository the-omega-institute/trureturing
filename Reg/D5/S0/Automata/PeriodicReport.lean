import D5.S0.Automata.PeriodicReport
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The observation is the length of the word in the state count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Automata.PeriodicReport

open _root_.D5.S0.Automata.PeriodicReport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Word) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ w => w.length) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), [false], [false, true], ?_⟩
  change (1 : ℕ) ≠ 2
  decide

/-- One nonblank clock tick already detects the loss of a prefix state. -/
private theorem length_matters {α : Type} {I : Fintype α} (h : Nonempty α) :
    ¬ (1 + (([false, true] : Word).length - 1) * @Fintype.card α I ≤
      1 + (erased.readout () () [false, true] - 1) * @Fintype.card α I) := by
  let _ : Fintype α := I
  have hp : 0 < @Fintype.card α I := Fintype.card_pos_iff.mpr h
  change ¬ (1 + (2 - 1) * @Fintype.card α I ≤ 1 + (1 - 1) * @Fintype.card α I)
  simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, show (2 : ℕ) - 1 = 1 by decide,
    Nat.one_mul]
  omega

namespace Natural

open Classical in
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {Y : Type} {q : ℕ} [NeZero q]
    (w : Word) (A0 : ℕ → Y) (blank : Y)
    (_hper : ∀ n : ℕ, A0 (n + q) = A0 n)
    (_hleast : ∀ k : ℕ, 0 < k →
      (∀ n : ℕ, A0 (n + k) = A0 n) → q ≤ k),
    IsLeast
      {n : ℕ | ∃ (τ : Type) (_inst : Fintype τ)
          (M : Machine τ Y),
        TraceCorrectNat w A0 blank M ∧
          Fintype.card (Reachable M) = n}
      (q + (R.readout () () w - 1) *
        Fintype.card {a : ZMod q // A0 a.val ≠ blank})

open Classical in
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have per : ∀ t : ℕ, (fun _ : ℕ => true) (t + 1) = (fun _ : ℕ => true) t :=
    fun _ => rfl
  have least : ∀ k : ℕ, 0 < k →
      (∀ t : ℕ, (fun _ : ℕ => true) (t + k) = (fun _ : ℕ => true) t) → 1 ≤ k :=
    fun _ hk _ => hk
  have good := exact_minimum_nat (q := 1) [false, true] (fun _ => true) false per least
  have bad := @h Bool 1 inferInstance [false, true] (fun _ => true) false per least
  have lower := good.2 bad.1
  exact length_matters (α := {a : ZMod 1 // (fun _ : ℕ => true) a.val ≠ false})
    ⟨⟨0, by decide⟩⟩ lower

def sourceRegistration : Registration arena (type_of% @exact_minimum_nat) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_minimum_nat, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_minimum_nat) (Realization signature) Unit Unit where
  unitName := .str ``exact_minimum_nat "__information_unit"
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
  readout := some (realize signature (fun _ _ w => w.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.PeriodicReport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Natural

namespace Distinct

open Classical in
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {Y : Type} {q : ℕ} [NeZero q]
    (w : Word) (A : ZMod q → Y) (blank : Y)
    (_hne : Nonempty (Active A blank))
    (_hinj : Function.Injective (fun e : Active A blank => A e.val)),
    IsLeast {n : ℕ | ∃ (τ : Type) (_inst : Fintype τ) (M : Machine τ Y),
      Correct w A blank M ∧ Fintype.card (Reachable M) = n}
      (q + (R.readout () () w - 1) * Fintype.card (Active A blank))

open Classical in
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let A : ZMod 1 → Bool := fun _ => true
  have hne : Nonempty (Active A false) := ⟨⟨0, by decide⟩⟩
  have hinj : Function.Injective (fun e : Active A false => A e.val) := by
    intro x y _
    apply Subtype.ext
    exact Subsingleton.elim _ _
  have good := distinct_phase_minimum [false, true] A false hne hinj
  have bad := @h Bool 1 inferInstance [false, true] A false hne hinj
  exact length_matters hne (good.2 bad.1)

def sourceRegistration : Registration arena (type_of% @distinct_phase_minimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@distinct_phase_minimum, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@distinct_phase_minimum) (Realization signature) Unit Unit where
  unitName := .str ``distinct_phase_minimum "__information_unit"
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
  readout := some (realize signature (fun _ _ w => w.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.PeriodicReport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Distinct

end Reg.D5.S0.Automata.PeriodicReport
