import D5.S3.Weil.PrimeNumberTheorem.DyadicProgressionPrimes
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Weil.PrimeNumberTheorem.DyadicProgressionPrimes

open _root_.D5.S3.Weil.PrimeNumberTheorem.DyadicProgressionPrimes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ l => 2 * l)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {M a : ℕ} (_hM : 0 < M) (_ha : a.Coprime M),
    ∀ᶠ l : ℕ in atTop, ∃ p q : ℕ,
      l < p ∧ p < R.readout () () l ∧ p.Prime ∧ p ≡ a [MOD M] ∧
      l < q ∧ q < 2 * l ∧ q.Prime ∧ q ≡ a [MOD M] ∧ p ≠ q

private theorem bridge : (type_of% (@eventually_two_primes_modEq)) ↔ arena.Law actual := by
  rfl

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  obtain ⟨l, hl⟩ := (h (M := 3) (a := 1) (by decide) (by decide)).exists
  obtain ⟨p, q, _, hp, _⟩ := hl
  exact (Nat.not_lt_zero p) hp

private theorem depends : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 1, 2, ?_⟩
  change 2 * 1 ≠ (2 * 2 : ℕ)
  decide

def family : Registration arena (type_of% (@eventually_two_primes_modEq)) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@eventually_two_primes_modEq), rejected, rejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejects
  dependence := depends

def registerProgression : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Weil.PrimeNumberTheorem.DyadicProgressionPrimes.eventually_two_primes_modEq)
    (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.PrimeNumberTheorem.DyadicProgressionPrimes.eventually_two_primes_modEq.audit
  realizationName := `Reg.D5.S3.Weil.PrimeNumberTheorem.DyadicProgressionPrimes.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ l => 2 * l) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.PrimeNumberTheorem.DyadicProgressionPrimes
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Weil.PrimeNumberTheorem.DyadicProgressionPrimes
