import D5.S3.Arith.Primes.FibonacciPrimeLevels
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The level set is a readout of the proposed first fixed-point step. -/

namespace Reg.D5.S3.Arith.Primes.FibonacciPrimeLevels

open LeanInformationAudit
open _root_.D5.S3.Arith.Primes.FibonacciPrimeLevels
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => fixedOrderLevel k) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev primesArena : Arena where
  signature := signature
  Law R := ∀ k : ℕ, 1 ≤ k → Set.Infinite {p : ℕ | p.Prime ∧ p ∈ R.readout () () k}

private abbrev coprimeArena : Arena where
  signature := signature
  Law R := ∀ k : ℕ, 1 ≤ k →
    ∃ S : Set ℕ, S.Infinite ∧ (∀ n ∈ S, 0 < n ∧ n ∈ R.readout () () k) ∧
      S.Pairwise Nat.Coprime

private theorem rejected_primes : ¬ primesArena.Law rejected := by
  intro h
  obtain ⟨p, hp⟩ := (h 1 (by decide)).nonempty
  exact hp.2

private theorem rejected_coprime : ¬ coprimeArena.Law rejected := by
  intro h
  obtain ⟨S, hinfinite, hlevel, _⟩ := h 1 (by decide)
  obtain ⟨n, hn⟩ := hinfinite.nonempty
  exact (hlevel n hn).2

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 1, 2, ?_⟩
  change fixedOrderLevel 1 ≠ fixedOrderLevel 2
  intro h
  obtain ⟨p, hp⟩ := (prime_level_infinite 1 (by decide)).nonempty
  have hp₂ : p ∈ fixedOrderLevel 2 := h ▸ hp.2
  have hle : 2 ≤ 1 := hp₂.2 hp.2.1
  omega

def primesFamily : Registration primesArena (type_of% @prime_level_infinite) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨prime_level_infinite, rejected, rejected_primes⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_primes
  dependence := actual_dependence

def coprimeFamily :
    Registration coprimeArena (type_of% @exists_infinite_pairwise_coprime_fixed_order) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_infinite_pairwise_coprime_fixed_order, rejected, rejected_coprime⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_coprime
  dependence := actual_dependence

def primesAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prime_level_infinite) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Primes.FibonacciPrimeLevels.prime_level_infinite.audit
  realizationName := ``primesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨primesArena⟩
  objectArena := .source ⟨primesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source primesArena ⟨primesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => fixedOrderLevel k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Primes.FibonacciPrimeLevels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def coprimeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_infinite_pairwise_coprime_fixed_order) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Arith.Primes.FibonacciPrimeLevels.exists_infinite_pairwise_coprime_fixed_order.audit
  realizationName := ``coprimeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coprimeArena⟩
  objectArena := .source ⟨coprimeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coprimeArena ⟨coprimeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => fixedOrderLevel k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Primes.FibonacciPrimeLevels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "fn", "arg",
        "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Primes.FibonacciPrimeLevels
