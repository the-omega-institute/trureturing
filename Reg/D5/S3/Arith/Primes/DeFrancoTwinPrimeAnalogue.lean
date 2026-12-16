import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Arith.Primes.DeFrancoTwinPrimeAnalogue

/-! The source-bound readout is the prime indicator at a sieve stage. -/

namespace Reg.D5.S3.Arith.Primes.DeFrancoTwinPrimeAnalogue

open _root_.D5.S3.Arith.Primes.DeFrancoTwinPrimeAnalogue
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

private abbrev signature : Signature where
  Params := List ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ks : List ℕ} (_ : Admissible ks) {i : ℕ} (_ : 1 ≤ i),
    (∃ p q : ℕ, InteriorAnalogue ks i p q) ∧ R.readout () ks i = true

private theorem two_two_admissible : Admissible [2, 2] := by
  simp [Admissible]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hfalse : false = true := (h two_two_admissible (i := 1) (by decide)).2
  exact Bool.false_ne_true hfalse

private theorem zero_stage_indicator : primeIndicator [2, 2] 0 = false := by
  cases h : primeIndicator [2, 2] 0
  · rfl
  · classical
    unfold primeIndicator at h
    obtain ⟨p, q, ht, _, _, hq⟩ := of_decide_eq_true h
    obtain ⟨r, t₁, t₂, hr, _, ht₂, _, heq, _, _, _⟩ := ht.2.2.2.2
    have hqle : q ≤ 4 := (Finset.mem_Icc.mp hq).2
    change (q : ℤ) = r * 4 + t₂ at heq
    omega

def family : Registration arena (type_of% @exists_twin_prime_analogue) where
  actual := realize signature (fun _ ks i => primeIndicator ks i) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@exists_twin_prime_analogue, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨[2, 2], 0, 1, ?_⟩
    change primeIndicator [2, 2] 0 ≠ primeIndicator [2, 2] 1
    rw [zero_stage_indicator, (exists_twin_prime_analogue two_two_admissible (i := 1) (by decide)).2]
    exact Bool.false_ne_true

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@exists_twin_prime_analogue) (Realization signature) Type Unit where
  unitName := `D5.S3.Arith.Primes.DeFrancoTwinPrimeAnalogue.exists_twin_prime_analogue.__information_unit
  realizationName := `Reg.D5.S3.Arith.Primes.DeFrancoTwinPrimeAnalogue.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ks i => primeIndicator ks i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- In a direct source binding the certificate derives the origin from the source scope.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Primes.DeFrancoTwinPrimeAnalogue
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.Primes.DeFrancoTwinPrimeAnalogue
