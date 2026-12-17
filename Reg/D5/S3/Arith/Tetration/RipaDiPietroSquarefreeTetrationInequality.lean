import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Tetration.RipaDiPietroSquarefreeTetrationInequality
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Arith.Tetration.RipaDiPietroSquarefreeTetrationInequality

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Arith.Tetration.RipaDiPietroSquarefreeTetrationInequality

set_option autoImplicit false

abbrev signature : Signature where
  Params := ℕ → ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ w p => w p) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ w p => w p + 1) (fun e => nomatch e)

/-- Observe the left operand of the final bound in the full source claim. -/
abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ r : ℕ, 1 < r → Squarefree r → ¬ Nat.Prime r →
      ∀ a : ℕ, 1 < a → ¬ r ∣ a →
        (∃ (v : ℕ) (w : ℕ → ℕ), IsSourceSpeeds r a v w) ∧
        ∀ (v : ℕ) (w : ℕ → ℕ), IsSourceSpeeds r a v w →
          ∃ p : ℕ, p ∈ a.primeFactors ∧
            (∀ q : ℕ, q ∈ a.primeFactors → w p ≤ w q) ∧
            R.readout () w p ≤ v

private theorem claim_iff_law : claim ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro hLaw
  have hr : 1 < (6 : ℕ) := by decide
  have hs : Squarefree (6 : ℕ) := by
    change Squarefree (2 * 3 : ℕ)
    have hCoprime : Nat.Coprime 2 3 :=
      (Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)
    exact (Nat.squarefree_mul hCoprime).mpr ⟨Nat.squarefree_two, Nat.prime_three.squarefree⟩
  have hc : ¬ Nat.Prime 6 := by decide
  have ha : 1 < (5 : ℕ) := by decide
  have hra : ¬ (6 : ℕ) ∣ 5 := by decide
  obtain ⟨v, _, hSpeeds⟩ := (result 6 hr hs hc 5 ha hra).1
  have hConstantSpeeds : IsSourceSpeeds 6 5 v (fun _ => v) := by
    refine ⟨hSpeeds.1, ?_⟩
    intro p hp
    have hp5 : p = 5 := by
      simpa only [Nat.prime_five.primeFactors, Finset.mem_singleton] using hp
    subst p
    exact hSpeeds.1
  obtain ⟨p, _, _, hBound⟩ := (hLaw 6 hr hs hc 5 ha hra).2 v (fun _ => v) hConstantSpeeds
  change v + 1 ≤ v at hBound
  exact Nat.not_succ_le_self v hBound

def sourceRegistration : Registration arena claim where
  actual := actual
  bridge := claim_iff_law
  variation := ⟨claim_iff_law.mp result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    cases i
    exact ⟨fun p => p, 0, 1, Nat.zero_ne_one⟩

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Tetration.RipaDiPietroSquarefreeTetrationInequality.result.__information_unit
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
  readout := some (realize signature (fun _ w p => w p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Tetration.RipaDiPietroSquarefreeTetrationInequality
    definition := some {
      owner := `D5.S3.Arith.Tetration.RipaDiPietroSquarefreeTetrationInequality
      name := ``claim
      path := #[] }
    coordinates := #[8]
    readouts := #[{
      -- Select `w p` in the final bound, with `w` and `p` at binder ordinals 8 and 10.
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "body", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Tetration.RipaDiPietroSquarefreeTetrationInequality
