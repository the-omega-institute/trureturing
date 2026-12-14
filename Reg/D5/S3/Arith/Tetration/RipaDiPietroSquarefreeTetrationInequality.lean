import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Tetration.RipaDiPietroSquarefreeTetrationInequality
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Arith.Tetration.RipaDiPietroSquarefreeTetrationInequality

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Arith.Tetration.RipaDiPietroSquarefreeTetrationInequality

set_option autoImplicit false

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ v speed => speed ≤ v) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

/-- Reify the final comparison in the full source claim. -/
abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ r : ℕ, 1 < r → Squarefree r → ¬ Nat.Prime r →
      ∀ a : ℕ, 1 < a → ¬ r ∣ a →
        (∃ (v : ℕ) (w : ℕ → ℕ), IsSourceSpeeds r a v w) ∧
        ∀ (v : ℕ) (w : ℕ → ℕ), IsSourceSpeeds r a v w →
          ∃ p : ℕ, p ∈ a.primeFactors ∧
            (∀ q : ℕ, q ∈ a.primeFactors → w p ≤ w q) ∧
            R.readout () v (w p)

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
  obtain ⟨v, w, hSpeeds⟩ := (result 6 hr hs hc 5 ha hra).1
  obtain ⟨p, _, _, hBound⟩ := (hLaw 6 hr hs hc 5 ha hra).2 v w hSpeeds
  change False at hBound
  exact hBound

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
    refine ⟨0, 0, 1, ?_⟩
    change (0 ≤ (0 : ℕ)) ≠ (1 ≤ (0 : ℕ))
    intro h
    have hZero : 0 ≤ (0 : ℕ) := Nat.le_refl 0
    have hOne : ¬ (1 ≤ (0 : ℕ)) := not_le_of_gt Nat.zero_lt_one
    exact hOne (Eq.mp h hZero)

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
  readout := some (realize signature (fun _ v speed => speed ≤ v) (fun e => nomatch e))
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
    coordinates := #[7]
    readouts := #[{
      -- Select `w p ≤ v` in the right conjunct, then abstract its left operand.
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "body", "body", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Tetration.RipaDiPietroSquarefreeTetrationInequality
