import D5.S3.Combinatorics.BinomialBases.SunDiagonalNondivisibility
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The two natural-valued operands of the diagonal nondivisibility assertion. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.BinomialBases.SunDiagonalNondivisibility

open _root_.D5.S3.Combinatorics.BinomialBases.SunDiagonalNondivisibility (claim result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

-- Bool.fintype enumerates true first, the divisor, and false second, the coefficient.
private def observe : Bool → ℕ → ℕ → ℕ
  | true, k, n => (k - 1) * n + 1
  | false, k, n => (k ^ 2 * n).choose (k * n)

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, 0 < n ∧
    ¬ r.readout true k n ∣ r.readout false k n

private def intervened (role : Bool) : Realization signature :=
  realize signature
    (fun j k n => if j = role then (if role then 1 else 0) else observe j k n)
    (fun e => nomatch e)

private theorem intervention_fails (role : Bool) : ¬ arena.Law (intervened role) := by
  intro law
  obtain ⟨n, _, hn⟩ := law 3 (by decide)
  cases role
  · exact hn (Nat.dvd_zero _)
  · exact hn (one_dvd _)

def family : Registration arena claim where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, intervened true, intervention_fails true⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨intervened role, ?_, rfl, intervention_fails role⟩
      intro other hne
      funext k n
      simp [actual, intervened, realize, hne]
    · intro e
      exact nomatch e
  dependence := by
    intro role
    refine ⟨3, 1, 2, ?_⟩
    cases role <;> decide +kernel

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.BinomialBases.SunDiagonalNondivisibility.auditUnit
  realizationName := `Reg.D5.S3.Combinatorics.BinomialBases.SunDiagonalNondivisibility.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.BinomialBases.SunDiagonalNondivisibility
    definition := some {
      owner := `D5.S3.Combinatorics.BinomialBases.SunDiagonalNondivisibility
      name := `D5.S3.Combinatorics.BinomialBases.SunDiagonalNondivisibility.claim
      path := #[] }
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "arg", "body", "arg", "arg", "fn", "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "arg", "body", "arg", "arg", "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.BinomialBases.SunDiagonalNondivisibility
