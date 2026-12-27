import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFourMultiple
import D5.S3.Combinatorics.Polycubes.NaturalThresholdTwoExceptionRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The radius residue restriction in two-exception rounding. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFourMultiple

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFourMultiple
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open LeanInformationAudit

open private witness from
  D5.S3.Combinatorics.Polycubes.NaturalThresholdTwoExceptionRefutation

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => r % 4) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ {k m r : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M), Function.Surjective rows →
    ∀ (a b : ↥(groups M)), a ≠ b →
    (∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2) →
    0 < r → V.readout () () r = 0 → ∀ (p : ℤ), groupedBest M r rows = some p →
    (p : ℝ) + 2 ∉ realScores M r rows

private theorem rejects_constant : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, M, rows, a, b, _, onto, distinct, regular, grid, real⟩ := witness
  exact law (r := 2) M rows onto a b distinct regular (by decide) rfl 0 grid
    (by simpa using real.1)

def residueFamily : Registration arena (type_of% @no_gap_at_four_multiple) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@no_gap_at_four_multiple, rejected, rejects_constant⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_constant
  dependence := by
    intro _
    refine ⟨(), 2, 4, ?_⟩
    change (2 : ℕ) % 4 ≠ 4 % 4
    decide

def residueAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@no_gap_at_four_multiple) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFourMultiple.no_gap_at_four_multiple
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFourMultiple.residueFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨residueFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => r % 4) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFourMultiple
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFourMultiple
