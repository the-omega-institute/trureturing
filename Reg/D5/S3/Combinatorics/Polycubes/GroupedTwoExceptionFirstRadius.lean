import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFirstRadius
import D5.S3.Combinatorics.Polycubes.NaturalThresholdTwoExceptionRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The half-radius parity constraint in the two-exception gap classification. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFirstRadius

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFirstRadius
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open LeanInformationAudit

open private witness from
  D5.S3.Combinatorics.Polycubes.NaturalThresholdTwoExceptionRefutation

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ h => h % 2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ {k m h : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M), Function.Surjective rows →
    ∀ (a b : ↥(groups M)), a ≠ b →
    (∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2) → 0 < h →
    ((∃ p : ℤ, groupedBest M (2 * h) rows = some p ∧
      (p : ℝ) + 2 ∈ realScores M (2 * h) rows) ↔
      V.readout () () h = 1 ∧ ∃ q : ℤ, groupedBest M 2 rows = some q ∧
        IsGreatest (realScores M 2 rows) ((q : ℝ) + 2))

private theorem rejects_constant : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, M, rows, a, b, _, onto, distinct, regular, grid, real⟩ := witness
  have gap := (law (h := 1) M rows onto a b distinct regular (by decide)).mp
    ⟨0, grid, by simpa using real.1⟩
  exact Nat.zero_ne_one gap.1

def residueFamily : Registration arena (type_of% @gap_iff_odd_half_radius_and_gap_at_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gap_iff_odd_half_radius_and_gap_at_two, rejected, rejects_constant⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_constant
  dependence := by
    intro _
    refine ⟨(), 1, 2, ?_⟩
    change (1 : ℕ) % 2 ≠ 2 % 2
    decide

def residueAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gap_iff_odd_half_radius_and_gap_at_two) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFirstRadius.gap_iff_odd_half_radius_and_gap_at_two
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFirstRadius.residueFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨residueFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ h => h % 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFirstRadius
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFirstRadius
