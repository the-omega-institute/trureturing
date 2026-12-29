import D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff
import D5.S3.Combinatorics.Polycubes.GroupedRounding.MinimalCoverCutoff
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisFirstOddComparisonRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.MinimalCoverCutoff
open IntervalThresholdObstruction
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisFirstOddComparisonRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open IntervalRowFiber MembershipParityFill LeanInformationAudit

set_option autoImplicit false

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ cut => cut) (fun e => nomatch e)

private def zeroEndpoint : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ k cut, PhysicalCutoff k cut ↔
    (∀ (M : Finset (Finset (Fin k))) (m : ℕ) (rows : Fin (m + 1) → ↥M)
      (exception : ↥(groups M)) (w : Fin k → ℕ) (q : ℕ),
      IsAntichain (· ⊆ ·) (↑M : Set (Finset (Fin k))) →
      Antitone w →
      (∀ S, (∃ U ∈ M, U ⊆ S) ↔ winning w q S) →
      m + 1 = M.card → M.card ≤ 4 * k - 2 →
      Function.Bijective rows →
      (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
      (∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) →
      ∀ r, V.readout () () cut ≤ r → r < 32 * k + 48 → r % 2 = 1 →
        floorGap M rows (r + 4) = floorGap M rows r)

private theorem reject_constant_zero : ¬ arena.Law zeroEndpoint := by
  intro law
  have upperCutoff : PhysicalCutoff 6 240 :=
    (uniform_physical_cutoff_iff_finite_window 6 240).mpr (by
      intro M m rows exception threshold length small bij regular varies r lower upper odd
      omega)
  have testsFromZero := (law 6 240).mp upperCutoff
  have zeroCutoff := (cutoff_window_sorted_weights 6 0).mpr testsFromZero
  exact refutes_first_odd_cutoff ⟨0, by decide, zeroCutoff⟩

def cutoffFamily : Registration arena (type_of% @cutoff_window_sorted_weights) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cutoff_window_sorted_weights, zeroEndpoint, reject_constant_zero⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_constant_zero
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def cutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cutoff_window_sorted_weights) (Realization signature) Type Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff.cutoff_window_sorted_weights
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff.cutoffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨cutoffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ cut => cut) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff
