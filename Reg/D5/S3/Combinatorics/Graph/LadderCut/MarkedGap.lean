import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.LadderCut.MarkedGap
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits for the interval threshold and recovered gaps. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.LadderCut.MarkedGap

open LeanInformationAudit
open _root_.BipartiteLadder.MarkedGap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

private abbrev ThresholdSignature := signature Nat (fun _ => Nat) (fun _ => Nat)

private abbrev thresholdArena : Arena where
  signature := ThresholdSignature
  Law R := ∀ {a B N M : Nat} {profile : List Nat},
    R.readout () a B ≤ N → a + B * (a + 1) ≤ M →
    (Realizes a B N profile ↔ Realizes a B M profile)

private def actualThreshold : Realization ThresholdSignature :=
  realize ThresholdSignature (fun _ a B => a + B * (a + 1)) (fun e => nomatch e)

private def zeroThreshold : Realization ThresholdSignature :=
  realize ThresholdSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem zeroThresholdRejected : ¬ thresholdArena.Law zeroThreshold := by
  intro h
  have valid : Realizes 0 1 1 [1] := ⟨Nat.zero_le _, [1], rfl, rfl, rfl⟩
  have impossible := (h (a := 0) (B := 1) (N := 0) (M := 1) (profile := [1]) (by decide)
    (by decide)).mpr valid
  rcases impossible with ⟨_, gaps, length, sum, cap⟩
  rcases gaps with _ | ⟨g, gaps⟩
  · simp at length
  · cases gaps with
    | nil => simp at sum; simp [sum] at cap
    | cons g' gaps => simp at length

def thresholdEvidence : Registration thresholdArena (type_of% @realizes_transfer) where
  actual := actualThreshold
  bridge := Iff.rfl
  variation := ⟨@realizes_transfer, zeroThreshold, zeroThresholdRejected⟩
  sensitivity := sensitivity thresholdArena.Law actualThreshold zeroThreshold zeroThresholdRejected
  dependence := by
    rintro ⟨⟩
    exact ⟨0, 0, 1, by decide⟩

def thresholdRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@realizes_transfer) (Realization ThresholdSignature) Unit Unit where
  unitName := `BipartiteLadder.MarkedGap.realizes_transfer.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.MarkedGap.thresholdEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨thresholdArena⟩
  objectArena := .source ⟨thresholdArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source thresholdArena ⟨thresholdEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ThresholdSignature (fun _ a B => a + B * (a + 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.MarkedGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev OffsetSignature :=
  signature Nat (fun _ => List Nat) (fun _ => List (Nat × Nat))

private abbrev offsetArena : Arena where
  signature := OffsetSignature
  Law R := ∀ {a B N : Nat} {profile : List Nat}, Realizes a B N profile ↔
    ∃ offsets : List Nat, offsets.length = a ∧ offsets.Pairwise (· < ·) ∧
      (∀ o ∈ offsets, o < N) ∧
      (R.readout () N offsets).map (fun p => min B (p.2 - p.1)) = profile

private def actualOffsets : Realization OffsetSignature :=
  realize OffsetSignature (fun _ N offsets => intervalsFromOffsets 0 N offsets) (fun e => nomatch e)

private def emptyOffsets : Realization OffsetSignature :=
  realize OffsetSignature (fun _ _ _ => []) (fun e => nomatch e)

private theorem emptyOffsetsRejected : ¬ offsetArena.Law emptyOffsets := by
  intro h
  have valid : Realizes 0 3 0 [0] := ⟨Nat.le_refl _, [0], rfl, rfl, rfl⟩
  obtain ⟨_, _, _, _, hp⟩ := (h (a := 0) (B := 3) (N := 0) (profile := [0])).mp valid
  exact (by decide : ([] : List Nat) ≠ [0]) hp

def offsetEvidence : Registration offsetArena (type_of% @realizes_iff_ordered_offsets) where
  actual := actualOffsets
  bridge := Iff.rfl
  variation := ⟨@realizes_iff_ordered_offsets, emptyOffsets, emptyOffsetsRejected⟩
  sensitivity := sensitivity offsetArena.Law actualOffsets emptyOffsets emptyOffsetsRejected
  dependence := by
    rintro ⟨⟩
    exact ⟨1, [], [0], by decide⟩

def offsetRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@realizes_iff_ordered_offsets) (Realization OffsetSignature) Unit Unit where
  unitName := `BipartiteLadder.MarkedGap.realizes_iff_ordered_offsets.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.MarkedGap.offsetEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨offsetArena⟩
  objectArena := .source ⟨offsetArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source offsetArena ⟨offsetEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize OffsetSignature
    (fun _ N offsets => intervalsFromOffsets 0 N offsets) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.MarkedGap
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body",
        "arg", "arg", "body", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.LadderCut.MarkedGap
