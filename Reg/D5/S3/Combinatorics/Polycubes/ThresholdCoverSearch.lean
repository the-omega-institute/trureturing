import D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Readouts of the cardinality used in the cover search and its five-row certificate. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev countSignature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun axes => Finset (Finset (Fin axes))) (fun _ => ℕ)

private def actualCount : Realization countSignature :=
  realize countSignature (fun _ _ rows => rows.card) (fun e => nomatch e)

private def constantZero : Realization countSignature :=
  realize countSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem count_depends : ObservationalDependence countSignature actualCount := by
  intro _
  refine ⟨0, ∅, {∅}, ?_⟩
  change (0 : ℕ) ≠ 1
  exact Nat.zero_ne_one

private abbrev rectangleArena : Arena where
  signature := countSignature
  Law T := ∀ {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ) (number : Fin k ≃ Axis L R),
    let e := coverNumbering L R number
    let F := (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet
    let found := findCover L R D number
    let result := found.1.toFinset
    found.2 ≤ 1 + 2 * k * T.readout () k result ∧
      ((result.card ≤ 4 ∧ result ⊆ F ∧ ∀ S ∈ F, ∃ U ∈ result, U ⊆ S) ∨
        (result.card = 5 ∧ ∀ M ⊆ F, (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) → 5 ≤ M.card))

private def singleLeft : Fin 1 → ℕ := fun _ => 1
private def singleRight : Fin 1 → ℕ := fun _ => 2

private def singleAxis : Fin 1 ≃ Axis singleLeft singleRight where
  toFun i := ⟨i, by
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi, bilateralAxes, singleLeft, singleRight]⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem reject_zero_rectangle : ¬ rectangleArena.Law constantZero := by
  intro claim
  have cost := (claim singleLeft singleRight 2 singleAxis).1
  change (findCover singleLeft singleRight 2 singleAxis).2 ≤ 1 at cost
  have rejects : ¬ (findCover singleLeft singleRight 2 singleAxis).2 ≤ 1 := by decide
  exact rejects cost

def rectangleFamily : Registration rectangleArena (type_of% @rectangle_cover_search) where
  actual := actualCount
  bridge := Iff.rfl
  variation := ⟨@rectangle_cover_search, constantZero, reject_zero_rectangle⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_zero_rectangle
  dependence := count_depends

def rectangleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rectangle_cover_search) (Realization countSignature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch.rectangle_cover_search "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch.rectangleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rectangleArena⟩
  objectArena := .source ⟨rectangleArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source rectangleArena ⟨rectangleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ _ rows => rows.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev certificateSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Finset (Finset (Fin 5))) (fun _ => ℕ)

private def certificateCard : Realization certificateSignature :=
  realize certificateSignature (fun _ _ rows => rows.card) (fun e => nomatch e)

private def certificateZero : Realization certificateSignature :=
  realize certificateSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem certificate_depends :
    ObservationalDependence certificateSignature certificateCard := by
  intro _
  refine ⟨(), ∅, {∅}, ?_⟩
  change (0 : ℕ) ≠ 1
  exact Nat.zero_ne_one

private abbrev certificateArena : Arena where
  signature := certificateSignature
  Law T := T.readout () () equalGapRows = 5

private theorem reject_zero_certificate : ¬ certificateArena.Law certificateZero := by
  intro claim
  change (0 : ℕ) = 5 at claim
  omega

def certificateFamily : Registration certificateArena (type_of% equal_gap_five_rows) where
  actual := certificateCard
  bridge := Iff.rfl
  variation := ⟨equal_gap_five_rows, certificateZero, reject_zero_certificate⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_zero_certificate
  dependence := certificate_depends

def certificateRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    equal_gap_five_rows (Realization certificateSignature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch.equal_gap_five_rows "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch.certificateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨certificateArena⟩
  objectArena := .source ⟨certificateArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source certificateArena ⟨certificateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize certificateSignature (fun _ _ rows => rows.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

abbrev positiveSetSignature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun k => Fin k → ℤ) (fun k => Finset (Fin k))

def positiveSetReadout : Realization positiveSetSignature :=
  realize positiveSetSignature (fun _ _ sign => posSet sign) (fun e => nomatch e)

def emptyPositiveSetReadout : Realization positiveSetSignature :=
  realize positiveSetSignature (fun _ _ _ => ∅) (fun e => nomatch e)

theorem positiveSetDependence : ObservationalDependence positiveSetSignature positiveSetReadout := by
  intro _
  refine ⟨1, fun _ => 1, fun _ => -1, ?_⟩
  change posSet (fun _ : Fin 1 => (1 : ℤ)) ≠ posSet (fun _ => -1)
  intro same
  have distinct := congrArg (fun S : Finset (Fin 1) => decide ((0 : Fin 1) ∈ S)) same
  simp [posSet] at distinct

private abbrev positiveSetArena : Arena where
  signature := positiveSetSignature
  Law T := ∀ {k : ℕ} (weight : Fin k → ℕ) (height : ℤ) (S : Finset (Fin k)),
    S ∈ (thresholdSigns (fun i => (weight i : ℤ)) height).image (T.readout () k) ↔
      ((height + ∑ i, (weight i : ℤ) + 1) / 2).toNat ≤ ∑ i ∈ S, weight i

private theorem reject_empty_positive_sets : ¬ positiveSetArena.Law emptyPositiveSetReadout := by
  intro law
  have membership := (law (fun _ : Fin 1 => 0) 0 Finset.univ).mpr (by simp)
  obtain ⟨_, _, eq⟩ := Finset.mem_image.mp membership
  change (∅ : Finset (Fin 1)) = Finset.univ at eq
  apply Finset.notMem_empty (0 : Fin 1)
  rw [eq]
  exact Finset.mem_univ _

def positiveSetFamily : Registration positiveSetArena (type_of% @positive_set_quota) where
  actual := positiveSetReadout
  bridge := Iff.rfl
  variation := ⟨@positive_set_quota, emptyPositiveSetReadout, reject_empty_positive_sets⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_empty_positive_sets
  dependence := positiveSetDependence

def positiveSetRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@positive_set_quota) (Realization positiveSetSignature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch.positive_set_quota "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch.positiveSetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨positiveSetArena⟩
  objectArena := .source ⟨positiveSetArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source positiveSetArena ⟨positiveSetFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize positiveSetSignature (fun _ _ sign => posSet sign) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch
