import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer
import Reg.Support.SingleDependentReadout

/-! Source-bound observations on arbitrary reflected gapsets and their signed excess. -/

namespace Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer

open LeanInformationAudit
open _root_.D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.SingleDependentReadout (signature sensitivity)
open scoped Pointwise BigOperators

open Finset
noncomputable section

private abbrev Cutoffs := Σ _ : ℕ, ℕ

private abbrev readoutSignature : Signature :=
  signature Cutoffs (fun _ => Finset ℕ) (fun _ => Finset ℕ)

private theorem gap_dependence :
    reflectedGapset ∅ 1 1 ≠ reflectedGapset {0} 1 1 := by
  decide

namespace SumsetCardinality

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p F => reflectedGapset F p.1 p.2) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => ∅) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {F : Finset ℕ} {L D n : ℕ},
    (h0 : 0 ∈ F) → (hF : ∀ x ∈ F, x < L) →
    (hD : 2 * L - 1 ≤ D) → (hn : 1 ≤ n) →
    (n • O.readout () ⟨L, D⟩ F).card =
      (truncatedFringe F L n).card + (n * D + 1 - L)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible := h (F := {0}) (L := 1) (D := 1) (n := 1) (by simp)
    (by simp) (by decide) (by decide)
  change 0 = 2 at impossible
  omega

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  exact ⟨⟨1, 1⟩, ∅, {0}, gap_dependence⟩

def evidence : Registration arena (type_of% @card_nsmul_reflectedGapset) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_nsmul_reflectedGapset, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_nsmul_reflectedGapset) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer.SumsetCardinality.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer.SumsetCardinality.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p F => reflectedGapset F p.1 p.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SumsetCardinality

namespace Complement

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p F => reflectedGapset F p.1 p.2) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => ∅) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {F : Finset ℕ} {L D : ℕ}
      (hF : ∀ x ∈ F, x < L) (hD : 2 * L - 1 ≤ D),
    (O.readout () ⟨L, D⟩ F : Set ℕ) = (reflectedSemigroup F L D hF hD : Set ℕ)ᶜ

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hF : ∀ x ∈ ({0} : Finset ℕ), x < 1 := by simp
  have hD : 2 * 1 - 1 ≤ (1 : ℕ) := by decide
  have hactual := reflectedGapset_eq_complement hF hD
  have hbad := h hF hD
  have hmem : (2 : ℕ) ∈ reflectedGapset {0} 1 1 := by decide
  have hm : (2 : ℕ) ∈ (reflectedGapset {0} 1 1 : Set ℕ) := hmem
  rw [hactual, ← hbad] at hm
  exact Finset.notMem_empty 2 hm

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  exact ⟨⟨1, 1⟩, ∅, {0}, gap_dependence⟩

def evidence : Registration arena (type_of% @reflectedGapset_eq_complement) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reflectedGapset_eq_complement, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reflectedGapset_eq_complement) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer.Complement.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer.Complement.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p F => reflectedGapset F p.1 p.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Complement

namespace Depth

abbrev readoutSignature : Signature :=
  signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ L D => gapBoundary L D) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {F : Finset ℕ} {L D : ℕ} (_h0 : 0 ∈ F)
      (hF : ∀ x ∈ F, x < L) (hD : 2 * L - 1 ≤ D) (_hmissing : L - 1 ∉ F),
    IsLeast {x : ℕ | 0 < x ∧ x ∈ reflectedSemigroup F L D hF hD}
        (O.readout () L D) ∧
      IsLeast {c : ℕ | ∀ x, c ≤ x → x ∈ reflectedSemigroup F L D hF hD} (D + 2) ∧
      (D + 2 + gapBoundary L D - 1) / gapBoundary L D = 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible := (h (F := {0}) (L := 2) (D := 3) (by simp)
    (by simp) (by decide) (by decide)).1.1.1
  exact Nat.lt_irrefl 0 impossible

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  exact ⟨2, 3, 4, by change gapBoundary 2 3 ≠ gapBoundary 2 4; decide⟩

def evidence : Registration arena (type_of% @reflectedSemigroup_depth_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reflectedSemigroup_depth_two, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reflectedSemigroup_depth_two) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer.Depth.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer.Depth.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ L D => gapBoundary L D) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Depth

namespace Excess

abbrev readoutSignature : Signature :=
  signature ℕ (fun _ => Finset ℕ) (fun _ => ℤ)

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ n G => beta G n) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {F : Finset ℕ} {L n d : ℕ},
    (h0 : 0 ∈ F) → (hF : ∀ x ∈ F, x < L) → (hd : 1 ≤ d) → (hn : 1 ≤ n) →
    O.readout () n (reflectedGapset F L (L + (L + d) - 2)) =
      ((truncatedFringe F L n).card : ℤ) - ((F.card : ℤ) - 1) -
        ((d : ℤ) + 2 * ((F.card : ℤ) - 1)) * ((n : ℤ) - 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible := h (F := {0}) (L := 1) (n := 1) (d := 1)
    (by simp) (by simp) (by decide) (by decide)
  change (0 : ℤ) = 1 at impossible
  omega

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  exact ⟨2, ∅, {1}, by change beta ∅ 2 ≠ beta {1} 2; decide⟩

def evidence : Registration arena (type_of% @beta_reflectedGapset_construction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@beta_reflectedGapset_construction, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@beta_reflectedGapset_construction) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer.Excess.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer.Excess.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ n G => beta G n) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Excess

end
end Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer
