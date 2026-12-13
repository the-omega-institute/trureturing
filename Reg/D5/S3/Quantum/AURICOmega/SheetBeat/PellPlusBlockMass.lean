import D5.S3.Quantum.AURICOmega.SheetBeat.PellPlusBlockMass
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option warningAsError true

namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellPlusBlockMass

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

/-- The coordinates are retention, the retained coefficient, and plus-block purity.
The observation varies the minus-block purity at fixed coordinates. -/
private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℝ, Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p minusPurity =>
    let plusSquareTrace := ((1 + p.1 * p.2.1) / 2) ^ 2 * p.2.2
    let minusSquareTrace := ((1 - p.1 * p.2.1) / 2) ^ 2 * minusPurity
    plusSquareTrace / (plusSquareTrace + minusSquareTrace)) (fun a => nomatch a)

/-- The intervention normalizes using only the squared trace of the plus block. -/
private def plusOnly : Realization signature :=
  realize signature (fun _ p _ =>
    let plusSquareTrace := ((1 + p.1 * p.2.1) / 2) ^ 2 * p.2.2
    plusSquareTrace / plusSquareTrace) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {c z plusPurity minusPurity : ℝ},
    0 ≤ c → c < 1 → z ≤ 1 → 0 ≤ plusPurity → plusPurity ≤ 1 → 1 / 2 ≤ minusPurity →
    let _plusSquareTrace := ((1 + c * z) / 2) ^ 2 * plusPurity
    let _minusSquareTrace := ((1 - c * z) / 2) ^ 2 * minusPurity
    let mass := R.readout () ⟨c, ⟨z, plusPurity⟩⟩ minusPurity
    let bound := 2 * (1 + c * z) ^ 2 / (2 * (1 + c * z) ^ 2 + (1 - c * z) ^ 2)
    mass ≤ bound ∧ mass ^ 2 ≤ bound ^ 2

private theorem plusOnlyFails : ¬ arena.Law plusOnly := by
  intro h
  have bad := h (c := 1/2) (z := 1) (plusPurity := 1) (minusPurity := 1/2)
    (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl le_rfl
  have hMass := bad.1
  norm_num [plusOnly, realize] at hMass

private theorem actualDepends : ObservationalDependence signature actual := by
  intro _
  have hHalf : actual.readout () ⟨1/2, ⟨1, 1⟩⟩ (1/2) = 18/19 := by
    norm_num [actual, realize]
  have hOne : actual.readout () ⟨1/2, ⟨1, 1⟩⟩ 1 = 9/10 := by
    norm_num [actual, realize]
  refine ⟨⟨1/2, ⟨1, 1⟩⟩, 1/2, 1, ?_⟩
  rw [hHalf, hOne]
  norm_num

def sourceRegistration : Registration arena (type_of% (@plusBlockMassAfterSquare_bounds)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@plusBlockMassAfterSquare_bounds, plusOnly, plusOnlyFails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ plusOnlyFails
  dependence := actualDepends

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@plusBlockMassAfterSquare_bounds) (Realization signature) Unit Unit where
  unitName := .str ``sourceRegistration "unit"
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
  readout := some (realize signature (fun _ p minusPurity =>
    let plusSquareTrace := ((1 + p.1 * p.2.1) / 2) ^ 2 * p.2.2
    let minusSquareTrace := ((1 - p.1 * p.2.1) / 2) ^ 2 * minusPurity
    plusSquareTrace / (plusSquareTrace + minusSquareTrace)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellPlusBlockMass
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellPlusBlockMass
