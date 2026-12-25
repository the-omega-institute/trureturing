import D5.S3.Combinatorics.Polycubes.FillShiftOnsetSearch
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Observations of the positive first stable width selected by the search. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FillShiftOnsetSearch

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
open _root_.D5.S3.Combinatorics.Polycubes.FamilyFillParity
open _root_.D5.S3.Combinatorics.Polycubes.FillShiftOnsetSearch
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev widthSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ × ℕ) (fun _ => ℕ)

private def firstWidth : Realization widthSignature :=
  realize widthSignature (fun _ _ result => result.1) (fun e => nomatch e)

private def zeroWidth : Realization widthSignature :=
  realize widthSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem width_depends : ObservationalDependence widthSignature firstWidth := by
  intro _
  refine ⟨(), (1, 0), (2, 0), ?_⟩
  change (1 : ℕ) ≠ 2
  decide

private abbrev rectangleArena : Arena where
  signature := widthSignature
  Law T := ∀ {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R),
    (bilateralAxes L R).card ≤ D →
    ∀ (M : Finset (Finset (Fin k))), M.Nonempty → M.card ≤ 4 →
    M ⊆ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet →
    (∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet,
      ∃ U ∈ M, U ⊆ S) →
    let K := 3 * (bilateralAxes L R).card * denominatorBound ((bilateralAxes L R).card + 1) + 1
    ∃ N : ℕ → ℕ, (∀ w > 0, AttainableBy L R w D (N w) ∧
      ∀ n, AttainableBy L R w D n → N w ≤ n) ∧
      let a := (N 5 : ℤ) - N 1
      let answer := onset (fun w => (N w : ℤ)) K 4 a
      0 < T.readout () () answer ∧ answer.2 ≤ Nat.clog 2 K ∧
      ∀ B > 0, answer.1 ≤ B ↔ ∀ w ≥ B, (N (w + 4) : ℤ) = N w + a

private theorem zero_rectangle_rejected : ¬ rectangleArena.Law zeroWidth := by
  intro h
  let L : Fin 0 → ℕ := Fin.elim0
  let e : Fin 0 ≃ Axis L L :=
    { toFun := Fin.elim0
      invFun := fun i => i.val
      left_inv := fun i => Fin.elim0 i
      right_inv := fun i => Fin.elim0 i.val }
  obtain ⟨N, _, hp, _⟩ := h L L 0 e (by decide) {∅}
    (by decide) (by decide) (by decide) (by decide)
  exact (Nat.lt_irrefl 0) hp

def rectangleFamily : Registration rectangleArena (type_of% @rectangle_four_onset) where
  actual := firstWidth
  bridge := Iff.rfl
  variation := ⟨@rectangle_four_onset, zeroWidth, zero_rectangle_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ zero_rectangle_rejected
  dependence := width_depends

def rectangleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rectangle_four_onset) (Realization widthSignature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.FillShiftOnsetSearch.rectangle_four_onset "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FillShiftOnsetSearch.rectangleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rectangleArena⟩
  objectArena := .source ⟨rectangleArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source rectangleArena ⟨rectangleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize widthSignature (fun _ _ result => result.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FillShiftOnsetSearch
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev starArena : Arena where
  signature := widthSignature
  Law T := T.readout () () (onset (fun w => (tickFormula 3 w : ℤ)) 33 4 21) = 1

private theorem zero_star_rejected : ¬ starArena.Law zeroWidth := by
  intro h
  change (0 : ℕ) = 1 at h
  exact Nat.zero_ne_one h

def starFamily : Registration starArena (type_of% @star_and_triple_onset) where
  actual := firstWidth
  bridge := Iff.rfl
  variation := ⟨star_and_triple_onset, zeroWidth, zero_star_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ zero_star_rejected
  dependence := width_depends

def starRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    star_and_triple_onset (Realization widthSignature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.FillShiftOnsetSearch.star_and_triple_onset "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FillShiftOnsetSearch.starFamily
  realizationSource := none
  generated := false
  arena := .source ⟨starArena⟩
  objectArena := .source ⟨starArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source starArena ⟨starFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize widthSignature (fun _ _ result => result.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FillShiftOnsetSearch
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


end Reg.D5.S3.Combinatorics.Polycubes.FillShiftOnsetSearch
