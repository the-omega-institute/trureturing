import D5.S3.Combinatorics.LymRankThree.Construction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Information escape registrations for the balanced rank-three construction. -/

namespace Reg.D5.S3.Combinatorics.LymRankThree.Construction

open _root_.D5.S3.Combinatorics.LymRankThree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev weightSignature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def upperArena : Arena where
  signature := weightSignature
  Law R := ∀ {n : ℕ}, 2 ≤ n → R.readout () () n ≤ 1 / 2 + 3 / ((n : ℝ) - 1)

private def rejectedWeight : Realization weightSignature :=
  realize weightSignature (fun _ _ _ => 4) (fun e => nomatch e)

private theorem rejectedWeight_fails : ¬ upperArena.Law rejectedWeight := by
  intro h
  have hAtTwo := h (n := 2) (by decide)
  change (4 : ℝ) ≤ 1 / 2 + 3 / ((2 : ℝ) - 1) at hAtTwo
  norm_num at hAtTwo

private def upperFamily : Registration upperArena (type_of% @balancedFamily_lymWeight_le) where
  actual := realize weightSignature (fun _ _ n => lymWeight (balancedFamily n)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@balancedFamily_lymWeight_le, rejectedWeight, rejectedWeight_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    upperArena.Law _ rejectedWeight rejectedWeight_fails
  dependence := by
    intro _
    refine ⟨(), (0 : ℕ), (2 : ℕ), ?_⟩
    change lymWeight (balancedFamily 0) ≠ lymWeight (balancedFamily 2)
    have h0 : balancedFamily 0 = ∅ := by decide
    have h2 : balancedFamily 2 = {Finset.univ} := by decide
    rw [h0, h2]
    norm_num [lymWeight, balancedFamily_ground_card]

def upperRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@balancedFamily_lymWeight_le) (Realization weightSignature) Unit Unit where
  unitName := Lean.Name.str ``balancedFamily_lymWeight_le "__information_unit"
  realizationName := ``upperFamily
  realizationSource := none
  generated := false
  arena := .source ⟨upperArena⟩
  objectArena := .source ⟨upperArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source upperArena ⟨upperFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize weightSignature
    (fun _ _ n => lymWeight (balancedFamily n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.LymRankThree.Construction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev cardSignature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def cardArena : Arena where
  signature := cardSignature
  Law R := ∀ n : ℕ, R.readout () () n = n + 1

private def rejectedCard : Realization cardSignature :=
  realize cardSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedCard_fails : ¬ cardArena.Law rejectedCard := by
  intro h
  have hAtZero := h 0
  change (0 : ℕ) = 0 + 1 at hAtZero
  omega

private def cardFamily : Registration cardArena (type_of% balancedFamily_ground_card) where
  actual := realize cardSignature
    (fun _ _ n => Fintype.card (TripartiteVertex (n / 2) ((n + 1) / 2))) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨balancedFamily_ground_card, rejectedCard, rejectedCard_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    cardArena.Law _ rejectedCard rejectedCard_fails
  dependence := by
    intro _
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change Fintype.card (TripartiteVertex (0 / 2) ((0 + 1) / 2)) ≠
      Fintype.card (TripartiteVertex (1 / 2) ((1 + 1) / 2))
    rw [balancedFamily_ground_card 0, balancedFamily_ground_card 1]
    decide

def cardRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (balancedFamily_ground_card) (Realization cardSignature) Unit Unit where
  unitName := Lean.Name.str ``balancedFamily_ground_card "__information_unit"
  realizationName := ``cardFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cardArena⟩
  objectArena := .source ⟨cardArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source cardArena ⟨cardFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cardSignature
    (fun _ _ n => Fintype.card (TripartiteVertex (n / 2) ((n + 1) / 2))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.LymRankThree.Construction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.LymRankThree.Construction
