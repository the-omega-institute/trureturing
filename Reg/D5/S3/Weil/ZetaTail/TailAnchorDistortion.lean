import D5.S3.Weil.ZetaTail.TailAnchorDistortion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the cutoff in the error allowance while leaving the tail fixed. -/

namespace Reg.D5.S3.Weil.ZetaTail.TailAnchorDistortion

open _root_.D5.S3.Weil.ZetaTail.TailAnchorDistortion (referenceLaw_tail_anchor_bounds)
open _root_.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw)
open _root_.D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit MeasureTheory Set

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ h => h) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => Real.exp (-1)) (fun e => nomatch e)

private abbrev anchorArena : Arena where
  signature := signature
  Law O := ∀ (s : ℝ) (_hs : 2 < s) (S : Set ℝ) (_hS : ∀ᵐ x ∂referenceLaw, x ∈ S),
    ∀ᶠ H : ℝ in atTop,
      let F := fun x : ℝ => x / Real.log x ^ s
      let W := ∫ x in Ioi H, F x ∂referenceLaw
      let E := (5 / (Real.pi * firstLiMass)) * Real.log (O.readout () () H) ^ (1 - s)
      (∀ r : ℝ, W - E ≤ ∫ x in Ioi H, |F x - r| ∂referenceLaw) ∧
      ∃ v ∈ S ∩ Ioc H (4 * H),
        (∫ x in Ioi H, |F x - F v| ∂referenceLaw) ≤ W + E

private theorem reject_negative_allowance : ¬ anchorArena.Law rejected := by
  intro h
  obtain ⟨H, hH⟩ := (h 4 (by norm_num) univ (ae_of_all _ fun _ => mem_univ _)).exists
  let F := fun x : ℝ => x / Real.log x ^ (4 : ℝ)
  let W := ∫ x in Ioi H, F x ∂referenceLaw
  let E := (5 / (Real.pi * firstLiMass)) * Real.log (Real.exp (-1)) ^ (1 - (4 : ℝ))
  have hE : E < 0 := by
    dsimp [E]
    rw [Real.log_exp]
    have hr : (-1 : ℝ) ^ (1 - (4 : ℝ)) = -1 := by
      rw [show (1 - (4 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      norm_num
    rw [hr]
    exact mul_neg_of_pos_of_neg
      (div_pos (by norm_num) (mul_pos Real.pi_pos firstLiMass_pos)) (by norm_num)
  obtain ⟨lower, v, _, upper⟩ := hH
  have hlo : W - E ≤ ∫ x in Ioi H, |F x - F v| ∂referenceLaw := lower (F v)
  have hhi : (∫ x in Ioi H, |F x - F v| ∂referenceLaw) ≤ W + E := upper
  linarith

def anchorSource : Registration anchorArena (type_of% @referenceLaw_tail_anchor_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨referenceLaw_tail_anchor_bounds, rejected, reject_negative_allowance⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    anchorArena.Law actual rejected reject_negative_allowance
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def anchorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@referenceLaw_tail_anchor_bounds) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaTail.TailAnchorDistortion.referenceLaw_tail_anchor_bounds.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.TailAnchorDistortion.anchorSource
  realizationSource := none
  generated := false
  arena := .source ⟨anchorArena⟩
  objectArena := .source ⟨anchorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source anchorArena ⟨anchorSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ h => h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.TailAnchorDistortion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "body",
        "value", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaTail.TailAnchorDistortion
