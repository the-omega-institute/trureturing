import D5.S3.Weil.ZetaTail.TailFiniteSites
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the cutoff in the grid error allowance. -/

namespace Reg.D5.S3.Weil.ZetaTail.TailFiniteSites

open _root_.D5.S3.Weil.ZetaTail.TailFiniteSites (referenceLaw_tail_finite_sites_lower)
open _root_.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit MeasureTheory Set

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ h => h) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => Real.exp (-1)) (fun e => nomatch e)

private abbrev gridArena : Arena where
  signature := signature
  Law O := ∀ (s : ℝ) (_hs : 2 < s),
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ (Γ : Finset ℝ) (hne : Γ.Nonempty),
      let F := fun x : ℝ => x / Real.log x ^ s
      (∫ x in Ioi H, F x ∂referenceLaw) -
          C * Γ.card * Real.log (O.readout () () H) ^ (1 - s) ≤
        ∫ x in Ioi H, Γ.inf' hne (fun r => |F x - r|) ∂referenceLaw

private theorem reject_negative_allowance : ¬ gridArena.Law rejected := by
  intro h
  obtain ⟨C, hC, hlaw⟩ := h 4 (by norm_num)
  have hlarge := hlaw.and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨H, hH, hcut⟩ := hlarge.exists
  let F := fun x : ℝ => x / Real.log x ^ (4 : ℝ)
  have horiginal : (∫ x in Ioi H, |F x| ∂referenceLaw) =
      ∫ x in Ioi H, F x ∂referenceLaw := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := referenceLaw) (s := Ioi H) measurableSet_Ioi]
      with x hx
    have hx1 := hcut.trans hx
    exact abs_of_nonneg (div_nonneg (zero_lt_one.trans hx1).le
      (Real.rpow_nonneg (Real.log_pos hx1).le _))
  have hb := hH ({0} : Finset ℝ) (by simp)
  change (∫ x in Ioi H, F x ∂referenceLaw) -
      C * (({0} : Finset ℝ).card : ℝ) * Real.log (Real.exp (-1)) ^ (1 - (4 : ℝ)) ≤
      ∫ x in Ioi H, ({0} : Finset ℝ).inf' (by simp) (fun r => |F x - r|) ∂referenceLaw
    at hb
  have hr : (-1 : ℝ) ^ (1 - (4 : ℝ)) = -1 := by
    rw [show (1 - (4 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  simp only [Finset.card_singleton, Nat.cast_one, mul_one, Real.log_exp, hr,
    Finset.inf'_singleton, sub_zero, horiginal] at hb
  linarith

def gridSource : Registration gridArena (type_of% @referenceLaw_tail_finite_sites_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨referenceLaw_tail_finite_sites_lower, rejected, reject_negative_allowance⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    gridArena.Law actual rejected reject_negative_allowance
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def gridAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@referenceLaw_tail_finite_sites_lower) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaTail.TailFiniteSites.referenceLaw_tail_finite_sites_lower.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.TailFiniteSites.gridSource
  realizationSource := none
  generated := false
  arena := .source ⟨gridArena⟩
  objectArena := .source ⟨gridArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gridArena ⟨gridSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ h => h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.TailFiniteSites
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "fn", "arg", "body", "body", "body",
        "body", "fn", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaTail.TailFiniteSites
