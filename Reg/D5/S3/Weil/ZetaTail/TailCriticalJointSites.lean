import D5.S3.Weil.ZetaTail.TailCriticalJointSites
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the tolerance multiplying the normalized absolute readout error. -/

namespace Reg.D5.S3.Weil.ZetaTail.TailCriticalJointSites

open _root_.D5.S3.Weil.ZetaTail.TailCriticalJointSites (referenceLaw_tail_critical_sites_joint)
open _root_.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit MeasureTheory Set

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ δ => δ) (fun e => nomatch e)

private def reversed : Realization signature :=
  realize signature (fun _ _ δ => -δ) (fun e => nomatch e)

private abbrev toleranceArena : Arena where
  signature := signature
  Law O := ∀ (S : Set ℝ) (_hS : ∀ᵐ x ∂referenceLaw, x ∈ S) (n : ℝ → ℕ)
    (_hn : Tendsto (fun L => (n L : ℝ)/(L^2*(Real.log L)^2)) atTop atTop)
    {a B : ℝ} (_ha : 0 < a),
    ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      let H := Real.exp (L/3)
      let F := fun u => u / Real.log u ^ (3 : ℝ)
      let w := fun u : ℝ => a * Real.sqrt (1 + B^2 * u⁻¹ ^ 2)
      ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
        (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧
        sites.card ≤ n L ∧
        (∫ u in Ioi H, |F u - F (Q u)| ∂referenceLaw) ≤ (O.readout () () δ)/L^2 ∧
        (∫ u in Ioi H, |w u - w (Q u)| / max (w u) (w (Q u)) ∂referenceLaw) ≤
          δ*Real.exp (-L)/L

private theorem reversed_tolerance_impossible : ¬ toleranceArena.Law reversed := by
  intro h
  let n : ℝ → ℕ := fun L => ⌈L * (L^2 * (Real.log L)^2)⌉₊
  have hn : Tendsto (fun L => (n L : ℝ)/(L^2*(Real.log L)^2)) atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (1:ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with L hc hL hlog
    have hDen : 0 < L^2 * (Real.log L)^2 :=
      mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))
    exact hc.trans ((le_div_iff₀ hDen).mpr (Nat.le_ceil _))
  have htail := h Set.univ (ae_of_all _ fun _ => mem_univ _) n hn
    (a := 1) (B := 0) (by norm_num) 1 (by norm_num)
  obtain ⟨L, hL, hL1⟩ := (htail.and (eventually_ge_atTop (1:ℝ))).exists
  obtain ⟨Q, sites, _, _, _, _, hread, _⟩ := hL
  have hnonneg : 0 ≤ ∫ u in Ioi (Real.exp (L/3)),
      |u / Real.log u ^ (3 : ℝ) - Q u / Real.log (Q u) ^ (3 : ℝ)| ∂referenceLaw :=
    integral_nonneg fun _ => abs_nonneg _
  change (∫ u in Ioi (Real.exp (L/3)),
      |u / Real.log u ^ (3 : ℝ) - Q u / Real.log (Q u) ^ (3 : ℝ)| ∂referenceLaw) ≤
    (-1 : ℝ)/L^2 at hread
  exact (not_le_of_gt (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (by linarith))))
    (hnonneg.trans hread)

def toleranceSource : Registration toleranceArena
    (type_of% @referenceLaw_tail_critical_sites_joint) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨referenceLaw_tail_critical_sites_joint, reversed, reversed_tolerance_impossible⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    toleranceArena.Law actual reversed reversed_tolerance_impossible
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def toleranceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@referenceLaw_tail_critical_sites_joint) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.ZetaTail.TailCriticalJointSites.referenceLaw_tail_critical_sites_joint.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.TailCriticalJointSites.toleranceSource
  realizationSource := none
  generated := false
  arena := .source ⟨toleranceArena⟩
  objectArena := .source ⟨toleranceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source toleranceArena ⟨toleranceSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ δ => δ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.TailCriticalJointSites
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaTail.TailCriticalJointSites
