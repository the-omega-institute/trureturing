import D5.S3.Weil.ZetaTail.TailSubcriticalJointSites
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the tolerance multiplying the absolute readout bound. -/

namespace Reg.D5.S3.Weil.ZetaTail.TailSubcriticalJointSites

open _root_.D5.S3.Weil.ZetaTail.TailSubcriticalJointSites (referenceLaw_tail_subcritical_sites_joint_iff)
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
  Law O := ∀ (S : Set ℝ) (_hS : ∀ᵐ x ∂referenceLaw, x ∈ S) {κ a B : ℝ}
    (_hκ₀ : 1/4 < κ) (_hκ₁ : κ < 1/3) (_ha : 0 < a) (_hB : 0 < B) (n : ℝ → ℕ),
    (∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      let H := Real.exp (κ*L)
      let F := fun x : ℝ => x/Real.log x^(3:ℝ)
      let w := fun u : ℝ => a * Real.sqrt (1 + B^2 * u⁻¹ ^ 2)
      ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
        (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧ sites.card ≤ n L ∧
        (∫ x in Ioi H, |F x - F (Q x)| ∂referenceLaw) ≤ (O.readout () () δ)/L^2 ∧
        (∫ x in Ioi H, |w x - w (Q x)| / max (w x) (w (Q x)) ∂referenceLaw) ≤
          δ*Real.exp (-L)/L) ↔
      Tendsto (fun L => (n L:ℝ)/(Real.exp ((1-3*κ)*L)*L^2)) atTop atTop

private theorem reversed_tolerance_impossible : ¬ toleranceArena.Law reversed := by
  intro h
  let κ : ℝ := 3/10
  let D := fun L : ℝ => Real.exp ((1-3*κ)*L)*L^2
  let n := fun L : ℝ => ⌈L*D L⌉₊
  have hn : Tendsto (fun L => (n L:ℝ)/D L) atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (1:ℝ)] with L hc hL
    exact hc.trans ((le_div_iff₀ (by dsimp [D]; positivity)).mpr (Nat.le_ceil _))
  have h := (h univ (ae_of_all _ (fun _ => mem_univ _)) (κ := κ) (a := 1) (B := 1)
    (by norm_num [κ]) (by norm_num [κ]) (by norm_num) (by norm_num) n).2 hn 1 (by norm_num)
  obtain ⟨L, hL, h1⟩ := (h.and (eventually_ge_atTop (1:ℝ))).exists
  obtain ⟨Q, _, _, _, _, _, hread, _⟩ := hL
  have hnonneg : 0 ≤ ∫ x in Ioi (Real.exp (κ*L)),
      |x/Real.log x^(3:ℝ) - Q x/Real.log (Q x)^(3:ℝ)| ∂referenceLaw :=
    integral_nonneg fun _ => abs_nonneg _
  exact (not_le_of_gt (div_neg_of_neg_of_pos (by norm_num : -(1:ℝ)<0)
    (sq_pos_of_pos (zero_lt_one.trans_le h1)))) (hnonneg.trans hread)

def toleranceSource : Registration toleranceArena
    (type_of% @referenceLaw_tail_subcritical_sites_joint_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨referenceLaw_tail_subcritical_sites_joint_iff, reversed, reversed_tolerance_impossible⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    toleranceArena.Law actual reversed reversed_tolerance_impossible
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def toleranceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@referenceLaw_tail_subcritical_sites_joint_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.ZetaTail.TailSubcriticalJointSites.referenceLaw_tail_subcritical_sites_joint_iff.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.TailSubcriticalJointSites.toleranceSource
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
    owner := `D5.S3.Weil.ZetaTail.TailSubcriticalJointSites
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "body", "body", "fn", "arg", "body", "body",
        "body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaTail.TailSubcriticalJointSites
