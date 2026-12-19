import D5.S3.Weil.ZetaTail.TailAdaptiveSites
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the target logarithmic height in the site allowance. -/

namespace Reg.D5.S3.Weil.ZetaTail.TailAdaptiveSites

open _root_.D5.S3.Weil.ZetaTail.TailAdaptiveSites (referenceLaw_tail_adaptive_sites_upper)
open _root_.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit MeasureTheory Set

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

private def reversed : Realization signature :=
  realize signature (fun _ _ y => -y) (fun e => nomatch e)

private abbrev siteBudgetArena : Arena where
  signature := signature
  Law O := ∀ (s : ℝ) (_hs : 2 < s) (_hs3 : s < 3),
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set ℝ), (∀ᵐ x ∂referenceLaw, x ∈ S) →
      ∀ᶠ H : ℝ in atTop,
        ∀ (Y θ : ℝ), Real.log H ≤ Y → 0 < θ → θ ≤ 1 →
          let F := fun x : ℝ => x / Real.log x ^ s
          ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
            (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧
            (sites.card : ℝ) ≤ C * (O.readout () () Y) / θ + 1 ∧
            (∫ x in Ioi H, |F x - F (Q x)| ∂referenceLaw) ≤ C * (1 + θ) * Y ^ (2 - s)

private theorem reversed_budget_impossible : ¬ siteBudgetArena.Law reversed := by
  intro h
  obtain ⟨C, hC, hlaw⟩ := h (5 / 2) (by norm_num) (by norm_num)
  obtain ⟨H, hH⟩ := (hlaw Set.univ (ae_of_all _ fun _ => Set.mem_univ _)).exists
  let Y := max (Real.log H) (2 / C)
  obtain ⟨Q, sites, _, _, _, hcard, _⟩ :=
    hH Y 1 (le_max_left _ _) (by norm_num) le_rfl
  change (sites.card : ℝ) ≤ C * (-Y) / 1 + 1 at hcard
  have hCY : 2 ≤ C * Y := by
    rw [mul_comm]
    exact (div_le_iff₀ hC).mp (le_max_right _ _)
  simp only [div_one, mul_neg] at hcard
  linarith [Nat.cast_nonneg (α := ℝ) sites.card]

def siteBudgetSource : Registration siteBudgetArena
    (type_of% @referenceLaw_tail_adaptive_sites_upper) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨referenceLaw_tail_adaptive_sites_upper, reversed, reversed_budget_impossible⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    siteBudgetArena.Law actual reversed reversed_budget_impossible
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def siteBudgetAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@referenceLaw_tail_adaptive_sites_upper) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaTail.TailAdaptiveSites.referenceLaw_tail_adaptive_sites_upper.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.TailAdaptiveSites.siteBudgetSource
  realizationSource := none
  generated := false
  arena := .source ⟨siteBudgetArena⟩
  objectArena := .source ⟨siteBudgetArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source siteBudgetArena ⟨siteBudgetSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.TailAdaptiveSites
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "body", "fn", "arg",
        "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "arg", "arg", "arg", "fn", "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaTail.TailAdaptiveSites
