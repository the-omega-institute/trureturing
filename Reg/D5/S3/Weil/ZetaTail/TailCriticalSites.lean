import D5.S3.Weil.ZetaTail.TailCriticalSites
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the target logarithmic height in the critical grid's site allowance. -/

namespace Reg.D5.S3.Weil.ZetaTail.TailCriticalSites

open _root_.D5.S3.Weil.ZetaTail.TailCriticalSites (referenceLaw_tail_critical_sites_upper)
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
  Law O := ∃ C : ℝ, 0 < C ∧ ∀ (S : Set ℝ), (∀ᵐ x ∂referenceLaw, x ∈ S) →
    ∀ᶠ H : ℝ in atTop,
      ∀ Y : ℝ, Real.log H ≤ Y →
        let F := fun x : ℝ => x / Real.log x ^ (3 : ℝ)
        let J := ⌈Real.log (Y / Real.log H) / Real.log 2⌉₊
        ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
          (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧
          (sites.card : ℝ) ≤ C * (O.readout () () Y) * ((J : ℝ) + 1)^2 + 1 ∧
          (∫ x in Ioi H, |F x - F (Q x)| ∂referenceLaw) ≤ C / Y

private theorem reversed_budget_impossible : ¬ siteBudgetArena.Law reversed := by
  intro h
  obtain ⟨C, hC, hlaw⟩ := h
  obtain ⟨H, hH⟩ := (hlaw Set.univ (ae_of_all _ fun _ => Set.mem_univ _)).exists
  let Y := max (Real.log H) (2 / C)
  let J := ⌈Real.log (Y / Real.log H) / Real.log 2⌉₊
  obtain ⟨Q, sites, _, _, _, hcard, _⟩ := hH Y (le_max_left _ _)
  change (sites.card : ℝ) ≤ C * (-Y) * ((J : ℝ) + 1)^2 + 1 at hcard
  have hCY : 2 ≤ C * Y := by
    rw [mul_comm]
    exact (div_le_iff₀ hC).mp (le_max_right _ _)
  have hJ : 1 ≤ ((J : ℝ) + 1)^2 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) J])
  have hbound : C * Y ≤ C * Y * ((J : ℝ) + 1)^2 :=
    le_mul_of_one_le_right (by linarith) hJ
  simp only [mul_neg, neg_mul] at hcard
  linarith [Nat.cast_nonneg (α := ℝ) sites.card]

def siteBudgetSource : Registration siteBudgetArena
    (type_of% @referenceLaw_tail_critical_sites_upper) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨referenceLaw_tail_critical_sites_upper, reversed, reversed_budget_impossible⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    siteBudgetArena.Law actual reversed reversed_budget_impossible
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def siteBudgetAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@referenceLaw_tail_critical_sites_upper) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaTail.TailCriticalSites.referenceLaw_tail_critical_sites_upper.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.TailCriticalSites.siteBudgetSource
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
    owner := `D5.S3.Weil.ZetaTail.TailCriticalSites
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "fn", "arg", "body", "body",
        "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg",
        "arg", "fn", "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaTail.TailCriticalSites
