import D5.S3.Weil.ZetaTail.TailCriticalSitesLower
import D5.S3.Weil.ZetaTail.TailCriticalSites
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The height scale in the distortion floor must vary with the cutoff. -/

namespace Reg.D5.S3.Weil.ZetaTail.TailCriticalSitesLower

open _root_.D5.S3.Weil.ZetaTail.TailCriticalSitesLower (referenceLaw_tail_critical_sites_lower)
open _root_.D5.S3.Weil.ZetaTail.TailCriticalSites (referenceLaw_tail_critical_sites_upper)
open _root_.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit MeasureTheory Set

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ L => L) (fun e => nomatch e)

private def fixed : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev floorArena : Arena where
  signature := signature
  Law O := ∀ (κ K : ℝ) (_hκ : 0 < κ) (_hK : 0 < K),
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (sites : Finset ℝ) (Q : ℝ → ℝ), Measurable Q →
      (sites.card : ℝ) ≤ K*L^2*(Real.log L)^2 →
      (∀ v ∈ sites, v ∈ Ioi (Real.exp (κ*L))) → (∀ x, Q x ∈ sites) →
      C/(O.readout () () L)^2 ≤
        ∫ x in Ioi (Real.exp (κ*L)),
          |x/Real.log x^(3:ℝ) - Q x/Real.log (Q x)^(3:ℝ)| ∂referenceLaw

private theorem fixed_floor_impossible : ¬ floorArena.Law fixed := by
  intro h
  obtain ⟨C, hC, hLb⟩ := h 1 1 (by norm_num) (by norm_num)
  obtain ⟨A, hA, hUb⟩ := referenceLaw_tail_critical_sites_upper
  have hup := Real.tendsto_exp_atTop.eventually (hUb Set.univ (ae_of_all _ fun _ => mem_univ _))
  have hex : ∀ᶠ L : ℝ in atTop,
      _ := hLb.and (hup.and ((eventually_ge_atTop (Real.exp 1)).and
        ((eventually_ge_atTop (A+2)).and (eventually_ge_atTop (2*A/C)))))
  obtain ⟨L, hLw, hUp, hL1, hLA, hLC⟩ := hex.exists
  have hL0 : 0 < L := (Real.exp_pos 1).trans_le hL1
  have hlog : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL1
  dsimp only [Function.comp_apply] at hUp
  obtain ⟨Q, sites, hQm, hQ, hsites, hcard, herror⟩ :=
    hUp L (by rw [Real.log_exp])
  have hJ : ⌈Real.log (L/Real.log (Real.exp L))/Real.log 2⌉₊ = 0 := by
    rw [Real.log_exp,div_self hL0.ne']
    simp
  simp only [hJ, Nat.cast_zero, zero_add, one_pow, mul_one] at hcard
  have hlog2 : 1 ≤ (Real.log L)^2 := one_le_pow₀ hlog
  have hallow : (sites.card : ℝ) ≤ 1*L^2*(Real.log L)^2 := by
    have hA2 : A*L+1 ≤ L^2 := by nlinarith [mul_le_mul_of_nonneg_right hLA hL0.le]
    simpa using hcard.trans (hA2.trans (le_mul_of_one_le_right (sq_nonneg _) hlog2))
  have hall : ∀ v ∈ sites, v ∈ Ioi (Real.exp (1*L)) := by
    intro v hv
    simpa only [one_mul] using (hsites v hv).2
  have hh := hLw sites Q hQm hallow hall hQ
  change C/(1:ℝ)^2 ≤
    ∫ x in Ioi (Real.exp (1*L)),
      |x/Real.log x^(3:ℝ) - Q x/Real.log (Q x)^(3:ℝ)| ∂referenceLaw at hh
  simp only [one_pow,div_one,one_mul] at hh
  have h2 : 2*A ≤ C*L := by
    rw [mul_comm C L]
    exact (div_le_iff₀ hC).mp hLC
  have h3 := (le_div_iff₀ hL0).mp (hh.trans herror)
  linarith

def floorSource : Registration floorArena
    (type_of% @referenceLaw_tail_critical_sites_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨referenceLaw_tail_critical_sites_lower, fixed, fixed_floor_impossible⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    floorArena.Law actual fixed fixed_floor_impossible
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def floorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@referenceLaw_tail_critical_sites_lower) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.ZetaTail.TailCriticalSitesLower.referenceLaw_tail_critical_sites_lower.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.TailCriticalSitesLower.floorSource
  realizationSource := none
  generated := false
  arena := .source ⟨floorArena⟩
  objectArena := .source ⟨floorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source floorArena ⟨floorSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ L => L) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.TailCriticalSitesLower
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "fn", "arg",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaTail.TailCriticalSitesLower
