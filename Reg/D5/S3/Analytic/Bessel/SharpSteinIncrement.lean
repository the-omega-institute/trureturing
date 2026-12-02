import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Bessel.SharpSteinIncrement
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout
import Batteries.Tactic.OpenPrivate

open _root_.D5.Analytic.Bessel.SharpSteinIncrement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit
open scoped Topology

open private mass factor steinAtSucc envelope mass_pos from D5.S3.Analytic.Bessel.SharpSteinIncrement

namespace Reg.D5.S3.Analytic.Bessel.SharpSteinIncrement
noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ) (fun _ => ℝ)

/-- Observe the scaled sharp factor as a real function of the parameter at each order. -/
def actual : Realization signature :=
  realize signature (fun _ k ν => ν * factor k ν) (fun e => nomatch e)

def zeroProfile : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- The finite-parameter factor and maximizing index and the limiting law
of the observed correction profile. -/
def arena : Arena where
  signature := signature
  Law R :=
    (∀ (k : ℕ) (ν : ℝ), 0 < ν →
      let p := mass k ν
      let sharp := factor k ν
      (∀ j : ℕ, 0 < j →
        IsGreatest (Set.range fun A : Set ℕ =>
          |steinAtSucc p ν A j - steinAtSucc p ν A (j - 1)|) (envelope k p ν j) ∧
        envelope k p ν j ≤ sharp ∧ (envelope k p ν j = sharp ↔ j = 1)) ∧
      IsGreatest {x : ℝ | ∃ (A : Set ℕ) (j : ℕ), 0 < j ∧
        x = |steinAtSucc p ν A j - steinAtSucc p ν A (j - 1)|} sharp ∧
      p 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 1 + ν)) ∧
    ∀ k : ℕ, Tendsto (fun ν : ℝ => R.readout () k ν) atTop (𝓝 1)

private theorem zeroProfile_fails : ¬ arena.Law zeroProfile := by
  intro h
  have hlim : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 1) := h.2 0
  have heq : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at heq

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  let m := mass 0 1 0
  have hm : 0 < m := mass_pos 0 zero_lt_one 0
  let ν := m⁻¹ + 1
  have hν : 0 < ν := by dsimp [ν]; positivity
  refine ⟨0, 1, ν, ?_⟩
  have hbound : mass 0 ν 0 ≤ 1 / (1 + ν) := by
    simpa using (result.1 0 ν hν).2.2
  have hlt : 1 / (1 + ν) < m := by
    apply (div_lt_iff₀ (show 0 < 1 + ν by positivity)).2
    have hi := mul_inv_cancel₀ hm.ne'
    dsimp [ν]
    nlinarith only [hm, hi]
  have hscaled (t : ℝ) (ht : 0 < t) : t * factor 0 t = 1 - mass 0 t 0 := by
    unfold factor
    field_simp [ht.ne']
  change (1 : ℝ) * factor 0 1 ≠ ν * factor 0 ν
  rw [hscaled 1 zero_lt_one, hscaled ν hν]
  exact ne_of_lt (sub_lt_sub_left (hbound.trans_lt hlt) 1)

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, zeroProfile, zeroProfile_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroProfile zeroProfile_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Bessel.SharpSteinIncrement.auditUnit
  realizationName := `Reg.D5.S3.Analytic.Bessel.SharpSteinIncrement.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k ν => ν * factor k ν) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Bessel.SharpSteinIncrement
    definition := some {
      owner := `D5.S3.Analytic.Bessel.SharpSteinIncrement
      name := `D5.Analytic.Bessel.SharpSteinIncrement.claim
      path := #[] }
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "body", "fn", "fn", "arg", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Bessel.SharpSteinIncrement
