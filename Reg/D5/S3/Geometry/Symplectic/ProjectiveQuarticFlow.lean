import D5.S3.Geometry.Symplectic.ProjectiveQuarticFlow
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Registration of the radial velocity in the exact projective flow law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Symplectic.ProjectiveQuarticFlow

open _root_.D5.S3.Geometry.Symplectic.ProjectiveQuarticFlow
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Set Filter MeasureTheory

noncomputable section

private abbrev signature : Signature.{0,0,0,0,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature Problem (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p t => radialVelocity p t) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena.{0,0,0,0,0} where
  signature := signature
  Law R :=
    ∀ p : Problem,
      let observe := R.readout () p
      0 < p.gamma → 0 < p.kappa → (∀ t, 0 < p.R t) →
      normalizedFlow p → (∀ t, chart p t = 0) →
      (∀ t, mixed p (x p t) (y p t) 1 (slope p t) ≤
        -p.kappa*transverseSquare p t) →
      (∀ t, p.pureFirst.value (x p t) (y p t) ≤ 0) →
      (∀ t, HasDerivAt (x p) (chartY p t-x p t*chartSlope p t) t ∧
        HasDerivAt (y p) (-chartX p t-y p t*chartSlope p t) t ∧
        HasDerivAt p.R (observe t) t ∧
        HasDerivAt (slope p) (slopeVelocity p t) t) ∧
      (∀ t, slopeVelocity p t ≤ -2*p.kappa*transverseSquare p t ∧
        (slopeVelocity p t < 0 ↔ x p t ≠ 0 ∨ y p t ≠ 0)) ∧
      (∀ a b, a ≤ b → 2*p.kappa*(∫ t in a..b, transverseSquare p t) ≤
        slope p a-slope p b) ∧
      ((∃ B, ∀ t ≥ 0, B ≤ slope p t) →
        (∃ C, ∀ t ≥ 0, ‖deriv (transverseSquare p) t‖ ≤ C) →
        Tendsto (transverseSquare p) atTop (nhds 0))

-- A pure characteristic ray of H = R³P, with varying radial velocity.
private abbrev sample : Problem where
  pureFirst := ⟨0,0,0,0,0⟩
  pureSecond := ⟨0,1,0,0,0⟩
  mixedXX := ⟨0,0,0⟩
  mixedXY := ⟨0,0,0⟩
  mixedYY := ⟨0,0,0⟩
  gamma := 1
  kappa := 1
  A := fun _ => 0
  W := fun _ => 0
  R := Real.exp
  P := fun _ => 0

private theorem sample_hamiltonian (a w r s : ℝ) :
    hamiltonian sample a w r s = r^3*s := by
  simp [hamiltonian,mixed,Quartic.value,Quadratic.value]

private theorem sample_flow : normalizedFlow sample := by
  intro t
  simp only [sample_hamiltonian]
  change HasDerivAt (fun _ : ℝ => (0 : ℝ))
    (1*deriv (fun _ : ℝ => Real.exp t^3*0) 0 / (1*Real.exp t^2)) t ∧
    HasDerivAt (fun _ : ℝ => (0 : ℝ))
    (-1*deriv (fun _ : ℝ => Real.exp t^3*0) 0 / (1*Real.exp t^2)) t ∧
    HasDerivAt Real.exp
    (1*deriv (fun s : ℝ => Real.exp t^3*s) 0 / (1*Real.exp t^2)) t ∧
    HasDerivAt (fun _ : ℝ => (0 : ℝ))
    (-1*deriv (fun r : ℝ => r^3*0) (Real.exp t) / (1*Real.exp t^2)) t
  have h := ((hasDerivAt_id (0:ℝ)).const_mul (Real.exp t^3)).deriv
  simp only [id_eq, mul_one] at h
  rw [h]
  have he : Real.exp t^3 / Real.exp t^2 = Real.exp t := by
    field_simp [Real.exp_ne_zero]
  simp [he, Real.hasDerivAt_exp, hasDerivAt_const]

private theorem sample_chart (t : ℝ) : chart sample t = 0 := by
  simp [chart, sample_hamiltonian, _root_.D5.S3.Geometry.Symplectic.ProjectiveQuarticFlow.slope, sample]

private theorem sample_mix (t : ℝ) :
    mixed sample (x sample t) (y sample t) 1 (slope sample t) ≤
      -sample.kappa*transverseSquare sample t := by
  simp [mixed,sample,Quadratic.value,x,y,transverseSquare]

private theorem sample_pure (t : ℝ) :
    sample.pureFirst.value (x sample t) (y sample t) ≤ 0 := by
  simp [sample,Quartic.value]

private theorem sample_readout (t : ℝ) : radialVelocity sample t = Real.exp t := by
  simp [radialVelocity,chartSlope,gradP,sample,Quartic.dy,Quadratic.dy]

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hb := h sample (by norm_num [sample]) (by norm_num [sample])
    Real.exp_pos sample_flow sample_chart sample_mix sample_pure
  have hzero := (hb.1 0).2.2.1
  change HasDerivAt Real.exp 0 0 at hzero
  have hreal := Real.hasDerivAt_exp 0
  have he := hzero.unique hreal
  norm_num at he

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨sample,0,1,?_⟩
  change radialVelocity sample 0 ≠ radialVelocity sample 1
  rw [sample_readout,sample_readout,Real.exp_zero]
  exact ne_of_lt (by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show (0:ℝ) < 1 by norm_num))

def source : Registration arena (type_of% @projective_flow_lyapunov) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@projective_flow_lyapunov, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projective_flow_lyapunov) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Symplectic.ProjectiveQuarticFlow.projective_flow_lyapunov.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Symplectic.ProjectiveQuarticFlow.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t => radialVelocity p t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Symplectic.ProjectiveQuarticFlow
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Symplectic.ProjectiveQuarticFlow
