import D5.S3.Geometry.Lorentz.CenteredMasslessCFL
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Reg.Support.SingleDependentReadout

open D5.S3.Geometry.Lorentz.CenteredMasslessCFL
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Lorentz.CenteredMasslessCFL

private abbrev Space := Fin 3 → ℝ
private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ t => Real.sin t) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ t => t) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (weight : Fin 3 → ℝ), (∀ i, 0 < weight i) → (∑ i, weight i) < 1 →
    ∀ (p₀ q₀ : ℝ) (p q : Space), OnShell weight p₀ p → OnShell weight q₀ q →
    OnShell weight (p₀ + q₀) (fun i => p i + q i) →
    CenteredZero p₀ p ∨ CenteredZero q₀ q ∨
      (R.readout () () (p₀ + q₀) = 0 ∧ ∀ i, Real.sin (p i + q i) = 0)

private theorem bridge :
    (type_of% @strict_massless_centered_triad) ↔ arena.Law actual := by
  rfl

private theorem erased_fails : ¬arena.Law erased := by
  intro h
  let p : ℝ := Real.pi / 6
  let q : ℝ := Real.pi - p
  let k : Space := fun _ => Real.pi / 2
  let weight : Fin 3 → ℝ := fun _ => 1 / 12
  have hpSin : Real.sin p = 1 / 2 := Real.sin_pi_div_six
  have hqSin : Real.sin q = 1 / 2 := by
    change Real.sin (Real.pi - p) = 1 / 2
    rw [Real.sin_pi_sub, hpSin]
  have hsum : p + q = Real.pi := by dsimp [q]; ring
  have hp : OnShell weight p k := by
    norm_num [OnShell, weight, k, hpSin, Real.sin_pi_div_two, Fin.sum_univ_three]
  have hq : OnShell weight q (fun i => -k i) := by
    norm_num [OnShell, weight, k, hqSin, Real.sin_neg, Real.sin_pi_div_two, Fin.sum_univ_three]
  have hr : OnShell weight (p + q) (fun i => k i + -k i) := by
    simp [OnShell, hsum]
  have hx := h weight (by intro i; norm_num [weight]) (by norm_num [weight, Fin.sum_univ_three])
    p q k (fun i => -k i) hp hq hr
  rcases hx with hx | hx | hx
  · have ht := hx.1
    norm_num [hpSin] at ht
  · have ht := hx.1
    norm_num [hqSin] at ht
  · have ht : p + q = 0 := hx.1
    exact Real.pi_pos.ne' (hsum ▸ ht)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, Real.pi / 2, ?_⟩
  simp [actual, realize, Real.sin_pi_div_two]

def source : Registration arena (type_of% @strict_massless_centered_triad) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp strict_massless_centered_triad, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@strict_massless_centered_triad) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.CenteredMasslessCFL.strict_massless_centered_triad.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.CenteredMasslessCFL.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => Real.sin t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.CenteredMasslessCFL
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Lorentz.CenteredMasslessCFL
