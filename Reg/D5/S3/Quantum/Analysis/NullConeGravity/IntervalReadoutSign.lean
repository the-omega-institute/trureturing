import D5.S3.Quantum.Analysis.NullConeGravity.IntervalReadoutSign
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! The actual squared signal distinguishes interval observations on an open chart. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.IntervalReadoutSign

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.IntervalReadoutSign
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev Input := (ℝ → ℝ) × (ℝ → ℝ) × (ℝ × ℝ)

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Input) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => squaredReadout x) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let observe := R.readout () ()
    ∀ (D : Set (ℝ × ℝ)) (late : ℝ) (slope A₁ A₂ P₁ P₂ : ℝ → ℝ),
      IsOpen D →
      (∀ z ∈ D, late < z.1 + 2 * z.2) →
      Continuous A₁ → Continuous A₂ →
      Differentiable ℝ P₁ → Differentiable ℝ P₂ →
      (∀ x, late < x → HasDerivAt P₁ (slope x) x ∧ HasDerivAt P₂ (slope x) x) →
      (∀ x, late < x → ¬ slope =ᶠ[𝓝 x] (fun _ => slope x)) →
      (∀ z ∈ D, observe (A₁, P₁, z) = observe (A₂, P₂, z)) →
      ∀ z ∈ D, intervalReadout (A₁, P₁, z) = intervalReadout (A₂, P₂, z)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let chart : Set (ℝ × ℝ) := {z | 0 < z.1 + 2 * z.2}
  let P (x : ℝ) := x ^ 2
  have hUpper : Continuous (fun z : ℝ × ℝ => z.1 + 2 * z.2) := by fun_prop
  have hchart : IsOpen chart := hUpper.isOpen_preimage _ isOpen_Ioi
  have hDeriv (x : ℝ) : HasDerivAt P (2 * x) x := by
    have h := (hasDerivAt_id x).mul (hasDerivAt_id x)
    have hFun : P = (id : ℝ → ℝ) * id := by
      funext y
      change y ^ 2 = y * y
      exact pow_two y
    rw [hFun]
    simpa only [id_eq, one_mul, mul_one, two_mul] using h
  have hVary (x : ℝ) : ¬ (fun y : ℝ => 2 * y) =ᶠ[𝓝 x] (fun _ => 2 * x) := by
    intro h
    have h' : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hz := h'.unique ((hasDerivAt_const x (2 * x)).congr_of_eventuallyEq h)
    norm_num at hz
  have h := law chart 0 (fun x => 2 * x) (fun _ => 0) (fun _ => 1) P P
    hchart (fun _ hz => hz) continuous_const continuous_const
    (fun x => (hDeriv x).differentiableAt) (fun x => (hDeriv x).differentiableAt)
    (fun x _ => ⟨hDeriv x, hDeriv x⟩) (fun x _ => hVary x) (fun _ _ => rfl)
    (1, 0) (by norm_num [chart])
  norm_num [intervalReadout, P] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (fun _ => 0, fun x => x ^ 2, (1, 0)), (fun _ => 1, fun x => x ^ 2, (1, 0)), ?_⟩
  change squaredReadout (fun _ => 0, fun x => x ^ 2, (1, 0)) ≠
    squaredReadout (fun _ => 1, fun x => x ^ 2, (1, 0))
  norm_num [squaredReadout, intervalReadout]

def source : Registration arena (type_of% @interval_readout_eq_of_squared_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨interval_readout_eq_of_squared_eq, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@interval_readout_eq_of_squared_eq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.IntervalReadoutSign.interval_readout_eq_of_squared_eq.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.IntervalReadoutSign.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => squaredReadout x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.IntervalReadoutSign
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.IntervalReadoutSign
