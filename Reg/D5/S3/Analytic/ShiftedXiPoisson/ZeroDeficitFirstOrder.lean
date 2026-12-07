import D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitFirstOrder
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The leading coefficient reads the Poisson density at each distinct center. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitFirstOrder

open _root_.D5.S3.Analytic.OriginalHalfBinomialIntegral (b)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit
open _root_.D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitFirstOrder (poisson_deficit_first_order)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal Topology

private abbrev firstOrderSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature NNReal (fun _ => ℝ) (fun _ => ℝ)

private def firstOrderActual : Realization firstOrderSignature :=
  realize firstOrderSignature (fun _ a γ => cauchyPDFReal 0 a γ) (fun e => nomatch e)

private def firstOrderRejected : Realization firstOrderSignature :=
  realize firstOrderSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def firstOrderArena : Arena where
  signature := firstOrderSignature
  Law R := ∀ {a : ℝ≥0}, 0 < a → ∀ (γ : ℕ → ℝ), Function.Injective γ →
    ∀ (m : ℕ → ℕ), Summable (fun i => (m i : ℝ) * cauchyPDFReal 0 a (γ i)) →
    TendstoUniformlyOn
      (fun h r : ℝ => h⁻¹ * (∫ t, 1 - ∏' i,
        (1 - deficit (m i) r ((t - γ i) / h)) ∂cauchyMeasure 0 a))
      (fun r => ∑' i, R.readout () a (γ i) * ∫ u : ℝ, deficit (m i) r u)
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1)

private theorem first_order_rejected_law : ¬ firstOrderArena.Law firstOrderRejected := by
  intro h
  let γ (i : ℕ) : ℝ := i
  let m (i : ℕ) : ℕ := if i = 0 then 1 else 0
  have hγ : Function.Injective γ := fun i j he => by
    change (i : ℝ) = (j : ℝ) at he
    exact_mod_cast he
  have ha : 0 < (1 : ℝ≥0) := zero_lt_one
  have hr : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hs : Summable (fun i => (m i : ℝ) * cauchyPDFReal 0 1 (γ i)) :=
    summable_of_ne_finset_zero (s := {0}) (fun i hi => by
      have hne : i ≠ 0 := by simpa using hi
      simp [m, hne])
  have hactual := (poisson_deficit_first_order ha γ hγ m hs).tendsto_at hr
  have hbad := (h ha γ hγ m hs).tendsto_at hr
  have he := tendsto_nhds_unique hactual hbad
  change (∑' i, cauchyPDFReal 0 1 (γ i) * ∫ u : ℝ, deficit (m i) 1 u) =
    ∑' i : ℕ, 0 * ∫ u : ℝ, deficit (m i) 1 u at he
  simp only [zero_mul, tsum_zero] at he
  have hone : 0 < ∫ u : ℝ, deficit 1 1 u := by
    rw [endpoint_deficit_mass]
    norm_num [b, Nat.centralBinom]
    exact Real.pi_pos
  have hsum : (∑' i, cauchyPDFReal 0 1 (γ i) * ∫ u : ℝ, deficit (m i) 1 u) =
      cauchyPDFReal 0 1 0 * ∫ u : ℝ, deficit 1 1 u := by
    rw [tsum_eq_single 0]
    · simp [γ, m]
    · intro i hi
      simp [m, hi, deficit]
  rw [hsum] at he
  exact (mul_pos (cauchyPDF_pos 0 ha.ne' 0) hone).ne' he

private theorem first_order_dependence :
    ObservationalDependence firstOrderSignature firstOrderActual := by
  intro role
  cases role
  refine ⟨1, 0, 1, ?_⟩
  change cauchyPDFReal 0 1 0 ≠ cauchyPDFReal 0 1 1
  norm_num [cauchyPDFReal_def, Real.pi_ne_zero]

def firstOrderFamily : Registration firstOrderArena (type_of% @poisson_deficit_first_order) where
  actual := firstOrderActual
  bridge := Iff.rfl
  variation := ⟨@poisson_deficit_first_order, firstOrderRejected, first_order_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    firstOrderArena.Law firstOrderActual firstOrderRejected first_order_rejected_law
  dependence := first_order_dependence

def firstOrderAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@poisson_deficit_first_order) (Realization firstOrderSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitFirstOrder.poisson_deficit_first_order.audit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitFirstOrder.firstOrderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨firstOrderArena⟩
  objectArena := .source ⟨firstOrderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source firstOrderArena ⟨firstOrderFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize firstOrderSignature (fun _ a γ => cauchyPDFReal 0 a γ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitFirstOrder
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "fn", "arg", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitFirstOrder
