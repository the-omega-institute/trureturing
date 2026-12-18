import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.ProbabilityTransport.DensityClippingCost
import D5.S3.Geometry.ProbabilityTransport.OrderedTransferCost
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

/-! The threshold in the excess integral is the observed state. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.DensityClippingCost

open _root_.CostTransport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

@[reducible] def signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ s => s) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

@[reducible] def arena : Arena where
  signature := signature
  Law O := ∀ (P : Measure ℝ) [IsProbabilityMeasure P]
    (_ : Integrable (fun x : ℝ => |x|) P) (p q : ℝ → ℝ) (R B : ℝ)
    (_ : Measurable p) (_ : Measurable q)
    (_ : ∀ x, 0 ≤ p x) (_ : ∀ x, 0 ≤ q x)
    (_ : ∀ᵐ x ∂P, |p x| ≤ B) (_ : ∀ᵐ x ∂P, |q x| ≤ B)
    [IsProbabilityMeasure (P.withDensity (fun x => ENNReal.ofReal (p x)))]
    [IsProbabilityMeasure (P.withDensity (fun x => ENNReal.ofReal (q x)))],
    let μ := P.withDensity (fun x => ENNReal.ofReal (p x))
    let ν := P.withDensity (fun x => ENNReal.ofReal (q x))
    let T := fun x => min x R
    let c := fun x y : ℝ => |x - y|
    wassersteinCostCoupling c μ ν ≤
      wassersteinCostCoupling c (μ.map T) (ν.map T) +
        ENNReal.ofReal (∫ x, |p x - q x| * max (x - O.readout () () R) 0 ∂P)

private def p (x : ℝ) : ℝ := if x = 0 then 2 else 0
private def q (x : ℝ) : ℝ := if x = 1 then 2 else 0
private def P : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

private theorem density_p : P.withDensity (fun x => ENNReal.ofReal (p x)) = Measure.dirac 0 := by
  rw [P, withDensity_smul_measure, withDensity_add_measure, dirac_withDensity,
    dirac_withDensity]
  simp [p, smul_smul, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by simp : (2 : ℝ≥0∞) ≠ ⊤)]

private theorem density_q : P.withDensity (fun x => ENNReal.ofReal (q x)) = Measure.dirac 1 := by
  rw [P, withDensity_smul_measure, withDensity_add_measure, dirac_withDensity,
    dirac_withDensity]
  simp [q, smul_smul, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by simp : (2 : ℝ≥0∞) ≠ ⊤)]

private theorem dirac_zero_one_cost :
    CostTransport.wassersteinCostCoupling (fun x y : ℝ => |x - y|)
      (Measure.dirac 0) (Measure.dirac 1) = 1 := by
  have hL : ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), x ≤ (0 : ℝ) :=
    (ae_dirac_iff (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ)))).mpr le_rfl
  have hH : ∀ᵐ x ∂(Measure.dirac (1 : ℝ)), (0 : ℝ) ≤ x :=
    (ae_dirac_iff (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))).mpr zero_le_one
  have h := CostTransport.ordered_transfer_cost 0 (Measure.dirac (0 : ℝ)) (Measure.dirac 1)
    (1 : ℝ≥0) 0 hL hH
  simpa [lintegral_dirac] using h

private theorem dirac_zero_zero_cost :
    CostTransport.wassersteinCostCoupling (fun x y : ℝ => |x - y|)
      (Measure.dirac 0) (Measure.dirac 0) = 0 := by
  have hL : ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), x ≤ (0 : ℝ) :=
    (ae_dirac_iff (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ)))).mpr le_rfl
  have hH : ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), (0 : ℝ) ≤ x :=
    (ae_dirac_iff (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))).mpr le_rfl
  have h := CostTransport.ordered_transfer_cost 0 (Measure.dirac (0 : ℝ)) (Measure.dirac 0)
    (1 : ℝ≥0) 0 hL hH
  simpa [lintegral_dirac] using h

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have : IsProbabilityMeasure P := ⟨by
    rw [P, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem (mem_univ _),
      Measure.dirac_apply_of_mem (mem_univ _)]
    rw [one_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)⟩
  have hm : Integrable (fun x : ℝ => |x|) P := by
    unfold P
    apply Integrable.smul_measure (by
      exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp)))
    simp
  have hp : Measurable p := measurable_const.ite (measurableSet_singleton 0) measurable_const
  have hq : Measurable q := measurable_const.ite (measurableSet_singleton 1) measurable_const
  have hp0 (x : ℝ) : 0 ≤ p x := by unfold p; split_ifs <;> norm_num
  have hq0 (x : ℝ) : 0 ≤ q x := by unfold q; split_ifs <;> norm_num
  have hpb (x : ℝ) : |p x| ≤ 2 := by unfold p; split_ifs <;> norm_num
  have hqb (x : ℝ) : |q x| ≤ 2 := by unfold q; split_ifs <;> norm_num
  have : IsProbabilityMeasure (P.withDensity (fun x => ENNReal.ofReal (p x))) :=
    density_p.symm ▸ inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0 : ℝ)))
  have : IsProbabilityMeasure (P.withDensity (fun x => ENNReal.ofReal (q x))) :=
    density_q.symm ▸ inferInstanceAs (IsProbabilityMeasure (Measure.dirac (1 : ℝ)))
  have hbad := h P hm p q 0 2 hp hq hp0 hq0 (ae_of_all _ hpb) (ae_of_all _ hqb)
  dsimp [rejected, realize, signature] at hbad
  rw [density_p, density_q, Measure.map_dirac (0 : ℝ), Measure.map_dirac (1 : ℝ),
    dirac_zero_one_cost, min_self, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1),
    dirac_zero_zero_cost, zero_add, P, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac] at hbad
  norm_num [p, q] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, zero_ne_one⟩

def sourceRegistration :
    Registration arena (type_of% (@coupling_clipping_density_difference)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coupling_clipping_density_difference, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    rejected rejected_law
  dependence := dependence

def registration_1 :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coupling_clipping_density_difference) (Realization signature) Unit Unit where
  unitName := `CostTransport.coupling_clipping_density_difference.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.DensityClippingCost.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.DensityClippingCost
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.DensityClippingCost
