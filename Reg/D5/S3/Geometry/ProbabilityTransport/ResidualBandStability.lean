import D5.S3.Geometry.ProbabilityTransport.ResidualBandStability
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The reciprocal error budget shifts the available right-hand tail test. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ResidualBandStability

open _root_.CostTransport.ResidualBandStability
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.CostTransport.InfiniteReciprocalSurvival (weighted)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set Filter

noncomputable section

private abbrev BudgetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a)

private def rejected : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev sufficientArena : Arena where
  signature := BudgetSignature
  Law O := ∀
      (Q : Measure ℝ) (g : ℝ → ℝ) (_hg : Integrable g Q)
      {c l r q ρ : ℝ} (_hc : 0 < c) (_hcl : c ≤ l) (_hQ : ∀ᵐ w ∂Q, c ≤ w)
      (_hs : ∀ᵐ w ∂Q, w ∈ Ioo l r → 0 ≤ g w) (_hq : q ∈ Icc l r) (_hρ : 0 ≤ ρ),
      let μ := weighted (Q.restrict (Ioo l r)) g
      let b := -(∫ w in Ici r, w⁻¹ * g w ∂Q)
      ((q = r ∨ μ.real (Ioi q) + O.readout () () ρ ≤ b) ∧
          (q = l ∨ b + ρ ≤ μ.real (Ici q))) →
        ∀ e : ℝ → ℝ, Integrable e Q → (∫ w, |e w / w| ∂Q) ≤ ρ →
          IsMinOn (correction Q (g + e)) (Icc l r) q

private abbrev exactArena : Arena where
  signature := BudgetSignature
  Law O := ∀
      (Q : Measure ℝ) [IsFiniteMeasure Q] (g : ℝ → ℝ) (_hg : Integrable g Q)
      {c l r q ρ : ℝ} (_hc : 0 < c) (_hcl : c ≤ l) (_hQ : ∀ᵐ w ∂Q, c ≤ w)
      (_hs : ∀ᵐ w ∂Q, w ∈ Ioo l r → 0 ≤ g w) (_hq : q ∈ Icc l r)
      (_hρ : 0 ≤ ρ) (_hMass : 0 < Q (Ici r)),
      let μ := weighted (Q.restrict (Ioo l r)) g
      let b := -(∫ w in Ici r, w⁻¹ * g w ∂Q)
      ((q = r ∨ μ.real (Ioi q) + O.readout () () ρ ≤ b) ∧
          (q = l ∨ b + ρ ≤ μ.real (Ici q))) ↔
        ∀ e : ℝ → ℝ, Integrable e Q → (∫ w, |e w / w| ∂Q) ≤ ρ →
          IsMinOn (correction Q (g + e)) (Icc l r) q

private abbrev carrier : Measure ℝ := Measure.dirac 3

private theorem rejected_right :
    (weighted (carrier.restrict (Ioo (1 : ℝ) 2)) (0 : ℝ → ℝ)).real (Ioi 1) +
        rejected.readout () () 1 ≤ -(∫ w in Ici 2, w⁻¹ * (0 : ℝ → ℝ) w ∂carrier) := by
  have hRestrict : carrier.restrict (Ioo (1 : ℝ) 2) = 0 := by
    rw [Measure.restrict_eq_zero]
    norm_num [carrier, Measure.dirac_apply' _ measurableSet_Ioo]
  simp [weighted, hRestrict, rejected, BudgetSignature,
    _root_.Reg.Support.SingleDependentReadout.signature, realize]

private theorem rejected_minimum :
    ¬ (∀ e : ℝ → ℝ, Integrable e carrier → (∫ w, |e w / w| ∂carrier) ≤ (1 : ℝ) →
      IsMinOn (correction carrier ((0 : ℝ → ℝ) + e)) (Icc 1 2) 1) := by
  intro law
  have h := law (fun _ => 1) (integrable_const _)
    (by norm_num [carrier, integral_dirac])
    (show (2 : ℝ) ∈ Icc 1 2 from right_mem_Icc.mpr (by norm_num))
  change correction carrier ((0 : ℝ → ℝ) + fun _ => 1) 1 ≤
    correction carrier ((0 : ℝ → ℝ) + fun _ => 1) 2 at h
  norm_num [correction, carrier, integral_dirac] at h

private theorem rejected_sufficient : ¬ sufficientArena.Law rejected := by
  intro law
  exact rejected_minimum (law carrier 0 (by simp)
    (c := 1) (l := 1) (r := 2) (q := 1) (ρ := 1)
    zero_lt_one le_rfl (by norm_num [carrier, ae_dirac_eq]) (by simp)
    (left_mem_Icc.mpr (by norm_num)) zero_le_one ⟨Or.inr rejected_right, Or.inl rfl⟩)

private theorem rejected_exact : ¬ exactArena.Law rejected := by
  intro law
  have test := law carrier 0 (by simp)
    (c := 1) (l := 1) (r := 2) (q := 1) (ρ := 1)
    zero_lt_one le_rfl (by norm_num [carrier, ae_dirac_eq]) (by simp)
    (left_mem_Icc.mpr (by norm_num)) zero_le_one
    (by norm_num [carrier, Measure.dirac_apply' _ measurableSet_Ici])
  exact rejected_minimum (test.mp ⟨Or.inr rejected_right, Or.inl rfl⟩)

def sufficientFamily : Registration sufficientArena (type_of% @stable_under_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stable_under_budget, rejected, rejected_sufficient⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    sufficientArena.Law actual rejected rejected_sufficient
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def exactFamily : Registration exactArena (type_of% @stable_iff_tail_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stable_iff_tail_budget, rejected, rejected_exact⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    exactArena.Law actual rejected rejected_exact
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def sufficientAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_under_budget) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.ResidualBandStability.stable_under_budget.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ResidualBandStability.sufficientFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sufficientArena⟩
  objectArena := .source ⟨sufficientArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sufficientArena ⟨sufficientFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ResidualBandStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def exactAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_iff_tail_budget) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.ResidualBandStability.stable_iff_tail_budget.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ResidualBandStability.exactFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exactArena⟩
  objectArena := .source ⟨exactArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exactArena ⟨exactFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ResidualBandStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg", "arg", "fn",
        "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.ResidualBandStability
