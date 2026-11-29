import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.GRH.New.Curve.FormalParameterInertCoefficient
import Reg.Support.SingleDependentReadout

/-! Source registration for the first retained coefficient in the inert estimate. -/

namespace Reg.D5.S3.Zeros.GRH.New.Curve.FormalParameterInertCoefficient

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open PowerSeries

set_option autoImplicit false
noncomputable section

abbrev PrimeParam := {p : ℕ // p.Prime}

local instance primeFact (a : PrimeParam) : Fact a.1.Prime := ⟨a.2⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature PrimeParam
    (fun a => ℂ_[a.1]⟦X⟧) (fun a => ℂ_[a.1])

def actual : Realization signature :=
  realize signature (fun _ a t => coeff (a.1 + 1) t) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ a _ => (a.1 : ℂ_[a.1])⁻¹) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p Q : ℕ} [Fact p.Prime], 5 ≤ p → Q + 1 = p ^ 2 →
    ∀ {ϖ : ℂ_[p]}, ‖ϖ ^ Q‖ ^ 2 = (p : ℝ)⁻¹ ^ 2 →
    ∀ {m n Z μ : ℂ_[p]⟦X⟧}, d⁄dX n ∈ seriesToCp.range → d⁄dX Z ∈ seriesToCp.range →
    (∀ j, ¬ Q ∣ j → coeff (j + 1) Z = 0) →
    d⁄dX m = n * d⁄dX Z →
    μ = (ϖ ^ (p + 1) / p)⁻¹ • rescale ϖ (congruencePart Q (p + 1) m) →
    ‖R.readout () ⟨p, Fact.out⟩ μ‖ ≤ 1 ∧ ‖coeff (p + p ^ 2) μ‖ ≤ 1 ∧
      (ϖ ^ Q)⁻¹ • (μ - coeff (p + 1) μ • X ^ (p + 1) - coeff (p + p ^ 2) μ • X ^ (p + p ^ 2)) ∈
        seriesToCp.range

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨ϖ, hϖ⟩ := IsAIC.exists_pow_eq 120 (11 : ℂ_[11])
  have norm_eleven : ‖(11 : ℂ_[11])‖ = (11 : ℝ)⁻¹ := norm_p_eq_inv (p := 11) (F := ℂ_[11])
  have hπ : ‖ϖ ^ 120‖ ^ 2 = (11 : ℝ)⁻¹ ^ 2 := by rw [hϖ, norm_eleven]
  have hfalse := (h (p := 11) (Q := 120) (by decide) (by decide) (ϖ := ϖ) hπ
    (m := 0) (n := 0) (Z := 0) (μ := 0) (by simp) (by simp) (by simp) (by simp)
    (by ext k; simp [congruencePart])).1
  change ‖(11 : ℂ_[11])⁻¹‖ ≤ 1 at hfalse
  rw [norm_inv, norm_eleven, inv_inv] at hfalse
  norm_num at hfalse

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨11, by decide⟩, 0, monomial 12 1, ?_⟩
  change coeff 12 (0 : ℂ_[11]⟦X⟧) ≠ coeff 12 (monomial 12 1 : ℂ_[11]⟦X⟧)
  simp

def source_registration : Registration arena (type_of% @norm_coeff_le_of_deriv_inert_coefficient) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_coeff_le_of_deriv_inert_coefficient, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@norm_coeff_le_of_deriv_inert_coefficient) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.GRH.New.Curve.FormalParameterInertCoefficient.unit
  realizationName := `Reg.D5.S3.Zeros.GRH.New.Curve.FormalParameterInertCoefficient.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a t => coeff (a.1 + 1) t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.New.Curve.FormalParameterInertCoefficient
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Zeros.GRH.New.Curve.FormalParameterInertCoefficient
