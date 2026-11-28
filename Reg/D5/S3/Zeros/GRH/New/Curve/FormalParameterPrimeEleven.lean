import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.GRH.New.Curve.FormalParameterPrimeEleven
import Reg.Support.SingleDependentReadout

/-! Source-bound registration for the degree-12 coefficient norm bound. -/

namespace Reg.D5.S3.Zeros.GRH.New.Curve.FormalParameterPrimeEleven

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open PowerSeries

set_option autoImplicit false
noncomputable section

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ_[11]⟦X⟧) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ t => ‖coeff 12 t‖) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ [Fact (Nat.Prime 11)] {ϖ : ℂ_[11]},
    ‖ϖ ^ 120‖ ^ 2 = (11 : ℝ)⁻¹ ^ 2 →
    ∀ {m n Z μ : ℂ_[11]⟦X⟧}, d⁄dX n ∈ seriesToCp.range → d⁄dX Z ∈ seriesToCp.range →
    (∀ j, ¬ 120 ∣ j → coeff (j + 1) Z = 0) →
    d⁄dX m = n * d⁄dX Z →
    μ = (ϖ ^ 12 / 11)⁻¹ • rescale ϖ (congruencePart 120 12 m) →
    R.readout () () μ ≤ 1 ∧ ‖coeff 132 μ‖ ≤ 1 ∧
      (ϖ ^ 120)⁻¹ • (μ - coeff 12 μ • X ^ 12 - coeff 132 μ • X ^ 132) ∈
        seriesToCp.range

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨ϖ, hϖ⟩ := IsAIC.exists_pow_eq 120 (11 : ℂ_[11])
  have hπ : ‖ϖ ^ 120‖ ^ 2 = (11 : ℝ)⁻¹ ^ 2 := by
    rw [hϖ]
    exact congrArg (fun x : ℝ => x ^ 2) (norm_p_eq_inv (p := 11) (F := ℂ_[11]))
  have hfalse := (h (ϖ := ϖ) hπ (m := 0) (n := 0) (Z := 0) (μ := 0)
    (by simp) (by simp) (by simp) (by simp)
    (by ext k; simp [congruencePart])).1
  change (2 : ℝ) ≤ 1 at hfalse
  norm_num at hfalse

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, monomial 12 1, ?_⟩
  change ‖coeff 12 (0 : ℂ_[11]⟦X⟧)‖ ≠ ‖coeff 12 (monomial 12 1 : ℂ_[11]⟦X⟧)‖
  simp [coeff_monomial]

def source_registration : Registration arena (type_of% @norm_coeff_le_of_deriv_prime_eleven) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_coeff_le_of_deriv_prime_eleven, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@norm_coeff_le_of_deriv_prime_eleven) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.GRH.New.Curve.FormalParameterPrimeEleven.unit
  realizationName := `Reg.D5.S3.Zeros.GRH.New.Curve.FormalParameterPrimeEleven.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => ‖coeff 12 t‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.New.Curve.FormalParameterPrimeEleven
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Zeros.GRH.New.Curve.FormalParameterPrimeEleven
