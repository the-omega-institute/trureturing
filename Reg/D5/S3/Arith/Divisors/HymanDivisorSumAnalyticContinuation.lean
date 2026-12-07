import D5.S3.Arith.Divisors.HymanDivisorSumAnalyticContinuation
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The positive-real agreement law uses the actual finite-N rotation. -/

namespace Reg.D5.S3.Arith.Divisors.HymanDivisorSumAnalyticContinuation

open _root_.D5.S3.Arith.Divisors.HymanDivisorSumAnalyticContinuation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℕ) (fun _ ↦ ℝ) (fun _ ↦ ℂ)

private def actual : Realization signature :=
  realize signature
    (fun _ p k ↦ Complex.exp ((p.1 : ℂ) * Complex.I * (k : ℂ) * (Real.log (p.2 : ℝ) : ℂ)))
    (fun a ↦ nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ ↦ 0) (fun a ↦ nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (τ : ℝ) (N : ℕ), 0 < N →
    AnalyticOnNhd ℂ (coefficient τ) (halfPlane 0) ∧
    AnalyticOnNhd ℂ (mainTerm τ N) (halfPlane 0) ∧
    (∀ k : ℝ, 0 < k → coefficient τ (k : ℂ) = realCoefficient τ k) ∧
    (∀ k : ℝ, 0 < k → mainTerm τ N (k : ℂ) = R.readout () ⟨τ, N⟩ k * realCoefficient τ k)

private theorem zero_frequency (k : ℝ) : realCoefficient 0 k = 1 := by
  have localProduct (p : Nat.Primes) :
      (1 - (p.val : ℂ)⁻¹) * (∑' a : ℕ, ((p.val : ℂ) ^ a)⁻¹) = 1 := by
    have hp : ‖(p.val : ℂ)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_natCast]
      apply inv_lt_one_of_one_lt₀
      exact_mod_cast p.property.one_lt
    simp only [← inv_pow, tsum_geometric_of_norm_lt_one hp]
    apply mul_inv_cancel₀
    apply sub_ne_zero.mpr
    intro h
    simp [← h] at hp
  simp only [realCoefficient, Complex.ofReal_zero, zero_mul, add_zero, Complex.cpow_zero,
    one_div, div_one, localProduct, tprod_one]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h 0 1 (by decide)).2.2.2 1 (by norm_num)
  have hgood := (fixed_mode_analytic_continuation 0 1 (by decide)).2.2.2 1 (by norm_num)
  rw [hgood, zero_frequency] at hbad
  norm_num [rejected, realize] at hbad

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Real.pi / Real.log 2, 2⟩, 1, 2, ?_⟩
  change
    Complex.exp ((↑(Real.pi / Real.log 2) : ℂ) * Complex.I * (↑(1 : ℝ) : ℂ) *
      (Real.log ((2 : ℕ) : ℝ) : ℂ)) ≠
    Complex.exp ((↑(Real.pi / Real.log 2) : ℂ) * Complex.I * (↑(2 : ℝ) : ℂ) *
      (Real.log ((2 : ℕ) : ℝ) : ℂ))
  have hlog : (Real.log 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hphase (x : ℂ) :
      (↑Real.pi / (Real.log 2 : ℂ)) * Complex.I * x * (Real.log 2 : ℂ) =
        x * (Real.pi : ℂ) * Complex.I := by
    field_simp
  push_cast
  rw [hphase, hphase, one_mul, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]
  norm_num

def rotationFamily : Registration arena (type_of% @fixed_mode_analytic_continuation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fixed_mode_analytic_continuation, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def rotationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_mode_analytic_continuation) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Arith.Divisors.HymanDivisorSumAnalyticContinuation.fixed_mode_analytic_continuation.__information_unit
  realizationName :=
    `Reg.D5.S3.Arith.Divisors.HymanDivisorSumAnalyticContinuation.rotationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨rotationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p k ↦ Complex.exp ((p.1 : ℂ) * Complex.I * (k : ℂ) * (Real.log (p.2 : ℝ) : ℂ)))
    (fun a ↦ nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Divisors.HymanDivisorSumAnalyticContinuation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "body", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Arith.Divisors.HymanDivisorSumAnalyticContinuation
