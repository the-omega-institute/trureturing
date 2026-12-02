import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.AnalyticClosure.OeisA023433ExactConstant

/-! # Registration for the OEIS A023433 coefficient limit -/

namespace Reg.D5.S3.AnalyticClosure.OeisA023433ExactConstant

open _root_.D5.S3.AnalyticClosure.OeisA023433ExactConstant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter Finset PowerSeries
open scoped Topology

noncomputable section

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => a n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R :=
    (X ^ 3 * generatingFunction ^ 2 - linearFactor X * generatingFunction + 1 = 0) ∧
    (∀ A : PowerSeries ℝ, X ^ 3 * A ^ 2 - linearFactor X * A + 1 = 0 →
      A = generatingFunction) ∧
    (∃! d : ℝ, 2 < d ∧ growthPolynomial d = 0) ∧
    ∀ d : ℝ, 2 < d → growthPolynomial d = 0 →
      0 < quotedConstant d ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * R.readout () () n / d ^ n)
        atTop (𝓝 (quotedConstant d))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨d, hd, _⟩ := h.2.2.1
  obtain ⟨hpos, hl⟩ := h.2.2.2 d hd.1 hd.2
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (quotedConstant d)) := by
    simpa [rejected, realize] using hl
  exact hpos.ne' (tendsto_nhds_unique hz tendsto_const_nhds)

private theorem actual_changes : a 0 ≠ a 5 := by
  let A := generatingFunction
  have ha (n : ℕ) : coeff n A = a n := rfl
  have hX (n : ℕ) : coeff n (X * A) =
      if 1 ≤ n then coeff (n - 1) A else 0 := by
    simpa only [pow_one] using (coeff_X_pow_mul' A 1 n)
  have h (n : ℕ) :
      coeff n (X ^ 3 * A ^ 2) -
        (a n - coeff n (X * A) + coeff n (X ^ 3 * A) + coeff n (X ^ 4 * A)) +
        coeff n (1 : PowerSeries ℝ) = 0 := by
    have he := congrArg (coeff n) result.1
    have hB : linearFactor X * A = A - X*A + X^3*A + X^4*A := by
      unfold linearFactor
      ring
    change coeff n (X ^ 3 * A ^ 2 - linearFactor X * A + 1) = _ at he
    simpa [hB, a, A] using he
  have h0 : a 0 = 1 := by
    have he := h 0
    norm_num [hX, coeff_X_pow_mul'] at he
    linarith
  have h1 : a 1 = 1 := by
    have he := h 1
    norm_num [hX, coeff_X_pow_mul', ha, h0] at he
    linarith
  have h2 : a 2 = 1 := by
    have he := h 2
    norm_num [hX, coeff_X_pow_mul', ha, h1] at he
    linarith
  have sq0 : coeff 0 (A^2) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply A,
      ha, h0, one_pow]
  have sq1 : coeff 1 (A^2) = 2 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i A * coeff j A)]
    norm_num [Finset.sum_range_succ, ha, h0, h1]
  have sq2 : coeff 2 (A^2) = 3 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i A * coeff j A)]
    norm_num [Finset.sum_range_succ, ha, h0, h1, h2]
  have h3 : a 3 = 1 := by
    have he := h 3
    norm_num [hX, coeff_X_pow_mul', sq0, ha, h0, h2] at he
    linarith
  have h4 : a 4 = 1 := by
    have he := h 4
    norm_num [hX, coeff_X_pow_mul', sq1, ha, h0, h1, h3] at he
    linarith
  have h5 : a 5 = 2 := by
    have he := h 5
    norm_num [hX, coeff_X_pow_mul', sq2, ha, h1, h2, h4] at he
    linarith
  rw [h0, h5]
  norm_num

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := fun _ => ⟨(), (0 : ℕ), (5 : ℕ), actual_changes⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.AnalyticClosure.OeisA023433ExactConstant.result.__information_unit
  realizationName := `Reg.D5.S3.AnalyticClosure.OeisA023433ExactConstant.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => a n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.AnalyticClosure.OeisA023433ExactConstant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "body", "body", "body", "arg", "fn", "fn", "arg",
        "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.AnalyticClosure.OeisA023433ExactConstant
