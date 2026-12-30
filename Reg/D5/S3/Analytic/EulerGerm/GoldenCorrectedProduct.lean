import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct
import Reg.Support.SingleDependentReadout
/-! Source observations of the evaluation point and the uniform bound. -/


open _root_.D5.S3.Analytic.GoldenEulerBeta
open _root_.D5.S3.Analytic.EulerGerm.GoldenLocalFactor
open _root_.D5.S3.Analytic.EulerGerm.GermProductNonvanishing
open _root_.D5.S3.Analytic.EulerGerm.EvaluatedEulerCertificate
open _root_.D5.S3.Analytic.EulerGerm.FiniteIntegerEulerCancellation
open _root_.D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct

noncomputable section

namespace Tail

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ _ s => s) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law Q := ∀ (M : ℕ) (p : Nat.Primes),
    (∀ s : ℂ, 0 < s.re → germLocalFactor (Q.readout () () s) p =
      1 + ∑ j : Fin M, point (fun i : Fin M => o5Beta (i.val + 1)) p s j + goldenTail M p s) ∧
    AnalyticOnNhd ℂ (goldenTail M p) {s : ℂ | 0 < s.re} ∧
    ∀ ε : ℝ, 0 < ε → ∀ s : ℂ, ε ≤ s.re →
      ‖goldenTail M p s‖ ≤ (p : ℝ) ^ (-ε *
        (Real.sqrt 5 * (M + 1 : ℝ) + 1 / Real.goldenRatio - 1)) /
        (1 - (2 : ℝ) ^ (-ε * Real.sqrt 5)) ∧
      (2 ≤ ε * (Real.sqrt 5 * (M + 1 : ℝ) + 1 / Real.goldenRatio - 1) →
        ‖goldenTail M p s‖ ≤ (1 - (2 : ℝ) ^ (-ε * Real.sqrt 5))⁻¹ / (p : ℝ) ^ 2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have heq : germLocalFactor 1 p = germLocalFactor 0 p :=
    ((golden_tail_uniform 0 p).1 1 (by simp)).trans ((h 0 p).1 1 (by simp)).symm
  have hz : germLocalFactor 0 p = 0 := by
    simp only [germLocalFactor, neg_zero, zero_mul, Complex.cpow_zero]
    exact tsum_eq_zero_of_not_summable (by simp [summable_const_iff])
  exact germ_local_factor_ne_zero_of_re_ge 1 (by simp) p (heq.trans hz)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by simp [actual, realize]⟩

def family : Registration arena (type_of% (@golden_tail_uniform)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_tail_uniform, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_tail_uniform) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct.golden_tail_uniform.audit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct.Tail.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Tail

namespace Product

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ C => C) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law Q := ∀ M N : ℕ,
    ∃ c : FunctionMode (Fin M) N → ℤ, ∀ ε : ℝ,
      2 ≤ ε * (Real.sqrt 5 * (M + 1 : ℝ) + 1 / Real.goldenRatio - 1) →
      2 ≤ (N + 1 : ℝ) * ε * Real.goldenRatio ^ 2 →
      ∃ C : ℝ, 0 ≤ Q.readout () () C ∧
        (∀ p, AnalyticOnNhd ℂ (goldenCorrected M N c p) {s : ℂ | ε < s.re} ∧
          ∀ s : ℂ, ε < s.re → ‖goldenCorrected M N c p s - 1‖ ≤ C / (p : ℝ) ^ 2) ∧
        HasProdLocallyUniformlyOn (goldenCorrected M N c)
          (fun s => ∏' p, goldenCorrected M N c p s) {s : ℂ | ε < s.re} ∧
        AnalyticOnNhd ℂ (fun s => ∏' p, goldenCorrected M N c p s) {s : ℂ | ε < s.re}

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨c, hc⟩ := h 0 0
  have hφ := Real.one_lt_goldenRatio
  have hcut : 2 ≤ (2 : ℝ) *
      (Real.sqrt 5 * ((0 : ℕ) + 1 : ℝ) + 1 / Real.goldenRatio - 1) := by
    have hi := one_div_pos.mpr Real.goldenRatio_pos
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  obtain ⟨C, hC, _⟩ := hc 2 hcut (by norm_num; nlinarith)
  change (0 : ℝ) ≤ -1 at hC
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) hC

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by simp [actual, realize]⟩

def family : Registration arena (type_of% (@golden_corrected_product)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@golden_corrected_product, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@golden_corrected_product) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct.golden_corrected_product.audit
  realizationName := `Reg.D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct.Product.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ C => C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "body", "arg", "body",
        "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Product

end

end Reg.D5.S3.Analytic.EulerGerm.GoldenCorrectedProduct
