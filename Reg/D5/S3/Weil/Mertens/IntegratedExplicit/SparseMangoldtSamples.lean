import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Reg.Support.SingleDependentReadout

/-! The output norm observes the complex block discrepancy. The intervention
keeps the actual sample and all approximation hypotheses in the source law. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples

open _root_.D5.S3.Analytic.FejerFirstQuadrature
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial MeasureTheory Set Finset
open scoped BigOperators Interval

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {j : ℕ} (_ : 1 ≤ j) (s : ℂ) (p q : ℝ[X])
    (_ : p.degree < (j + 1 : ℕ)) (_ : q.degree < (j + 1 : ℕ))
    (E B : ℝ) (_ : IntervalIntegrable (blockIntegrand j s) volume 1 2)
    (_ : ∀ t ∈ Icc (1 : ℝ) 2,
      ‖blockIntegrand j s t - (((p.eval t : ℝ) : ℂ) + ((q.eval t : ℝ) : ℂ) * Complex.I)‖ ≤ E)
    (_ : ∀ i : Fin (j + 1),
      ‖sampleIntegrand j s i - blockIntegrand j s (node i)‖ ≤ B),
    R.readout () () ((∑ i : Fin (j + 1), (weight i : ℂ) * sampleIntegrand j s i) -
      (∫ t in (1 : ℝ)..2, blockIntegrand j s t)) ≤ 2 * E + B

private theorem continuous_witness :
    ContinuousOn (blockIntegrand 1 (-1)) (Icc (1 : ℝ) 2) := by
  have hterm (n : ℕ) : ContinuousOn
      (fun t : ℝ => ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / (2 * t)))
      (Icc 1 2) := by
    refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
    exact continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ne_of_gt (by linarith [ht.1]))
  have hr : ‖Real.exp (-(1 / 4 : ℝ))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hs : Summable (fun n : ℕ => (n : ℝ) * Real.exp (-(1 / 4 : ℝ)) ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hsum := continuousOn_tsum hterm hs (fun n t ht => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.exp_pos _).le), ← Real.exp_nat_mul]
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg _))
    apply mul_le_mul hΛ _ (Real.exp_pos _).le (Nat.cast_nonneg _)
    rw [Real.exp_le_exp]
    have ht' : 0 < 2 * t := by linarith [ht.1]
    apply (div_le_iff₀ ht').mpr
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith [mul_nonneg hn' (sub_nonneg.mpr ht.2)])
  have hexponent : -(-1 : ℂ) - 1 = 0 := by norm_num
  have hscale : ContinuousOn (fun t : ℝ => 2 * t) (Icc 1 2) :=
    (continuous_const.mul continuous_id).continuousOn
  have hcenter : ContinuousOn (fun t : ℝ =>
      (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / (2 * t))) - 2 * t)
      (Icc 1 2) := hsum.sub hscale
  have heq : blockIntegrand 1 (-1) = fun t : ℝ =>
      (((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) / (2 * t))) -
        2 * t : ℝ) : ℂ) := by
    funext t
    simp [blockIntegrand, centered, hexponent]
  rw [heq]
  exact Complex.continuous_ofReal.comp_continuousOn hcenter

private noncomputable def approximationBound : ℝ :=
  sSup ((fun t => ‖blockIntegrand 1 (-1) t‖) '' Icc (1 : ℝ) 2)

private noncomputable def sampleBound : ℝ :=
  ∑ i : Fin 2, ‖sampleIntegrand 1 (-1) i - blockIntegrand 1 (-1) (node i)‖

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2 * approximationBound + sampleBound + 1)
    (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb : BddAbove ((fun t => ‖blockIntegrand 1 (-1) t‖) '' Icc (1 : ℝ) 2) :=
    (isCompact_Icc.image_of_continuousOn continuous_witness.norm).bddAbove
  have hInt : IntervalIntegrable (blockIntegrand 1 (-1)) volume 1 2 :=
    continuous_witness.intervalIntegrable_of_Icc (by norm_num)
  have hApprox (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) :
      ‖blockIntegrand 1 (-1) t -
        ((((0 : ℝ[X]).eval t : ℝ) : ℂ) + (((0 : ℝ[X]).eval t : ℝ) : ℂ) * Complex.I)‖ ≤
        approximationBound := by
    simpa [approximationBound] using le_csSup hb ⟨t, ht, rfl⟩
  have hSample (i : Fin 2) :
      ‖sampleIntegrand 1 (-1) i - blockIntegrand 1 (-1) (node i)‖ ≤ sampleBound := by
    unfold sampleBound
    exact Finset.single_le_sum
      (f := fun k : Fin 2 => ‖sampleIntegrand 1 (-1) k - blockIntegrand 1 (-1) (node k)‖)
      (fun k _ => norm_nonneg _) (mem_univ i)
  have hDegree : (0 : ℝ[X]).degree < (2 : ℕ) := by
    rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  have hc := @h 1 (by norm_num) (-1) 0 0 hDegree hDegree
    approximationBound sampleBound hInt hApprox hSample
  change 2 * approximationBound + sampleBound + 1 ≤ 2 * approximationBound + sampleBound at hc
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  norm_num [actual, realize]

def family : Registration arena (type_of% @sparse_mangoldt_block_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sparse_mangoldt_block_error, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sparse_mangoldt_block_error) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples.sparse_mangoldt_block_error.audit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples
