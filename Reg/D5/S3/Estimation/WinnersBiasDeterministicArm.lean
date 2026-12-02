import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Estimation.WinnersBiasDeterministicArm
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open _root_.D5.Probability.Extremal.WinnersBiasDeterministicArm
open scoped ENNReal

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Estimation.WinnersBiasDeterministicArm

private def coin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure coin where
  measure_univ := by
    norm_num [coin, Measure.smul_apply, Measure.add_apply]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private def law : Measure (Fin 2 → Bool) := Measure.pi fun _ => coin

instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def arms (floor : Bool) (i : Fin 2) (ω : Fin 2 → Bool) : ℝ :=
  if floor = true ∧ i = 1 then 0 else sign (ω i)

private theorem coinIntegral (f : Bool → ℝ) :
    ∫ b, f b ∂coin = (f false + f true) / 2 := by
  rw [coin, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [div_eq_mul_inv, mul_comm, ENNReal.toReal_inv]

private theorem integralEval (i : Fin 2) (f : Bool → ℝ) :
    ∫ ω, f (ω i) ∂law = ∫ b, f b ∂coin :=
  by
    have h := measurePreserving_eval (fun _ : Fin 2 => coin) i
    have hm := integral_map h.aemeasurable
      (Measurable.of_discrete : Measurable f).aestronglyMeasurable
    rw [h.map_eq] at hm
    exact hm.symm

private theorem armsLp (floor : Bool) (i : Fin 2) : MemLp (arms floor i) 2 law :=
  MemLp.of_discrete

private theorem armsCentered (floor : Bool) (i : Fin 2) : ∫ ω, arms floor i ω ∂law = 0 := by
  by_cases hi : floor = true ∧ i = 1
  · simp [arms, hi]
  · simp only [arms, ite_eq_right hi]
    rw [integralEval, coinIntegral]
    norm_num [sign]

private theorem armsIndependent (floor : Bool) : iIndepFun (arms floor) law := by
  exact iIndepFun_pi (μ := fun _ : Fin 2 => coin)
    (X := fun i b => if floor = true ∧ i = 1 then (0 : ℝ) else sign b)
    (fun _ => Measurable.of_discrete.aemeasurable)

private theorem armVariance (floor : Bool) (i : Fin 2) :
    variance (arms floor i) law = if floor = true ∧ i = 1 then 0 else 1 := by
  rw [variance_of_integral_eq_zero (armsLp floor i).aemeasurable (armsCentered floor i)]
  by_cases hi : floor = true ∧ i = 1
  · simp [arms, hi]
  · simp only [arms, ite_eq_right hi]
    rw [integralEval i (fun b => sign b ^ 2), coinIntegral]
    norm_num [sign]

private theorem varianceWithoutFloor : totalVariance law (arms false) = 2 := by
  norm_num [totalVariance, Fin.sum_univ_two, armVariance]

private theorem biasWithFloor : winnerBias law (arms true) = 1 / 2 := by
  unfold winnerBias
  have hmax (ω : Fin 2 → Bool) :
      sSup (Set.range (fun i : Fin 2 => arms true i ω)) = max (sign (ω 0)) 0 := by
    have hr : Set.range (fun i : Fin 2 => arms true i ω) = {sign (ω 0), 0} := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [arms]
      · rintro (rfl | rfl)
        · exact ⟨0, by simp [arms]⟩
        · exact ⟨1, by simp [arms]⟩
    rw [hr, csSup_pair]
  simp_rw [hmax]
  rw [integralEval 0 (fun b => max (sign b) 0), coinIntegral]
  norm_num [sign, max_def]

private theorem noZeroArm (i : Fin 2) : ¬ (∀ᵐ ω ∂law, arms false i ω = 0) := by
  intro h
  obtain ⟨ω, hω⟩ := h.exists
  cases he : ω i <;> norm_num [arms, sign, he] at hω


open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev Parameters :=
  Σ _M : ℕ, Σ Ω : Type, Σ mΩ : MeasurableSpace Ω, @Measure Ω mΩ

private abbrev ArmFamily (p : Parameters) := Fin p.1 → p.2.1 → ℝ

private abbrev signature : Signature where
  Params := Parameters
  State := ArmFamily
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ p Z => @winnerBias p.2.1 p.2.2.1 p.1 p.2.2.2 Z)
    (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature
    (fun _ p Z => sharpConstant p.1 * Real.sqrt (@totalVariance p.2.1 p.2.2.1 p.1 p.2.2.2 Z))
    (fun a => nomatch a)

def arena : Arena where
  signature := signature
  Law r := ∀ (M : ℕ), 2 ≤ M →
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω),
      IsProbabilityMeasure P →
      ∀ (Z : Fin M → Ω → ℝ),
        (∀ i : Fin M, MemLp (Z i) 2 P) →
        (∀ i : Fin M, (∫ ω, Z i ω ∂P) = 0) →
        iIndepFun Z P →
        0 < totalVariance P Z →
        r.readout () ⟨M, Ω, mΩ, P⟩ Z = sharpConstant M * Real.sqrt (totalVariance P Z) →
        ∃ i : Fin M, ∀ᵐ ω ∂P, Z i ω = 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨i, hi⟩ := h 2 le_rfl (Fin 2 → Bool) law inferInstance (arms false)
    (armsLp false) (armsCentered false) (armsIndependent false)
    (by rw [varianceWithoutFloor]; norm_num) rfl
  exact noZeroArm i hi

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨2, Fin 2 → Bool, inferInstance, law⟩, arms true, fun _ _ => 0, ?_⟩
  change winnerBias law (arms true) ≠ winnerBias law (fun (_ : Fin 2) _ => 0)
  rw [biasWithFloor]
  have hzero : winnerBias law (fun (_ : Fin 2) _ => 0) = 0 := by
    have h : Set.range (fun _ : Fin 2 => (0 : ℝ)) = {0} := Set.range_const
    simp [winnerBias, h]
  rw [hzero]
  norm_num

def evidence : Registration arena claim where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      cases i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        cases j
        exact (hj rfl).elim
      · funext a
        exact nomatch a
    · intro a
      exact nomatch a
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      result (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Estimation.WinnersBiasDeterministicArm.unit
  realizationName := `Reg.D5.S3.Estimation.WinnersBiasDeterministicArm.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p Z => @winnerBias p.2.1 p.2.2.1 p.1 p.2.2.2 Z) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.WinnersBiasDeterministicArm
    definition := some {
      owner := `D5.S3.Estimation.WinnersBiasDeterministicArm
      name := `D5.Probability.Extremal.WinnersBiasDeterministicArm.claim
      path := #[] }
    coordinates := #[0, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "domain", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms evidence
#print axioms registration

namespace BinaryStrictness

open scoped BigOperators

private abbrev Parameters := Σ n : ℕ, Fin (n + 2) → ℝ
private abbrev Values (p : Parameters) := Fin (p.1 + 2) → ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters Values (fun _ => ℝ)

private def expectedMaximum {n : ℕ} (p u : Fin (n + 2) → ℝ) : ℝ :=
  ∑ b : Fin (n + 2) → Bool,
    (∏ i, if b i then p i else 1 - p i) *
      Finset.univ.sup' Finset.univ_nonempty
        (fun i => if b i then u i else -(p i * u i / (1 - p i)))

private def actual : Realization signature :=
  realize signature (fun _ p u =>
    Real.sqrt (((p.1 : ℝ) + 1) / (2 * ((p.1 : ℝ) + 2))) *
      Real.sqrt (∑ i, p.2 i * (u i)^2 / (1 - p.2 i))) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ p u => expectedMaximum p.2 u) (fun a => nomatch a)

def arena : Arena where
  signature := signature
  Law r := ∀ {n : ℕ} (p u : Fin (n + 2) → ℝ)
      (_ : ∀ i, 0 < p i) (_ : ∀ i, p i < 1) (_ : ∀ i, 0 < u i),
    expectedMaximum p u < r.readout () ⟨n, p⟩ u

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (n := 0) (fun _ => 1 / 2) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
  exact (lt_irrefl _) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨0, fun _ => 1 / 2⟩, fun _ => 0, fun _ => 1, ?_⟩
  change
    Real.sqrt (((0 : ℕ) + (1 : ℝ)) / (2 * ((0 : ℕ) + (2 : ℝ)))) *
        Real.sqrt (∑ i : Fin 2, (1 / 2 : ℝ) * (0 : ℝ)^2 / (1 - 1 / 2)) ≠
      Real.sqrt (((0 : ℕ) + (1 : ℝ)) / (2 * ((0 : ℕ) + (2 : ℝ)))) *
        Real.sqrt (∑ i : Fin 2, (1 / 2 : ℝ) * (1 : ℝ)^2 / (1 - 1 / 2))
  norm_num [Fin.sum_univ_two]

abbrev sourceStatement := type_of% (@two_point_product_mean_max_lt)

def evidence : Registration arena sourceStatement where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_point_product_mean_max_lt, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@two_point_product_mean_max_lt) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Estimation.WinnersBiasDeterministicArm.BinaryStrictness.unit
  realizationName := `Reg.D5.S3.Estimation.WinnersBiasDeterministicArm.BinaryStrictness.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p u =>
    Real.sqrt (((p.1 : ℝ) + 1) / (2 * ((p.1 : ℝ) + 2))) *
      Real.sqrt (∑ i, p.2 i * (u i)^2 / (1 - p.2 i))) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.WinnersBiasDeterministicArm
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BinaryStrictness

end Reg.D5.S3.Estimation.WinnersBiasDeterministicArm
end
