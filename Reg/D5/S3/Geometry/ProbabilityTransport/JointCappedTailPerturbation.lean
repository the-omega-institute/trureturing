import D5.S3.Geometry.ProbabilityTransport.JointCappedTailPerturbation
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-! The cap payoff laws detect interventions on the common mass budget in
their value sets, including at a compact endpoint with unbounded secants. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedTailPerturbation

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.CostTransport.JointCappedTailPerturbation
open _root_.CostTransport.JointCappedCompactDual
open LeanInformationAudit
open Set MeasureTheory
open scoped ENNReal NNReal

noncomputable section

private abbrev BudgetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a)

private def rejected : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ _ => -2) (fun a => nomatch a)

private theorem no_negative_budget {K : Set ℝ} {C p n : FiniteMeasure ℝ}
    (h : Feasible K C (-2) p n) : False := by
  exact (not_le_of_gt (by norm_num : (-2 : ℝ) / 2 < 0))
    (p.mass.coe_nonneg.trans h.2.2.2)

private abbrev comparisonArena : Arena where
  signature := BudgetSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K) (_ : K.Nonempty)
    (F : ℝ → ℝ) (_ : ContinuousOn F K) (C E : FiniteMeasure ℝ)
    (_ : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) (_ : ∀ᵐ t ∂(E : Measure ℝ), t ∈ K)
    (rho : ℝ) (_ : 0 ≤ rho) (b : ℝ),
    let G := fun t => F t - b * t
    let values := fun cap : FiniteMeasure ℝ => {v | ∃ p n : FiniteMeasure ℝ,
      Feasible K cap (O.readout () () rho) p n ∧
        readoutDifference F p n - b * momentDefect p n = v}
    ∃ lo ∈ K, IsMinOn G K lo ∧ ∃ hi ∈ K, IsMaxOn G K hi ∧
      ∃ base added, IsGreatest (values C) base ∧ IsGreatest (values (C + E)) added ∧
        0 ≤ added - base ∧ added - base ≤ (E : Measure ℝ).real K * (G hi - G lo)

private theorem comparison_rejected : ¬ comparisonArena.Law rejected := by
  intro law
  obtain ⟨_, _, _, _, _, _, _, _, base, _⟩ :=
    law (K := {(0 : ℝ)}) isCompact_singleton (singleton_nonempty 0)
      (fun _ => 0) continuousOn_const 0 0 (by simp) (by simp) 0 le_rfl 0
  obtain ⟨p, n, hp, _⟩ := base.1
  exact no_negative_budget hp

def comparisonFamily : Registration comparisonArena (type_of% @exists_fixed_slope_cap_comparison) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_fixed_slope_cap_comparison, rejected, comparison_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    comparisonArena.Law actual rejected comparison_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def comparisonAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_fixed_slope_cap_comparison) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCappedTailPerturbation.exists_fixed_slope_cap_comparison.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedTailPerturbation.comparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨comparisonArena⟩
  objectArena := .source ⟨comparisonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source comparisonArena ⟨comparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedTailPerturbation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "value", "body", "arg",
        "body", "arg", "body", "arg", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev endpointArena : Arena where
  signature := BudgetSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    {a z e : ℝ} (_ : a ∈ K) (_ : z ∈ K)
    (_ : IsMinOn id K a) (_ : IsMaxOn id K z)
    (F : ℝ → ℝ) (_ : ContinuousOn F K) {rho : ℝ} (_ : 0 < rho)
    (C₀ : FiniteMeasure ℝ) (_ : ∀ᵐ t ∂(C₀ : Measure ℝ), t = e)
    (_ : 0 < (C₀ : Measure ℝ) univ)
    (_ : (e = a ∧ ∀ L : ℝ, ∃ t ∈ K, a < t ∧ L < (F t - F a) / (t - a)) ∨
      (e = z ∧ ∀ L : ℝ, ∃ t ∈ K, t < z ∧ (F t - F z) / (t - z) < L)),
    let values := fun E : FiniteMeasure ℝ => {v | ∃ p n : FiniteMeasure ℝ,
      Feasible K (C₀ + E) (O.readout () () rho) p n ∧
        momentDefect p n = 0 ∧ readoutDifference F p n = v}
    let bound := fun (E : FiniteMeasure ℝ) (b v : ℝ) => ∀ p n : FiniteMeasure ℝ,
      Feasible K (C₀ + E) rho p n → readoutDifference F p n - b * momentDefect p n ≤ v
    let optimum := fun E => sSup (values E)
    optimum 0 = 0 ∧
    (∀ E : FiniteMeasure ℝ, (∀ᵐ t ∂(E : Measure ℝ), t ∈ K) →
      IsGreatest (values E) (optimum E) ∧ IsGLB {v | ∃ b, bound E b v} (optimum E) ∧
      ((e = a ∧ 0 < (E : Measure ℝ) (Ioi a)) ∨ (e = z ∧ 0 < (E : Measure ℝ) (Iio z)) →
        ∃ b, bound E b (optimum E))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ E : FiniteMeasure ℝ, (∀ᵐ t ∂(E : Measure ℝ), t ∈ K) →
        (E : Measure ℝ).real K < δ → 0 ≤ optimum E ∧ optimum E < ε) ∧
    ∀ L : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ E : FiniteMeasure ℝ, (∀ᵐ t ∂(E : Measure ℝ), t ∈ K) →
        (E : Measure ℝ).real K < δ → ∀ b : ℝ, bound E b (optimum E) →
          (e = a → L < b) ∧ (e = z → b < L)

/-- Square-root secants are unbounded at the lower endpoint of the unit interval. -/
private theorem sqrt_secants (L : ℝ) :
    ∃ t ∈ Icc (0 : ℝ) 1, 0 < t ∧ L < (Real.sqrt t - Real.sqrt 0) / (t - 0) := by
  let u := 1 / (|L| + 2)
  have denom_pos : 0 < |L| + 2 := by positivity
  have u_pos : 0 < u := one_div_pos.mpr denom_pos
  have u_le : u ≤ 1 := (div_le_iff₀ denom_pos).mpr (by linarith [abs_nonneg L])
  have cancel : (|L| + 2) * u = 1 := mul_one_div_cancel denom_pos.ne'
  have slope_mul : L * u < 1 := by
    have h := mul_le_mul_of_nonneg_right (le_abs_self L) u_pos.le
    linarith only [h, cancel, u_pos]
  have square_pos : 0 < u ^ 2 := pow_pos u_pos _
  have square_le : u ^ 2 ≤ 1 := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left u_le u_pos.le).trans (by simpa using u_le)
  refine ⟨u ^ 2, ⟨square_pos.le, square_le⟩, square_pos, ?_⟩
  rw [Real.sqrt_zero, sub_zero, sub_zero, Real.sqrt_sq u_pos.le]
  apply (lt_div_iff₀ square_pos).mpr
  calc
    L * u ^ 2 = (L * u) * u := by ring
    _ < 1 * u := mul_lt_mul_of_pos_right slope_mul u_pos
    _ = u := one_mul u

private theorem endpoint_rejected : ¬ endpointArena.Law rejected := by
  intro law
  let C₀ : FiniteMeasure ℝ := ⟨Measure.dirac (0 : ℝ), inferInstance⟩
  have supp : ∀ᵐ t ∂(C₀ : Measure ℝ), t = (0 : ℝ) := by
    change ∀ᵐ t ∂Measure.dirac (0 : ℝ), t = 0
    simp [ae_dirac_eq]
  have cap_pos : 0 < (C₀ : Measure ℝ) univ := by
    change 0 < Measure.dirac (0 : ℝ) univ
    simp
  have minA : IsMinOn id (Icc (0 : ℝ) 1) 0 := fun _ ht => ht.1
  have maxZ : IsMaxOn id (Icc (0 : ℝ) 1) 1 := fun _ ht => ht.2
  have result := law (K := Icc (0 : ℝ) 1) isCompact_Icc
    (a := 0) (z := 1) (e := 0) (by norm_num) (by norm_num) minA maxZ
    Real.sqrt Real.continuous_sqrt.continuousOn (rho := 1) (by norm_num)
    C₀ supp cap_pos (Or.inl ⟨rfl, sqrt_secants⟩)
  have primal := (result.2.1 0 (by simp)).1
  obtain ⟨p, n, hp, _, _⟩ := primal.1
  exact no_negative_budget hp

def endpointFamily : Registration endpointArena (type_of% @endpoint_cap_perturbation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_cap_perturbation, rejected, endpoint_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    endpointArena.Law actual rejected endpoint_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def endpointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpoint_cap_perturbation) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCappedTailPerturbation.endpoint_cap_perturbation.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedTailPerturbation.endpointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena⟩
  objectArena := .source ⟨endpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena ⟨endpointFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedTailPerturbation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value", "body", "arg", "body", "arg", "body", "arg", "body", "fn", "arg",
        "fn", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedTailPerturbation
