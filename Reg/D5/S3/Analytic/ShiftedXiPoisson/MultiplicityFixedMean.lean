import D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples

/-! The feasible first moments and the stability witnesses depend on moment admissibility. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped BigOperators

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean

open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean
open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ q => ((2 : ℝ) ^ q - 1)⁻¹) (fun e => nomatch e)

private def shortened : Realization signature :=
  realize signature (fun _ _ _ => 1 / 6) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 2, 3, ?_⟩
  norm_num [actual, realize]

namespace Interval

private def arena : Arena where
  signature := signature
  Law R := ∀ (q : ℕ), 2 ≤ q → ∀ s : ℝ,
    (∃ w, admissibleAtMean q s w) ↔ s ∈ Icc 1 (1 + R.readout () () q)

private theorem rejected_law : ¬ arena.Law shortened := by
  intro h
  have hreal : (1 + 1 / 3 : ℝ) ∈ Icc 1 (1 + ((2 : ℝ) ^ (2 : ℕ) - 1)⁻¹) := by
    constructor <;> norm_num
  have hfeasible := (admissible_mean_iff 2 le_rfl _).2 hreal
  have hw := (h 2 le_rfl _).1 hfeasible
  have hbad := hw.2
  change (1 + 1 / 3 : ℝ) ≤ 1 + 1 / 6 at hbad
  norm_num at hbad

def family : Registration arena (type_of% @admissible_mean_iff) where
  actual := actual
  bridge := by simp [arena, actual, realize]
  variation := ⟨by simpa [arena, actual, realize] using @admissible_mean_iff, shortened, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual shortened rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@admissible_mean_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean.admissible_mean_iff.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean.Interval.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Interval

namespace Endpoints

private def arena : Arena where
  signature := signature
  Law R := ∀ (q : ℕ), 2 ≤ q → ∀ s : ℝ,
    (s = 1 ∨ s = 1 + R.readout () () q) → ∃! w, admissibleAtMean q s w

private theorem rejected_law : ¬ arena.Law shortened := by
  intro h
  have hs : (1 + 1 / 6 : ℝ) = 1 + shortened.readout () () 2 := rfl
  have hU := h 2 le_rfl (1 + 1 / 6) (Or.inr hs)
  obtain ⟨τ, hτ, _, _, hPair⟩ :=
    fixed_mean_coefficient_instability 2 le_rfl (1 + 1 / 6) (by norm_num) (by norm_num)
  obtain ⟨w, v, hw, hv, _, _, _, hdist, _⟩ := hPair 2 le_rfl
  have heq := hU.unique hw hv
  rw [heq] at hdist
  norm_num at hdist
  linarith

def family : Registration arena (type_of% @admissible_endpoint_unique) where
  actual := actual
  bridge := by simp [arena, actual, realize]
  variation := ⟨by simpa [arena, actual, realize] using @admissible_endpoint_unique, shortened, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual shortened rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@admissible_endpoint_unique) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean.admissible_endpoint_unique.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean.Endpoints.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Endpoints

namespace Interior

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ → ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ w => multiplicityCoefficient w) (fun e => nomatch e)

private def coordinateReadout (w : ℕ → ℝ) (k : ℝ) : ℝ :=
  16 * (if k = 0 then w 0 else if k = 1 / 4 then w 1 else if k = 1 / 2 then w 2 else w 3)

private def coordinates : Realization signature :=
  realize signature (fun _ _ w => coordinateReadout w) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (q : ℕ), 2 ≤ q → ∀ s : ℝ,
    1 < s → s < 1 + ((2 : ℝ) ^ q - 1)⁻¹ →
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      τ = min (((2 : ℝ) ^ q - 1) * (s - 1)) (1 - ((2 : ℝ) ^ q - 1) * (s - 1)) / 2 ∧
      ∀ n : ℕ, 2 ≤ n →
      ∃ w v : ℕ → ℝ, admissibleAtMean q s w ∧ admissibleAtMean q s v ∧
        (∑' i : ℕ, (i + 1 : ℝ) ^ q * w i) ≤
          2 - (1 - ((2 : ℝ) ^ q - 1) * (s - 1)) / 2 - τ / ((2 * n : ℕ) : ℝ) ^ q ∧
        (∑' i : ℕ, (i + 1 : ℝ) ^ q * v i) ≤
          2 - (1 - ((2 : ℝ) ^ q - 1) * (s - 1)) / 2 - τ / ((2 * n : ℕ) : ℝ) ^ q ∧
        (∀ i, 2 * n ≤ i → w i = 0 ∧ v i = 0) ∧
        (∑' i : ℕ, (i + 1 : ℝ) * |w i - v i|) =
          τ * (3 * (n : ℝ) / ((2 * n : ℕ) : ℝ) ^ q) ∧
        ∀ k ∈ Icc (0 : ℝ) 1,
          |R.readout () () w k - R.readout () () v k| ≤
            τ * (2 * Real.pi / (((2 * n : ℕ) : ℝ) ^ q * (8 : ℝ) ^ (n - 1)))

private theorem coordinates_rejected : ¬ arena.Law coordinates := by
  intro law
  obtain ⟨τ, hτ, _, _, hPair⟩ := law 2 le_rfl (7 / 6) (by norm_num) (by norm_num)
  obtain ⟨w, v, _, _, _, _, hsupport, hdistance, hcurve⟩ := hPair 2 le_rfl
  change ∀ k ∈ Icc (0 : ℝ) 1, |coordinateReadout w k - coordinateReadout v k| ≤ _ at hcurve
  norm_num at hcurve hdistance
  have bound (k : ℝ) (hk : k ∈ Icc (0 : ℝ) 1) :
      |coordinateReadout w k - coordinateReadout v k| ≤ τ / 4 := by
    refine (hcurve k hk.1 hk.2).trans ?_
    have hpi := mul_le_mul_of_nonneg_left Real.pi_lt_four.le hτ.le
    linarith
  have h0 := bound 0 (by constructor <;> norm_num)
  have h1 := bound (1 / 4) (by constructor <;> norm_num)
  have h2 := bound (1 / 2) (by constructor <;> norm_num)
  have h3 := bound 1 (by constructor <;> norm_num)
  norm_num [coordinateReadout] at h0 h1 h2 h3
  simp_rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at h0 h1 h2 h3
  rw [tsum_eq_sum (s := Finset.range 4)] at hdistance
  · norm_num [Finset.sum_range_succ] at hdistance
    linarith
  · intro i hi
    have h : 4 ≤ i := Nat.le_of_not_gt (by simpa using hi)
    obtain ⟨hw, hv⟩ := hsupport i h
    simp [hw, hv]

def family : Registration arena (type_of% @fixed_mean_coefficient_instability) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fixed_mean_coefficient_instability, coordinates, coordinates_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual coordinates coordinates_rejected
  dependence := _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples.dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_mean_coefficient_instability) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean.fixed_mean_coefficient_instability.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean.Interior.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "body",
        "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "body", "body",
        "fn", "arg", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Interior

end Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityFixedMean
