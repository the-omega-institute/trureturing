import D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentInstability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The modulus obstruction depends on the full-line coefficient observation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped BigOperators

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentInstability

open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentInstability
open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition (multiplicityProfile)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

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
  Law R := ∀ (n q : ℕ), 2 ≤ n →
    ∃ w v : ℕ → ℝ,
      (∀ i, 0 ≤ w i ∧ 0 ≤ v i) ∧
      (∀ i, 2 * n ≤ i → w i = 0 ∧ v i = 0) ∧
      (∑' i, w i) = 1 ∧ (∑' i, v i) = 1 ∧
      (∑' i : ℕ, (i + 1 : ℝ) * w i) = (∑' i : ℕ, (i + 1 : ℝ) * v i) ∧
      (∑' i : ℕ, w i * (i + 1 : ℝ)^q) ≤ 2 - (((2 * n : ℕ) : ℝ)^q)⁻¹ ∧
      (∑' i : ℕ, v i * (i + 1 : ℝ)^q) ≤ 2 - (((2 * n : ℕ) : ℝ)^q)⁻¹ ∧
      (∑' i : ℕ, (i + 1 : ℝ) * |w i - v i|) = 3 * (n : ℝ) / ((2 * n : ℕ) : ℝ)^q ∧
      ∀ k ∈ Icc (0 : ℝ) 1, |R.readout () () w k - R.readout () () v k| ≤
        2 * Real.pi / (((2 * n : ℕ) : ℝ)^q * (8 : ℝ)^(n-1))

private theorem coordinates_rejected : ¬ arena.Law coordinates := by
  intro law
  obtain ⟨w, v, _, hsupport, _, _, _, _, _, hdistance, hcurve⟩ :=
    law 2 2 le_rfl
  change ∀ k ∈ Icc (0 : ℝ) 1, |coordinateReadout w k - coordinateReadout v k| ≤ _ at hcurve
  norm_num at hcurve hdistance
  have bound (k : ℝ) (hk : k ∈ Icc (0 : ℝ) 1) :
      |coordinateReadout w k - coordinateReadout v k| ≤ 1 / 4 := by
    exact (hcurve k hk.1 hk.2).trans (by linarith [Real.pi_lt_four])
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

private theorem coefficient_at_zero (w : ℕ → ℝ) :
    multiplicityCoefficient w 0 = 4 * Real.pi * (∑' i : ℕ, (i + 1 : ℝ) * w i) := by
  simp [multiplicityCoefficient, multiplicityProfile]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let atom (i : ℕ) : ℝ := if i = 0 then 1 else 0
  refine ⟨(), atom, (fun _ => 0), ?_⟩
  intro h
  have he : multiplicityCoefficient atom 0 = multiplicityCoefficient (fun _ => 0) 0 :=
    congrFun h 0
  have hmass : (∑' i : ℕ, (i + 1 : ℝ) * atom i) = 1 := by
    rw [tsum_eq_single 0]
    · simp [atom]
    · intro i hi
      simp [atom, hi]
  rw [coefficient_at_zero, coefficient_at_zero, hmass] at he
  simp at he

def family : Registration arena (type_of% @bounded_moment_coefficient_instability) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨bounded_moment_coefficient_instability, coordinates, coordinates_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual coordinates coordinates_rejected
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bounded_moment_coefficient_instability) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentInstability.bounded_moment_coefficient_instability.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentInstability.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentInstability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg",
        "body", "body", "fn", "arg", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentInstability
