import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
import D5.S3.Analytic.Polynomial.DencilLimitingSecant
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Source-bound registrations for the smooth-correlation error and its bounds. -/

namespace Reg.D5.S3.Analytic.Polynomial.DencilSmoothCorrelation

open _root_.D5.S3.Analytic.Polynomial.DencilEndpointMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit Complex
open scoped ComplexConjugate

noncomputable section

namespace Exact

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ u => -Real.cos u) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {t u : ℝ}, 0 < t → t < 1 → ∀ {k : ℕ}, 0 < k →
    0 < u → u < Real.pi → 0 ≤ Real.cos u →
    let x := R.readout () () u
    let r := exp (-(u : ℂ) * I)
    let M := fun f w => betaRadialMoment f r w
    let J := fun f => M f (fun _ => 1)
    let W := fun f => M f (fun s => 1 - (s : ℂ))
    let T := fun f => M f (fun s => (s : ℂ))
    let g := normalizedBetaG t k
    let L := limitingBetaG t
    let η := normalizedBetaError t k
    let d : ℂ := betaD t k
    normalizedBetaSmoothCorrelation t k u - betaD t k * limitingCorrelationIntegral t x =
      Neg.neg (r * T η + (t : ℂ) * (J η * conj (W g) + d * J L * conj (W η)) +
        (t : ℂ) * d * (d - 1) * (J L * conj (W L))).im / Real.sin u

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hu : 0 < Real.pi / 2 := by positivity
  have huπ : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hc : 0 ≤ Real.cos (Real.pi / 2) := by simp
  have hBad := h (t := 1 / 2) (u := Real.pi / 2) (by norm_num) (by norm_num)
    (k := 1) (by norm_num) hu huπ hc
  have hGood := normalizedBetaSmoothCorrelation_sub_limiting_eq
    (t := 1 / 2) (u := Real.pi / 2) (by norm_num) (by norm_num)
    (k := 1) (by norm_num) hu huπ hc
  change normalizedBetaSmoothCorrelation (1 / 2) 1 (Real.pi / 2) -
    betaD (1 / 2) 1 * limitingCorrelationIntegral (1 / 2) (-1) = _ at hBad
  change normalizedBetaSmoothCorrelation (1 / 2) 1 (Real.pi / 2) -
    betaD (1 / 2) 1 * limitingCorrelationIntegral (1 / 2) (-Real.cos (Real.pi / 2)) = _ at hGood
  rw [Real.cos_pi_div_two, neg_zero] at hGood
  rw [← hGood] at hBad
  have hSecant := (limitingCorrelationIntegral_secant_explicit
    (t := 1 / 2) (x := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at hSecant
  have hd : 0 < betaD (1 / 2) 1 := by unfold betaD; positivity
  have hDiff : 0 < limitingCorrelationIntegral (1 / 2) 0 -
      limitingCorrelationIntegral (1 / 2) (-1) := by linarith
  have hPos := mul_pos hd hDiff
  rw [mul_sub] at hPos
  linarith only [hPos, hBad]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, Real.pi, ?_⟩
  norm_num [actual, realize, Real.cos_pi]

def family : Registration arena (type_of% @normalizedBetaSmoothCorrelation_sub_limiting_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalizedBetaSmoothCorrelation_sub_limiting_eq, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalizedBetaSmoothCorrelation_sub_limiting_eq) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilSmoothCorrelation.Exact.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilSmoothCorrelation.Exact.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ u => -Real.cos u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Exact

namespace Bounds

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ t k => (1 - t) / (k : ℝ)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {t u : ℝ}, 0 < t → t < 1 → ∀ {k : ℕ}, 129 ≤ k →
    0 < u → u < Real.pi → -(3 / 4) ≤ -Real.cos u → -Real.cos u ≤ 0 →
    let x := -Real.cos u
    let e := R.readout () t k
    let Δ := normalizedBetaSmoothCorrelation t k u - betaD t k * limitingCorrelationIntegral t x
    (x ≤ -(1 / 2) → |Δ| < (37 / 25) * e) ∧
    (-(1 / 2) ≤ x → |Δ| < (9 / 5) * e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hu : 0 < Real.pi / 2 := by positivity
  have huπ : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hBounds := h (t := 1 / 2) (u := Real.pi / 2) (by norm_num) (by norm_num)
    (k := 129) (by norm_num) hu huπ (by norm_num [Real.cos_pi_div_two]) (by simp)
  have hBad := hBounds.2 (by simp)
  change |normalizedBetaSmoothCorrelation (1 / 2) 129 (Real.pi / 2) -
    betaD (1 / 2) 129 * limitingCorrelationIntegral (1 / 2) (-Real.cos (Real.pi / 2))| <
    (9 / 5) * (-1) at hBad
  exact (not_lt_of_ge ((by norm_num : (9 / 5 : ℝ) * (-1) ≤ 0).trans (abs_nonneg _))) hBad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 1, 2, ?_⟩
  norm_num [actual, realize]

def family :
    Registration arena (type_of% @abs_normalizedBetaSmoothCorrelation_sub_limiting_lt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@abs_normalizedBetaSmoothCorrelation_sub_limiting_lt, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@abs_normalizedBetaSmoothCorrelation_sub_limiting_lt) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Polynomial.DencilSmoothCorrelation.Bounds.unit
  realizationName := `Reg.D5.S3.Analytic.Polynomial.DencilSmoothCorrelation.Bounds.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ t k => (1 - t) / (k : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "value"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bounds

end

end Reg.D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
