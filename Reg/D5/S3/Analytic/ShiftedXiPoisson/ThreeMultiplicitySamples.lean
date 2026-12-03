import D5.S3.Analytic.ShiftedXiPoisson.ThreeMultiplicitySamples
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The classification depends on the actual Nyman coefficient readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.ThreeMultiplicitySamples

open _root_.D5.S3.Analytic.ShiftedXiPoisson.ThreeMultiplicitySamples
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples (finiteMultiplicityWeights)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition (multiplicityProfile)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ → ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ w => multiplicityCoefficient w) (fun e => nomatch e)

private def constantReadout (c : ℝ) : Realization signature :=
  realize signature (fun _ _ _ _ => c) (fun e => nomatch e)

private theorem zero_coefficient {M : ℕ} (k : ℝ) :
    multiplicityCoefficient (finiteMultiplicityWeights (fun _ : Fin M => 0)) k = 0 := by
  have h : finiteMultiplicityWeights (fun _ : Fin M => (0 : ℝ)) = fun _ => 0 := by
    funext n
    simp [finiteMultiplicityWeights]
  simp [multiplicityCoefficient, multiplicityProfile, h]

private theorem coefficient_at_zero (w : ℕ → ℝ) :
    multiplicityCoefficient w 0 = 4 * Real.pi * (∑' n : ℕ, (n+1 : ℝ) * w n) := by
  simp [multiplicityCoefficient, multiplicityProfile]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let oneWeight (n : ℕ) : ℝ := if n = 0 then 1 else 0
  refine ⟨(), oneWeight, (fun _ => 0), ?_⟩
  intro h
  have he : multiplicityCoefficient oneWeight 0 = multiplicityCoefficient (fun _ => 0) 0 :=
    congrFun h 0
  have hsum : (∑' n : ℕ, (n+1 : ℝ) * oneWeight n) = 1 := by
    rw [tsum_eq_single 0]
    · simp [oneWeight]
    · intro n hn
      simp [oneWeight, hn]
  rw [coefficient_at_zero, coefficient_at_zero, hsum] at he
  simp at he

private def arena : Arena where
  signature := signature
  Law R := ∀ (k : Fin 3 → ℝ), (∀ i, 0 ≤ k i) → StrictMono k →
    ((∀ w v : Fin 3 → ℝ, (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ v i) →
      (∀ i, R.readout () () (finiteMultiplicityWeights w) (k i) =
        multiplicityCoefficient (finiteMultiplicityWeights v) (k i)) → w = v) ↔
    let a := k 0 / (1 + k 0)
    let b := k 1 / (1 + k 1)
    let c := k 2 / (1 + k 2)
    a*b + a*c + b*c ≠ (a+b)*(a+c)*(b+c))

private theorem rejected_law : ¬ arena.Law (constantReadout 0) := by
  intro h
  let k : Fin 3 → ℝ := ![0, 1/2, 1]
  have hk (i : Fin 3) : 0 ≤ k i := by
    fin_cases i <;> norm_num [k]
  have hmono : StrictMono k := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [k] at *
  have hsep := (h k hk hmono).mpr (by norm_num [k])
  have he := hsep (fun _ => 1) (fun _ => 0) (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun i => (zero_coefficient (k i)).symm)
  have hz := congrFun he (0 : Fin 3)
  norm_num at hz

def family : Registration arena (type_of% @three_samples_distinguish_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_samples_distinguish_iff, constantReadout 0, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual (constantReadout 0) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_samples_distinguish_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.ThreeMultiplicitySamples.three_samples_distinguish_iff.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.ThreeMultiplicitySamples.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.ThreeMultiplicitySamples
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "body", "body",
        "domain", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.ThreeMultiplicitySamples
