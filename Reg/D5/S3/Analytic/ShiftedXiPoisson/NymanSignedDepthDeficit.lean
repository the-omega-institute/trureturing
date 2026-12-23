import D5.S3.Analytic.ShiftedXiPoisson.NymanSignedDepthDeficit
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The signed correction at zero spectral argument detects removal of the depth remainder. -/

set_option autoImplicit false

open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSignedDepthDeficit

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanSignedDepthDeficit
  (normalizedRemainder_signed_deficit)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (positiveRemainder reciprocalProduct)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing (binomialWeight)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev Parameters := Σ _ : List ℝ, Σ _ : ℝ, Σ _ : ℕ, Σ _ : List ℝ, ℕ

private abbrev depthSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℝ) (fun _ => ℝ)

private def actualRemainder : Realization depthSignature :=
  realize depthSignature
    (fun _ ⟨_, _, _, D, n⟩ s => positiveRemainder D n s)
    (fun e => nomatch e)

private def zeroRemainder : Realization depthSignature :=
  realize depthSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def depthArena : Arena where
  signature := depthSignature
  Law R := ∀ {tail : List ℝ} {b : ℝ}, 0 < b →
    (∀ r ∈ tail, 0 ≤ r ∧ r < b) → ∀ d : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : List ℝ),
        D.Perm (List.replicate (d + 2) b ++ tail) → ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
          let T := tail.map (· / b)
          let M := reciprocalProduct T (-1)
          let μ := (T.map fun t => t / (1 - t)).sum
          |M - (1 + b * s) * (R.readout () ⟨tail, b, d, D, n⟩ s /
            (b ^ n * binomialWeight (d + 1) n)) -
            M * (μ + b * s / (1 + b * s)) * (((d : ℝ) + 1) / ((n : ℝ) + d + 1))| ≤
              C / ((n : ℝ) + 1)^2

private theorem zero_remainder_rejected : ¬ depthArena.Law zeroRemainder := by
  intro h
  obtain ⟨C, _hC, hbound⟩ := h (tail := []) (b := 1) zero_lt_one (by simp) 0
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hs := hbound [1, 1] (List.Perm.refl _) n 0 le_rfl
  norm_num [zeroRemainder, realize, reciprocalProduct] at hs
  have h := (le_div_iff₀ (show 0 < ((n : ℝ) + 1)^2 by positivity)).mp hs
  nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]

private theorem actual_remainder_dependence : ObservationalDependence depthSignature actualRemainder := by
  intro role
  cases role
  by_contra! h
  have hsame := h ⟨[], 1, 0, [1, 1], 0⟩ (0 : ℝ) 1
  norm_num [actualRemainder, realize, positiveRemainder, reciprocalProduct] at hsame

def depthFamily : Registration depthArena (type_of% @normalizedRemainder_signed_deficit) where
  actual := actualRemainder
  bridge := Iff.rfl
  variation := ⟨@normalizedRemainder_signed_deficit, zeroRemainder, zero_remainder_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity depthArena.Law
    actualRemainder zeroRemainder zero_remainder_rejected
  dependence := actual_remainder_dependence

def depthAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalizedRemainder_signed_deficit) (Realization depthSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanSignedDepthDeficit.depthAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSignedDepthDeficit.depthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨depthArena⟩
  objectArena := .source ⟨depthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source depthArena ⟨depthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize depthSignature actualRemainder.readout actualRemainder.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanSignedDepthDeficit
    definition := none
    coordinates := #[0, 1, 4, 6, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg", "arg",
        "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSignedDepthDeficit
