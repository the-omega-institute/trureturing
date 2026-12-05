import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The critical mass readout must vary with the cutoff. For four unit gap rates
and two unit depth rates, the normalized comparison is a positive constant. -/

set_option autoImplicit false

open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass (critical_mass_uniform_bound)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth (depthRates reciprocalProduct)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing (binomialWeight binomialWeight_one_le)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanApproachingTail (approachingTripleGapVector)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail
  (tetrahedronAverage tetrahedronAverage_eq tetrahedronExp)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections (higherRemainderMass)
open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (simplex_volume)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory

private abbrev Parameters := Σ _ : ℕ, Σ N : ℕ, ℝ × ℝ × ℝ × ℝ × ℝ × (Fin N → ℝ) × ℝ

private abbrev massSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℕ) (fun _ => ℝ)

private def actualMass : Realization massSignature :=
  realize massSignature
    (fun _ ⟨m, N, a, v, α, β, γ, q, r⟩ k =>
      higherRemainderMass m k (N + 3) a
        (approachingTripleGapVector v α β γ (fun _ => r) q k))
    (fun e => nomatch e)

private def zeroMass : Realization massSignature :=
  realize massSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def massArena : Arena where
  signature := massSignature
  Law R := ∀ (m N : ℕ) {a b v : ℝ},
    0 < a → 0 < b → 0 < v → b * v = 1 →
    ∀ (d : ℕ) {D : List ℝ},
      (depthRates m a).Perm (List.replicate (d + 1) b ++ D) →
      (∀ t ∈ D, 0 ≤ t ∧ t < b) →
      ∀ (α β γ : ℝ) (q : Fin N → ℝ), (∀ j, (q j)^2 < v) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ), 0 < k → 0 ≤ r → r ≤ 1 →
        let n := N + 3
        let lam := (k : ℝ) * (1 - r)
        let p := approachingTripleGapVector v α β γ (fun _ => r) q k
        let HD := reciprocalProduct (D.map (· / b)) (-1)
        let HG := reciprocalProduct (List.ofFn fun j => (q j)^2 / v) (-1)
        (1 + lam) * |R.readout () ⟨m, N, a, v, α, β, γ, q, r⟩ k /
            (binomialWeight d (n + k + 1) * (k : ℝ)^3) -
          (a^m)⁻¹ * b^(n + 1) * HD * HG / (6 * Real.sqrt b) *
            tetrahedronAverage α β γ (-lam)| ≤ C / k

private def unitParameters : Parameters := ⟨0, 0, 1, 1, 0, 0, 0, Fin.elim0, 1⟩

private theorem tetrahedronAverage_zero : tetrahedronAverage 0 0 0 0 = 1 := by
  have h (x : Fin 3 → ℝ) : tetrahedronExp 0 0 0 0 x = 1 := by simp [tetrahedronExp]
  rw [tetrahedronAverage_eq]
  simp_rw [h]
  rw [setIntegral_const, measureReal_def, simplex_volume 3]
  norm_num

private theorem cutoff_changes_mass (R : Realization massSignature) (hR : massArena.Law R) :
    ¬ ∀ k : ℕ, R.readout () unitParameters k = R.readout () unitParameters 0 := by
  intro hconstant
  let B := R.readout () unitParameters 0
  have hperm : (depthRates 0 1).Perm (List.replicate (1 + 1) 1 ++ []) := by
    simp [depthRates]
  obtain ⟨C, hC, hbound⟩ := hR 0 0 (a := 1) (b := 1) (v := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 (D := [])
    hperm (by simp) 0 0 0 Fin.elim0 (fun j => j.elim0)
  obtain ⟨k, hk⟩ := exists_nat_gt (6 * (|B| + C))
  have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  have hkNat : 0 < k := by exact_mod_cast hk0
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hkNat
  let den := binomialWeight 1 (3 + k + 1) * (k : ℝ)^3
  have hden : (k : ℝ) ≤ den := by
    have hpow : (k : ℝ) ≤ (k : ℝ)^3 := by
      calc
        _ = (k : ℝ) * 1 := by ring
        _ ≤ (k : ℝ) * (k : ℝ)^2 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hk1) hk0.le
        _ = _ := by ring
    exact hpow.trans (le_mul_of_one_le_left (by positivity) (binomialWeight_one_le _ _))
  have hd : 0 < den := hk0.trans_le hden
  have hspecial := hbound k 1 hkNat (by norm_num) le_rfl
  have herror : |R.readout () unitParameters k / den - 1 / 6| ≤ C / k := by
    simpa [unitParameters, den, reciprocalProduct, tetrahedronAverage_zero] using hspecial
  rw [hconstant k] at herror
  change |B / den - 1 / 6| ≤ C / k at herror
  have hupper : B / den ≤ |B| / k :=
    (div_le_div_of_nonneg_right (le_abs_self _) hd.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hk0 hden)
  have h := (abs_le.mp herror).1
  have hsum : (1 : ℝ) / 6 ≤ (|B| + C) / k := by
    rw [add_div]
    linarith
  have hcontra := (le_div_iff₀ hk0).1 hsum
  linarith

private theorem zero_mass_rejected : ¬ massArena.Law zeroMass := by
  intro h
  exact cutoff_changes_mass _ h (fun _ => rfl)

private theorem actual_mass_dependence : ObservationalDependence massSignature actualMass := by
  intro role
  cases role
  by_contra! h
  exact cutoff_changes_mass actualMass critical_mass_uniform_bound (fun k => h unitParameters k 0)

def massFamily : Registration massArena (type_of% @critical_mass_uniform_bound) where
  actual := actualMass
  bridge := Iff.rfl
  variation := ⟨@critical_mass_uniform_bound, zeroMass, zero_mass_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity massArena.Law
    actualMass zeroMass zero_mass_rejected
  dependence := actual_mass_dependence

def massAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@critical_mass_uniform_bound) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass.massAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass.massFamily
  realizationSource := none
  generated := false
  arena := .source ⟨massArena⟩
  objectArena := .source ⟨massArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source massArena ⟨massFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature actualMass.readout actualMass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass
    definition := none
    coordinates := #[0, 1, 2, 4, 13, 14, 15, 16, 19, 20]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass
