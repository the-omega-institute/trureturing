import D5.S3.Analytic.ShiftedXiPoisson.NymanSignedCriticalGapMass
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Zero mass violates the signed estimate even at zero fourth rate and empty tails. -/

set_option autoImplicit false

open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSignedCriticalGapMass

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanSignedCriticalGapMass
  (critical_mass_signed_correction)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (depthRates reciprocalProduct)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing
  (binomialWeight)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanApproachingTail (approachingTripleGapVector)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeGapSplitting (triangle simplexExp)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections
  (higherRemainderMass)
open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (simplexCoords simplex_volume)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory Set

private abbrev Parameters := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℝ, ℕ

private abbrev massSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters
    (fun p => Fin (p.2.1 + 3 + 1) → ℝ) (fun _ => ℝ)

private def actualMass : Realization massSignature :=
  realize massSignature
    (fun _ ⟨m, N, a, k⟩ p => higherRemainderMass m k (N + 3) a p)
    (fun e => nomatch e)

private def zeroMass : Realization massSignature :=
  realize massSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def massArena : Arena where
  signature := massSignature
  Law R := ∀ (m N : ℕ) {a b v : ℝ}, 0 < a → b * v = 1 →
    ∀ (d : ℕ) {D : List ℝ},
      (depthRates m a).Perm (List.replicate (d + 2) b ++ D) →
      (∀ t ∈ D, t < b) →
      ∀ (α β γ : ℝ) (q : Fin N → ℝ), (∀ j, (q j)^2 < v) →
    let A := ∫ z in triangle, simplexExp α β γ z
    let L := fun x y : ℝ => ∫ t in (0 : ℝ)..1, Real.exp (x * t + y * (1-t))
    let S := L α β + L β γ + L γ α
    let Dgap := L α β + γ * A
    let H := α * A + L β γ
    let depthTail := D.map (· / b)
    let gapTail := List.ofFn fun j => (q j) ^ 2 / v
    let MD := reciprocalProduct depthTail (-1)
    let MG := reciprocalProduct gapTail (-1)
    let μD := (depthTail.map fun t => t / (1 - t)).sum
    let μG := (gapTail.map fun t => t / (1 - t)).sum
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ), 0 < k → 0 ≤ r → r < 1 →
      let n := N + 3
      let j := n + k + 1
      let lam := (k : ℝ) * (1 - r)
      let p := approachingTripleGapVector v α β γ (fun _ => r) q k
      let w := ((d : ℝ) + 1) / ((j : ℝ) + d + 1)
      |(1 - r) * R.readout () ⟨m, N, a, k⟩ p / (binomialWeight (d + 1) j * (k : ℝ) ^ 2) -
        (a ^ m)⁻¹ * b ^ (n + 1) * MD * MG / Real.sqrt b * (A + (S / 2 - r / (1-r) * Dgap - (μG + 1 / 4) * H) / k - A * (μD + 3 / 4) * w)| ≤
        C / lam ^ 2

private theorem unit_triangle_integral : (∫ z in triangle, simplexExp 0 0 0 z) = 1 / 2 := by
  have htriangle : triangle = simplexCoords 3 := by
    ext z
    simp only [triangle, simplexCoords, mem_ofPred_eq]
    change (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1) ↔
      (∀ i : Fin 2, 0 ≤ z i) ∧ (∑ i : Fin 2, z i) ≤ 1
    rw [Fin.sum_univ_two]
    constructor
    · rintro ⟨h0,h1,hsum⟩
      refine ⟨fun i => ?_, ?_⟩
      fin_cases i
      · exact h0
      · exact h1
      · exact hsum
    · rintro ⟨hp, hsum⟩
      exact ⟨hp 0, hp 1, hsum⟩
  simp only [simplexExp, mul_zero, add_zero, Real.exp_zero]
  rw [setIntegral_const, measureReal_def, htriangle, simplex_volume 2]
  norm_num


private theorem zero_mass_rejected : ¬ massArena.Law zeroMass := by
  intro h
  have hperm : (depthRates 0 1).Perm (List.replicate (0 + 2) 1 ++ []) := by simp [depthRates]
  obtain ⟨C, hC, hbound⟩ := h 0 0 (a := 1) (b := 1) (v := 1)
    (by norm_num) (by norm_num) 0 (D := []) hperm (by simp) 0 0 0 Fin.elim0 (fun j => j.elim0)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * C + 1)
  have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  have hkNat : 0 < k := by exact_mod_cast hk0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkNat
  have hspecial := hbound k 0 hkNat le_rfl (by norm_num)
  have hL : (∫ t in (0 : ℝ)..1, Real.exp (0*t+0*(1-t))) = 1 := by simp
  norm_num [zeroMass, realize, reciprocalProduct, unit_triangle_integral, hL] at hspecial
  have hlead : (1 : ℝ) / 2 ≤ 1/2 + 5/4/(k:ℝ) - 3/8/((k:ℝ)+5) := by
    apply (le_sub_iff_add_le).2
    have hden : 0 < (k : ℝ) + 5 := by positivity
    have hle := (div_le_div_iff₀ hden hk0).2
      (show (3 : ℝ)/8 * k ≤ (5 : ℝ)/4 * ((k:ℝ) + 5) by linarith)
    linarith
  have herror : |(0 : ℝ) - (1/2 + 5/4/(k:ℝ) - 3/8/((k:ℝ)+5))| ≤ C / (k : ℝ)^2 := by
    convert hspecial using 1
    congr 1
    ring
  rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)] at herror
  have hfin := (le_div_iff₀ (sq_pos_of_pos hk0)).1 (hlead.trans herror)
  have hsquare : (k : ℝ) ≤ (k : ℝ)^2 := by nlinarith [mul_nonneg hk0.le (sub_nonneg.mpr hk1)]
  linarith

def massFamily : Registration massArena (type_of% @critical_mass_signed_correction) where
  actual := actualMass
  bridge := Iff.rfl
  variation := ⟨@critical_mass_signed_correction, zeroMass, zero_mass_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity massArena.Law
    actualMass zeroMass zero_mass_rejected
  dependence := _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass.actual_mass_dependence

def massAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@critical_mass_signed_correction) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanSignedCriticalGapMass.massAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSignedCriticalGapMass.massFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanSignedCriticalGapMass
    definition := none
    coordinates := #[0, 1, 2, 28]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSignedCriticalGapMass
