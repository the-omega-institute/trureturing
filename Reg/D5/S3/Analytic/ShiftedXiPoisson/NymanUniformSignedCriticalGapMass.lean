import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformSignedCriticalGapMass
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Zero mass violates the uniform signed estimate at the unit fourth-gap rate. -/

set_option autoImplicit false

open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformSignedCriticalGapMass

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformSignedCriticalGapMass
  (critical_mass_uniform_signed_correction)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (depthRates depthRemainder reciprocalProduct)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing (binomialWeight)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanApproachingTail (approachingTripleGapVector)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass (criticalKernel)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanSignedCriticalGapMass (gapFraction)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections (higherRemainderMass gapRemainder)
open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords simplex_volume)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory Set
open scoped BigOperators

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
      (depthRates m a).Perm (List.replicate (d + 1) b ++ D) →
      (∀ t ∈ D, t < b) → ∀ (α β γ δ : ℝ), 0 < δ →
    let exponents : Fin 3 → ℝ := ![α, β, γ]
    let depthTail := D.map (· / b)
    let MD := reciprocalProduct depthTail (-1)
    let μD := (depthTail.map fun t => t / (1 - t)).sum
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Fin N → ℝ), (∀ i, (q i) ^ 2 / v ≤ 1 - δ) →
      ∀ (k : ℕ) (lam : ℝ), 0 < k → 0 ≤ lam → lam ≤ (k : ℝ) →
      let gapTail := List.ofFn fun i => (q i) ^ 2 / v
      let MG := reciprocalProduct gapTail (-1)
      let μG := (gapTail.map fun t => t / (1 - t)).sum
      let n := N + 3
      let j := n + k + 1
      let r := 1 - lam / (k : ℝ)
      let p := approachingTripleGapVector v α β γ (fun _ => r) q k
      let w := (d : ℝ) / ((j : ℝ) + d)
      let A := fun t : Fin 3 → ℝ => (∑ i, t i * exponents i) - lam * (1 - ∑ i, t i)
      let Q := fun t : Fin 3 → ℝ => ((∑ i, t i * (exponents i) ^ 2) - (A t) ^ 2) / 2
      let I := ∫ t in simplexCoords 4, Real.exp (A t)
      let L := ∫ t in simplexCoords 4, Real.exp (A t) * (6 + Q t)
      let face := ∫ t : Fin 2 → ℝ in simplexCoords 3,
        Real.exp (β * t 0 + γ * t 1 - lam * (1 - (t 0 + t 1)))
      let H := α * I + face
      let c := (a ^ m)⁻¹ * b ^ (n + 1)
      let den := binomialWeight d j * (k : ℝ) ^ 3
      let F : ℝ → ℝ := fun u => gapRemainder k n p u * depthRemainder m j a (u ^ 2) / den
      let Z := c * (MD * (MG * I) + MD * MG * ((L - μG * H) / k) -
        (MG * I) * MD * (μD + 1) * w)
      let B := c * (-MD * MG * H / k + (MG * I) * MD * w)
      (∫ u in Ioi (0 : ℝ), |F u - (Z + B * gapFraction v u) * criticalKernel b v u|) ≤
        C / ((k : ℝ) ^ 2 * (1 + lam)) ∧
      |R.readout () ⟨m, N, a, k⟩ p / (binomialWeight d j * (k : ℝ) ^ 3) -
        (a ^ m)⁻¹ * b ^ (n + 1) * MD * MG / Real.sqrt b *
          (I + (L - (μG + 1 / 4) * H) / k - I * (μD + 3 / 4) * w)| ≤
        C / ((k : ℝ) ^ 2 * (1 + lam))

private theorem zero_mass_rejected : ¬ massArena.Law zeroMass := by
  intro h
  have hperm : (depthRates 0 1).Perm (List.replicate (1 + 1) 1 ++ []) := by
    simp [depthRates]
  obtain ⟨C, hC, hbound⟩ := h 0 0 (a := 1) (b := 1) (v := 1)
    (by norm_num) (by norm_num) 1 (D := []) hperm (by simp) 0 0 0 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_gt (6 * C)
  have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  have hkNat : 0 < k := by exact_mod_cast hk0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkNat
  have hspecial := (hbound Fin.elim0 (fun j => j.elim0) k 0 hkNat le_rfl hk0.le).2
  have htetrahedron : volume.real (simplexCoords 4) = 1 / 6 := by
    change (volume (simplexCoords (3 + 1))).toReal = _
    rw [simplex_volume]
    norm_num [Nat.factorial]
  have hface : volume.real (simplexCoords 3) = 1 / 2 := by
    change (volume (simplexCoords (2 + 1))).toReal = _
    rw [simplex_volume]
    norm_num [Nat.factorial]
  have hvec (i : Fin 3) : (![0, 0, 0] : Fin 3 → ℝ) i = 0 := by
    fin_cases i <;> rfl
  norm_num [zeroMass, realize, reciprocalProduct, integral_const, hvec, htetrahedron, hface]
    at hspecial
  have hcomparison : (1 / 6 : ℝ) + (7 / 8) / (k : ℝ) -
      (8 : ℝ)⁻¹ * (3 + (k : ℝ) + 1 + 1)⁻¹ =
      1 / 6 + 7 / (8 * (k : ℝ)) - 1 / (8 * (k + 5 : ℝ)) := by
    have hk5 : 0 < (k + 5 : ℝ) := by positivity
    rw [show 3 + (k : ℝ) + 1 + 1 = k + 5 by ring]
    field_simp [hk0.ne', hk5.ne']
  have herror : |-(1 / 6 + 7 / (8 * (k : ℝ)) - 1 / (8 * (k + 5 : ℝ)))| ≤
      C / (k : ℝ) ^ 2 := by
    rw [← hcomparison]
    simpa [Nat.cast_add, Nat.cast_one] using hspecial
  have hcorrection : 1 / (8 * (k + 5 : ℝ)) ≤ 7 / (8 * (k : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith
  have hlower : (1 : ℝ) / 6 ≤ 1 / 6 + 7 / (8 * (k : ℝ)) - 1 / (8 * (k + 5 : ℝ)) := by
    linarith
  rw [abs_neg, abs_of_nonneg (by linarith)] at herror
  have hboundC := (le_div_iff₀ (sq_pos_of_pos hk0)).1 (hlower.trans herror)
  have hsquare : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hk0.le (sub_nonneg.mpr hk1)]
  linarith

def massFamily : Registration massArena (type_of% @critical_mass_uniform_signed_correction) where
  actual := actualMass
  bridge := Iff.rfl
  variation := ⟨@critical_mass_uniform_signed_correction, zeroMass, zero_mass_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity massArena.Law
    actualMass zeroMass zero_mass_rejected
  dependence :=
    _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformCriticalGapMass.actual_mass_dependence

def massAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@critical_mass_uniform_signed_correction) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanUniformSignedCriticalGapMass.massAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformSignedCriticalGapMass.massFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanUniformSignedCriticalGapMass
    definition := none
    coordinates := #[0, 1, 2, 23]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "fn", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformSignedCriticalGapMass
