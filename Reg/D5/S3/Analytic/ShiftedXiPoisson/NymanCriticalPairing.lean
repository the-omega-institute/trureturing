import D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapSeries

/-! Dependent readout of the coefficients paired at the critical radius. -/

set_option autoImplicit false

open LeanInformationAudit Filter
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth (depthRates reciprocalProduct)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections (higherRemainderMass)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapSeries (finiteGapSeriesTerm)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev pairSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, Σ _ : ℕ, ℝ)
    (fun inputs => Fin (inputs.2.1 + 1) → ℝ) (fun _ => ℕ → ℝ)

private def coefficientReadout : Realization pairSignature :=
  realize pairSignature (fun _ inputs p => finiteGapSeriesTerm inputs.1 inputs.2.1 inputs.2.2 p)
    (fun e => nomatch e)

private def zeroReadout : Realization pairSignature :=
  realize pairSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def pairArena : Arena where
  signature := pairSignature
  Law R := ∀ (m n : ℕ) {a : ℝ}, 0 < a → ∀ (p : Fin (n + 1) → ℝ) {b v : ℝ},
    0 < b → b * v = 1 → ∀ (d g : ℕ) {depthTail gapTail : List ℝ},
    (depthRates m a).Perm (List.replicate (d + 1) b ++ depthTail) →
    (List.ofFn fun i => (p i) ^ 2).Perm (List.replicate (g + 1) v ++ gapTail) →
    (∀ r ∈ depthTail, 0 ≤ r ∧ r < b) → (∀ r ∈ gapTail, 0 ≤ r ∧ r < v) →
    let A := fun k => higherRemainderMass m k n a p
    let T := R.readout () ⟨m, n, a⟩ p
    let S := fun N => ∑ k ∈ Finset.range N, (T (2 * k) + T (2 * k + 1))
    let c := (a ^ m)⁻¹ * b ^ (n + 1) *
      reciprocalProduct (depthTail.map (· / b)) (-1) *
      reciprocalProduct (gapTail.map (· / v)) (-1) /
      (Real.sqrt b * (d.factorial : ℝ) * (g.factorial : ℝ))
    0 < c ∧
      Tendsto (fun k : ℕ => A k / (k : ℝ) ^ (d + g)) atTop (𝓝 c) ∧
      (d + g = 0 → Tendsto S atTop (𝓝 (A 0 - c))) ∧
      (0 < d + g → Tendsto S atTop atBot)

private theorem zeroReadoutRejected : ¬ pairArena.Law zeroReadout := by
  intro h
  have hdepth : (depthRates 0 1).Perm (List.replicate (1 + 1) 1 ++ []) := by
    simp [depthRates]
  have hgap : (List.ofFn (fun _ : Fin 1 => (1 : ℝ) ^ 2)).Perm
      (List.replicate (0 + 1) 1 ++ []) := by
    simp [List.ofFn_succ]
  have hdiv := (h 0 0 (a := 1) one_pos (fun _ => 1) (b := 1) (v := 1) one_pos
    (by norm_num) 1 0 hdepth hgap (by simp) (by simp)).2.2.2 (by decide)
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop atBot := by
    simpa [zeroReadout, realize] using hdiv
  exact not_tendsto_const_atBot (0 : ℝ) (atTop : Filter ℕ) hz

def pairFamily : Registration pairArena (type_of% @finite_gap_series_critical_pairing) where
  actual := coefficientReadout
  bridge := Iff.rfl
  variation := ⟨@finite_gap_series_critical_pairing, zeroReadout, zeroReadoutRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity pairArena.Law
    coefficientReadout zeroReadout zeroReadoutRejected
  dependence :=
    _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapSeries.seriesFamily.dependence

def pairingAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_gap_series_critical_pairing) (Realization pairSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing.pairingAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing.pairFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena⟩
  objectArena := .source ⟨pairArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairArena ⟨pairFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSignature coefficientReadout.readout coefficientReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing
