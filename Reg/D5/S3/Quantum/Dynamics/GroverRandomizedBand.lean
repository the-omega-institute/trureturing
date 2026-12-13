import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.GroverRandomizedBand
import Reg.Support.DependentFamily

/-! Source-bound audits of the angle-band width used in Grover's randomized guarantee. -/

namespace Reg.D5.S3.Quantum.Dynamics.GroverRandomizedBand

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Dynamics.GroverRandomizedBand

set_option autoImplicit false

noncomputable section

private abbrev widthSignature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization widthSignature :=
  realize widthSignature (fun _ _ h => Real.sin (2 * h)) (fun e => nomatch e)

private def zeroWidth : Realization widthSignature :=
  realize widthSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence widthSignature actual := by
  intro _
  refine ⟨(), 0, Real.pi / 4, ?_⟩
  change Real.sin (2 * 0) ≠ Real.sin (2 * (Real.pi / 4))
  rw [mul_zero, Real.sin_zero, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    Real.sin_pi_div_two]
  exact zero_ne_one

abbrev minimaxArena : Arena where
  signature := widthSignature
  Law R := ∀ (N : ℕ) {h : ℝ}, 0 < h → h < Real.pi / 4 →
    let w := optimalWeights N (R.readout () () h)
    let band := Set.Icc (Real.pi / 4 - h) (Real.pi / 4 + h)
    IsLottery w ∧
    (∀ θ ∈ band, guarantee N h ≤ success w θ) ∧
    (∃ θ ∈ band, success w θ = guarantee N h) ∧
    (∀ u, IsLottery u →
      ((∀ θ ∈ band, guarantee N h ≤ success u θ) ↔ u = w))

private theorem zeroWidth_minimax : ¬ minimaxArena.Law zeroWidth := by
  intro h
  have hw := (h 0 (h := Real.pi / 8) (by positivity) (by linarith [Real.pi_pos])).1.2
  have he : optimalWeights 0 0 0 = 0 := by
    simp [optimalWeights]
  have hz : optimalWeights 0 0 0 = 1 := by simpa [zeroWidth, realize] using hw
  exact zero_ne_one (he.symm.trans hz)

def minimaxEvidence : Registration minimaxArena (type_of% minimax) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨minimax, zeroWidth, zeroWidth_minimax⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroWidth, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, zeroWidth_minimax⟩
    · intro e
      exact nomatch e
  dependence := dependence

def minimaxRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@minimax) (Realization widthSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.GroverRandomizedBand.minimax.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.GroverRandomizedBand.minimaxEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨minimaxArena⟩
  objectArena := .source ⟨minimaxArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source minimaxArena ⟨minimaxEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize widthSignature (fun _ _ h => Real.sin (2 * h)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.GroverRandomizedBand
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev minimaxZeroArena : Arena where
  signature := widthSignature
  Law R := ∀ {h : ℝ}, 0 < h → h < Real.pi / 4 →
    optimalWeights 0 (Real.sin (2 * h)) 0 = 1 ∧
      guarantee 0 h = (1 - R.readout () () h) / 2

private theorem zeroWidth_minimax_zero : ¬ minimaxZeroArena.Law zeroWidth := by
  intro h
  have hh : 0 < Real.pi / 8 := by positivity
  have hl : Real.pi / 8 < Real.pi / 4 := by linarith [Real.pi_pos]
  have ht := (minimax_zero hh hl).2
  have hz := (h hh hl).2
  change guarantee 0 (Real.pi / 8) = (1 - 0) / 2 at hz
  have hp : 0 < Real.sin (2 * (Real.pi / 8)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  linarith

def minimaxZeroEvidence : Registration minimaxZeroArena (type_of% (@minimax_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨minimax_zero, zeroWidth, zeroWidth_minimax_zero⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroWidth, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, zeroWidth_minimax_zero⟩
    · intro e
      exact nomatch e
  dependence := dependence

def minimaxZeroRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@minimax_zero) (Realization widthSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.GroverRandomizedBand.minimax_zero.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.GroverRandomizedBand.minimaxZeroEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨minimaxZeroArena⟩
  objectArena := .source ⟨minimaxZeroArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source minimaxZeroArena ⟨minimaxZeroEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize widthSignature (fun _ _ h => Real.sin (2 * h)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.GroverRandomizedBand
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.GroverRandomizedBand
