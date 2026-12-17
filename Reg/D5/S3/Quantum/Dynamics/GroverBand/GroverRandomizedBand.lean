import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.GroverBand.GroverRandomizedBand
import Reg.Support.DependentFamily

/-! Source-bound audits of the angle-band width used in Grover's randomized guarantee. -/

namespace Reg.D5.S3.Quantum.Dynamics.GroverBand.GroverRandomizedBand

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Dynamics.GroverBand.GroverRandomizedBand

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
  unitName := `D5.S3.Quantum.Dynamics.GroverBand.GroverRandomizedBand.minimax.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.GroverBand.GroverRandomizedBand.minimaxEvidence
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
    owner := `D5.S3.Quantum.Dynamics.GroverBand.GroverRandomizedBand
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

end

end Reg.D5.S3.Quantum.Dynamics.GroverBand.GroverRandomizedBand
