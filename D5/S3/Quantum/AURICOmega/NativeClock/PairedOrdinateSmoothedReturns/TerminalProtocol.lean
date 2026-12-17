/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/TerminalProtocol
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gate-level terminal probabilities for independent common-reflection draws. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.TerminalProtocol

open Matrix
open PairedCoordinates PhysicalChannel BellMeasurement IndependentGateComposition
open RayMeasurements PhysicalReturnFormulas ReturnNorm
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralGate

abbrev Draw := GateLabel × Fin 2

/-- The second coordinate chooses the common reflection of both gate labels. -/
noncomputable def drawGate (draw : Draw) : Matrix Signal Signal ℝ :=
  physicalGate (if draw.2 = 0 then draw.1 else reflected draw.1)

/-- Each original label has two equally weighted sign outcomes. -/
noncomputable def drawWeight (weight : GateLabel → ℝ) (draw : Draw) : ℝ :=
  weight draw.1 / 2

private theorem draw_channel (weight : GateLabel → ℝ) :
    (∑ draw, drawWeight weight draw • conjugation (drawGate draw)) =
      physicalPairedChannel weight := by
  rw [Fintype.sum_prod_type]
  change (∑ label, ∑ sign : Fin 2, (weight label/2) •
    conjugation (physicalGate (if sign = 0 then label else reflected label))) =
      ∑ label, weight label • ((1/2 : ℝ) •
        (conjugation (physicalGate label) + conjugation (physicalGate (reflected label))))
  apply Finset.sum_congr rfl
  intro label _
  rw [Fin.sum_univ_two]
  simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, smul_add, smul_smul]
  rw [show weight label * (1/2) = weight label/2 by ring]

private theorem two_draw_channel (weight : GateLabel → ℝ) :
    (∑ i : Draw, ∑ j : Draw, (drawWeight weight i * drawWeight weight j) •
      conjugation (drawGate i * drawGate j)) =
        physicalPairedChannel weight * physicalPairedChannel weight := by
  rw [independent_channel_square, draw_channel]

private noncomputable def rayReadout (q : Fin 12) :
    Matrix Coordinate Coordinate ℝ →ₗ[ℝ] ℝ where
  toFun C := physicalRayReturn C q
  map_add' C D := by unfold physicalRayReturn; rw [add_mulVec, dotProduct_add]
  map_smul' c C := by unfold physicalRayReturn; rw [smul_mulVec, dotProduct_smul]; rfl

private noncomputable def rayAverage : Matrix Coordinate Coordinate ℝ →ₗ[ℝ] ℝ :=
  (1/12 : ℝ) • ∑ q : Fin 12, rayReadout q

private theorem rayAverage_apply (C : Matrix Coordinate Coordinate ℝ) :
    rayAverage C = (∑ q : Fin 12, physicalRayReturn C q)/12 := by
  simp [rayAverage, rayReadout, div_eq_mul_inv, mul_comm]

/-- The Bell return of a realized gate, using the normalized signal-reference overlap. -/
noncomputable def gateBellReturn (gate : Matrix Signal Signal ℝ) : ℝ :=
  (gate.trace/4)^2

/-- The uniform twelve-ray same-state return of a realized gate. -/
noncomputable def gateRayReturn (gate : Matrix Signal Signal ℝ) : ℝ :=
  (∑ q : Fin 12, physicalRayReturn (conjugation gate) q)/12

/-- The actual weighted word expectations agree with the one- and two-use channel
readouts. For a probability law the weights are nonnegative and sum to one. -/
theorem independent_word_return_expectations (weight : GateLabel → ℝ) :
    let C := physicalPairedChannel weight
    (∑ i, drawWeight weight i * gateBellReturn (drawGate i)) = C.trace/16 ∧
    (∑ ij : Draw × Draw, (drawWeight weight ij.1 * drawWeight weight ij.2) *
      gateBellReturn (drawGate ij.1 * drawGate ij.2)) = (C*C).trace/16 ∧
    (∑ i, drawWeight weight i * gateRayReturn (drawGate i)) =
      (∑ q : Fin 12, physicalRayReturn C q)/12 ∧
    (∑ ij : Draw × Draw, (drawWeight weight ij.1 * drawWeight weight ij.2) *
      gateRayReturn (drawGate ij.1 * drawGate ij.2)) =
        (∑ q : Fin 12, physicalRayReturn (C*C) q)/12 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have result := mean_bell_probability (drawWeight weight) drawGate
    rw [draw_channel] at result
    simpa only [gateBellReturn, bell_overlap] using result
  · have result := mean_bell_probability
      (fun ij : Draw × Draw => drawWeight weight ij.1 * drawWeight weight ij.2)
      (fun ij => drawGate ij.1 * drawGate ij.2)
    rw [Fintype.sum_prod_type (f := fun ij : Draw × Draw =>
      (drawWeight weight ij.1 * drawWeight weight ij.2) •
        conjugation (drawGate ij.1 * drawGate ij.2)), two_draw_channel] at result
    simpa only [gateBellReturn, bell_overlap] using result
  · simp_rw [gateRayReturn, ← rayAverage_apply]
    rw [← draw_channel weight, map_sum]
    simp [LinearMap.map_smul, smul_eq_mul]
  · simp_rw [gateRayReturn, ← rayAverage_apply]
    rw [Fintype.sum_prod_type, ← two_draw_channel weight, map_sum]
    simp [LinearMap.map_smul, smul_eq_mul]

/-- Retracing one specific gate with its common reflection gives the identity. -/
theorem undo_same_gate (label : GateLabel) :
    physicalGate (reflected label) * physicalGate label = 1 := by
  have undo := congrArg (fun A : Matrix Signal Signal ℚ => A.map (Rat.castHom ℝ))
    (gate_orthogonal label.1 label.2)
  change ((gate label.1 label.2)ᵀ * gate label.1 label.2).map (Rat.castHom ℝ) = _ at undo
  rw [← gate_reflection] at undo
  simpa only [physicalGate, reflected, Matrix.map_mul (f := Rat.castHom ℝ),
    Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _)] using undo

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.TerminalProtocol
