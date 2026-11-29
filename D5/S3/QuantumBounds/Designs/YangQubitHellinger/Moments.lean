/- GID: D5/S3/QuantumBounds/Designs/YangQubitHellinger/Moments
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/YangQubitHellinger/Moments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Evaluate four traceless qubit contractions against the normalized symmetric projector. -/

import D5.S3.QuantumBounds.Designs.YangQubitHellinger.Tensor
import D5.S3.QuantumBounds.Designs.YangQubitHellinger.Pure

open Matrix
open scoped BigOperators

namespace D5.S3.QuantumBounds.Designs.YangQubitHellinger

noncomputable def contract (A B C D : QubitMatrix) : ℂ :=
  trace (fourTensor A B C D * ((5 : ℂ)⁻¹ • symmetricProjector4))

set_option maxHeartbeats 600000 in
theorem contract_second (X : QubitMatrix) (hX : trace X = 0) :
    contract X X 1 1 = trace (X * X) / 6 := by
  have h11 := traceless_matrix X hX
  rw [contract, trace_four_entries]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, weight, Fin.val_zero, Fin.val_one]
  norm_num [normalizedEntry, Matrix.one_apply, Fin.isValue]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h11]
  ring

set_option maxHeartbeats 600000 in
theorem contract_third (X Y : QubitMatrix) (hX : trace X = 0) (hY : trace Y = 0) :
    contract X X Y 1 = 0 := by
  have hX11 := traceless_matrix X hX
  have hY11 := traceless_matrix Y hY
  rw [contract, trace_four_entries]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, weight, Fin.val_zero, Fin.val_one]
  norm_num [normalizedEntry, Matrix.one_apply, Fin.isValue]
  rw [hX11, hY11]
  ring

set_option maxHeartbeats 600000 in
theorem contract_mixed_fourth (X Y : QubitMatrix) (hX : trace X = 0) (hY : trace Y = 0) :
    contract X X Y Y =
      (trace (X * X) * trace (Y * Y) + 2 * (trace (X * Y)) ^ 2) / 60 := by
  have hX11 := traceless_matrix X hX
  have hY11 := traceless_matrix Y hY
  rw [contract, trace_four_entries]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, weight, Fin.val_zero, Fin.val_one]
  norm_num [normalizedEntry, Matrix.one_apply, Fin.isValue]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hX11, hY11]
  ring

theorem contract_fourth (X : QubitMatrix) (hX : trace X = 0) :
    contract X X X X = (trace (X * X)) ^ 2 / 20 := by
  rw [contract_mixed_fourth X X hX hX]
  ring

end D5.S3.QuantumBounds.Designs.YangQubitHellinger
