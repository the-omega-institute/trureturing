/- GID: D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64TwoSheetPurity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform native Hurwitz gates depolarize rational matrix blocks and determine the purity after every positive number of two-sheet steps. -/

import D5.S3.Quantum.AURICOmega.HurwitzGateRelation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity

abbrev Axis := Fin 4
abbrev Mat := Matrix Axis Axis ℚ
abbrev Index := Bool × Axis
abbrev State := Matrix Index Index ℚ

open NativeCyclicSpinObstruction (axisI axisJ axisK)

private def basis (j : Axis) : Quaternion ℚ := ![1, axisI, axisJ, axisK] j

private def coord (q : Quaternion ℚ) (i : Axis) : ℚ := ![q.re, q.imI, q.imJ, q.imK] i

/-- Column j gives the registered signed gate acting on the j-th quaternion basis vector. -/
def gateMatrix (g : Fin 64) : Mat := fun i j => coord (HurwitzGateRelation.action g (basis j)) i

/-- The four-dimensional channel obtained by discarding a uniformly drawn native address. -/
def gateMean (X : Mat) : Mat :=
  (1/64 : ℚ) • ∑ g : Fin 64, gateMatrix g * X * (gateMatrix g).transpose

set_option maxRecDepth 4096 in
private theorem covariance : ∀ i j k l : Axis,
    (∑ g : Fin 64, gateMatrix g i k * gateMatrix g j l) =
      if i = j ∧ k = l then 16 else 0 := by decide +kernel

/-- Uniform conjugation by all 64 bilateral gates completely depolarizes each rational
matrix block, including the nonsymmetric blocks between distinct sheets. -/
theorem uniform_gate_twirl (X : Mat) : gateMean X = (X.trace / 4) • (1 : Mat) := by
  ext i j
  simp only [gateMean, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun g l => ∑ k, gateMatrix g i k * X k l * gateMatrix g j l)]
  have inner (l : Axis) :
      (∑ g : Fin 64, ∑ k : Axis, gateMatrix g i k * X k l * gateMatrix g j l) =
        ∑ k : Axis, ∑ g : Fin 64, gateMatrix g i k * X k l * gateMatrix g j l := Finset.sum_comm
  simp_rw [inner]
  simp_rw [show ∀ g k l, gateMatrix g i k * X k l * gateMatrix g j l =
      gateMatrix g i k * gateMatrix g j l * X k l from fun g k l => mul_right_comm _ _ _]
  simp_rw [← Finset.sum_mul, covariance]
  by_cases hij : i = j
  · subst j
    simp [Matrix.trace, Matrix.diag, Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv]
    ring_nf
  · simp [hij]

/-- Scalar four-dimensional blocks with their four independent traces. -/
private def scalarBlocks (a b c d : ℚ) : State := fun i j =>
  if i.2 = j.2 then
    (if i.1 then (if j.1 then d else c) else (if j.1 then b else a)) / 4
  else 0

/-- Swap both sheet indices, then attenuate the off-diagonal entries of the
full computational basis. This is defined on arbitrary eight-by-eight matrices. -/
private def swapDephase (r : ℚ) (M : State) : State := fun i j =>
  (if i = j then 1 else r) * M (!i.1, i.2) (!j.1, j.2)

private theorem step_scalarBlocks (r a b c d : ℚ) :
    swapDephase r (scalarBlocks a b c d) = scalarBlocks d (r*c) (r*b) a := by
  funext ⟨s,i⟩ ⟨t,j⟩
  by_cases h : i = j <;> cases s <;> cases t <;>
    simp [swapDephase, scalarBlocks, h] <;> ring

private theorem trace_square (a b c d : ℚ) :
    ((scalarBlocks a b c d) * (scalarBlocks a b c d)).trace =
      (a^2 + d^2 + 2*b*c)/4 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    scalarBlocks, Fin.sum_univ_four]
  ring

/-- The four-by-four block at the ordered pair of sheets. -/
private def block (M : State) (s t : Bool) : Mat := fun i j => M (s,i) (t,j)

/-- Matrix of q ↦ conjugate(q) i in the ordered basis 1,i,j,k. -/
private def throat : Mat := fun i j => coord
  (star (basis j) * axisI) i

private theorem throat_orthogonal : throat * throat.transpose = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem throat_scalar (q : ℚ) :
    throat * (q • (1 : Mat)) * throat.transpose = q • (1 : Mat) := by
  rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, throat_orthogonal]

private def sharedPayload (M : State) : State := fun i j =>
  (throat * gateMean (block M i.1 j.1) * throat.transpose) i.2 j.2

/-- One full step, with the same gate on each sheet, a common throat, a sheet swap and
full-basis dephasing with off-diagonal retention factor r. -/
def step (r : ℚ) (M : State) : State := swapDephase r (sharedPayload M)

/-- Partial trace of the four-dimensional payload at an ordered pair of sheets. -/
def sheetTrace (M : State) (s t : Bool) : ℚ := (block M s t).trace

private theorem payload_apply (M : State) (s t : Bool) (i j : Axis) :
    sharedPayload M (s,i) (t,j) =
      (((block M s t).trace / 4) • (1 : Mat)) i j := by
  unfold sharedPayload
  rw [uniform_gate_twirl, throat_scalar]

private theorem payload_scalar (a b c d : ℚ) :
    sharedPayload (scalarBlocks a b c d) = scalarBlocks a b c d := by
  funext ⟨s,i⟩ ⟨t,j⟩
  rw [payload_apply]
  cases s <;> cases t <;> by_cases h : i = j <;>
    simp [block, scalarBlocks, Matrix.trace, Matrix.diag, h]

private theorem payload_initial (M : State) :
    sharedPayload M = scalarBlocks (sheetTrace M false false) (sheetTrace M false true)
      (sheetTrace M true false) (sheetTrace M true true) := by
  funext ⟨s,i⟩ ⟨t,j⟩
  rw [payload_apply]
  cases s <;> cases t <;> by_cases h : i = j <;> simp [scalarBlocks, sheetTrace, h]

private theorem scalar_iterate_trace (r : ℚ) (k : ℕ) (a b c d : ℚ) :
    let N := (step r)^[k] (scalarBlocks a b c d)
    (N * N).trace = (a^2 + d^2 + 2*r^(2*k)*b*c)/4 := by
  induction k generalizing a b c d with
  | zero => simpa using trace_square a b c d
  | succ k ih =>
    dsimp only
    rw [Function.iterate_succ_apply, step, payload_scalar, step_scalarBlocks]
    have h := ih d (r*c) (r*b) a
    dsimp only at h
    rw [h, show 2*(k+1) = 2*k+2 by omega, pow_add]
    ring

/-- The trace of the squared averaged operator at every positive depth for arbitrary rational
eight-by-eight input. On symmetric trace-one inputs this is the two-sheet purity formula. -/
theorem two_sheet_purity (r : ℚ) (M : State) (k : ℕ) :
    let N := (step r)^[k+1] M
    (N * N).trace = ((sheetTrace M false false)^2 + (sheetTrace M true true)^2 +
      2*r^(2*(k+1))*sheetTrace M false true*sheetTrace M true false)/4 := by
  dsimp only
  rw [Function.iterate_succ_apply, step, payload_initial, step_scalarBlocks]
  rw [scalar_iterate_trace, show 2*(k+1) = 2*k+2 by omega, pow_add]
  ring

end D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
