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

/-- The four blocks are multiples of I₄/4, with sheet masses a and 1-a
and a common cross-sheet trace c. -/
private def scalarBlocks (a c : ℚ) : State := fun i j =>
  if i.2 = j.2 then
    (if i.1 = j.1 then (if i.1 then 1 - a else a) else c) / 4
  else 0

/-- Swap both sheet indices, then attenuate the off-diagonal entries of the
full computational basis. This is defined on arbitrary eight-by-eight matrices. -/
private def swapDephase (r : ℚ) (M : State) : State := fun i j =>
  (if i = j then 1 else r) * M (!i.1, i.2) (!j.1, j.2)

private theorem step_scalarBlocks (r a c : ℚ) :
    swapDephase r (scalarBlocks a c) = scalarBlocks (1 - a) (r*c) := by
  funext ⟨s,i⟩ ⟨t,j⟩
  by_cases h : i = j <;> cases s <;> cases t <;>
    simp [swapDephase, scalarBlocks, h] <;> ring

private theorem trace_square (a c : ℚ) :
    ((scalarBlocks a c) * (scalarBlocks a c)).trace =
      1/8 + ((a - 1/2)^2 + c^2)/2 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    scalarBlocks, Fin.sum_univ_four]
  ring

/-- The closed expression is derived from the matrix recurrence, including
the sign alternation of the sheet imbalance. -/
private theorem iterate_scalarBlocks (r a c : ℚ) (n : ℕ) :
    (swapDephase r)^[n] (scalarBlocks a c) =
      scalarBlocks (1/2 + (-1 : ℚ)^n * (a - 1/2)) (r^n*c) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    congr 1
    ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, step_scalarBlocks, pow_succ, pow_succ]
    congr 1 <;> ring

/-- Interface to the gate twirl: the first observed matrix, after one full
step, has sheet mass 1-a and cross-sheet trace r*c. Each subsequent gate
twirl fixes scalar blocks, leaving the swap and dephasing above. -/
private theorem purity_after_first (r a c : ℚ) (first : State)
    (hfirst : first = scalarBlocks (1-a) (r*c)) (k : ℕ) :
    let M := (swapDephase r)^[k] first
    (M * M).trace = 1/8 + ((a-1/2)^2 + r^(2*(k+1))*c^2)/2 := by
  subst first
  dsimp only
  rw [iterate_scalarBlocks, trace_square]
  have sign_sq : ((-1 : ℚ)^k)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [show (1/2 + (-1 : ℚ)^k * (1-a-1/2) - 1/2) =
      (-1 : ℚ)^k * (1-a-1/2) by ring, mul_pow, sign_sq]
  rw [show 2*(k+1) = k*2+2 by omega, pow_add, pow_mul]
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

/-- Probability mass on the first sheet. -/
def mass (M : State) : ℚ := (block M false false).trace

/-- Trace of the cross-sheet block. -/
def coherence (M : State) : ℚ := (block M false true).trace

private theorem payload_apply (M : State) (s t : Bool) (i j : Axis) :
    sharedPayload M (s,i) (t,j) =
      (((block M s t).trace / 4) • (1 : Mat)) i j := by
  unfold sharedPayload
  rw [uniform_gate_twirl, throat_scalar]

private theorem payload_scalar (a c : ℚ) :
    sharedPayload (scalarBlocks a c) = scalarBlocks a c := by
  funext ⟨s,i⟩ ⟨t,j⟩
  rw [payload_apply]
  cases s <;> cases t <;> by_cases h : i = j <;>
    simp [block, scalarBlocks, Matrix.trace, Matrix.diag, h]

private theorem payload_initial (M : State) (hs : M.IsSymm) (ht : M.trace = 1) :
    sharedPayload M = scalarBlocks (mass M) (coherence M) := by
  have hdiag : (block M true true).trace = 1 - mass M := by
    have hsum : M.trace = mass M + (block M true true).trace := by
      simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, mass, block, add_comm]
    rw [hsum] at ht
    exact eq_sub_of_add_eq' ht
  have hcross : (block M true false).trace = coherence M := by
    apply Finset.sum_congr rfl
    intro j _
    exact hs.apply (false,j) (true,j)
  funext ⟨s,i⟩ ⟨t,j⟩
  rw [payload_apply]
  cases s <;> cases t <;> by_cases h : i = j <;>
    simp [scalarBlocks, hdiag, hcross, mass, coherence, h]

private theorem channel_scalar_iterate (r a c : ℚ) (k : ℕ) :
    (step r)^[k] (scalarBlocks a c) = (swapDephase r)^[k] (scalarBlocks a c) := by
  induction k generalizing a c with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [step, payload_scalar, step_scalarBlocks]
    apply ih

/-- The averaged state at every positive depth, starting from any symmetric
unit-trace rational eight-by-eight matrix. Positive semidefinite states are included. -/
theorem two_sheet_purity (r : ℚ) (M : State) (hs : M.IsSymm) (ht : M.trace = 1)
    (k : ℕ) :
    let N := (step r)^[k+1] M
    (N * N).trace =
      1/8 + ((mass M - 1/2)^2 + r^(2*(k+1))*(coherence M)^2)/2 := by
  dsimp only
  rw [Function.iterate_succ_apply]
  have hfirst : step r M = scalarBlocks (1 - mass M) (r * coherence M) := by
    rw [step, payload_initial M hs ht, step_scalarBlocks]
  rw [hfirst, channel_scalar_iterate]
  exact purity_after_first r (mass M) (coherence M) _ rfl k

end D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
