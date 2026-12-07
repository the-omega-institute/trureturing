/- GID: D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64TwoSheetPurity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform native Hurwitz gates depolarize rational matrix blocks and determine the purity after every positive number of two-sheet steps. -/

import D5.S3.Quantum.AURICOmega.HurwitzGateRelation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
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

/-- The rational symmetric trace-one sheet matrix with horizontal and vertical coordinates. -/
def sheet (x z : ℚ) : Matrix Bool Bool ℚ := fun s t =>
  if s = t then (if s then (1-z)/2 else (1+z)/2) else x/2

private def quad (x z u v : ℚ) : ℚ :=
  (1+z)*u^2 + 2*x*u*v + (1-z)*v^2

private theorem univ_quad_iff (x z : ℚ) :
    (∀ u v, 0 ≤ quad x z u v) ↔ x^2+z^2 ≤ 1 := by
  constructor
  · intro h
    have h₁ := h (-x) (1+z)
    have h₂ := h (1-z) (-x)
    unfold quad at h₁ h₂
    linarith only [h₁, h₂]
  · intro h u v
    unfold quad
    nlinarith only [sq_nonneg (u+z*u+x*v), sq_nonneg (v+x*u-z*v),
      mul_nonneg (sub_nonneg.mpr h) (add_nonneg (sq_nonneg u) (sq_nonneg v))]

open scoped Matrix in
private theorem evaluate (x z : ℚ) (f : Bool → ℚ) :
    2 * (star f ⬝ᵥ (sheet x z *ᵥ f)) = quad x z (f false) (f true) := by
  simp [dotProduct, Matrix.mulVec, sheet, quad]
  ring

private theorem psd_iff_disk (x z : ℚ) :
    (sheet x z).PosSemidef ↔ x^2+z^2 ≤ 1 := by
  rw [← univ_quad_iff]
  constructor
  · intro h u v
    let f : Bool → ℚ := fun s => if s then v else u
    have hq := mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (h.dotProduct_mulVec_nonneg f)
    simpa only [evaluate, f, Bool.false_eq_true, ↓reduceIte] using hq
  · intro h
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact Matrix.IsHermitian.ext (fun s t => by cases s <;> cases t <;> simp [sheet])
    · intro f
      linarith only [h (f false) (f true), evaluate x z f]

private theorem partial_pos (M : State) (hp : M.PosSemidef) :
    Matrix.PosSemidef (sheetTrace M) := by
  have eqn : sheetTrace M = ∑ i : Axis, M.submatrix (fun s : Bool => (s,i)) (fun s => (s,i)) := by
    ext s t
    change (∑ i : Axis, M (s,i) (t,i)) = _
    simp [Matrix.sum_apply]
  rw [eqn]
  exact Matrix.posSemidef_sum _ fun i _ => hp.submatrix _

/-- Lift a sheet matrix to the state space with all payload entries equal within each block. -/
def sheetLift (x z : ℚ) : State :=
  (1/4 : ℚ) • (sheet x z).submatrix Prod.fst Prod.fst

/-- The lift of a disk point is positive semidefinite, has unit trace, and recovers its sheet. -/
theorem sheetLift_correct (x z : ℚ) (h : x^2 + z^2 ≤ 1) :
    (sheetLift x z).PosSemidef ∧ (sheetLift x z).trace = 1 ∧
      sheetTrace (sheetLift x z) = sheet x z := by
  have tr (s t : Bool) : sheetTrace (sheetLift x z) s t = sheet x z s t := by
    change (∑ i : Axis, sheetLift x z (s,i) (t,i)) = _
    simp [sheetLift]
  have hp : (sheetLift x z).PosSemidef := by
    have lift := ((psd_iff_disk x z).mpr h).submatrix (Prod.fst : Index → Bool)
    have scaled := lift.conjTranspose_mul_mul_same ((1/2 : ℚ) • (1 : State))
    simpa [sheetLift, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_smul,
      show (2 : ℚ)⁻¹ * 2⁻¹ = 4⁻¹ by norm_num] using scaled
  refine ⟨hp, ?_, funext fun s => funext (tr s)⟩
  change (∑ p : Index, sheetLift x z p p) = 1
  simp [Fintype.sum_prod_type, sheetLift, sheet, Fin.sum_univ_four]
  ring

/-- Every rational disk point, including its boundary, is the actual partial trace
of a positive semidefinite trace-one state, and every such trace is a disk point. -/
private theorem reachable_disk (x z : ℚ) :
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ sheetTrace M = sheet x z) ↔
      x^2+z^2 ≤ 1 := by
  constructor
  · rintro ⟨M,hp,_,hs⟩
    exact (psd_iff_disk x z).mp (hs ▸ partial_pos M hp)
  · intro h
    exact ⟨sheetLift x z, sheetLift_correct x z h⟩

/-- A two-sheet state with a completely depolarized payload. -/
def output (x z : ℚ) : State := fun i j =>
  if i.2 = j.2 then sheet x z i.1 j.1 / 4 else 0

private theorem one_step {M : State} {x z : ℚ} (h : sheetTrace M = sheet x z) (r : ℚ) :
    step r M = output (r*x) (-z) := by
  rw [step, payload_initial, step_scalarBlocks]
  simp_rw [h]
  funext ⟨s,i⟩ ⟨t,j⟩
  cases s <;> cases t <;> by_cases hi : i=j <;>
    simp [output, scalarBlocks, sheet, hi] <;> ring

private theorem trace_output (x z : ℚ) : sheetTrace (output x z) = sheet x z := by
  funext s t
  change (∑ i : Axis, output x z (s,i) (t,i)) = _
  simp [output]
  ring

/-- The full output determines both sheet coordinates. -/
theorem inject_output : Function.Injective (fun p : ℚ × ℚ => output p.1 p.2) := by
  rintro ⟨x,z⟩ ⟨x',z'⟩ h
  have eqn := congrArg sheetTrace h
  change sheetTrace (output x z) = sheetTrace (output x' z') at eqn
  rw [trace_output, trace_output] at eqn
  have hx := congrFun (congrFun eqn false) true
  have hz := congrFun (congrFun eqn false) false
  simp [sheet] at hx hz
  apply Prod.ext <;> dsimp <;> linarith

/-- The sheet trace of a density operator has rational sheet coordinates. -/
theorem coordinates {M : State} (hp : M.PosSemidef) (ht : M.trace = 1) :
    ∃ x z, sheetTrace M = sheet x z := by
  have tr : M.trace = sheetTrace M false false + sheetTrace M true true := by
    change (∑ i, M i i) = (∑ j, M (false,j) (false,j)) + (∑ j, M (true,j) (true,j))
    simp [Fintype.sum_prod_type, add_comm]
  have hs := Matrix.isHermitian_iff_isSymm.mp hp.isHermitian
  have symm : sheetTrace M true false = sheetTrace M false true := by
    change (∑ j, M (true,j) (false,j)) = ∑ j, M (false,j) (true,j)
    exact Finset.sum_congr rfl fun j _ => hs.apply (false,j) (true,j)
  refine ⟨2 * sheetTrace M false true, 2 * sheetTrace M false false-1, ?_⟩
  funext s t
  cases s <;> cases t <;> simp [sheet] <;> linarith

/-- A positive iterate scales the horizontal coordinate and alternates the vertical sign. -/
theorem positive_iterate {M : State} {x z : ℚ} (hs : sheetTrace M = sheet x z) (r : ℚ) (k : ℕ) :
    (step r)^[k+1] M = output (r^(k+1)*x) ((-1:ℚ)^(k+1)*z) := by
  induction k with
  | zero => simpa using one_step hs r
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, one_step (trace_output _ _) r]
    congr 1 <;> rw [pow_succ] <;> ring

/-- The exact output image is parametrized by the disk of input sheet coordinates. -/
theorem image_disk {N : State} (r : ℚ) (k : ℕ) :
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ (step r)^[k+1] M = N) ↔
    ∃ x z : ℚ, x^2+z^2 ≤ 1 ∧ N = output (r^(k+1)*x) ((-1:ℚ)^(k+1)*z) := by
  constructor
  · rintro ⟨M,hp,ht,rfl⟩
    obtain ⟨x,z,hs⟩ := coordinates hp ht
    exact ⟨x,z,(reachable_disk x z).mp ⟨M,hp,ht,hs⟩,positive_iterate hs r k⟩
  · rintro ⟨x,z,hd,rfl⟩
    obtain ⟨M,hp,ht,hs⟩ := (reachable_disk x z).mpr hd
    exact ⟨M,hp,ht,positive_iterate hs r k⟩

private theorem sign_square (n : ℕ) : ((-1:ℚ)^n)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem image_ellipse (r X Z : ℚ) (hr : r ≠ 0) (k : ℕ) :
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ (step r)^[k+1] M = output X Z) ↔
    (X/r^(k+1))^2+Z^2 ≤ 1 := by
  rw [image_disk]
  have H : r^(k+1) ≠ 0 := pow_ne_zero _ hr
  have signed (t : ℚ) : (((-1:ℚ)^(k+1))*t)^2 = t^2 := by rw [mul_pow, sign_square, one_mul]
  constructor
  · rintro ⟨x,z,hd,he⟩
    have e : (X,Z) = (r^(k+1)*x,(-1:ℚ)^(k+1)*z) := inject_output he
    have hx := congrArg Prod.fst e
    have hz := congrArg Prod.snd e
    dsimp at hx hz
    simpa [hx,hz, signed,H] using hd
  · intro hd
    refine ⟨X/r^(k+1),(-1:ℚ)^(k+1)*Z,by rwa [signed],?_⟩
    rw [show r^(k+1)*(X/r^(k+1)) = X by field_simp, ← mul_assoc, ← sq, sign_square, one_mul]

private theorem image_segment (X Z : ℚ) (k : ℕ) :
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ (step 0)^[k+1] M = output X Z) ↔
    X = 0 ∧ Z^2 ≤ 1 := by
  rw [image_disk]
  constructor
  · rintro ⟨x,z,hd,he⟩
    have e : (X,Z) = ((0:ℚ)^(k+1)*x,(-1:ℚ)^(k+1)*z) := inject_output he
    have hx := congrArg Prod.fst e
    have hz := congrArg Prod.snd e
    dsimp at hx hz
    refine ⟨by simpa using hx, ?_⟩
    rw [hz,mul_pow,sign_square,one_mul]
    linarith [sq_nonneg x]
  · rintro ⟨rfl,hd⟩
    refine ⟨0,(-1:ℚ)^(k+1)*Z,by simpa [mul_pow,sign_square] using hd,?_⟩
    rw [← mul_assoc ((-1:ℚ)^(k+1)), ← sq, sign_square, one_mul, mul_zero]

/-- The exact image of every positive iterate on rational positive semidefinite
trace-one inputs. Nonzero retention gives an ellipse and zero retention a segment,
both including their boundaries. -/
theorem two_sheet_reachability (r : ℚ) (k : ℕ) (N : State) :
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ (step r)^[k+1] M = N) ↔
      ∃ X Z : ℚ, N = output X Z ∧
        (if r = 0 then X = 0 ∧ Z^2 ≤ 1 else (X / r^(k+1))^2 + Z^2 ≤ 1) := by
  constructor
  · intro h
    obtain ⟨x, z, _, hN⟩ := (image_disk r k).mp h
    refine ⟨_, _, hN, ?_⟩
    rw [hN] at h
    by_cases hr : r = 0
    · subst r
      simpa using (image_segment _ _ k).mp h
    · simpa [hr] using (image_ellipse r _ _ hr k).mp h
  · rintro ⟨X, Z, rfl, h⟩
    by_cases hr : r = 0
    · subst r
      exact (image_segment X Z k).mpr (by simpa using h)
    · exact (image_ellipse r X Z hr k).mpr (by simpa [hr] using h)

end D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
