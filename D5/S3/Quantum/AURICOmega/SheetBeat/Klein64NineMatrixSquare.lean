/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nine explicit rational matrices on the quaternion payload whose expansion of every matrix is its symmetric part, and dephasing in the three vertex frames carried along every gate sequence to one vertex frame, already singled out for each retention other than one by one matrix diagonal in it. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The payload coordinates are ordered 1, i, j, k. Rows of the square are the three
vertex frames of the 24-cell (axis, even half-integer, odd half-integer); columns are the
three pairings of the four coordinates. A gate is a native bilateral Hurwitz multiplication
followed by the throat `q ↦ conj(q) i`, exactly as in the two-sheet channel. -/

namespace D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

open Klein64TwoSheetPurity
open scoped Matrix
open private throat from D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity

/-- The nine matrices: entry `b k` lies in row `b` (vertex frame) and column `k`. -/
def square : Fin 3 → Fin 3 → Mat :=
  ![![!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1],
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
      !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]],
    ![!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0],
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
      !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]],
    ![!![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0],
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0],
      !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0]]]

/-- The linear combination of the nine matrices with coefficients `μ`. -/
def comb (μ : Fin 3 → Fin 3 → ℚ) : Mat := ∑ b, ∑ k, μ b k • square b k

-- Brute-force entrywise expansion over all index cases needs a larger budget.
set_option maxHeartbeats 4000000 in
/-- The expansion of any rational four-by-four matrix in the identity and the nine matrices,
with the trace coefficients `tr X / 4` and `tr (X P_{bk}) / 4`, is its symmetric part. -/
theorem expansion_eq_symm_part (X : Mat) :
    (X.trace / 4) • (1 : Mat) + comb (fun b k => (X * square b k).trace / 4) =
      (1/2 : ℚ) • (X + Xᵀ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comb, square, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.sum_univ_three] <;> ring

/-! ## Dephasing in the vertex frames -/

/-- The vertex frames as orthogonal matrices whose columns are the four frame vectors. -/
def frame : Fin 3 → Mat :=
  ![(1 : Mat),
    !![1/2, 1/2, 1/2, 1/2; 1/2, 1/2, -1/2, -1/2; 1/2, -1/2, 1/2, -1/2; 1/2, -1/2, -1/2, 1/2],
    !![1/2, 1/2, 1/2, 1/2; 1/2, 1/2, -1/2, -1/2; 1/2, -1/2, 1/2, -1/2; -1/2, 1/2, 1/2, -1/2]]

/-- Keep the diagonal and multiply every off-diagonal entry by the retention `c`. -/
def dephase (c : ℚ) (Y : Mat) : Mat := fun i j => if i = j then Y i j else c * Y i j

/-- The diagonal part. -/
def diagPart (Y : Mat) : Mat := fun i j => if i = j then Y i j else 0

/-- Dephasing with retention `c` in vertex frame `a`. Frame `0` is the coordinate frame. -/
def frameDephase (c : ℚ) (a : Fin 3) (Y : Mat) : Mat :=
  frame a * dephase c ((frame a)ᵀ * Y * frame a) * (frame a)ᵀ

/-- The trace-orthogonal projection onto the identity and row `a` of the square. -/
def frameProj (a : Fin 3) (Y : Mat) : Mat :=
  (Y.trace / 4) • (1 : Mat) + ∑ k, ((Y * square a k).trace / 4) • square a k

private theorem dephase_eq (c : ℚ) (Y : Mat) :
    dephase c Y = c • Y + (1 - c) • diagPart Y := by
  ext i j
  by_cases h : i = j <;> simp [dephase, diagPart, h] <;> ring

private theorem frame_orthogonal (a : Fin 3) :
    frame a * (frame a)ᵀ = 1 ∧ (frame a)ᵀ * frame a = 1 := by
  fin_cases a <;> constructor <;> decide +kernel

private theorem frameDephase_split (c : ℚ) (a : Fin 3) (Y : Mat) :
    frameDephase c a Y =
      c • Y + (1 - c) • (frame a * diagPart ((frame a)ᵀ * Y * frame a) * (frame a)ᵀ) := by
  have hY : frame a * ((frame a)ᵀ * Y * frame a) * (frame a)ᵀ = Y := by
    calc frame a * ((frame a)ᵀ * Y * frame a) * (frame a)ᵀ
        = (frame a * (frame a)ᵀ) * Y * (frame a * (frame a)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = Y := by rw [(frame_orthogonal a).1, Matrix.one_mul, Matrix.mul_one]
  rw [frameDephase, dephase_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hY]

-- Brute-force entrywise expansion over all index cases needs a larger budget.
set_option maxHeartbeats 4000000 in
/-- Dephasing in vertex frame `a`, for every rational retention and every rational matrix:
it keeps `c Y` and adds `1 - c` times the projection onto the identity and row `a` of the
square. -/
theorem frameDephase_eq (c : ℚ) (a : Fin 3) (Y : Mat) :
    frameDephase c a Y = c • Y + (1 - c) • frameProj a Y := by
  rw [frameDephase_split, frameProj]
  congr 2
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, diagPart, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.trace, Matrix.diag, smul_eq_mul]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [frame, square, Matrix.one_apply, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

/-- Entries in `{0, 1, -1}`. -/
private abbrev IsSignTable (M : Mat) : Prop := ∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1

/-- An orthogonal matrix with entries in `{0, 1, -1}` commutes with taking diagonal parts. -/
private theorem signTable_diagPart (M Z : Mat) (hM : Mᵀ * M = 1) (hE : IsSignTable M) :
    M * diagPart (Mᵀ * Z * M) * Mᵀ = diagPart Z := by
  have hMM : M * Mᵀ = 1 := mul_eq_one_comm.mp hM
  have hcol : ∀ t, ∑ p, M p t * M p t = 1 := fun t => by
    have := congrFun (congrFun hM t) t
    simpa [Matrix.mul_apply] using this
  have hrow : ∀ i, ∑ t, M i t * M i t = 1 := fun i => by
    have := congrFun (congrFun hMM i) i
    simpa [Matrix.mul_apply] using this
  have unit : ∀ i t, M i t ≠ 0 → M i t * M i t = 1 := fun i t hi => by
    rcases hE i t with h | h | h
    · exact absurd h hi
    · rw [h]; norm_num
    · rw [h]; norm_num
  have uniq : ∀ t p q, p ≠ q → M p t * M q t = 0 := by
    intro t p q hpq
    by_contra hne
    have hp : M p t ≠ 0 := left_ne_zero_of_mul hne
    have hq : M q t ≠ 0 := right_ne_zero_of_mul hne
    have hsub : ∑ r ∈ ({p, q} : Finset Axis), M r t * M r t ≤ ∑ r, M r t * M r t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun r _ _ => mul_self_nonneg _)
    rw [Finset.sum_pair hpq, unit p t hp, unit q t hq, hcol t] at hsub
    norm_num at hsub
  have hD : ∀ (W : Mat) (i j : Axis), (M * diagPart W * Mᵀ) i j = ∑ t, M i t * W t t * M j t := by
    intro W i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t]
    · simp [diagPart]
    · intro s _ hs
      simp [diagPart, hs]
    · intro h
      exact absurd (Finset.mem_univ t) h
  have point : ∀ i j t, M i t * (Mᵀ * Z * M) t t * M j t =
      if i = j then M i t * M i t * Z i i else 0 := by
    intro i j t
    by_cases hi : M i t = 0
    · simp [hi]
    · have hp : ∀ p, p ≠ i → M p t = 0 := fun p hp => by
        rcases mul_eq_zero.mp (uniq t p i hp) with h | h
        · exact h
        · exact absurd h hi
      have hW : (Mᵀ * Z * M) t t = M i t * Z i i * M i t := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · intro p _ hq
            rw [hp p hq, zero_mul]
          · intro h
            exact absurd (Finset.mem_univ i) h
        · intro q _ hq
          rw [hp q hq, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hW]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl]
        have h1 := unit i t hi
        calc M i t * (M i t * Z i i * M i t) * M i t
            = (M i t * M i t) * (M i t * M i t) * Z i i := by ring
          _ = M i t * M i t * Z i i := by rw [h1, one_mul]
      · rw [ite_eq_right hij, hp j (fun h => hij h.symm), mul_zero]
  ext i j
  rw [hD]
  simp only [point]
  by_cases hij : i = j
  · subst hij
    simp only [diagPart, ite_true]
    rw [← Finset.sum_mul, hrow i, one_mul]
  · simp [hij, diagPart]

/-- A native gate: the bilateral Hurwitz multiplication of `gateMatrix`, then the throat. -/
def gate (g : Fin 64) : Mat := throat * gateMatrix g

/-- The 64 gates as exact rational tables; equal to `gate` entry by entry. -/
private def gateTable : Fin 64 → Mat := ![
    !![0, 0, 0, 1; 1, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0],
    !![1/2, 1/2, 1/2, 1/2; 1/2, 1/2, -1/2, -1/2; -1/2, 1/2, -1/2, 1/2; -1/2, 1/2, 1/2, -1/2],
    !![-1/2, 1/2, -1/2, 1/2; 1/2, -1/2, -1/2, 1/2; -1/2, -1/2, -1/2, -1/2; 1/2, 1/2, -1/2, -1/2],
    !![0, 1, 0, 0; 0, 0, -1, 0; -1, 0, 0, 0; 0, 0, 0, -1],
    !![1/2, -1/2, -1/2, 1/2; 1/2, -1/2, 1/2, -1/2; 1/2, 1/2, -1/2, -1/2; 1/2, 1/2, 1/2, 1/2],
    !![1, 0, 0, 0; 0, 0, 0, -1; 0, 1, 0, 0; 0, 0, 1, 0],
    !![0, 0, -1, 0; 0, -1, 0, 0; 0, 0, 0, -1; 1, 0, 0, 0],
    !![1/2, 1/2, -1/2, -1/2; -1/2, -1/2, -1/2, -1/2; -1/2, 1/2, 1/2, -1/2; 1/2, -1/2, 1/2, -1/2],
    !![-1/2, 1/2, 1/2, 1/2; 1/2, -1/2, 1/2, 1/2; 1/2, 1/2, -1/2, 1/2; 1/2, 1/2, 1/2, -1/2],
    !![0, 0, 1, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1],
    !![0, 1, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0; 1, 0, 0, 0],
    !![1/2, 1/2, 1/2, -1/2; 1/2, 1/2, -1/2, 1/2; -1/2, 1/2, -1/2, -1/2; 1/2, -1/2, -1/2, -1/2],
    !![0, 0, 0, 1; 0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0],
    !![1/2, -1/2, 1/2, 1/2; 1/2, -1/2, -1/2, -1/2; 1/2, 1/2, 1/2, -1/2; -1/2, -1/2, 1/2, -1/2],
    !![1/2, 1/2, -1/2, 1/2; -1/2, -1/2, -1/2, 1/2; 1/2, -1/2, -1/2, -1/2; 1/2, -1/2, 1/2, 1/2],
    !![1, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1; 0, -1, 0, 0],
    !![1/2, 1/2, -1/2, 1/2; 1/2, 1/2, 1/2, -1/2; 1/2, -1/2, -1/2, -1/2; -1/2, 1/2, -1/2, -1/2],
    !![0, 1, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0; -1, 0, 0, 0],
    !![0, 0, -1, 0; 1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 0, -1],
    !![-1/2, 1/2, -1/2, -1/2; 1/2, -1/2, -1/2, -1/2; -1/2, -1/2, -1/2, 1/2; -1/2, -1/2, 1/2, -1/2],
    !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1; 0, 1, 0, 0],
    !![1/2, 1/2, 1/2, -1/2; -1/2, -1/2, 1/2, -1/2; -1/2, 1/2, -1/2, -1/2; -1/2, 1/2, 1/2, 1/2],
    !![1/2, -1/2, -1/2, -1/2; 1/2, -1/2, 1/2, 1/2; -1/2, -1/2, 1/2, -1/2; 1/2, 1/2, 1/2, -1/2],
    !![0, 0, 0, -1; 0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0],
    !![0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0; 0, 0, 0, -1],
    !![-1/2, 1/2, 1/2, -1/2; 1/2, -1/2, 1/2, -1/2; 1/2, 1/2, -1/2, -1/2; -1/2, -1/2, -1/2, -1/2],
    !![1/2, 1/2, -1/2, -1/2; 1/2, 1/2, 1/2, 1/2; 1/2, -1/2, -1/2, 1/2; 1/2, -1/2, 1/2, -1/2],
    !![0, 0, 0, -1; 1, 0, 0, 0; 0, 0, -1, 0; 0, -1, 0, 0],
    !![1/2, 1/2, 1/2, 1/2; -1/2, -1/2, 1/2, 1/2; 1/2, -1/2, 1/2, -1/2; -1/2, 1/2, 1/2, -1/2],
    !![0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, -1; -1, 0, 0, 0],
    !![1, 0, 0, 0; 0, 0, 0, 1; 0, -1, 0, 0; 0, 0, 1, 0],
    !![1/2, -1/2, 1/2, -1/2; 1/2, -1/2, -1/2, 1/2; -1/2, -1/2, -1/2, -1/2; -1/2, -1/2, 1/2, 1/2],
    !![-1/2, -1/2, -1/2, 1/2; 1/2, 1/2, -1/2, 1/2; -1/2, 1/2, -1/2, -1/2; -1/2, 1/2, 1/2, 1/2],
    !![0, 0, 0, 1; 0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0],
    !![-1, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1; 0, 1, 0, 0],
    !![-1/2, 1/2, 1/2, 1/2; -1/2, 1/2, -1/2, -1/2; -1/2, -1/2, 1/2, -1/2; 1/2, 1/2, 1/2, -1/2],
    !![0, 0, -1, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1],
    !![1/2, 1/2, -1/2, 1/2; 1/2, 1/2, 1/2, -1/2; -1/2, 1/2, 1/2, 1/2; 1/2, -1/2, 1/2, 1/2],
    !![-1/2, 1/2, -1/2, -1/2; 1/2, -1/2, -1/2, -1/2; 1/2, 1/2, 1/2, -1/2; 1/2, 1/2, -1/2, 1/2],
    !![0, 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0; 1, 0, 0, 0],
    !![-1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0],
    !![-1/2, -1/2, 1/2, 1/2; 1/2, 1/2, 1/2, 1/2; -1/2, 1/2, 1/2, -1/2; 1/2, -1/2, 1/2, -1/2],
    !![-1/2, 1/2, 1/2, -1/2; -1/2, 1/2, -1/2, 1/2; 1/2, 1/2, -1/2, -1/2; 1/2, 1/2, 1/2, 1/2],
    !![0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, -1; 1, 0, 0, 0],
    !![-1/2, 1/2, -1/2, 1/2; 1/2, -1/2, -1/2, 1/2; 1/2, 1/2, 1/2, 1/2; -1/2, -1/2, 1/2, 1/2],
    !![0, 0, 0, 1; 1, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0],
    !![0, 1, 0, 0; 0, 0, -1, 0; 1, 0, 0, 0; 0, 0, 0, 1],
    !![1/2, 1/2, 1/2, 1/2; 1/2, 1/2, -1/2, -1/2; 1/2, -1/2, 1/2, -1/2; 1/2, -1/2, -1/2, 1/2],
    !![0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, -1; -1, 0, 0, 0],
    !![-1/2, 1/2, -1/2, 1/2; -1/2, 1/2, 1/2, -1/2; -1/2, -1/2, -1/2, -1/2; -1/2, -1/2, 1/2, 1/2],
    !![-1/2, -1/2, -1/2, -1/2; 1/2, 1/2, -1/2, -1/2; 1/2, -1/2, 1/2, -1/2; -1/2, 1/2, 1/2, -1/2],
    !![-1, 0, 0, 0; 0, 0, 0, -1; 0, -1, 0, 0; 0, 0, 1, 0],
    !![1/2, 1/2, -1/2, -1/2; 1/2, 1/2, 1/2, 1/2; -1/2, 1/2, 1/2, -1/2; -1/2, 1/2, -1/2, 1/2],
    !![0, 1, 0, 0; 0, 0, 1, 0; -1, 0, 0, 0; 0, 0, 0, 1],
    !![0, 0, 0, -1; 1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0],
    !![-1/2, 1/2, 1/2, -1/2; 1/2, -1/2, 1/2, -1/2; -1/2, -1/2, 1/2, 1/2; 1/2, 1/2, 1/2, 1/2],
    !![-1/2, 1/2, -1/2, -1/2; -1/2, 1/2, 1/2, 1/2; 1/2, 1/2, 1/2, -1/2; -1/2, -1/2, 1/2, -1/2],
    !![-1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1; 0, -1, 0, 0],
    !![0, 0, 0, -1; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0],
    !![-1/2, -1/2, 1/2, -1/2; 1/2, 1/2, 1/2, -1/2; 1/2, -1/2, -1/2, -1/2; 1/2, -1/2, 1/2, 1/2],
    !![0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; -1, 0, 0, 0],
    !![-1/2, 1/2, 1/2, 1/2; 1/2, -1/2, 1/2, 1/2; -1/2, -1/2, 1/2, -1/2; -1/2, -1/2, -1/2, 1/2],
    !![1/2, 1/2, 1/2, -1/2; 1/2, 1/2, -1/2, 1/2; 1/2, -1/2, 1/2, 1/2; -1/2, 1/2, 1/2, 1/2],
    !![0, 0, 1, 0; 1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 0, 1]
]

set_option maxRecDepth 8192 in
private theorem gate_eq_table : ∀ g : Fin 64, gate g = gateTable g := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem table_orthogonal : ∀ g : Fin 64, (gateTable g)ᵀ * gateTable g = 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- Each gate carries every vertex frame onto a vertex frame, up to order and signs. -/
private theorem table_frame_step : ∀ (g : Fin 64) (a : Fin 3), ∃ a' : Fin 3,
    IsSignTable ((frame a')ᵀ * (gateTable g)ᵀ * frame a) := by
  decide +kernel

private theorem gate_conj_frameDephase (g : Fin 64) (a : Fin 3) : ∃ a' : Fin 3, ∀ (c : ℚ) (Y : Mat),
    (gate g)ᵀ * frameDephase c a (gate g * Y * (gate g)ᵀ) * gate g = frameDephase c a' Y := by
  obtain ⟨a', hM⟩ := table_frame_step g a
  rw [← gate_eq_table] at hM
  refine ⟨a', fun c Y => ?_⟩
  have hG : (gate g)ᵀ * gate g = 1 := by rw [gate_eq_table]; exact table_orthogonal g
  have hGG : gate g * (gate g)ᵀ = 1 := mul_eq_one_comm.mp hG
  have hF := frame_orthogonal a
  have hF' := frame_orthogonal a'
  generalize hMdef : (frame a')ᵀ * (gate g)ᵀ * frame a = M at hM
  have hL : (gate g)ᵀ * frame a = frame a' * M := by
    rw [← hMdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF'.1, Matrix.one_mul]
  have hR : (frame a)ᵀ * gate g = Mᵀ * (frame a')ᵀ := by
    have := congrArg Matrix.transpose hL
    simpa [Matrix.transpose_mul] using this
  have hMorth : Mᵀ * M = 1 := by
    rw [← hMdef]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (frame a') (frame a')ᵀ, hF'.1, Matrix.one_mul,
      ← Matrix.mul_assoc (gate g) (gate g)ᵀ, hGG, Matrix.one_mul, hF.2]
  have h1 : (gate g)ᵀ * (gate g * Y * (gate g)ᵀ) * gate g = Y := by
    calc (gate g)ᵀ * (gate g * Y * (gate g)ᵀ) * gate g
        = ((gate g)ᵀ * gate g) * Y * ((gate g)ᵀ * gate g) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hG, Matrix.one_mul, Matrix.mul_one]
  have h2 : (gate g)ᵀ * (frame a * diagPart ((frame a)ᵀ * (gate g * Y * (gate g)ᵀ) * frame a) *
        (frame a)ᵀ) * gate g = frame a' * diagPart ((frame a')ᵀ * Y * frame a') * (frame a')ᵀ := by
    calc (gate g)ᵀ * (frame a * diagPart ((frame a)ᵀ * (gate g * Y * (gate g)ᵀ) * frame a) *
          (frame a)ᵀ) * gate g
        = ((gate g)ᵀ * frame a) * diagPart (((frame a)ᵀ * gate g) * Y * ((gate g)ᵀ * frame a)) *
            ((frame a)ᵀ * gate g) := by simp only [Matrix.mul_assoc]
      _ = frame a' * (M * diagPart (Mᵀ * ((frame a')ᵀ * Y * frame a') * M) * Mᵀ) * (frame a')ᵀ := by
            rw [hL, hR]; simp only [Matrix.mul_assoc]
      _ = frame a' * diagPart ((frame a')ᵀ * Y * frame a') * (frame a')ᵀ := by
            rw [signTable_diagPart M _ hMorth hM]
  rw [frameDephase_split, frameDephase_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2]

/-- The product `G_n ⋯ G_1` of a gate sequence written `[g_n, …, g_1]`. -/
def gateProduct (gs : List (Fin 64)) : Mat := (gs.map gate).prod

/-- Every finite native gate product is orthogonal. -/
theorem gateProduct_transpose_mul_self (word : List (Fin 64)) :
    (gateProduct word)ᵀ * gateProduct word = 1 := by
  induction word with
  | nil => simp [gateProduct]
  | cons g tail ih =>
    have hg : (gate g)ᵀ * gate g = 1 := by
      rw [gate_eq_table]
      exact table_orthogonal g
    change (gate g * gateProduct tail)ᵀ * (gate g * gateProduct tail) = 1
    calc
      _ = (gateProduct tail)ᵀ * ((gate g)ᵀ * gate g) * gateProduct tail := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hg, Matrix.mul_one, ih]

private theorem gateProduct_conj_exists (gs : List (Fin 64)) (a : Fin 3) :
    ∃ a' : Fin 3, ∀ (c : ℚ) (Y : Mat),
      (gateProduct gs)ᵀ * frameDephase c a (gateProduct gs * Y * (gateProduct gs)ᵀ) *
        gateProduct gs = frameDephase c a' Y := by
  induction gs generalizing a with
  | nil => exact ⟨a, fun c Y => by simp [gateProduct]⟩
  | cons g gs ih =>
    obtain ⟨b, hb⟩ := gate_conj_frameDephase g a
    obtain ⟨b', hb'⟩ := ih b
    refine ⟨b', fun c Y => ?_⟩
    have hp : gateProduct (g :: gs) = gate g * gateProduct gs := by simp [gateProduct]
    rw [hp]
    calc (gate g * gateProduct gs)ᵀ *
          frameDephase c a (gate g * gateProduct gs * Y * (gate g * gateProduct gs)ᵀ) *
            (gate g * gateProduct gs)
        = (gateProduct gs)ᵀ * ((gate g)ᵀ *
            frameDephase c a (gate g * (gateProduct gs * Y * (gateProduct gs)ᵀ) * (gate g)ᵀ) *
              gate g) * gateProduct gs := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (gateProduct gs)ᵀ * frameDephase c b (gateProduct gs * Y * (gateProduct gs)ᵀ) *
            gateProduct gs := by rw [hb]
      _ = frameDephase c b' Y := hb' c Y

/-- With retention `0`, dephasing in frame `a` keeps a matrix of row `b` exactly when `a = b`
and removes it otherwise. -/
private theorem frameDephase_zero_square : ∀ a b : Fin 3,
    frameDephase 0 a (square b 0) = if a = b then square b 0 else 0 := by
  unfold frameDephase dephase frame
  decide +kernel

private theorem square_ne_zero : ∀ b : Fin 3, square b 0 ≠ 0 := by
  decide +kernel

/-- Comoving coordinates for every gate sequence: there is a vertex frame `a'` such that
conjugating dephasing in frame `a` back through the accumulated gates is dephasing in `a'`, for
every rational retention and every rational matrix. For each single retention `c ≠ 1`, the one
test matrix `square a' 0`, which is diagonal in frame `a'`, already identifies `a'`: every vertex
frame with this property for `c` at that matrix is `a'`, so in particular every vertex frame
with this property for `c` and every rational matrix is `a'`. -/
theorem gateProduct_conj_frameDephase (gs : List (Fin 64)) (a : Fin 3) :
    ∃ a' : Fin 3, (∀ (c : ℚ) (Y : Mat),
      (gateProduct gs)ᵀ * frameDephase c a (gateProduct gs * Y * (gateProduct gs)ᵀ) *
        gateProduct gs = frameDephase c a' Y) ∧
      ∀ c : ℚ, c ≠ 1 → ∀ a'' : Fin 3,
        (gateProduct gs)ᵀ *
            frameDephase c a (gateProduct gs * square a' 0 * (gateProduct gs)ᵀ) *
          gateProduct gs = frameDephase c a'' (square a' 0) → a'' = a' := by
  obtain ⟨a', h⟩ := gateProduct_conj_exists gs a
  refine ⟨a', h, fun c hc a'' h'' => ?_⟩
  by_contra hne
  have hc' : (1 - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  have hP : frameProj a' (square a' 0) = frameProj a'' (square a' 0) := by
    have e := (h c (square a' 0)).symm.trans h''
    rw [frameDephase_eq, frameDephase_eq] at e
    have e' := congrArg (fun M => (1 - c)⁻¹ • (M - c • square a' 0)) e
    simpa only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc', one_smul] using e'
  have e0 : frameDephase 0 a' (square a' 0) = frameDephase 0 a'' (square a' 0) := by
    rw [frameDephase_eq, frameDephase_eq, hP]
  rw [frameDephase_zero_square, frameDephase_zero_square, ite_eq_left rfl,
    ite_eq_right hne] at e0
  exact square_ne_zero a' e0

end D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
