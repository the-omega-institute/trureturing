/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nine traceless rational involutions on the quaternion payload, their Jordan and commutant laws, dephasing in the three vertex frames along every gate sequence, and the exact squared-normalized beat in coefficients. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
import Mathlib.Tactic.FieldSimp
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

/-- The sign `ε` of each column: the product of a column is `ε k` times the identity. -/
def colSign : Fin 3 → ℚ := ![1, 1, -1]

/-- The linear combination of the nine matrices with coefficients `μ`. -/
def comb (μ : Fin 3 → Fin 3 → ℚ) : Mat := ∑ b, ∑ k, μ b k • square b k

/-- The single-sheet matrix `(I + ∑ ζ P) / 4`; its trace is one. -/
def state (ζ : Fin 3 → Fin 3 → ℚ) : Mat := (1/4 : ℚ) • (1 + comb ζ)

/-- The quadratic coefficient of the squared combination at `b k`: the other two entries
of row `b`, and the other two entries of column `k` with the column sign. -/
def jordan (μ : Fin 3 → Fin 3 → ℚ) (b k : Fin 3) : ℚ :=
  μ b (k + 1) * μ b (k + 2) + colSign k * μ (b + 1) k * μ (b + 2) k

/-- The sum of squares of the nine coefficients. -/
def normSq (μ : Fin 3 → Fin 3 → ℚ) : ℚ := ∑ b, ∑ k, μ b k ^ 2

private theorem square_transpose (b k : Fin 3) : (square b k)ᵀ = square b k := by
  fin_cases b <;> fin_cases k <;> decide +kernel

private theorem comb_transpose (μ : Fin 3 → Fin 3 → ℚ) : (comb μ)ᵀ = comb μ := by
  simp [comb, Matrix.transpose_sum, Matrix.transpose_smul, square_transpose]

/-- The identity and the nine matrices are orthogonal for the trace pairing, with
`tr I = 4`, `tr P = 0` and `tr (P P') = 4 δ`: the trace and the nine traces against the
square recover every coefficient. -/
theorem trace_coefficients (α : ℚ) (ζ : Fin 3 → Fin 3 → ℚ) :
    (α • (1 : Mat) + comb ζ).trace = 4 * α ∧
      ∀ b k, ((α • (1 : Mat) + comb ζ) * square b k).trace = 4 * ζ b k := by
  refine ⟨?_, fun b k => ?_⟩
  · simp [comb, square, Matrix.trace, Matrix.sum_apply, Fin.sum_univ_four,
      Fin.sum_univ_three] <;> ring
  · fin_cases b <;> fin_cases k <;>
      simp [comb, square, Matrix.trace, Matrix.mul_apply, Matrix.sum_apply,
        Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

-- Brute-force entrywise expansion over all index cases needs a larger budget.
set_option maxHeartbeats 4000000 in
/-- A rational four-by-four matrix is symmetric exactly when it equals its expansion in
the identity and the nine matrices. -/
theorem transpose_eq_iff_eq_expansion (X : Mat) :
    Xᵀ = X ↔ X = (X.trace / 4) • (1 : Mat) + comb (fun b k => (X * square b k).trace / 4) := by
  constructor
  · intro h
    have s : ∀ i j, X j i = X i j := fun i j => by
      simpa using congrFun (congrFun h i) j
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [comb, square, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four,
        Fin.sum_univ_three, s 1 0, s 2 0, s 3 0, s 2 1, s 3 1, s 3 2] <;> ring
  · intro h
    rw [h, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, comb_transpose]

/-- The Jordan law of the square: the square of any combination is a multiple of the
identity plus twice the combination with the `jordan` coefficients. -/
theorem comb_mul_self (μ : Fin 3 → Fin 3 → ℚ) :
    comb μ * comb μ = normSq μ • (1 : Mat) + comb (fun b k => 2 * jordan μ b k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comb, jordan, normSq, colSign, square, Matrix.mul_apply, Matrix.sum_apply,
      Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

private theorem square_mul_comm : ∀ b k b' k' : Fin 3,
    square b k * square b' k' =
      (if b = b' ∨ k = k' then (1 : ℚ) else -1) • (square b' k' * square b k) := by
  decide +kernel

-- Brute-force entrywise expansion over all index cases needs a larger budget.
set_option maxHeartbeats 4000000 in
/-- The commutant of one matrix of the square: a combination commutes with the matrix at
`b k` exactly when its coefficients vanish off row `b` and column `k`. In particular two
matrices of the square commute when they share a row or a column and anticommute otherwise. -/
theorem commute_square_iff (α : ℚ) (ζ : Fin 3 → Fin 3 → ℚ) (b k : Fin 3) :
    Commute (α • (1 : Mat) + comb ζ) (square b k) ↔
      ∀ b' k', b' ≠ b → k' ≠ k → ζ b' k' = 0 := by
  constructor
  · intro h b' k' hb hk
    have e : ∀ i j, ((α • (1 : Mat) + comb ζ) * square b k) i j =
        (square b k * (α • (1 : Mat) + comb ζ)) i j := fun i j => by rw [h.eq]
    have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2; have e03 := e 0 3
    have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2; have e13 := e 1 3
    have e20 := e 2 0; have e21 := e 2 1; have e22 := e 2 2; have e23 := e 2 3
    have e30 := e 3 0; have e31 := e 3 1; have e32 := e 3 2; have e33 := e 3 3
    clear e h
    fin_cases b <;> fin_cases k <;> fin_cases b' <;> fin_cases k' <;>
      simp at hb hk <;>
      simp [comb, square, Matrix.mul_apply, Matrix.sum_apply, Fin.sum_univ_four,
        Fin.sum_univ_three] at e00 e01 e02 e03 e10 e11 e12 e13 e20 e21 e22 e23 e30 e31 e32 e33 ⊢ <;>
      linarith
  · intro hz
    have hc : ∀ b' k', ζ b' k' • (square b' k' * square b k) =
        ζ b' k' • (square b k * square b' k') := by
      intro b' k'
      by_cases h : b' = b ∨ k' = k
      · rw [square_mul_comm b' k' b k, ite_eq_left h, one_smul]
      · push_neg at h
        rw [hz b' k' h.1 h.2, zero_smul, zero_smul]
    show (α • (1 : Mat) + comb ζ) * square b k = square b k * (α • (1 : Mat) + comb ζ)
    simp only [comb, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Finset.sum_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun k' _ => hc b' k'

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
it keeps `c Y` and adds `1 - c` times the trace-orthogonal projection onto the identity
and row `a` of the square. -/
theorem frameDephase_eq (c : ℚ) (a : Fin 3) (Y : Mat) :
    frameDephase c a Y = c • Y + (1 - c) • ((Y.trace / 4) • (1 : Mat) +
      ∑ k, ((Y * square a k).trace / 4) • square a k) := by
  rw [frameDephase_split]
  congr 2
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, diagPart, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.trace, Matrix.diag, smul_eq_mul]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [frame, square, Matrix.one_apply, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

/-- Entries in `{0, 1, -1}`. -/
abbrev IsSignTable (M : Mat) : Prop := ∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1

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

/-- Comoving coordinates for every gate sequence: conjugating dephasing in any vertex frame
back through the accumulated gates is dephasing in one vertex frame, the same for every
rational retention and every rational matrix. With frame `0`, dephasing after the gates is
dephasing in the frame that the inverse product assigns to the coordinate frame. -/
theorem gateProduct_conj_frameDephase (gs : List (Fin 64)) (a : Fin 3) :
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

/-! ## The beat in coefficients -/

/-- Retention on the coefficients: row `a` is kept, the other two rows are multiplied by `c`. -/
def retain (c : ℚ) (a : Fin 3) (ζ : Fin 3 → Fin 3 → ℚ) : Fin 3 → Fin 3 → ℚ :=
  fun b k => (if b = a then 1 else c) * ζ b k

/-- Square and renormalize to unit trace. -/
def squareNormalize (R : Mat) : Mat := ((R * R).trace)⁻¹ • (R * R)

/-- The coefficients after one beat whose current row is `a`. -/
def beat (c : ℚ) (a : Fin 3) (ζ : Fin 3 → Fin 3 → ℚ) : Fin 3 → Fin 3 → ℚ :=
  fun b k => 2 * (retain c a ζ b k + jordan (retain c a ζ) b k) / (1 + normSq (retain c a ζ))

-- Brute-force entrywise expansion over all index cases needs a larger budget.
set_option maxHeartbeats 4000000 in
/-- Dephasing in vertex frame `a` keeps the three coefficients of row `a` and multiplies the
six others by the retention, for every rational retention. -/
theorem frameDephase_state (c : ℚ) (a : Fin 3) (ζ : Fin 3 → Fin 3 → ℚ) :
    frameDephase c a (state ζ) = state (retain c a ζ) := by
  rw [frameDephase_eq]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [state, comb, retain, square, Matrix.trace, Matrix.mul_apply, Matrix.sum_apply,
      Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

private theorem state_mul_self (μ : Fin 3 → Fin 3 → ℚ) :
    state μ * state μ = (1/16 : ℚ) • ((1 + normSq μ) • (1 : Mat) +
      comb (fun b k => 2 * (μ b k + jordan μ b k))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [state, comb, jordan, normSq, colSign, square, Matrix.mul_apply, Matrix.sum_apply,
      Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

private theorem trace_state_mul_self (μ : Fin 3 → Fin 3 → ℚ) :
    (state μ * state μ).trace = (1 + normSq μ) / 4 := by
  rw [state_mul_self]
  simp [comb, square, Matrix.trace, Matrix.sum_apply, Fin.sum_univ_four, Fin.sum_univ_three] <;>
    ring

private theorem squareNormalize_state (μ : Fin 3 → Fin 3 → ℚ) :
    squareNormalize (state μ) =
      state (fun b k => 2 * (μ b k + jordan μ b k) / (1 + normSq μ)) := by
  have hn : (1 + normSq μ) ≠ 0 := by
    have : 0 ≤ normSq μ :=
      Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun k _ => sq_nonneg (μ b k)
    linarith
  rw [squareNormalize, trace_state_mul_self, state_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [state, comb, square, Matrix.sum_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

/-- One beat in comoving coordinates, exactly: dephase in the current vertex frame `a`,
square and renormalize. In coefficients,
`ζ'_{b,k} = 2 (μ_{b,k} + μ_{b,k+1} μ_{b,k+2} + ε_k μ_{b+1,k} μ_{b+2,k}) / (1 + |μ|²)` with
`μ = retain c a ζ`, for every rational retention `c` and every rational coefficient vector. -/
theorem squareNormalize_frameDephase_state (c : ℚ) (a : Fin 3) (ζ : Fin 3 → Fin 3 → ℚ) :
    squareNormalize (frameDephase c a (state ζ)) = state (beat c a ζ) := by
  rw [frameDephase_state, squareNormalize_state]
  rfl

end D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
