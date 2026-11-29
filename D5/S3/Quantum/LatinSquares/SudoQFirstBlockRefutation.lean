/- GID: D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.claim; result=D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.result; claim=D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.claim
   digest: First-block probabilities fail to determine a higher-order quantum Sudoku. -/

module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import OmegaBuild.Commands

/-! A family of counterexamples to first-block injectivity for labelled quantum Sudoku. -/

compile_only_with_mathlib

public section

open scoped BigOperators Matrix

namespace D5.S3.Quantum.LatinSquares.SudoQFirstBlockRefutation

noncomputable section

/-- A row or column index consists of a block coordinate and an offset. -/
abbrev Coordinate (N : ℕ) := ZMod N × ZMod N

/-- The row and column pair, in that order. -/
abbrev Cell (N : ℕ) := Coordinate N × Coordinate N

/-- Each cell acts on the complex Hilbert space with paired coordinate basis. -/
abbrev Grid (N : ℕ) := Cell N → Matrix (Coordinate N) (Coordinate N) ℂ

/-- The outer product of a vector with its adjoint. -/
@[expose] def projector {ι : Type} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec v (star v)

/-- Definition 2.1 on paired labels. A normalized outer product is a rank-one
orthogonal projector. The three sums run over the source row, column and block. -/
@[expose] def IsSudoku {N : ℕ} [NeZero N] (P : Grid N) : Prop :=
  (∀ u, ∃ v : Coordinate N → ℂ, star v ⬝ᵥ v = 1 ∧ P u = projector v) ∧
  (∀ ab, ∑ cd : Coordinate N, P (ab, cd) = 1) ∧
  (∀ cd, ∑ ab : Coordinate N, P (ab, cd) = 1) ∧
  (∀ a c : ZMod N, ∑ bd : Coordinate N, P ((a, bd.1), (c, bd.2)) = 1)

/-- A single unitary acts at every fixed label, as in Definition 2.2. -/
@[expose] def CommonUnitary {N : ℕ} [NeZero N] (P Q : Grid N) : Prop :=
  ∃ U : Matrix.unitaryGroup (Coordinate N) ℂ, ∀ u,
    Q u = (U : Matrix _ _ ℂ) * P u * star (U : Matrix _ _ ℂ)

/-- The outcome `(s,t)` in Eq. (7.1) is the top-left-block cell `((0,s),(0,t))`. -/
@[expose] def firstBlockProbabilities {N : ℕ} [NeZero N] (P : Grid N)
    (st : Coordinate N) (u : Cell N) : ℝ :=
  (Matrix.trace (P ((0, st.1), (0, st.2)) * P u)).re

/-- The phase-shifted basis is used in block column one, and the standard basis elsewhere. -/
@[expose] def basisMatrix {N : ℕ} (c : ZMod N) : Matrix (ZMod N) (ZMod N) ℂ :=
  if c = 1 then 1 + Matrix.of (fun _ _ => (Complex.I - 1) / (N : ℂ)) else 1

/-- A tensor basis vector with the second coordinate taken from a column of the chosen matrix. -/
@[expose] def wave {N : ℕ} (c s t : ZMod N) (x : Coordinate N) : ℂ :=
  if x.1 = s then basisMatrix c x.2 t else 0

/-- The projector of `e_(b+c) ⊗ V_c e_(a+d)` at the labelled cell. -/
@[expose] def phaseGrid {N : ℕ} : Grid N := fun u =>
  projector (wave u.2.1 (u.1.2 + u.2.1) (u.1.1 + u.2.2))

/-- Entrywise conjugation of the phase grid in the paired coordinate basis. -/
@[expose] def conjugateGrid {N : ℕ} : Grid N :=
  fun u => (phaseGrid u).map (starRingEnd ℂ)

/-- Four cells in cyclic order, all with first tensor coordinate zero. -/
@[expose] def cycleCells (N : ℕ) : Cell N × Cell N × Cell N × Cell N :=
  (((0, 0), (0, 0)), ((0, -1), (1, 0)), ((0, 0), (0, 1)), ((0, -1), (1, 1)))

/-- Trace of the ordered product along the four cells. -/
@[expose] def cycleTrace {N : ℕ} [NeZero N] (P : Grid N) : ℂ :=
  let cells := cycleCells N
  Matrix.trace (P cells.1 * P cells.2.1 * P cells.2.2.1 * P cells.2.2.2)

/-- A collision on the same labelled grid shape, with its explicit trace witness. -/
structure Collision (N : ℕ) [NeZero N] (P Q : Grid N) : Prop where
  sudokuP : IsSudoku P
  sudokuQ : IsSudoku Q
  projections : ∀ u, IsStarProjection (P u) ∧ (P u).rank = 1 ∧
    IsStarProjection (Q u) ∧ (Q u).rank = 1
  traceOne : ∀ u, Matrix.trace (P u) = 1 ∧ Matrix.trace (Q u) = 1
  firstBlock : firstBlockProbabilities P = firstBlockProbabilities Q
  pairTrace : ∀ u v, Matrix.trace (P u * P v) = Matrix.trace (Q u * Q v)
  cycleImaginary : (cycleTrace P).im = 2 * ((N : ℝ) - 2) / (N : ℝ) ^ 3
  cycleConjugate : cycleTrace Q = star (cycleTrace P)
  inequivalent : ¬ CommonUnitary P Q

/-- Some block side at least three has injective first-block readout on common-unitary classes. -/
@[expose] def claim : Prop :=
  ∃ N : ℕ, ∃ hN : 3 ≤ N,
    letI : NeZero N := ⟨by omega⟩
    ∀ P Q : Grid N, IsSudoku P → IsSudoku Q →
      firstBlockProbabilities P = firstBlockProbabilities Q → CommonUnitary P Q

private theorem cast_ne_zero (N : ℕ) [NeZero N] : (N : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (NeZero.ne N)

private theorem phase_unitary (N : ℕ) [NeZero N] (c : ZMod N) :
    basisMatrix c ∈ Matrix.unitaryGroup (ZMod N) ℂ := by
  by_cases hc : c = 1
  · rw [Matrix.mem_unitaryGroup_iff]
    let x : ℂ := (Complex.I - 1) / (N : ℂ)
    let J : Matrix (ZMod N) (ZMod N) ℂ := Matrix.of (fun _ _ => 1)
    have hJ : star J = J := by
      ext i j
      simp [J, Matrix.star_apply]
    have hJJ : J * J = (N : ℂ) • J := by
      ext i j
      simp [Matrix.mul_apply, J, ZMod.card]
    have hstar : star x = (-Complex.I - 1) / (N : ℂ) := by
      simp [x]
    have hcoeff : x + star x + (x * star x) * (N : ℂ) = 0 := by
      rw [hstar]
      dsimp [x]
      field_simp [cast_ne_zero N]
      linear_combination -Complex.I_mul_I
    have hV : basisMatrix c = 1 + x • J := by
      ext i j
      simp [basisMatrix, hc, x, J]
    rw [hV, star_add, star_one, star_smul, hJ, add_mul, mul_add, one_mul, one_mul,
      mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, hJJ, ← mul_smul, ← mul_smul]
    calc
      _ = 1 + (x + star x + (x * star x) * (N : ℂ)) • J := by
        rw [add_smul, add_smul]
        abel
      _ = 1 := by rw [hcoeff, zero_smul, add_zero]
  · simp [basisMatrix, hc]

private theorem proj_apply {ι : Type} (v : ι → ℂ) (i j : ι) :
    projector v i j = v i * star (v j) := rfl

private theorem trace_projector {ι : Type} [Fintype ι] (v : ι → ℂ) :
    Matrix.trace (projector v) = star v ⬝ᵥ v := by
  rw [projector, Matrix.trace_vecMulVec, dotProduct_comm]

private theorem wave_norm {N : ℕ} [NeZero N] (c s t : ZMod N) :
    star (wave c s t) ⬝ᵥ wave c s t = 1 := by
  have h := congrArg (fun M : Matrix (ZMod N) (ZMod N) ℂ => M t t)
    (Matrix.mem_unitaryGroup_iff'.mp (phase_unitary N c))
  simpa [dotProduct, Fintype.sum_prod_type, wave, apply_ite (star : ℂ → ℂ),
    ite_mul, mul_ite, Matrix.mul_apply, Matrix.star_apply] using h

private theorem unit_sum {N : ℕ} [NeZero N] (c : ZMod N → ZMod N) :
    (∑ st : Coordinate N, projector (wave (c st.1) st.1 st.2)) = 1 := by
  ext x y
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  by_cases h : x.1 = y.1
  · have hU := congrArg (fun M : Matrix (ZMod N) (ZMod N) ℂ => M x.2 y.2)
        (Matrix.mem_unitaryGroup_iff.mp (phase_unitary N (c x.1)))
    simpa [proj_apply, wave, h, Matrix.one_apply, Prod.ext_iff, Matrix.mul_apply,
      Matrix.star_apply, apply_ite (star : ℂ → ℂ), ite_mul, mul_ite] using hU
  · rw [Matrix.one_apply_ne (fun hxy => h (congrArg Prod.fst hxy))]
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro t _
    by_cases hx : x.1 = s
    · have hy : y.1 ≠ s := fun hy => h (hx.trans hy.symm)
      simp [proj_apply, wave, hy]
    · simp [proj_apply, wave, hx]

private theorem phase_sudoku {N : ℕ} [NeZero N] : IsSudoku (phaseGrid : Grid N) := by
  refine ⟨fun u => ⟨wave u.2.1 (u.1.2 + u.2.1) (u.1.1 + u.2.2),
    wave_norm _ _ _, rfl⟩, ?_, ?_, ?_⟩
  · intro ab
    rw [← unit_sum (fun s => s - ab.2)]
    apply Fintype.sum_equiv ((Equiv.addLeft ab.2).prodCongr (Equiv.addLeft ab.1))
    intro cd
    simp [phaseGrid]
  · intro cd
    rw [← unit_sum (fun _ => cd.1)]
    apply Fintype.sum_equiv ((Equiv.prodComm _ _).trans
      ((Equiv.addRight cd.1).prodCongr (Equiv.addRight cd.2)))
    intro ab
    rfl
  · intro a c
    rw [← unit_sum (fun _ => c)]
    apply Fintype.sum_equiv ((Equiv.addRight c).prodCongr (Equiv.addLeft a))
    intro bd
    rfl

private theorem conj_projector {ι : Type} (v : ι → ℂ) :
    (projector v).map (starRingEnd ℂ) = projector (star v) := by
  ext i j
  simp [proj_apply, Matrix.map_apply]

private theorem conjugate_sudoku {N : ℕ} [NeZero N] :
    IsSudoku (conjugateGrid : Grid N) := by
  obtain ⟨hnorm, hrow, hcol, hblock⟩ := phase_sudoku (N := N)
  let conj : Matrix (Coordinate N) (Coordinate N) ℂ →+* Matrix _ _ ℂ :=
    (starRingEnd ℂ).mapMatrix
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨v, hv, hp⟩ := hnorm u
    exact ⟨star v, by simpa [dotProduct_comm] using hv,
      by simp [conjugateGrid, hp, conj_projector]⟩
  · intro ab
    change (∑ cd : Coordinate N, conj (phaseGrid (ab, cd))) = 1
    rw [← map_sum, hrow, map_one]
  · intro cd
    change (∑ ab : Coordinate N, conj (phaseGrid (ab, cd))) = 1
    rw [← map_sum, hcol, map_one]
  · intro a c
    change (∑ bd : Coordinate N, conj (phaseGrid ((a, bd.1), (c, bd.2)))) = 1
    rw [← map_sum, hblock, map_one]

private theorem trace_one {N : ℕ} [NeZero N] {P : Grid N} (h : IsSudoku P) (u : Cell N) :
    Matrix.trace (P u) = 1 := by
  obtain ⟨v, hv, hp⟩ := h.1 u
  rwa [hp, trace_projector]

private def overlap {ι : Type} [Fintype ι] (v w : ι → ℂ) : ℂ :=
  star v ⬝ᵥ w

private theorem overlap_star {ι : Type} [Fintype ι] (v w : ι → ℂ) :
    star (overlap v w) = overlap w v := by
  simp [overlap, dotProduct, star_sum, mul_comm]

private theorem projector_mul {ι : Type} [Fintype ι] (v w z : ι → ℂ) :
    Matrix.vecMulVec v (star w) * projector z =
      overlap w z • Matrix.vecMulVec v (star z) := by
  rw [projector, Matrix.vecMulVec_mul_vecMulVec]
  ext i j
  simp [Matrix.vecMulVec_apply, overlap, mul_left_comm]

private theorem projector_properties {ι : Type} [Fintype ι]
    (v : ι → ℂ) (hv : star v ⬝ᵥ v = 1) :
    IsStarProjection (projector v) ∧ (projector v).rank = 1 := by
  classical
  refine ⟨isStarProjection_iff'.mpr ⟨?_, ?_⟩, ?_⟩
  · change Matrix.vecMulVec v (star v) * projector v = _
    rw [projector_mul, overlap, hv, one_smul]
    rfl
  · ext i j
    simp [Matrix.star_apply, proj_apply, mul_comm]
  · have hle := Matrix.rank_vecMulVec_le v (star v)
    have hne : (projector v).rank ≠ 0 := by
      intro h
      have hbot : LinearMap.range (projector v).mulVecLin = ⊥ := by
        rw [← Submodule.subsingleton_iff_eq_bot, ← Module.finrank_zero_iff (R := ℂ)]
        exact h
      have hlin : Matrix.toLin' (projector v) = Matrix.toLin' (0 : Matrix ι ι ℂ) := by
        rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_zero]
        exact LinearMap.range_eq_bot.mp hbot
      have hzero := Matrix.toLin'.injective hlin
      have htrace := trace_projector v
      rw [hzero, Matrix.trace_zero, hv] at htrace
      exact zero_ne_one htrace
    change (projector v).rank ≤ 1 at hle
    omega

private theorem sudoku_projections {N : ℕ} [NeZero N]
    {P : Grid N} (h : IsSudoku P) (u : Cell N) :
    IsStarProjection (P u) ∧ (P u).rank = 1 := by
  obtain ⟨v, hv, hp⟩ := h.1 u
  rw [hp]
  exact projector_properties v hv

private theorem pair_trace {ι : Type} [Fintype ι] (v w : ι → ℂ) :
    Matrix.trace (projector v * projector w) = (Complex.normSq (overlap v w) : ℝ) := by
  calc
    _ = overlap v w * overlap w v := by
      change Matrix.trace (Matrix.vecMulVec v (star v) * projector w) = _
      rw [projector_mul, Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm]
      rfl
    _ = _ := by
      rw [← overlap_star v w]
      exact Complex.mul_conj _

private theorem conjugate_trace {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) :
    Matrix.trace (M.map (starRingEnd ℂ)) = star (Matrix.trace M) := by
  simp [Matrix.trace, Matrix.diag, Matrix.map_apply, star_sum]

private theorem pair_eq {N : ℕ} [NeZero N] (u v : Cell N) :
    Matrix.trace (phaseGrid u * phaseGrid v) =
      Matrix.trace (conjugateGrid u * conjugateGrid v) := by
  rw [conjugateGrid, conjugateGrid, ← Matrix.map_mul, conjugate_trace]
  unfold phaseGrid
  rw [pair_trace]
  simp

private theorem four_trace {ι : Type} [Fintype ι] (v w y z : ι → ℂ) :
    Matrix.trace (projector v * projector w * projector y * projector z) =
      overlap v w * overlap w y * overlap y z * overlap z v := by
  change Matrix.trace (Matrix.vecMulVec v (star v) * projector w * projector y * projector z) = _
  rw [projector_mul, Matrix.smul_mul, projector_mul, Matrix.smul_mul, Matrix.smul_mul,
    projector_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_vecMulVec, dotProduct_comm]
  simp [overlap, mul_assoc]

private theorem overlap_standard {N : ℕ} [NeZero N] (h : (0 : ZMod N) ≠ 1)
    (t u : ZMod N) :
    overlap (wave 0 0 t) (wave 1 0 u) = basisMatrix 1 t u := by
  simp [overlap, dotProduct, Fintype.sum_prod_type, wave, basisMatrix, h, Matrix.one_apply,
    apply_ite (star : ℂ → ℂ), ite_mul, mul_ite]

private theorem cycle_im {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    (cycleTrace (phaseGrid : Grid N)).im = 2 * ((N : ℝ) - 2) / (N : ℝ) ^ 3 := by
  have h01 : (0 : ZMod N) ≠ 1 := by
    let : Fact (1 < N) := ⟨by omega⟩
    exact zero_ne_one
  have h : cycleTrace (phaseGrid : Grid N) =
      (basisMatrix (1 : ZMod N) 0 0 * star (basisMatrix (1 : ZMod N) 1 0)) *
      (basisMatrix (1 : ZMod N) 1 1 * star (basisMatrix (1 : ZMod N) 0 1)) := by
    change (Matrix.trace
      (projector (wave (0 : ZMod N) (0 + 0) (0 + 0)) *
        projector (wave (1 : ZMod N) (-1 + 1) (0 + 0)) *
        projector (wave (0 : ZMod N) (0 + 0) (0 + 1)) *
        projector (wave (1 : ZMod N) (-1 + 1) (0 + 1)))) = _
    rw [four_trace]
    simp only [zero_add, neg_add_cancel, ← overlap_star (wave 0 0 1) (wave 1 0 0),
      ← overlap_star (wave 0 0 0) (wave 1 0 1), overlap_standard h01]
    ring
  rw [h]
  have hR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [basisMatrix, h01, h01.symm,
    Complex.div_natCast, Complex.mul_re, Complex.mul_im]
  field_simp [hR]
  ring

private theorem cycle_conjugate {N : ℕ} [NeZero N] :
    cycleTrace (conjugateGrid : Grid N) = star (cycleTrace (phaseGrid : Grid N)) := by
  simp only [cycleTrace, conjugateGrid, ← Matrix.map_mul, conjugate_trace]

private theorem trace_common_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (A B C D : Matrix ι ι ℂ) :
    Matrix.trace ((U.val * A * star U.val) * (U.val * B * star U.val) *
      (U.val * C * star U.val) * (U.val * D * star U.val)) =
      Matrix.trace (A * B * C * D) := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp U.property
  have mul_conj (X Y : Matrix ι ι ℂ) :
      (U.val * X * star U.val) * (U.val * Y * star U.val) =
        U.val * (X * Y) * star U.val := by
    rw [← Matrix.mul_assoc (U.val * X * star U.val), ← Matrix.mul_assoc (U.val * X * star U.val),
      Matrix.mul_assoc (U.val * X) (star U.val) U.val, hU, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [mul_conj, mul_conj, mul_conj, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU,
    Matrix.one_mul]

private theorem phase_inequivalent {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    ¬ CommonUnitary (phaseGrid : Grid N) conjugateGrid := by
  rintro ⟨U, hU⟩
  have heq : cycleTrace (conjugateGrid : Grid N) = cycleTrace (phaseGrid : Grid N) := by
    simp only [cycleTrace, hU]
    exact trace_common_unitary U _ _ _ _
  have h := congrArg Complex.im (cycle_conjugate.symm.trans heq)
  have hpos : 0 < (cycleTrace (phaseGrid : Grid N)).im := by
    rw [cycle_im hN]
    have hR : (2 : ℝ) < N := by exact_mod_cast (show 2 < N by omega)
    positivity
  simp at h
  linarith

/-- The two explicitly constructed grids and the certificates of their collision. -/
def counterexample (N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    {w : Grid N × Grid N // w = (phaseGrid, conjugateGrid) ∧ Collision N w.1 w.2} :=
  ⟨(phaseGrid, conjugateGrid), rfl, {
    sudokuP := phase_sudoku
    sudokuQ := conjugate_sudoku
    projections u := by
      obtain ⟨hp, hr⟩ := sudoku_projections phase_sudoku u
      exact ⟨hp, hr, sudoku_projections conjugate_sudoku u⟩
    traceOne u := ⟨trace_one phase_sudoku u, trace_one conjugate_sudoku u⟩
    firstBlock := by
      funext st u
      exact congrArg Complex.re (pair_eq ((0, st.1), (0, st.2)) u)
    pairTrace := pair_eq
    cycleImaginary := cycle_im hN
    cycleConjugate := cycle_conjugate
    inequivalent := phase_inequivalent hN }⟩

/-- First-block probabilities fail to determine the common-unitary class
at every side at least three. -/
theorem result : ¬ claim := by
  rintro ⟨N, hN, hinj⟩
  let : NeZero N := ⟨by omega⟩
  let w := counterexample N hN
  have hw := w.property.2
  exact hw.inequivalent (hinj w.val.1 w.val.2 hw.sudokuP hw.sudokuQ hw.firstBlock)

end

end D5.S3.Quantum.LatinSquares.SudoQFirstBlockRefutation
