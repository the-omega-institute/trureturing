/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The physical Bell score has a strict gap along every native gate list. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame
import D5.S3.Quantum.AURICOmega.LabelledQubit.PhysicalMatrix
import D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
import D5.S3.Quantum.AURICOmega.SheetBeat.LaboratoryKernelWeight
import D5.S3.Quantum.AURICOmega.SheetBeat.PellBellReadoutCap
import D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryTransport
import D5.S3.Quantum.AURICOmega.SheetBeat.PellRelativeMinusCap
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.List.Induction
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The laboratory kernel weight bounds the Bell trace in physical and comoving coordinates. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryBellGap

open Matrix
open LaboratoryKernelWeight (kernelProjector kernelProjector_isStarProjection
  kernelProjector_mulVec_eq_self_iff kernelProjector_rank_two kernel_weight_at_zero
  kernel_weight_normalized lastPinch normalizedSquare pinch trace_mul_psd)
open LabelledQubit (Mat frameDephase squareNormalize)
open LabelledQubit.Laboratory
open scoped Matrix MatrixOrder

noncomputable section

private abbrev involution : Mat :=
  RationalLabTransfer.castMat (Klein64NineMatrixSquare.square 2 2)

private theorem bell_entries :
    laboratoryBell = !![1, 1, 1, -1; 1, -1, -1, -1; 1, -1, -1, -1; -1, -1, -1, 1] := by
  have h : RationalLabTransfer.laboratoryBell =
      !![1, 1, 1, -1; 1, -1, -1, -1; 1, -1, -1, -1; -1, -1, -1, 1] := by
    decide +kernel
  rw [← RationalLabTransfer.cast_laboratoryBell, h]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [RingHom.mapMatrix_apply]

private theorem involution_entries :
    involution = !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [involution, Klein64NineMatrixSquare.square, RingHom.mapMatrix_apply]

private theorem bell_hermitian : laboratoryBell.IsHermitian := by
  change laboratoryBellᴴ = laboratoryBell
  rw [bell_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem bell_square :
    laboratoryBell * laboratoryBell = (4 : ℝ) • (1 + involution) := by
  rw [bell_entries, involution_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

private theorem involution_hermitian : involution.IsHermitian := by
  change involutionᴴ = involution
  rw [involution_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem involution_square : involution * involution = 1 := by
  rw [involution_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

private theorem involution_diag : involution.diag = 0 := by
  rw [involution_entries]
  funext i
  fin_cases i <;> norm_num [Matrix.diag]

private theorem involution_preserves_laboratory_diagonal (d : Fin 4 → ℝ) :
    ∃ e : Fin 4 → ℝ, involution * diagonal d * involution = diagonal e := by
  rw [involution_entries]
  refine ⟨![d 3, d 2, d 1, d 0], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal,
      Fin.sum_univ_four]

private theorem kernel_weight {Y : Mat} (hY : Y.PosSemidef) (hY₀ : Y ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    let Z := normalizedSquare (lastPinch c Y)
    Z.PosSemidef ∧ Z.trace = 1 ∧
      (1 - c) ^ 2 / (2 * (1 + 3 * c ^ 2)) ≤ (kernelProjector involution * Z).trace :=
  kernel_weight_normalized (by simp) involution_hermitian involution_square involution_diag
    involution_preserves_laboratory_diagonal hY hY₀ hc hc₁

private theorem frameDephase_zero_row (c : ℝ) (Y : Mat) : frameDephase c 0 Y = lastPinch c Y := by
  have h : LabelledQubit.vertexFrame 0 = (1 : Mat) := by
    change (Rat.castHom ℝ).mapMatrix (LabelledQubit.rationalVertexFrame 0) = 1
    rw [show LabelledQubit.rationalVertexFrame 0 = 1 by rfl, map_one]
  unfold frameDephase lastPinch pinch
  change c • Y + (1 - c) • (LabelledQubit.vertexFrame 0 *
    diagonal (diag ((LabelledQubit.vertexFrame 0)ᵀ * Y * LabelledQubit.vertexFrame 0)) *
    (LabelledQubit.vertexFrame 0)ᵀ) = _
  rw [h, Matrix.transpose_one, one_mul, mul_one, one_mul, mul_one]

/-- The projector onto the kernel of the physical laboratory Bell reader. -/
def kernel : Mat := kernelProjector involution

/-- The laboratory Bell kernel projector is Hermitian and idempotent. -/
theorem kernel_projection : IsStarProjection kernel :=
  kernelProjector_isStarProjection involution_hermitian
    involution_square

/-- The physical reader has a two-dimensional kernel. -/
theorem kernel_rank : kernel.rank = 2 :=
  kernelProjector_rank_two (by simp) involution_hermitian involution_square involution_diag

/-- The projector fixes precisely the vectors killed by the physical reader. -/
theorem kernel_fixes_iff (v : Fin 4 → ℝ) :
    kernel *ᵥ v = v ↔ laboratoryBell *ᵥ v = 0 := by
  exact kernelProjector_mulVec_eq_self_iff bell_hermitian bell_square v

private def support : Mat := 1 - kernel

private theorem support_hermitian : support.IsHermitian :=
  isHermitian_one.sub (isStarProjection_iff'.mp kernel_projection).2

private theorem support_square : support * support = support := by
  simp [support, sub_mul, mul_sub, (isStarProjection_iff'.mp kernel_projection).1]

private theorem bell_sq : laboratoryBell * laboratoryBell = (8 : ℝ) • support := by
  rw [bell_square, support, kernel, kernelProjector]
  module

private theorem bell_mul_support : laboratoryBell * support = laboratoryBell := by
  have hBQ : laboratoryBell * involution = laboratoryBell := by
    rw [bell_entries, involution_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  unfold support kernel kernelProjector
  rw [mul_sub, mul_one, Matrix.mul_smul, mul_sub, mul_one, hBQ, sub_self, smul_zero, sub_zero]

private theorem support_mul_bell : support * laboratoryBell = laboratoryBell := by
  simpa only [Matrix.conjTranspose_mul, support_hermitian.eq,
    bell_hermitian.eq] using
    congrArg Matrix.conjTranspose bell_mul_support

/-- The unconstrained Bell spectral endpoint. -/
def bellEndpoint : ℝ := 2 * Real.sqrt 2

private theorem endpoint_pos : 0 < bellEndpoint := by unfold bellEndpoint; positivity

private theorem endpoint_square : bellEndpoint * bellEndpoint = 8 := by
  unfold bellEndpoint
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem endpoint_support_add_posSemidef {s : ℝ} (hs : s * s = 1) :
    (bellEndpoint • support + s • laboratoryBell).PosSemidef := by
  let M := bellEndpoint • support + s • laboratoryBell
  have hM : Mᴴ = M := by
    change (bellEndpoint • support + s • laboratoryBell).IsHermitian
    exact (support_hermitian.smul (star_trivial _)).add
      (bell_hermitian.smul (star_trivial _))
  have hM_sq : M * M = (2 * bellEndpoint) • M := by
    calc
      M * M = (bellEndpoint * bellEndpoint) • (support * support) +
          (bellEndpoint * s) • (support * laboratoryBell) +
          (s * bellEndpoint) • (laboratoryBell * support) +
          (s * s) • (laboratoryBell * laboratoryBell) := by
        simp only [M, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        module
      _ = (2 * bellEndpoint) • M := by
        have h : (2 * bellEndpoint) * bellEndpoint = 16 := by
          rw [mul_assoc, endpoint_square]
          norm_num
        simp only [M, support_square, support_mul_bell, bell_mul_support, endpoint_square,
          bell_sq, hs, smul_add, smul_smul, h]
        module
  have hp := (Matrix.posSemidef_conjTranspose_mul_self M).smul
    (inv_nonneg.mpr (show 0 ≤ 2 * bellEndpoint by linarith [endpoint_pos]))
  rw [hM, hM_sq, smul_smul, inv_mul_cancel₀ (by linarith [endpoint_pos]), one_smul] at hp
  exact hp

/-- A trace-one PSD state contributes only its mass on the support of the reader. -/
theorem laboratoryBell_support_bound {Z : Mat} (hZ : Z.PosSemidef) (htr : Z.trace = 1) :
    |(Z * laboratoryBell).trace| ≤ bellEndpoint * (1 - (kernel * Z).trace) := by
  have hS : (support * Z).trace = 1 - (kernel * Z).trace := by
    rw [support, sub_mul, one_mul, Matrix.trace_sub, htr]
  have hplus := trace_mul_psd (endpoint_support_add_posSemidef (s := 1) (by norm_num)) hZ
  have hminus := trace_mul_psd (endpoint_support_add_posSemidef (s := -1) (by norm_num)) hZ
  simp only [add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    hS, one_mul, neg_one_mul] at hplus hminus
  rw [Matrix.trace_mul_comm Z laboratoryBell, abs_le]
  constructor <;> linarith

/-- The Pell coefficients of the canonical laboratory seed. -/
def pellSeed : PellRelativeMinusCap.Coefficients := ⟨1 / 4, 1 / 5, 3 / 20, 3 / 20, 1 / 4⟩

private def seedVector : Fin 4 → ℝ := ![2, 1, 1, -2]

private theorem pellSeed_payload : pellSeed.payload = PellBellReadoutCap.laboratorySeed := by
  decide +kernel

/-- The real fixed seed is the entrywise cast of the canonical rational laboratory input. -/
abbrev seed : Mat := RationalLabTransfer.castMat PellBellReadoutCap.laboratorySeed

private theorem seed_eq :
    seed = (1 / 10 : ℝ) • vecMulVec seedVector seedVector := by
  have hp :
      pellSeed.payload = (1 / 10 : ℚ) • vecMulVec (![2, 1, 1, -2] : Fin 4 → ℚ)
        ![2, 1, 1, -2] := by
    decide +kernel
  change RationalLabTransfer.castMat PellBellReadoutCap.laboratorySeed = _
  rw [← pellSeed_payload, hp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [seedVector, Matrix.vecMulVec, RingHom.mapMatrix_apply, Matrix.smul_apply]

private theorem seed_psd : seed.PosSemidef := by
  rw [seed_eq]
  have h : (vecMulVec seedVector seedVector).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star seedVector
  exact h.smul (by norm_num)

private theorem seed_trace : seed.trace = 1 := by
  rw [seed_eq]
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_four, seedVector, Matrix.vecMulVec]

/-- The real fixed-seed laboratory score along a chronological native history. -/
def score (c : ℝ) (gs : List (Fin 64)) : ℝ :=
  (laboratoryFold c gs seed * laboratoryBell).trace

/-- The real fixed laboratory score is the terminal pullback trace. -/
private theorem score_eq_terminal (c : ℝ) (gs : List (Fin 64)) :
    score c gs =
      (comovingFold c gs seed * ((beatProduct gs)ᵀ * laboratoryBell * beatProduct gs)).trace :=
  laboratoryBell_trace_transfer c gs seed

private theorem laboratoryFold_snoc (c : ℝ) (gs : List (Fin 64)) (g : Fin 64) :
    laboratoryFold c (gs ++ [g]) seed =
      normalizedSquare (lastPinch c (act g (laboratoryFold c gs seed))) := by
  simp only [laboratoryFold, List.foldl_append, List.foldl_cons, List.foldl_nil,
    frameDephase_zero_row, squareNormalize, normalizedSquare]

private theorem act_psd {Y : Mat} (hY : Y.PosSemidef) (g : Fin 64) :
    (act g Y).PosSemidef := by
  simpa only [act, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hY.mul_mul_conjTranspose_same (beatMatrix g)

private theorem act_ne_zero {Y : Mat} (htr : Y.trace = 1) (g : Fin 64) : act g Y ≠ 0 := by
  intro hz
  have ht := act_trace g Y
  rw [hz, Matrix.trace_zero, htr] at ht
  exact zero_ne_one ht

private theorem laboratoryFold_psd_trace {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (gs : List (Fin 64)) :
    (laboratoryFold c gs seed).PosSemidef ∧ (laboratoryFold c gs seed).trace = 1 := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨seed_psd, seed_trace⟩
  | append_singleton gs g ih =>
      rw [laboratoryFold_snoc]
      have h := kernel_weight (act_psd ih.1 g)
        (act_ne_zero ih.2 g) hc hc₁
      exact ⟨h.1, h.2.1⟩

private theorem last_input_psd_nonzero {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (gs : List (Fin 64)) (g : Fin 64) :
    let Y := act g (laboratoryFold c gs seed)
    Y.PosSemidef ∧ Y ≠ 0 := by
  obtain ⟨hpsd, htr⟩ := laboratoryFold_psd_trace hc hc₁ gs
  exact ⟨act_psd hpsd g, act_ne_zero htr g⟩

/-- The lower bound on kernel mass after the last beat. -/
def kernelFloor (c : ℝ) : ℝ := (1 - c) ^ 2 / (2 * (1 + 3 * c ^ 2))

/-- Every nonempty native history has at least the kernel floor after its last beat. -/
theorem nonempty_kernel_weight {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (gs : List (Fin 64)) (hne : gs ≠ []) :
    kernelFloor c ≤ (kernel * laboratoryFold c gs seed).trace := by
  induction gs using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton gs g =>
      obtain ⟨hY, hY₀⟩ := last_input_psd_nonzero hc hc₁ gs g
      rw [laboratoryFold_snoc]
      exact (kernel_weight hY hY₀ hc hc₁).2.2

/-- The kernel floor yields a uniform Bell envelope at every nonempty depth. -/
theorem nonempty_score_bound {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (gs : List (Fin 64)) (hne : gs ≠ []) :
    |score c gs| ≤ bellEndpoint * (1 - kernelFloor c) := by
  obtain ⟨hpsd, htr⟩ := laboratoryFold_psd_trace hc hc₁ gs
  exact (laboratoryBell_support_bound hpsd htr).trans
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (nonempty_kernel_weight hc hc₁ gs hne) 1) endpoint_pos.le)

/-- A positive additive gap at fixed retention holds uniformly over nonempty histories. -/
theorem nonempty_score_gap {c : ℝ} (hc : 0 ≤ c) (hc₁ : c < 1)
    (gs : List (Fin 64)) (hne : gs ≠ []) :
    0 < bellEndpoint * kernelFloor c ∧
      bellEndpoint * kernelFloor c ≤ bellEndpoint - |score c gs| := by
  have hfloor : 0 < kernelFloor c := by
    unfold kernelFloor
    exact div_pos (pow_pos (sub_pos.mpr hc₁) _) (by positivity)
  refine ⟨mul_pos endpoint_pos hfloor, ?_⟩
  linarith only [nonempty_score_bound hc hc₁.le gs hne]

/-- The quantitative gap also holds for the real terminal pullback trace. -/
theorem nonempty_terminal_gap {c : ℝ} (hc : 0 ≤ c) (hc₁ : c < 1)
    (gs : List (Fin 64)) (hne : gs ≠ []) :
    0 < bellEndpoint * kernelFloor c ∧
      bellEndpoint * kernelFloor c ≤ bellEndpoint -
        |(comovingFold c gs seed *
          ((beatProduct gs)ᵀ * laboratoryBell * beatProduct gs)).trace| := by
  rw [← score_eq_terminal]
  exact nonempty_score_gap hc hc₁ gs hne

/-- The exact terminal pullback score on the rational Pell coefficient fold. -/
def rationalTerminalScore (c : ℚ) (gs : List (Fin 64)) : ℚ :=
  (((RationalLabTransfer.chronologicalRows gs).foldl (fun q r => q.step c r) pellSeed).payload *
    RationalLabTransfer.terminalBell gs).trace

private theorem score_eq_rational_terminal (c : ℚ) (gs : List (Fin 64)) :
    score (c : ℝ) gs = (rationalTerminalScore c gs : ℝ) := by
  unfold score rationalTerminalScore
  rw [← RationalLabTransfer.realLaboratoryBell_pellTrace, pellSeed_payload]

/-- The real bound controls the exact chronological terminal Pell trace at rational retention. -/
theorem rational_terminal_bound {c : ℚ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (gs : List (Fin 64)) (hne : gs ≠ []) :
    |(rationalTerminalScore c gs : ℝ)| ≤ bellEndpoint * (1 - kernelFloor (c : ℝ)) := by
  rw [← score_eq_rational_terminal]
  exact nonempty_score_bound (by exact_mod_cast hc) (by exact_mod_cast hc₁) gs hne

section ZeroRetention

/-- Complete pinching puts exactly half the weight on the kernel after a nonempty history. -/
theorem zero_nonempty_kernel_weight (gs : List (Fin 64)) (hne : gs ≠ []) :
    (kernel * laboratoryFold 0 gs seed).trace = 1 / 2 := by
  induction gs using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton gs g =>
      obtain ⟨hY, hY₀⟩ := last_input_psd_nonzero (c := 0) le_rfl zero_le_one gs g
      rw [laboratoryFold_snoc]
      exact kernel_weight_at_zero involution_diag hY hY₀

private theorem zero_fold_is_diagonal (gs : List (Fin 64)) (hne : gs ≠ []) :
    ∃ d : Fin 4 → ℝ, laboratoryFold 0 gs seed = diagonal d := by
  induction gs using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton gs g =>
      rw [laboratoryFold_snoc]
      simp only [lastPinch, zero_smul, sub_zero, one_smul, zero_add, normalizedSquare, pinch,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
      exact ⟨_, rfl⟩

/-- At zero retention the diagonal of the fixed reader gives the sharper bound 1. -/
theorem zero_nonempty_score_bound (gs : List (Fin 64)) (hne : gs ≠ []) :
    |score 0 gs| ≤ 1 := by
  obtain ⟨d, hd⟩ := zero_fold_is_diagonal gs hne
  obtain ⟨hpsd, htr⟩ := laboratoryFold_psd_trace (c := 0) le_rfl zero_le_one gs
  rw [hd, Matrix.trace_diagonal] at htr
  rw [hd] at hpsd
  have hdiag (i : Fin 4) : |laboratoryBell i i| = 1 := by
    rw [bell_entries]
    fin_cases i <;> norm_num
  rw [score, hd]
  change |∑ i, (diagonal d * laboratoryBell) i i| ≤ 1
  simp only [Matrix.diagonal_mul]
  calc
    |∑ i, d i * laboratoryBell i i| ≤ ∑ i, |d i * laboratoryBell i i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = 1 := by
      simpa only [abs_mul, hdiag, mul_one,
        abs_of_nonneg (Matrix.posSemidef_diagonal_iff.mp hpsd _)] using htr

private theorem score_cast_laboratory (c : ℚ) (gs : List (Fin 64)) :
    score (c : ℝ) gs =
      (((RationalLabTransfer.laboratoryFold c gs PellBellReadoutCap.laboratorySeed *
        RationalLabTransfer.laboratoryBell).trace : ℚ) : ℝ) := by
  rw [score, ← RationalLabTransfer.cast_laboratoryFold,
    ← RationalLabTransfer.cast_laboratoryBell, ← map_mul]
  simp [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply]

/-- Gate 8 attains the sharp nonempty bound at zero retention. -/
theorem zero_gate_eight_score : score 0 [8] = 1 := by
  have h : (RationalLabTransfer.laboratoryFold 0 [8] PellBellReadoutCap.laboratorySeed *
      RationalLabTransfer.laboratoryBell).trace = 1 := by
    decide +kernel
  rw [← Rat.cast_zero, score_cast_laboratory, h, Rat.cast_one]

/-- The empty history reads the seed directly at every retention. -/
theorem empty_score (c : ℝ) : score c [] = 14 / 5 := by
  change score 0 [] = 14 / 5
  have h : (RationalLabTransfer.laboratoryFold 0 [] PellBellReadoutCap.laboratorySeed *
      RationalLabTransfer.laboratoryBell).trace = 14 / 5 := by
    decide +kernel
  rw [← Rat.cast_zero, score_cast_laboratory, h]
  norm_num

/-- Including the empty history raises the sharp zero-retention bound to 14/5. -/
theorem zero_all_histories_score_bound (gs : List (Fin 64)) :
    |score 0 gs| ≤ 14 / 5 := by
  cases gs with
  | nil => rw [empty_score]; norm_num
  | cons g gs => exact (zero_nonempty_score_bound _ (List.cons_ne_nil g gs)).trans (by norm_num)

end ZeroRetention

private theorem empty_score_gap : 0 < bellEndpoint - 14 / 5 := by
  by_contra! h
  have hle : bellEndpoint ≤ 14 / 5 := by linarith
  have hsq := mul_self_le_mul_self endpoint_pos.le hle
  rw [endpoint_square] at hsq
  norm_num at hsq

/-- Below full retention a single positive gap holds for every finite history. -/
theorem score_gap {c : ℝ} (hc : 0 ≤ c) (hc₁ : c < 1) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ gs : List (Fin 64), gap ≤ bellEndpoint - |score c gs| := by
  let gap := min (bellEndpoint - 14 / 5) (bellEndpoint * kernelFloor c)
  have hfloor : 0 < kernelFloor c :=
    div_pos (pow_pos (sub_pos.mpr hc₁) _) (by positivity)
  refine ⟨gap, lt_min empty_score_gap (mul_pos endpoint_pos hfloor), ?_⟩
  intro gs
  cases gs with
  | nil =>
      rw [empty_score, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 14 / 5)]
      exact min_le_left _ _
  | cons g gs =>
      exact (min_le_right _ _).trans (nonempty_score_gap hc hc₁ _ (List.cons_ne_nil g gs)).2

private theorem endpoint_irrational : Irrational bellEndpoint := by
  simpa [bellEndpoint] using irrational_sqrt_two.ratCast_mul (q := 2) (by norm_num)

private theorem full_retention_score_lt (gs : List (Fin 64)) : |score 1 gs| < bellEndpoint := by
  cases gs with
  | nil =>
      rw [empty_score, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 14 / 5)]
      exact sub_pos.mp empty_score_gap
  | cons g gs =>
      have hle := nonempty_score_bound (c := 1) zero_le_one le_rfl
        (g :: gs) (List.cons_ne_nil _ _)
      have hbound : |score 1 (g :: gs)| ≤ bellEndpoint := by
        simpa [kernelFloor] using hle
      refine lt_of_le_of_ne hbound ?_
      intro heq
      have he : score 1 (g :: gs) = (rationalTerminalScore 1 (g :: gs) : ℝ) := by
        simpa only [Rat.cast_one] using score_eq_rational_terminal 1 (g :: gs)
      rw [he, ← Rat.cast_abs] at heq
      exact endpoint_irrational ⟨_, heq⟩

/-- Every finite native history has a strict Bell gap on the closed retention interval. -/
theorem score_lt_endpoint {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) (gs : List (Fin 64)) :
    |score c gs| < bellEndpoint := by
  rcases hc₁.lt_or_eq with hlt | rfl
  · obtain ⟨gap, hgap, hle⟩ := score_gap hc hlt
    exact sub_pos.mp (hgap.trans_le (hle gs))
  · exact full_retention_score_lt gs

/-- The strict gap holds for the exact rational terminal score after casting to the reals. -/
theorem rational_terminal_lt_endpoint {c : ℚ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (gs : List (Fin 64)) :
    |(rationalTerminalScore c gs : ℝ)| < bellEndpoint := by
  rw [← score_eq_rational_terminal]
  exact score_lt_endpoint (by exact_mod_cast hc) (by exact_mod_cast hc₁) gs

end
end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryBellGap
