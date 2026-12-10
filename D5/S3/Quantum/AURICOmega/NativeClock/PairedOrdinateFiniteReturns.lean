/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.observed_table_certified; instance=D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns/OdlyzkoTable.batches; result=D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.observed_table_certified
   digest: The certified signed ordinate sample gives exact paired-gate return gaps and inertia. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.OdlyzkoTable
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.ReturnInertia

/-! The certified signed ordinate sample gives exact paired-gate return gaps and inertia. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns

open Matrix RHLinalg
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.InertiaCore
open D5.S3.Weil.Pick.DiagonalSignNegativeIndex
open D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns (weightedBlock)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.Odlyzko (batches certified_row_octant signedCount signed_count_replay
  table_row_certified verifiedCounts)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.HardBins (bin)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting (Row)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationWindows (ordinateScale)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.ReturnNorm (frobeniusSquared)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.ReturnBlocks (return_identities)

private def counts : Fin 8 → Fin 8 → ℕ :=
  !![161, 264, 270, 268, 290, 283, 255, 153;
    242, 331, 374, 379, 362, 361, 331, 247;
    260, 354, 364, 392, 372, 364, 353, 251;
    260, 360, 361, 373, 375, 385, 350, 255;
    255, 350, 385, 375, 373, 361, 360, 260;
    251, 353, 364, 372, 392, 364, 354, 260;
    247, 331, 361, 362, 379, 374, 331, 242;
    153, 255, 283, 290, 268, 270, 264, 161]

open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.NativeRotations (rotation)

private def axisMajor (j : Fin 9) : Fin 3 := ⟨j.val / 3, by omega⟩

private def axisMinor (j : Fin 9) : Fin 3 := ⟨j.val % 3, by omega⟩

private def jointRotation (p q : Fin 8) : Matrix (Fin 9) (Fin 9) ℚ :=
  fun i j => rotation p (axisMajor i) (axisMajor j) *
    rotation q (axisMinor i) (axisMinor j)

/-- Physical bin counts computed from the exact certified table. -/
def tableCounts (left right : Fin 8) : ℕ :=
  signedCount ⟨8 * left.val + right.val, by omega⟩

/-- Every recorded ordinate has its certified physical bin throughout the error
interval, and its common reflection reverses both labels. -/
theorem observed_table_certified (third : Bool) (rows : Array Row) (member : rows ∈ batches)
    (i : ℕ) (index : i < rows.size) (γ : ℝ)
    (lower : ((rows[i].1 - 3 : ℤ) : ℝ) / (ordinateScale : ℝ) ≤ γ)
    (upper : γ ≤ ((rows[i].1 + 3 : ℤ) : ℝ) / (ordinateScale : ℝ)) :
    let x := γ * Real.log (if third then 3 else 2) / (2 * Real.pi)
    let clockFloor := if third then rows[i].2.2 else rows[i].2.1
    (bin x).val = (clockFloor % 8).toNat ∧ bin (-x) = (bin x).rev :=
  certified_row_octant third rows[i] γ (table_row_certified rows member i index) lower upper

/-- The exact inertia and return calculation uses the histogram produced by
both physical signs of the ten thousand certified records. -/
theorem histogram_from_certified_table (i j : Fin 8) :
    counts i j = tableCounts i j := by
  rw [tableCounts, signed_count_replay]
  have same : ∀ ij : Fin 8 × Fin 8,
      counts ij.1 ij.2 = verifiedCounts[8*ij.1.val+ij.2.val]! := by
    decide +kernel
  exact same (i,j)

private theorem table_eq_counts : tableCounts = counts :=
  funext fun i => funext fun j => (histogram_from_certified_table i j).symm

theorem paired_histogram_counts :
    (∑ i, ∑ j, tableCounts i j) = 20000 := by
  rw [table_eq_counts]
  decide +kernel

theorem paired_histogram_symmetric (i j : Fin 8) :
    tableCounts (Fin.rev i) (Fin.rev j) = tableCounts i j := by
  rw [table_eq_counts]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem reflected_rotation (j : Fin 8) : rotation (Fin.rev j) = (rotation j)ᵀ := by
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;> decide +kernel

private def left_block : Matrix (Fin 3) (Fin 3) ℚ :=
    !![0, -429/10000, -173/5000;
      -429/10000, 0, -337/10000;
      -173/5000, -337/10000, 0]

private def left_basis : Matrix (Fin 3) (Fin 3) ℚ :=
    !![1, -1/2, -337/429;
      1, 1/2, -346/429;
      0, 0, 1]

private def left_inverse : Matrix (Fin 3) (Fin 3) ℚ :=
    !![1/2, 1/2, 683/858;
      -1, 1, 3/143;
      0, 0, 1]

private def left_weights : Fin 3 → ℚ :=
    ![-429/5000, 429/20000, 58301/1072500]

private theorem left_symmetric : left_blockᵀ = left_block := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem left_negative_count :
    negIndex (complexify_hermitian left_symmetric) = 1 := by
  rw [negative_index_of_congruence left_block left_basis left_inverse left_weights left_symmetric]
  · classical
    have equal : (Finset.univ.filter fun i => (left_weights i : ℝ) < 0) =
        (Finset.univ.filter fun i => left_weights i < 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rat.cast_lt_zero]
    unfold negativeWeightCount
    rw [equal]
    decide +kernel
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel

private def right_block : Matrix (Fin 3) (Fin 3) ℚ :=
    !![0, -573/10000, -409/10000;
      -573/10000, 0, -9/250;
      -409/10000, -9/250, 0]

private def right_basis : Matrix (Fin 3) (Fin 3) ℚ :=
    !![1, -1/2, -120/191;
      1, 1/2, -409/573;
      0, 0, 1]

private def right_inverse : Matrix (Fin 3) (Fin 3) ℚ :=
    !![1/2, 1/2, 769/1146;
      -1, 1, 49/573;
      0, 0, 1]

private def right_weights : Fin 3 → ℚ :=
    ![-573/5000, 573/20000, 1227/23875]

private theorem right_symmetric : right_blockᵀ = right_block := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem right_negative_count :
    negIndex (complexify_hermitian right_symmetric) = 1 := by
  rw [negative_index_of_congruence right_block right_basis right_inverse right_weights right_symmetric]
  · classical
    have equal : (Finset.univ.filter fun i => (right_weights i : ℝ) < 0) =
        (Finset.univ.filter fun i => right_weights i < 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rat.cast_lt_zero]
    unfold negativeWeightCount
    rw [equal]
    decide +kernel
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel

private def joint_block : Matrix (Fin 9) (Fin 9) ℚ :=
    !![0, 0, 0, 0, -7/10000, 1/10000, 0, 1/10000, -1/500;
      0, 0, 0, -23/10000, 0, -1/2500, 1/500, 0, 3/10000;
      0, 0, 0, 19/10000, -3/10000, 0, -13/10000, -3/10000, 0;
      0, -23/10000, 19/10000, 0, 0, 0, 0, 3/10000, -11/10000;
      -7/10000, 0, -3/10000, 0, 0, 0, 23/10000, 0, -1/1000;
      1/10000, -1/2500, 0, 0, 0, 0, 13/10000, -23/10000, 0;
      0, 1/500, -13/10000, 0, 23/10000, 13/10000, 0, 0, 0;
      1/10000, 0, -3/10000, 3/10000, 0, -23/10000, 0, 0, 0;
      -1/500, 3/10000, 0, -11/10000, -1/1000, 0, 0, 0, 0]

private def joint_basis : Matrix (Fin 9) (Fin 9) ℚ :=
    !![1, -3/14, 19/3, -69/266, -76/69, -1/2, 851/601, 11489687/2774817, 69992598/1980287;
      0, 0, 0, 1, 21527/4761, -1/8, 2166/601, -68602/48681, -18547613/1980287;
      0, 1, -266/9, 23/19, 1133/207, -23/152, 2622/601, -90731/48681, -23994339/1980287;
      0, 0, 1, -207/5054, -4/23, 3/38, 424/601, 2434336/2774817, 15386503/1980287;
      1, -3/14, 19/3, -69/266, -76/69, 1/2, 81/601, 5095/34257, -2057017/1980287;
      0, 0, 0, 0, 1, -69/152, 567/601, 1408/34257, 8179788/1980287;
      0, 0, 0, 0, 0, 0, 1, 4696/4617, 19033393/1980287;
      0, 0, 0, 0, 0, 0, 0, 1, 17026833/1980287;
      0, 0, 0, 0, 0, 0, 0, 0, 1]

private def joint_inverse : Matrix (Fin 9) (Fin 9) ℚ :=
    !![1/2, 0, 3/14, 0, 1/2, -1/14, -23/14, -1/14, 15/7;
      7/3, 0, 1, 266/9, -7/3, -1/3, -251/9, -5, 10;
      3/38, 207/5054, 0, 1, -3/38, -3/266, -251/266, -63/361, 1809/5054;
      133/69, 1, 0, 0, -133/69, -21527/4761, -2869/1587, -98/23, 18923/1587;
      -69/152, 0, 0, 0, 69/152, 1, -16527/45676, 24426/11419, -231009/91352;
      -1, 0, 0, 0, 1, 0, 770/601, 1616/601, 571/601;
      0, 0, 0, 0, 0, 0, 1, -4696/4617, -1333/1539;
      0, 0, 0, 0, 0, 0, 0, 1, -17026833/1980287;
      0, 0, 0, 0, 0, 0, 0, 0, 1]

private def joint_weights : Fin 9 → ℚ :=
    ![-7/5000, 9/140000, -2527/45000, 4761/50540000, -11419/5951250, 601/1520000, 4617/1502500, 1980287/1734260625, -802088081/9901435000]

private theorem joint_symmetric : joint_blockᵀ = joint_block := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem joint_negative_count :
    negIndex (complexify_hermitian joint_symmetric) = 4 := by
  rw [negative_index_of_congruence joint_block joint_basis joint_inverse joint_weights joint_symmetric]
  · classical
    have equal : (Finset.univ.filter fun i => (joint_weights i : ℝ) < 0) =
        (Finset.univ.filter fun i => joint_weights i < 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rat.cast_lt_zero]
    unfold negativeWeightCount
    rw [equal]
    decide +kernel
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel


private theorem left_block_matches_histogram :
    weightedBlock counts (fun p _ => rotation p) = left_block := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem left_histogram_negative_count :
    ∃ h : (complexify (weightedBlock tableCounts (fun p _ => rotation p))).IsHermitian, negIndex h = 1 := by
  rw [table_eq_counts, left_block_matches_histogram]
  exact ⟨complexify_hermitian left_symmetric, left_negative_count⟩


private theorem right_block_matches_histogram :
    weightedBlock counts (fun _ q => rotation q) = right_block := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem right_histogram_negative_count :
    ∃ h : (complexify (weightedBlock tableCounts (fun _ q => rotation q))).IsHermitian, negIndex h = 1 := by
  rw [table_eq_counts, right_block_matches_histogram]
  exact ⟨complexify_hermitian right_symmetric, right_negative_count⟩


private theorem joint_block_matches_histogram :
    weightedBlock counts (jointRotation) = joint_block := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem joint_histogram_negative_count :
    ∃ h : (complexify (weightedBlock tableCounts (jointRotation))).IsHermitian, negIndex h = 4 := by
  rw [table_eq_counts, joint_block_matches_histogram]
  exact ⟨complexify_hermitian joint_symmetric, joint_negative_count⟩


noncomputable def realBlock {n : Type} (A : Matrix n n ℚ) : Matrix n n ℝ :=
  A.map (Rat.castHom ℝ)

private theorem norm_cast {n : Type} [Fintype n] (M : Matrix n n ℚ) :
    frobeniusSquared (realBlock M) = ((∑ i, ∑ j, M i j^2 : ℚ) : ℝ) := by
  simp only [frobeniusSquared, realBlock, Matrix.map_apply,
    Rat.cast_sum, Rat.cast_pow]
  rfl

private theorem symm_cast {n : Type} (M : Matrix n n ℚ) (h : Mᵀ = M) :
    (realBlock M)ᵀ = realBlock M := by
  ext i j
  change ((M j i : ℚ) : ℝ) = (M i j : ℝ)
  exact congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun h i) j)

private theorem trace_cast {n : Type} [Fintype n] (M : Matrix n n ℚ) :
    (realBlock M).trace = (M.trace : ℝ) := by
  simp only [realBlock, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Rat.cast_sum]
  rfl

private theorem left_trace_zero : left_block.trace = 0 := by decide +kernel

private theorem right_trace_zero : right_block.trace = 0 := by decide +kernel

private theorem joint_trace_zero : joint_block.trace = 0 := by decide +kernel

private theorem left_norm : (∑ i, ∑ j, left_block i j^2) = (208663/25000000 : ℚ) := by
  decide +kernel

private theorem right_norm : (∑ i, ∑ j, right_block i j^2) = (62521/5000000 : ℚ) := by
  decide +kernel

private theorem joint_norm : (∑ i, ∑ j, joint_block i j^2) = (341/5000000 : ℚ) := by
  decide +kernel

/-- The two physical measurements on the signed finite sample have the checked rational
two-step return advantages over their one-step baselines. -/
theorem finite_return_values :
    let L := realBlock (weightedBlock tableCounts (fun p _ => rotation p))
    let R := realBlock (weightedBlock tableCounts (fun _ q => rotation q))
    let K := realBlock (weightedBlock tableCounts jointRotation)
    let bell := D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns.bellReturn 16
    bell L R K = 1/16 ∧ 1/4 + K.trace/12 = (1/4 : ℝ) ∧
    bell (L*L) (R*R) (K*K) - bell L R K = 522973/400000000 ∧
    (1/4 + (K*K).trace/12) - (1/4 + K.trace/12) = 341/60000000 := by
  dsimp only
  rw [table_eq_counts, left_block_matches_histogram, right_block_matches_histogram,
    joint_block_matches_histogram]
  have ht := return_identities (realBlock left_block)
    (realBlock right_block) (realBlock joint_block)
    (symm_cast _ left_symmetric) (symm_cast _ right_symmetric) (symm_cast _ joint_symmetric)
    (by rw [trace_cast, left_trace_zero]; simp)
    (by rw [trace_cast, right_trace_zero]; simp)
    (by rw [trace_cast, joint_trace_zero]; simp)
  norm_num [norm_cast, left_norm, right_norm, joint_norm] at ht ⊢
  exact ht

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns
