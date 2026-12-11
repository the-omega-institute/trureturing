/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.observed_table_certified; instance=D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns/OdlyzkoTable.batches; result=D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.observed_table_certified
   digest: The certified signed ordinate sample gives exact paired-gate return gaps and inertia. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.OdlyzkoTable
import D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns
import D5.S3.Weil.Pick.DiagonalSignNegativeIndex
import D5.S3.Weil.Pick.InvertibleHermitianInertiaPullback

/-! The certified signed ordinate sample gives exact paired-gate return gaps and inertia. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns

open Matrix RHLinalg
open D5.S3.Weil.Pick.InvertibleHermitianInertiaPullback
open D5.S3.Weil.Pick.DiagonalSignNegativeIndex
open D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns (weightedBlock)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.Odlyzko (batches certified_row_octant signedCount signed_count_replay
  table_row_certified verifiedCounts)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.HardBins (bin)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting (Row address histogram)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationWindows (ordinateScale)
open D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns
  (counts leftRotation rightRotation jointRotation rotations)

noncomputable def complexify {n : Type} (A : Matrix n n ℚ) : Matrix n n ℂ :=
  A.map (Rat.castHom ℂ)

private theorem complexify_mul {n : Type} [Fintype n] (A B : Matrix n n ℚ) :
    complexify (A * B) = complexify A * complexify B := Matrix.map_mul

private theorem complexify_transpose {n : Type} (A : Matrix n n ℚ) :
    complexify Aᵀ = (complexify A)ᴴ := by
  ext i j
  change ((A j i : ℚ) : ℂ) = star ((A j i : ℚ) : ℂ)
  simp

private theorem complexify_diag {n : Type} [DecidableEq n] (w : n → ℚ) :
    complexify (diagonal w) = realDiagonal (fun i => (w i : ℝ)) := by
  ext i j
  by_cases same : i = j
  · subst j
    simp [complexify, realDiagonal]
  · simp [complexify, realDiagonal, diagonal_apply_ne _ same]

private theorem complexify_hermitian {n : Type} {A : Matrix n n ℚ} (symm : Aᵀ = A) :
    (complexify A).IsHermitian := by
  change (complexify A)ᴴ = complexify A
  rw [← complexify_transpose, symm]

/-- A rational invertible congruence provides a kernel-checkable negative-index certificate. -/
private theorem negative_index_of_congruence {n : Type} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℚ) (w : n → ℚ) (symm : Aᵀ = A) (unit : B * C = 1)
    (congruence : Bᵀ * A * B = diagonal w) :
    negIndex (complexify_hermitian symm) =
      negativeWeightCount (fun i => (w i : ℝ)) := by
  have unitC : complexify B * complexify C = 1 := by
    rw [← complexify_mul, unit]
    exact Matrix.map_one (n := n) (Rat.castHom ℂ) (map_zero _) (map_one _)
  have detEq : (complexify B).det * (complexify C).det = 1 := by
    rw [← Matrix.det_mul, unitC, Matrix.det_one]
  have detUnit : IsUnit (complexify B).det :=
    isUnit_iff_ne_zero.mpr (fun h => by simp [h] at detEq)
  have eq : (complexify B)ᴴ * complexify A * complexify B =
      realDiagonal (fun i => (w i : ℝ)) := by
    rw [← complexify_transpose, ← complexify_mul, ← complexify_mul, congruence, complexify_diag]
  have h := (inertia_invariant_of_isUnit_det (complexify_hermitian symm)
    (complexify B) detUnit).2
  rw [← h]
  have target : ∀ (M : Matrix n n ℂ) (hermitian : M.IsHermitian),
      M = realDiagonal (fun i => (w i : ℝ)) →
      negIndex hermitian = negativeWeightCount (fun i => (w i : ℝ)) := by
    intro M hermitian e
    subst M
    exact real_diagonal_negIndex_eq_negative_count _
  exact target _ _ eq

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

private def pairedCount (h : Fin 8 → Fin 8 → ℕ) (i j : Fin 8) : ℕ :=
  h i j + h i.rev j.rev

/-- The checked physical counts agree with the fair common reflection of
the original one-sign finite return protocol. -/
theorem histogram_from_certified_table (i j : Fin 8) :
    pairedCount counts i j = tableCounts i j := by
  rw [tableCounts, signed_count_replay]
  have same : ∀ ij : Fin 8 × Fin 8,
      pairedCount counts ij.1 ij.2 = verifiedCounts[8*ij.1.val+ij.2.val]! := by
    decide +kernel
  exact same (i,j)

private theorem table_eq_counts : tableCounts = pairedCount counts :=
  funext fun i => funext fun j => (histogram_from_certified_table i j).symm

def encloses (row : Row) (γ : ℝ) : Prop :=
  ((row.1-3 : ℤ) : ℝ) / (ordinateScale : ℝ) ≤ γ ∧
    γ ≤ ((row.1+3 : ℤ) : ℝ) / (ordinateScale : ℝ)

private noncomputable def physicalAddress (γ : ℝ) : ℕ :=
  8 * (bin (γ * Real.log 2 / (2*Real.pi))).val +
    (bin (γ * Real.log 3 / (2*Real.pi))).val

private theorem matched_addresses (rows : Array Row) (witness : rows ∈ batches)
    (row : Row) (row_mem : row ∈ rows) (γ : ℝ) (hw : encloses row γ) :
    physicalAddress γ = address row.2.1 row.2.2 ∧
    physicalAddress (-γ) = 63 - address row.2.1 row.2.2 := by
  obtain ⟨i,hi,eq⟩ := Array.getElem_of_mem row_mem
  subst row
  have left := observed_table_certified false rows witness i hi γ hw.1 hw.2
  have right := observed_table_certified true rows witness i hi γ hw.1 hw.2
  simp at left right
  unfold physicalAddress address
  have left_rev :
      bin (-γ * Real.log 2 / (2*Real.pi)) = (bin (γ * Real.log 2 / (2*Real.pi))).rev := by
    rw [show -γ * Real.log 2 / (2*Real.pi) = -(γ * Real.log 2 / (2*Real.pi)) by ring]
    exact left.2
  have right_rev :
      bin (-γ * Real.log 3 / (2*Real.pi)) = (bin (γ * Real.log 3 / (2*Real.pi))).rev := by
    rw [show -γ * Real.log 3 / (2*Real.pi) = -(γ * Real.log 3 / (2*Real.pi)) by ring]
    exact right.2
  constructor
  · rw [left.1,right.1]
    omega
  · rw [left_rev,right_rev,Fin.val_rev,Fin.val_rev]
    have lb := (bin (γ*Real.log 2/(2*Real.pi))).isLt
    have rb := (bin (γ*Real.log 3/(2*Real.pi))).isLt
    rw [left.1,right.1]
    rw [left.1] at lb
    rw [right.1] at rb
    omega

private noncomputable def physicalBatchHistogram (ordinates : Row → ℝ) (rows : Array Row) :
    Array ℕ :=
  rows.foldl (fun counts row =>
    ((counts.modify (physicalAddress (ordinates row)) (· + 1)).modify
      (physicalAddress (-ordinates row)) (· + 1))) (Array.replicate 64 0)

private theorem fold_agrees {α β : Type} (xs : List α) (f g : β → α → β) (init : β)
    (same : ∀ x ∈ xs, ∀ a, f a x = g a x) : xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, same x (by simp)]
    exact ih _ (fun y hy => same y (List.mem_cons_of_mem _ hy))

private theorem batch_eq (ordinates : Row → ℝ)
    (rows : Array Row) (member : rows ∈ batches) (h : ∀ row ∈ rows, encloses row (ordinates row)) :
    physicalBatchHistogram ordinates rows = histogram rows := by
  unfold physicalBatchHistogram histogram
  simp only [← Array.foldl_toList]
  apply fold_agrees
  intro row row_mem acc
  have inside : row ∈ rows := by simpa using row_mem
  obtain ⟨positive,negative⟩ := matched_addresses rows member row inside (ordinates row) (h row inside)
  rw [positive,negative]

/-- Every choice of an ordinate inside each certified row produces the same
reflected physical two-clock histogram, with each occurrence counted. -/
theorem physical_histogram_matches_certificate (ordinates : Row → ℝ)
    (inside : ∀ rows ∈ batches, ∀ row ∈ rows, encloses row (ordinates row))
    (i j : Fin 8) :
    ((batches.map (physicalBatchHistogram ordinates)).map (fun arr => arr[8*i.val+j.val]!)).sum
      = tableCounts i j := by
  have eq : batches.map (physicalBatchHistogram ordinates) = batches.map histogram := by
    generalize hl : batches = xs at *
    have agree : ∀ l ∈ xs, physicalBatchHistogram ordinates l = histogram l := by
      intro rows member
      have hm : rows ∈ batches := hl ▸ member
      exact batch_eq ordinates rows hm (inside rows member)
    clear inside hl
    induction xs with
    | nil => rfl
    | cons first rest ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨agree first (by simp), ih (fun x hx => agree x (List.mem_cons_of_mem _ hx))⟩
  unfold tableCounts signedCount
  rw [eq]

/-- The finite experiment counts the positive record and its reflected pair
for every row, with the clock labels computed from the enclosing ordinates. -/
noncomputable def physicalCounts (ordinates : Row → ℝ) (i j : Fin 8) : ℕ :=
  ((batches.map (physicalBatchHistogram ordinates)).map
    (fun arr => arr[8*i.val+j.val]!)).sum

private theorem physical_eq_table (ordinates : Row → ℝ)
    (inside : ∀ rows ∈ batches, ∀ row ∈ rows, encloses row (ordinates row)) :
    physicalCounts ordinates = tableCounts :=
  funext fun i => funext fun j => physical_histogram_matches_certificate ordinates inside i j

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
private theorem left_negative_count :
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
private theorem right_negative_count :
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
private theorem joint_negative_count :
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
    weightedBlock (pairedCount counts) leftRotation = left_block := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem left_histogram_negative_count (ordinates : Row → ℝ)
    (inside : ∀ rows ∈ batches, ∀ row ∈ rows, encloses row (ordinates row)) :
    ∃ h : (complexify (weightedBlock (physicalCounts ordinates) leftRotation)).IsHermitian, negIndex h = 1 := by
  rw [physical_eq_table ordinates inside, table_eq_counts, left_block_matches_histogram]
  exact ⟨complexify_hermitian left_symmetric, left_negative_count⟩


private theorem right_block_matches_histogram :
    weightedBlock (pairedCount counts) rightRotation = right_block := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem right_histogram_negative_count (ordinates : Row → ℝ)
    (inside : ∀ rows ∈ batches, ∀ row ∈ rows, encloses row (ordinates row)) :
    ∃ h : (complexify (weightedBlock (physicalCounts ordinates) rightRotation)).IsHermitian, negIndex h = 1 := by
  rw [physical_eq_table ordinates inside, table_eq_counts, right_block_matches_histogram]
  exact ⟨complexify_hermitian right_symmetric, right_negative_count⟩


private theorem joint_block_matches_histogram :
    weightedBlock (pairedCount counts) jointRotation = joint_block := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem joint_histogram_negative_count (ordinates : Row → ℝ)
    (inside : ∀ rows ∈ batches, ∀ row ∈ rows, encloses row (ordinates row)) :
    ∃ h : (complexify (weightedBlock (physicalCounts ordinates) (jointRotation))).IsHermitian, negIndex h = 4 := by
  rw [physical_eq_table ordinates inside, table_eq_counts, joint_block_matches_histogram]
  exact ⟨complexify_hermitian joint_symmetric, joint_negative_count⟩


private theorem paired_mean {n : Type} (h : Fin 8 → Fin 8 → ℕ)
    (rot : Fin 8 → Fin 8 → Matrix n n ℚ)
    (reflection : ∀ i j, rot i.rev j.rev = (rot i j)ᵀ) :
    ReflectionMemoryReturns.positiveMean (pairedCount h) rot =
      ReflectionMemoryReturns.oneStep (ReflectionMemoryReturns.positiveMean h rot) := by
  ext u v
  let pairs : Equiv.Perm (Fin 8 × Fin 8) := Equiv.prodCongr Fin.revPerm Fin.revPerm
  have change_sum (f : Fin 8 → Fin 8 → ℝ) :
      (∑ i : Fin 8, ∑ j : Fin 8, f i.rev j.rev) = ∑ i, ∑ j, f i j := by
    have h := Equiv.sum_comp pairs (fun ij : Fin 8 × Fin 8 => f ij.1 ij.2)
    simpa only [Fintype.sum_prod_type, pairs, Equiv.prodCongr_apply, Prod.map, Fin.revPerm_apply] using h
  have counts : (∑ i : Fin 8, ∑ j : Fin 8, (h i.rev j.rev : ℝ)) = ∑ i, ∑ j, (h i j : ℝ) :=
    change_sum (fun i j => (h i j : ℝ))
  have numerator :
      (∑ i : Fin 8, ∑ j : Fin 8, (h i.rev j.rev : ℝ) * (rot i j u v : ℝ)) =
        ∑ i, ∑ j, (h i j : ℝ) * (rot i j v u : ℝ) := by
    have reindex := change_sum (fun i j => (h i j : ℝ) * (rot i.rev j.rev u v : ℝ))
    simpa only [Fin.rev_rev, reflection, Matrix.transpose_apply] using reindex
  simp only [ReflectionMemoryReturns.positiveMean, pairedCount, Nat.cast_add, add_mul,
    Finset.sum_add_distrib, counts, numerator, ReflectionMemoryReturns.oneStep,
    Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

private theorem rotation_reflect (i : Fin 8) : rotations i.rev = (rotations i)ᵀ := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel

private theorem left_reflect (i j : Fin 8) : leftRotation i.rev j.rev = (leftRotation i j)ᵀ := by
  ext u v
  simp [leftRotation, rotation_reflect, Matrix.transpose_apply]

private theorem right_reflect (i j : Fin 8) : rightRotation i.rev j.rev = (rightRotation i j)ᵀ := by
  ext u v
  simp [rightRotation, rotation_reflect, Matrix.transpose_apply]

private theorem joint_reflect (i j : Fin 8) : jointRotation i.rev j.rev = (jointRotation i j)ᵀ := by
  ext u v
  simp [jointRotation, rotation_reflect, Matrix.transpose_apply]

private theorem independent_steps {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    ReflectionMemoryReturns.twoStep 0 A =
      ReflectionMemoryReturns.oneStep A * ReflectionMemoryReturns.oneStep A := by
  let S := ReflectionMemoryReturns.oneStep A
  let D := (1/2 : ℝ) • (A - Aᵀ)
  have plus : S + D = A := by unfold S D ReflectionMemoryReturns.oneStep; module
  have minus : S - D = Aᵀ := by unfold S D ReflectionMemoryReturns.oneStep; module
  simpa [ReflectionMemoryReturns.twoStep, plus, minus] using
    (ReflectionMemoryReturns.reflected_means S D 0).2

private theorem paired_once {n : Type} (A : Matrix n n ℝ) :
    ReflectionMemoryReturns.oneStep (ReflectionMemoryReturns.oneStep A) =
      ReflectionMemoryReturns.oneStep A := by
  simp only [ReflectionMemoryReturns.oneStep, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose]
  module

/-- The checked physical histogram instantiates the existing return
protocol for the same row enclosures and independent reflected draws. -/
theorem finite_return_values (ordinates : Row → ℝ)
    (inside : ∀ rows ∈ batches, ∀ row ∈ rows, encloses row (ordinates row)) :
    let h := physicalCounts ordinates
    let bellOne := ReflectionMemoryReturns.bellReturnOneFor h
    let bellTwo := ReflectionMemoryReturns.bellReturnTwoFor h 0
    let rayOne := ReflectionMemoryReturns.rayReturnOneFor h
    let rayTwo := ReflectionMemoryReturns.rayReturnTwoFor h 0
    bellTwo - bellOne = 522973/400000000 ∧
      (∑ i, (rayTwo i - rayOne i))/12 = 341/60000000 := by
  have known := (physical_eq_table ordinates inside).trans table_eq_counts
  have L := paired_mean counts leftRotation left_reflect
  have R := paired_mean counts rightRotation right_reflect
  have K := paired_mean counts jointRotation joint_reflect
  have bell := ReflectionMemoryReturns.bell_difference 0
  have ray := ReflectionMemoryReturns.ray_mean_difference 0
  dsimp only
  rw [known]
  simp only [ReflectionMemoryReturns.bellDifference, ReflectionMemoryReturns.bellReturnOne,
    ReflectionMemoryReturns.bellReturnTwo, ReflectionMemoryReturns.rayMeanDifference,
    ReflectionMemoryReturns.rayReturnOne, ReflectionMemoryReturns.rayReturnTwo,
    ReflectionMemoryReturns.bellReturnOneFor, ReflectionMemoryReturns.bellReturnTwoFor,
    ReflectionMemoryReturns.rayReturnOneFor, ReflectionMemoryReturns.rayReturnTwoFor,
    L, R, K, independent_steps, paired_once] at bell ray ⊢
  exact ⟨by linarith [bell], by linarith [ray]⟩

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns
