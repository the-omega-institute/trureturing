/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingXorDrift
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingXorDrift
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: XOR output distance can understate joint-table distance at fixed Pauli marginals. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
import D5.S3.TotalVariation.Pinsker

/-! Omega original. -/

set_option autoImplicit false

noncomputable section

open Finset
open D5.S3.TotalVariation.Pinsker (totalVariation)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingXorDrift

/-- Both ends use the first three labels uniformly. -/
def uniformThree : Fin 4 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 0]

/-- An output line in the edge-face where the Y label is absent. -/
def xorLine (t : ℝ) : Fin 4 → ℝ := ![1 / 3, 2 * (t / 3), 0, 2 * ((1 - t) / 3)]

private def table (t : ℝ) : JointTable :=
  ![![(1 - t) / 3, t / 3, 0, 0],
    ![t / 3, 0, (1 - t) / 3, 0],
    ![0, (1 - t) / 3, t / 3, 0],
    ![0, 0, 0, 0]]

private theorem realizes (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    HasMarginals uniformThree uniformThree (table t) ∧
    ∀ k, xorWeight (table t) k = xorLine t k := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    have hleft : 0 ≤ t / 3 := by positivity
    have hright : 0 ≤ (1 - t) / 3 := by positivity
    fin_cases i <;> fin_cases j <;> simp [table, hleft, hright]
  · intro i
    fin_cases i <;> norm_num [table, uniformThree, Fin.sum_univ_four] <;> ring
  · intro j
    fin_cases j <;> norm_num [table, uniformThree, Fin.sum_univ_four] <;> ring
  · intro k
    fin_cases k <;> simp only [xorWeight, Fin.sum_univ_four]
    · change (1 - t) / 3 + 0 + t / 3 + 0 = 1 / 3
      ring
    · change t / 3 + t / 3 + 0 + 0 = 2 * (t / 3)
      ring
    · change (0 : ℝ) + 0 + 0 + 0 = 0
      ring
    · change 0 + (1 - t) / 3 + (1 - t) / 3 + 0 = 2 * ((1 - t) / 3)
      ring

private theorem forced_table (t : ℝ) (m : JointTable)
    (hm : HasMarginals uniformThree uniformThree m)
    (hq : ∀ k, xorWeight m k = xorLine t k) : m = table t := by
  obtain ⟨nonneg, rows, cols⟩ := hm
  have row_zero (i : Fin 4) : m 3 i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nonneg 3 j).mp (rows 3) i
      (Finset.mem_univ i)
  have col_zero (i : Fin 4) : m i 3 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nonneg j 3).mp (cols 3) i
      (Finset.mem_univ i)
  have qx := hq 1
  have qy := hq 2
  have qz := hq 3
  simp only [xorWeight, Fin.sum_univ_four] at qx qy qz
  change m 0 1 + m 1 0 + m 2 3 + m 3 2 = 2 * (t / 3) at qx
  change m 0 2 + m 1 3 + m 2 0 + m 3 1 = 0 at qy
  change m 0 3 + m 1 2 + m 2 1 + m 3 0 = 2 * ((1 - t) / 3) at qz
  rw [col_zero 2, row_zero 2] at qx
  rw [col_zero 1, row_zero 1] at qy
  rw [col_zero 0, row_zero 0] at qz
  have zero02 : m 0 2 = 0 := by linarith [nonneg 0 2, nonneg 2 0]
  have zero20 : m 2 0 = 0 := by linarith [nonneg 0 2, nonneg 2 0]
  have row0 := rows 0
  have row1 := rows 1
  have row2 := rows 2
  have col0 := cols 0
  have col2 := cols 2
  simp [Fin.sum_univ_four, uniformThree, row_zero, col_zero, zero02, zero20]
    at row0 row1 row2 col0 col2
  have h01 : m 0 1 = t / 3 := by linarith
  have h10 : m 1 0 = t / 3 := by linarith
  have h12 : m 1 2 = (1 - t) / 3 := by linarith
  have h21 : m 2 1 = (1 - t) / 3 := by linarith
  have h00 : m 0 0 = (1 - t) / 3 := by linarith
  have h11 : m 1 1 = 0 := by linarith
  have h22 : m 2 2 = t / 3 := by linarith
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [table, row_zero, col_zero, zero02, zero20, h01, h10, h12, h21, h00, h11, h22]

/-- Each XOR output on the line forces the same joint table for all realizations. -/
private theorem unique_xor_lift (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃! m, HasMarginals uniformThree uniformThree m ∧ ∀ k, xorWeight m k = xorLine t k := by
  exact ⟨table t, realizes t ht₀ ht₁, fun m h => forced_table t m h.1 h.2⟩

/-- Each output on the line forces one joint table. The XOR total variation
between two such outputs is two thirds of the joint-table total variation. -/
theorem xor_lift_drift_spec (s t : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let distance := |s - t|
    (∃! m, HasMarginals uniformThree uniformThree m ∧ ∀ k, xorWeight m k = xorLine s k) ∧
    (∃! n, HasMarginals uniformThree uniformThree n ∧ ∀ k, xorWeight n k = xorLine t k) ∧
    ∀ m n : JointTable,
      HasMarginals uniformThree uniformThree m →
      HasMarginals uniformThree uniformThree n →
      (∀ k, xorWeight m k = xorLine s k) →
      (∀ k, xorWeight n k = xorLine t k) →
      (totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2)
        (fun ij => n ij.1 ij.2) = distance) ∧
      (totalVariation (xorWeight m) (xorWeight n) = (2 / 3) * distance) := by
  refine ⟨unique_xor_lift s hs₀ hs₁, unique_xor_lift t ht₀ ht₁, ?_⟩
  intro m n hm hn hms hnt
  have same : (1 - s) / 3 - (1 - t) / 3 = -(s - t) / 3 := by ring
  have other : s / 3 - t / 3 = (s - t) / 3 := by ring
  have same₂ : 2 * ((1 - s) / 3) - 2 * ((1 - t) / 3) = -(2 * (s - t)) / 3 := by ring
  have other₂ : 2 * (s / 3) - 2 * (t / 3) = 2 * (s - t) / 3 := by ring
  constructor
  · rw [forced_table s m hm hms, forced_table t n hn hnt]
    simp [totalVariation, Fintype.sum_prod_type, Fin.sum_univ_four,
      table, same, other, abs_div, abs_sub_comm t s]
    ring
  · simp [totalVariation, hms, hnt, Fin.sum_univ_four, xorLine,
      same₂, other₂, abs_div, abs_neg, abs_mul]
    ring

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingXorDrift
