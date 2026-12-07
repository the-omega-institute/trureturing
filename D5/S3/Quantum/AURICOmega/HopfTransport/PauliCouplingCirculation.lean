/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCirculation
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCirculation
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: Three-label Pauli lifts form an interval with an attained total-variation diameter. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
import D5.S3.TotalVariation.Pinsker

/-! Omega original. -/

set_option autoImplicit false

noncomputable section

open Finset
open D5.S3.TotalVariation.Pinsker (totalVariation)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation

/-- Lower endpoint of the oriented circulation at fixed marginals and output. -/
def lower (p r q : Fin 4 → ℝ) : ℝ :=
  max (-q 1 - (p 0 - r 0)) (max (-q 3 + (p 2 - r 2)) (-q 2))

/-- Upper endpoint of the oriented circulation at fixed marginals and output. -/
def upper (p r q : Fin 4 → ℝ) : ℝ :=
  min (q 1 - (p 0 - r 0)) (min (q 3 + (p 2 - r 2)) (q 2))

/-- The table supported on the three labels 0, X, Y at circulation `t`. -/
def circulationTable (p r q : Fin 4 → ℝ) (t : ℝ) : JointTable :=
  let b₀ := p 0 - r 0
  let b₂ := p 2 - r 2
  ![![(p 0 + r 0 - q 1 - q 2) / 2, (q 1 + (t + b₀)) / 2, (q 2 - t) / 2, 0],
    ![(q 1 - (t + b₀)) / 2, (p 1 + r 1 - q 1 - q 3) / 2, (q 3 + (t - b₂)) / 2, 0],
    ![(q 2 + t) / 2, (q 3 - (t - b₂)) / 2, (p 2 + r 2 - q 2 - q 3) / 2, 0],
    ![0, 0, 0, 0]]

private theorem forced {p r q : Fin 4 → ℝ} {m : JointTable}
    (hpz : p 3 = 0) (hrz : r 3 = 0)
    (hm : HasMarginals p r m) (hq : ∀ k, xorWeight m k = q k) :
    m = circulationTable p r q (m 2 0 - m 0 2) := by
  obtain ⟨nonneg, rows, cols⟩ := hm
  have row_zero (i : Fin 4) : m 3 i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nonneg 3 j).mp
      ((rows 3).trans hpz) i (Finset.mem_univ i)
  have col_zero (i : Fin 4) : m i 3 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nonneg j 3).mp
      ((cols 3).trans hrz) i (Finset.mem_univ i)
  have qx := hq 1
  have qy := hq 2
  have qz := hq 3
  simp only [xorWeight, Fin.sum_univ_four] at qx qy qz
  change m 0 1 + m 1 0 + m 2 3 + m 3 2 = q 1 at qx
  change m 0 2 + m 1 3 + m 2 0 + m 3 1 = q 2 at qy
  change m 0 3 + m 1 2 + m 2 1 + m 3 0 = q 3 at qz
  simp only [row_zero, col_zero, add_zero, zero_add] at qx qy qz
  have row0 := rows 0
  have row1 := rows 1
  have row2 := rows 2
  have col0 := cols 0
  have col1 := cols 1
  have col2 := cols 2
  simp only [Fin.sum_univ_four, row_zero, col_zero, add_zero]
    at row0 row1 row2 col0 col1 col2
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [circulationTable, row_zero, col_zero] <;> linarith only [row0, row1, row2,
      col0, col1, col2, qx, qy, qz]

private theorem nonnegative_iff (p r q : Fin 4 → ℝ) (t : ℝ) :
    (∀ i j, 0 ≤ circulationTable p r q t i j) ↔
      q 1 + q 2 ≤ p 0 + r 0 ∧ q 1 + q 3 ≤ p 1 + r 1 ∧
      q 2 + q 3 ≤ p 2 + r 2 ∧ lower p r q ≤ t ∧ t ≤ upper p r q := by
  simp only [lower, upper, max_le_iff, le_min_iff]
  constructor
  · intro h
    have h00 := h 0 0
    have h01 := h 0 1
    have h02 := h 0 2
    have h10 := h 1 0
    have h11 := h 1 1
    have h12 := h 1 2
    have h20 := h 2 0
    have h21 := h 2 1
    have h22 := h 2 2
    simp [circulationTable] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    exact ⟨by linarith, by linarith, by linarith,
      ⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · rintro ⟨d₀, d₁, d₂, ⟨lx, lz, ly⟩, ux, uz, uy⟩ i j
    fin_cases i <;> fin_cases j <;> simp [circulationTable] <;>
      linarith only [d₀, d₁, d₂, lx, lz, ly, ux, uz, uy]

private theorem realizes {p r q : Fin 4 → ℝ} (t : ℝ)
    (hpz : p 3 = 0) (hrz : r 3 = 0)
    (hp : ∑ i, p i = ∑ i, q i) (hr : ∑ i, r i = ∑ i, q i)
    (hn : ∀ i j, 0 ≤ circulationTable p r q t i j) :
    HasMarginals p r (circulationTable p r q t) ∧
      ∀ k, xorWeight (circulationTable p r q t) k = q k := by
  simp only [Fin.sum_univ_four, hpz, hrz, add_zero] at hp hr
  refine ⟨⟨hn, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num [circulationTable, Fin.sum_univ_four, hpz] <;> linarith only [hp, hr]
  · intro j
    fin_cases j <;> norm_num [circulationTable, Fin.sum_univ_four, hrz] <;> linarith only [hp, hr]
  · intro k
    fin_cases k <;> simp only [xorWeight, Fin.sum_univ_four]
    · change (p 0 + r 0 - q 1 - q 2) / 2 + (p 1 + r 1 - q 1 - q 3) / 2 +
        (p 2 + r 2 - q 2 - q 3) / 2 + 0 = q 0
      linarith only [hp, hr]
    · change (q 1 + (t + (p 0 - r 0))) / 2 + (q 1 - (t + (p 0 - r 0))) / 2 + 0 + 0 = q 1
      ring
    · change (q 2 - t) / 2 + 0 + (q 2 + t) / 2 + 0 = q 2
      ring
    · change 0 + (q 3 + (t - (p 2 - r 2))) / 2 + (q 3 - (t - (p 2 - r 2))) / 2 + 0 = q 3
      ring

/-- All three-label lifts at a prescribed XOR output are parametrized by a closed interval. -/
theorem circulation_fiber_iff (p r q : Fin 4 → ℝ) (m : JointTable)
    (hpz : p 3 = 0) (hrz : r 3 = 0)
    (hp : ∑ i, p i = ∑ i, q i) (hr : ∑ i, r i = ∑ i, q i) :
    (HasMarginals p r m ∧ ∀ k, xorWeight m k = q k) ↔
      q 1 + q 2 ≤ p 0 + r 0 ∧ q 1 + q 3 ≤ p 1 + r 1 ∧
      q 2 + q 3 ≤ p 2 + r 2 ∧
      ∃ t, lower p r q ≤ t ∧ t ≤ upper p r q ∧ m = circulationTable p r q t := by
  constructor
  · rintro ⟨hm, hq⟩
    have hform := forced hpz hrz hm hq
    have hn := hm.1
    rw [hform] at hn
    obtain ⟨d₀, d₁, d₂, hlo, hhi⟩ := (nonnegative_iff p r q (m 2 0 - m 0 2)).mp hn
    exact ⟨d₀, d₁, d₂, _, hlo, hhi, hform⟩
  · rintro ⟨d₀, d₁, d₂, t, hlo, hhi, rfl⟩
    exact realizes t hpz hrz hp hr ((nonnegative_iff p r q t).mpr ⟨d₀, d₁, d₂, hlo, hhi⟩)

private theorem table_tv (p r q : Fin 4 → ℝ) (s t : ℝ) :
    totalVariation (fun ij : Fin 4 × Fin 4 => circulationTable p r q s ij.1 ij.2)
      (fun ij => circulationTable p r q t ij.1 ij.2) = 3 / 2 * |s - t| := by
  simp [totalVariation, Fintype.sum_prod_type, Fin.sum_univ_four, circulationTable]
  ring_nf
  have forward : s * (1 / 2) + t * (-1 / 2) = (s - t) / 2 := by ring
  have reverse : s * (-1 / 2) + t * (1 / 2) = -(s - t) / 2 := by ring
  rw [forward, reverse, abs_div, abs_div, abs_neg]
  norm_num
  ring

/-- For a nonempty three-label fiber, the total-variation diameter is attained
by the two circulation endpoints. -/
theorem circulation_diameter (p r q : Fin 4 → ℝ)
    (hpz : p 3 = 0) (hrz : r 3 = 0)
    (hp : ∑ i, p i = ∑ i, q i) (hr : ∑ i, r i = ∑ i, q i)
    (d₀ : q 1 + q 2 ≤ p 0 + r 0) (d₁ : q 1 + q 3 ≤ p 1 + r 1)
    (d₂ : q 2 + q 3 ≤ p 2 + r 2) (hne : lower p r q ≤ upper p r q) :
    let fiber := {m : JointTable | HasMarginals p r m ∧ ∀ k, xorWeight m k = q k}
    let distance := fun (m n : JointTable) =>
      totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2) (fun ij => n ij.1 ij.2)
    let diameter := 3 / 2 * (upper p r q - lower p r q)
    (∀ m ∈ fiber, ∀ n ∈ fiber, distance m n ≤ diameter) ∧
      ∃ m ∈ fiber, ∃ n ∈ fiber, distance m n = diameter := by
  dsimp only
  have realizes_endpoint (t : ℝ) (lo : lower p r q ≤ t) (hi : t ≤ upper p r q) :=
    (circulation_fiber_iff p r q (circulationTable p r q t) hpz hrz hp hr).mpr
      ⟨d₀, d₁, d₂, t, lo, hi, rfl⟩
  constructor
  · intro m hm n hn
    obtain ⟨_, _, _, s, slo, shi, rfl⟩ :=
      (circulation_fiber_iff p r q m hpz hrz hp hr).mp hm
    obtain ⟨_, _, _, t, tlo, thi, rfl⟩ :=
      (circulation_fiber_iff p r q n hpz hrz hp hr).mp hn
    rw [table_tv]
    have diff : |s - t| ≤ upper p r q - lower p r q :=
      abs_le.mpr ⟨by linarith only [slo, thi], by linarith only [shi, tlo]⟩
    exact mul_le_mul_of_nonneg_left diff (by norm_num)
  · refine ⟨circulationTable p r q (upper p r q), realizes_endpoint _ hne le_rfl,
      circulationTable p r q (lower p r q), realizes_endpoint _ le_rfl hne, ?_⟩
    rw [table_tv, abs_of_nonneg (sub_nonneg.mpr hne)]

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation
