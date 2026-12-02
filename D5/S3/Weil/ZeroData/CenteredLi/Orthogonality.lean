/- GID: D5/S3/Weil/ZeroData/CenteredLi/Orthogonality
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Orthogonality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Distinct unit complex frequencies have diagonal finite-packet square energy. -/

import D5.S3.Weil.ZeroData.CenteredLi.Angle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic

noncomputable section

open Filter
open scoped Topology BigOperators ComplexConjugate

namespace D5.S3.Weil.ZeroData.CenteredLi

def characterAverage (z : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range N, z ^ n) / (N : ℂ)

theorem characterAverage_tendsto {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (characterAverage z) atTop (𝓝 (if z = 1 then 1 else 0)) := by
  classical
  by_cases h1 : z = 1
  · subst z
    simp only [ite_true]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [characterAverage, hN0]
  · simp only [h1, ite_false]
    have hb (N : ℕ) : ‖∑ n ∈ Finset.range N, z ^ n‖ ≤ 2 / ‖z - 1‖ := by
      rw [geom_sum_eq h1, norm_div]
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      calc
        ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by norm_num [norm_pow, hz]
    apply squeeze_zero_norm
      (fun N => show ‖characterAverage z N‖ ≤ (2 / ‖z - 1‖) / (N : ℝ) from by
        simpa only [characterAverage, norm_div, Complex.norm_natCast] using
          div_le_div_of_nonneg_right (hb N) (Nat.cast_nonneg (α := ℝ) N))
      (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖z - 1‖))

private theorem paired_frequency_eq_one_iff {ι : Type*} (s : Finset ι)
    (r : ι → ℂ) (hr : ∀ i ∈ s, ‖r i‖ = 1) (hinj : Set.InjOn r s)
    (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
    r i * conj (r j) = 1 ↔ i = j := by
  constructor
  · intro h
    apply hinj hi hj
    have hnorm : conj (r j) * r j = 1 := by rw [Complex.conj_mul', hr j hj]; norm_num
    have he := congrArg (fun z : ℂ => z * r j) h
    simpa only [mul_assoc, hnorm, mul_one, one_mul] using he
  · rintro rfl
    rw [Complex.mul_conj', hr i hi]
    norm_num

private theorem finite_packet_energy_identity {ι : Type*} (s : Finset ι)
    (r c : ι → ℂ) (N : ℕ) :
    (((∑ n ∈ Finset.range N, ‖∑ j ∈ s, c j * r j ^ n‖ ^ 2) / (N : ℝ) : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s,
        c i * conj (c j) * characterAverage (r i * conj (r j)) N := by
  have hpoint (n : ℕ) :
      ((‖∑ j ∈ s, c j * r j ^ n‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * (r i * conj (r j)) ^ n := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [map_sum, map_mul, map_pow, Finset.sum_mul, Finset.mul_sum, mul_pow]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hswap (F : ℕ → ι → ι → ℂ) :
      (∑ n ∈ Finset.range N, ∑ i ∈ s, ∑ j ∈ s, F n i j) =
        ∑ i ∈ s, ∑ j ∈ s, ∑ n ∈ Finset.range N, F n i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [hpoint]
  rw [hswap, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum]
  simp only [characterAverage, mul_div_assoc]

theorem finite_packet_energy_tendsto {ι : Type*} (s : Finset ι)
    (r c : ι → ℂ) (hr : ∀ i ∈ s, ‖r i‖ = 1) (hinj : Set.InjOn r s) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, ‖∑ j ∈ s, c j * r j ^ n‖ ^ 2) / (N : ℝ))
      atTop (𝓝 (∑ j ∈ s, ‖c j‖ ^ 2)) := by
  classical
  have ht (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      Tendsto (fun N => c i * conj (c j) * characterAverage (r i * conj (r j)) N)
        atTop (𝓝 (if i = j then ((‖c i‖ ^ 2 : ℝ) : ℂ) else 0)) := by
    have hu : ‖r i * conj (r j)‖ = 1 := by simp [norm_mul, hr i hi, hr j hj]
    have h := (characterAverage_tendsto hu).const_mul (c i * conj (c j))
    have he := paired_frequency_eq_one_iff s r hr hinj i hi j hj
    by_cases hij : i = j
    · subst j
      have hone : r i * conj (r i) = 1 := he.mpr rfl
      rw [if_pos hone, mul_one] at h
      rw [if_pos (rfl : i = i)]
      simpa only [Complex.ofReal_pow, Complex.mul_conj'] using h
    · have hne : r i * conj (r j) ≠ 1 := fun hz => hij (he.mp hz)
      simpa only [if_neg hne, if_neg hij, mul_zero] using h
  have hsum := tendsto_finsetSum s (fun i hi =>
    tendsto_finsetSum s (fun j hj => ht i hi j hj))
  apply Filter.tendsto_ofReal_iff.mp
  convert hsum using 1
  · funext N
    exact finite_packet_energy_identity s r c N
  · simp

end D5.S3.Weil.ZeroData.CenteredLi
