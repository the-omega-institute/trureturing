/- GID: D5/S3/Quantum/Information/MultiEntropy/ReplicaSpikeLaw
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Power sums and Shannon entropy for a spike with a flat tail. -/

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Fin

/-! Scalar estimates for probability laws with one fixed mass and a growing flat tail. -/

open Filter
open scoped BigOperators Topology

namespace D5.S3.Quantum.Information.MultiEntropy.ReplicaSpikeLaw

/-- The first coordinate has mass `a`. The remaining `d + 1` coordinates share the rest. -/
noncomputable def mass (a : ℝ) (d : ℕ) (i : Fin (d + 2)) : ℝ :=
  if i = 0 then a else (1 - a) / ((d : ℝ) + 1)

theorem mass_nonneg {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (d : ℕ) (i : Fin (d + 2)) :
    0 ≤ mass a d i := by
  unfold mass
  split
  · exact ha
  · exact div_nonneg (sub_nonneg.mpr ha') (by positivity)

theorem mass_power_sum (a : ℝ) (d k : ℕ) :
    ∑ i, mass a d i ^ (k + 1) =
      a ^ (k + 1) + (1 - a) ^ (k + 1) * (((d : ℝ) + 1)⁻¹) ^ k := by
  have hd : (d : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
  rw [Fin.sum_univ_succ]
  simp only [mass, eq_self, ite_true, Fin.succ_ne_zero, ite_false, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [div_pow, pow_succ ((d : ℝ) + 1), inv_pow]
  field_simp
  <;> ring

theorem sum_mass (a : ℝ) (d : ℕ) : ∑ i, mass a d i = 1 := by
  simpa using mass_power_sum a d 0

theorem power_sum_lower_bound {a : ℝ} (ha : a ≤ 1) {k : ℕ} (hk : 0 < k) (d : ℕ) :
    a ^ k ≤ ∑ i, mass a d i ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [mass_power_sum]
  exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (sub_nonneg.mpr ha) _)
    (pow_nonneg (inv_nonneg.mpr (by positivity)) _))

theorem tendsto_power_sum (a : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun d : ℕ => ∑ i, mass a d i ^ k) atTop (𝓝 (a ^ k)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h_inv : Tendsto (fun d : ℕ => ((d : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h_term : Tendsto (fun d : ℕ => (1 - a) ^ (j + 1) * (((d : ℝ) + 1)⁻¹) ^ j)
      atTop (𝓝 0) := by
    simpa [zero_pow (by omega : j ≠ 0)] using
      (tendsto_const_nhds (x := (1 - a) ^ (j + 1))).mul (h_inv.pow j)
  simp_rw [mass_power_sum]
  simpa using (tendsto_const_nhds (x := a ^ (j + 1))).add h_term

theorem shannon_mass {a : ℝ} (ha : 0 < a) (ha' : a < 1) (d : ℕ) :
    -(∑ i, mass a d i * Real.log (mass a d i)) =
    -(a * Real.log a + (1 - a) * Real.log (1 - a)) +
      (1 - a) * Real.log ((d : ℝ) + 1) := by
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [Fin.sum_univ_succ]
  simp only [mass, eq_self, ite_true, Fin.succ_ne_zero, ite_false, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [Real.log_div (sub_pos.mpr ha').ne' hd.ne']
  field_simp
  <;> ring

theorem tendsto_shannon_mass {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Tendsto (fun d : ℕ => -(∑ i, mass a d i * Real.log (mass a d i))) atTop atTop := by
  have h_log : Tendsto (fun d : ℕ => Real.log ((d : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simp_rw [shannon_mass ha ha']
  exact tendsto_atTop_add_const_left _ _ (h_log.const_mul_atTop (sub_pos.mpr ha'))

end D5.S3.Quantum.Information.MultiEntropy.ReplicaSpikeLaw
