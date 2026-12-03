/- GID: D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Sandpiles/GaoLiWideExclusion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/StatisticalMechanics/Sandpiles/GaoLiCriticalGroupUpper, D5/S3/StatisticalMechanics/Sandpiles/GaoLiGridLower, D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathWidthTwo, D5/S3/StatisticalMechanics/Sandpiles/GaoLiWideArithmetic]
   utility: none
   digest: All ordered strong path grids satisfy the complete maximal identity classification. -/
import D5.S3.StatisticalMechanics.Sandpiles.GaoLiCriticalGroupUpper
import D5.S3.StatisticalMechanics.Sandpiles.GaoLiGridLower
import D5.S3.StatisticalMechanics.Sandpiles.GaoLiStrongPathWidthTwo
import D5.S3.StatisticalMechanics.Sandpiles.GaoLiWideArithmetic

open scoped BigOperators Matrix
open Finset Matrix

namespace GaoLiStrongPath

private theorem dvd_pairing_laplacian {i j : ℕ} (q : ℤ) (z f : Fin i × Fin j → ℤ)
    (hz : ∀ v, q ∣ (laplacian i j *ᵥ z) v) :
    q ∣ z ⬝ᵥ (laplacian i j *ᵥ f) := by
  rw [← Matrix.dotProduct_transpose_mulVec, (kingGraph i j).isSymm_lapMatrix ℤ |>.eq]
  exact Finset.dvd_sum fun v _ => dvd_mul_of_dvd_right (hz v) _

private theorem dot_spike {i j : ℕ} (z : Fin i × Fin j → ℤ) (v : Fin i × Fin j) :
    z ⬝ᵥ spike v = z v := by
  simp [dotProduct, spike, mul_ite]

/-- The periodic kernel supported in a single off-corner column is an
integer nullvector modulo the weight of that column. -/
theorem singular_column_weight_dvd_mass {n m : ℕ} (hn : 1 ≤ n) (hs : (n + 1) % 3 = 2)
    (hc : CMIP (n + 1) (m + 1)) (b : Fin (m + 1)) (hb : b ≠ 0) :
    pathWeight b ∣ mass (n + 1) (m + 1) := by
  let z := putColumn b (pathKernelVector (n + 1))
  have hz : ∀ v, pathWeight b ∣ (laplacian (n + 1) (m + 1) *ᵥ z) v := by
    intro v
    rcases v with ⟨x, c⟩
    dsimp only [z]
    rw [laplacian_putColumn, pathBlock_periodic_kernel hn hs]
    simp only [Pi.zero_apply, ite_self, sub_zero]
    split_ifs
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_zero _
  obtain ⟨f, hf⟩ := mass_vertex_difference_mem_range hc (corner n m) (0, b)
  change laplacian (n + 1) (m + 1) *ᵥ f =
    mass (n + 1) (m + 1) • (spike (0, b) - spike (corner n m)) at hf
  have hd := dvd_pairing_laplacian (pathWeight b) z f hz
  rw [hf, dotProduct_smul, dotProduct_sub, dot_spike, dot_spike] at hd
  have ht : z (0, b) = 1 := by simp [z, putColumn, pathKernelEntry]
  have ho : z (corner n m) = 0 := by simp [z, putColumn, corner, Ne.symm hb]
  simpa [ht, ho, smul_eq_mul] using hd

/-- Both 2 and 3 must divide the mass for singular widths and length at least three. -/
theorem singular_six_dvd_mass {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hs : (n + 1) % 3 = 2) (hc : CMIP (n + 1) (m + 1)) :
    (6 : ℤ) ∣ mass (n + 1) (m + 1) := by
  let b : Fin (m + 1) := ⟨1, by omega⟩
  have hlast : Fin.last m ≠ 0 := by
    intro h
    have he := congrArg Fin.val h
    simp at he
    omega
  have hb : b ≠ 0 := by simp [b, Fin.ext_iff]
  have ha : pathWeight (Fin.last m) = 2 := by
    rw [pathWeight_eq]
    simp [show 0 < m by omega]
  have hz : pathWeight b = 3 := by
    rw [pathWeight_eq]
    simp [b, show 2 < m + 1 by omega]
  have h₂ := singular_column_weight_dvd_mass hn hs hc (Fin.last m) hlast
  have h₃ := singular_column_weight_dvd_mass hn hs hc b hb
  rw [ha] at h₂
  rw [hz] at h₃
  omega

private def cornerNull (v : Fin 3 × Fin 3) : ℤ :=
  if v.1 = 1 ∨ v.2 = 1 then 1 else if v.1 = v.2 then 0 else 2

private theorem mass_natAbs_eq {i j : ℕ} (hi : 3 ≤ i) (hij : i ≤ j) :
    (mass i j).natAbs = 7 * i * j + 4 - (6 * i + 6 * j) := by
  have hf := mass_eq (show 1 ≤ i by omega) (show 1 ≤ j by omega)
  have hp := (wide_mass_bounds hi hij).1
  let a := 7 * i * j + 4
  let b := 6 * i + 6 * j
  have he : (a : ℤ) - b = mass i j := by
    dsimp [a, b]
    rw [hf]
    ring
  have hle : b ≤ a := by
    exact_mod_cast (sub_nonneg.mp (he.symm ▸ hp.le))
  change (mass i j).natAbs = a - b
  rw [← he, ← Int.ofNat_sub hle, Int.natAbs_natCast]

private theorem order_bounds_consistent {i j : ℕ} (hi : 3 ≤ i) (hij : i ≤ j)
    (hc : CMIP i j) :
    (6 * 4 ^ (i - 2)) ^ (j - 1) ≤ (mass i j).natAbs ^ (i - 1) *
      (if i % 3 = 2 then (6 * i) ^ (j - 1) else 1) := by
  have hm := (wide_mass_bounds hi hij).1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
  have hn : 1 ≤ n := by omega
  simpa only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] using
    (criticalGroup_card_lower (m := m) hn).trans (criticalGroup_card_upper hn hc hm)

/-- All ordered king grids of width at least three fail complete maximal identity. -/
theorem not_cmip_width_at_least_three {i j : ℕ} (hi : 3 ≤ i) (hij : i ≤ j) :
    ¬ CMIP i j := by
  intro hc
  have hle := order_bounds_consistent hi hij hc
  by_cases hj : 16 ≤ j
  · exact (not_lt_of_ge hle) (wide_order_comparison hi hj (wide_mass_bounds hi hij).2)
  · let a : Fin 16 := ⟨i, by omega⟩
    let b : Fin 16 := ⟨j, by omega⟩
    have boundedComparison (x y : Fin 16) (hx : 3 ≤ x.val) (hxy : x ≤ y) :
        let M := 7 * x.val * y.val + 4 - (6 * x.val + 6 * y.val)
        M ^ (x.val - 1) * (if x.val % 3 = 2 then (6 * x.val) ^ (y.val - 1) else 1) <
          (6 * 4 ^ (x.val - 2)) ^ (y.val - 1) ∨
          (x.val = 3 ∧ y.val = 3) ∨ (x.val = 5 ∧ 5 ≤ y.val ∧ y.val ≤ 9) := by
      revert x y
      decide
    rcases boundedComparison a b hi hij with h | ⟨rfl, rfl⟩ | ⟨rfl, h₅, h₉⟩
    · rw [mass_natAbs_eq hi hij] at hle
      exact (not_lt_of_ge hle) h
    · -- The exceptional square has an integer nullvector modulo three.
      obtain ⟨f, hf⟩ := (maximalIdentityAt_iff_full (0, 0)).mp (hc (0, 0))
      have hz : ∀ v, (3 : ℤ) ∣ (laplacian 3 3 *ᵥ cornerNull) v := by decide
      have hbad : ¬ (3 : ℤ) ∣ cornerNull ⬝ᵥ (fun v =>
          maximalStable v - (if v = (0, 0) then mass 3 3 else 0)) := by decide
      exact hbad (show (3 : ℤ) ∣ cornerNull ⬝ᵥ _ from by
        rw [← funext hf]
        exact dvd_pairing_laplacian _ _ _ hz)
    · -- The remaining width-five grids contradict mass divisibility.
      change 5 ≤ j at h₅
      change j ≤ 9 at h₉
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
      have hd := singular_six_dvd_mass (n := 4) (m := m) (by decide) (by omega) (by decide) hc
      rw [mass_eq (by decide) (by omega)] at hd
      norm_num at hd
      omega

/-- Gao–Li, Conjecture 6.2. -/
theorem gao_li_conjecture62 : conjecture62 := by
  intro i j hi hij
  by_cases h : i = 2
  · subst i
    simpa using cmip_width_two hij
  · have h₃ : 3 ≤ i := by omega
    simp [h, not_cmip_width_at_least_three h₃ hij]

end GaoLiStrongPath
