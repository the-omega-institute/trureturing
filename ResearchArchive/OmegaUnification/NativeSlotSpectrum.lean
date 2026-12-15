import NativeSlotRows
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
namespace NativeSlotSpectrum
open NativeSlotRows
noncomputable section

def entry (m i j : ℕ) : ℚ :=
  if i = j then 1 + ∑ k ∈ Finset.range m,
    if i < k then 1 / weight i k m else if k < i then 4 / weight k i m else 0
  else 1 + 2 / weight (min i j) (max i j) m

def x (v : List ℕ) (i : ℕ) : ℚ := v[i]?.getD 0

set_option maxHeartbeats 4000000 in
theorem check : ∀ v ∈ vectors, ∀ i ∈ List.range v.length,
    ∑ j ∈ Finset.range v.length, entry v.length i j * x v j = row v i := by
  decide +kernel

theorem bound (v : List ℕ) (hv : v ∈ vectors)
    (A : ℕ → ℕ → ℂ) (dom : ∀ i < v.length, ∀ j < v.length, ‖A i j‖ ≤ (entry v.length i j : ℝ))
    (z : ℕ → ℂ) (nz : ∃ i < v.length, z i ≠ 0) (μ : ℂ)
    (eig : ∀ i < v.length, μ * z i = ∑ j ∈ Finset.range v.length, A i j * z j) :
    ‖μ‖ < (220298626/10000000 : ℝ) := by
  let S := Finset.range v.length
  let w := fun i => (x v i : ℝ)
  have pos (i : ℕ) (hi : i ∈ S) : 0 < w i := by
    have h := (rows.2 v hv i (List.mem_range.mpr (Finset.mem_range.mp hi))).1
    unfold w x
    exact_mod_cast h
  obtain ⟨k,hk,n⟩ := nz
  have m : k ∈ S := Finset.mem_range.mpr hk
  obtain ⟨i,hi,b⟩ := Finset.exists_max_image S (fun j => ‖z j‖ / w j) ⟨k,m⟩
  let r := ‖z i‖ / w i
  have pr : 0 < r := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr n) (pos k m)) (b k m)
  have eq : r * w i = ‖z i‖ := div_mul_cancel₀ _ (pos i hi).ne'
  have il := Finset.mem_range.mp hi
  have rowlt : (∑ j ∈ S, (entry v.length i j : ℝ) * w j) < 220298626/10000000 * w i := by
    have h := (rows.2 v hv i (List.mem_range.mpr il)).2.1
    rw [← check v hv i (List.mem_range.mpr il)] at h
    change _ < (220298626/10000000:ℚ) * x v i at h
    unfold S w
    have t := (Rat.cast_lt (K := ℝ)).mpr h
    push_cast at t
    exact t
  apply lt_of_mul_lt_mul_right _ (mul_pos pr (pos i hi)).le
  calc
    ‖μ‖ * (r * w i) = ‖μ * z i‖ := by rw [eq,norm_mul]
    _ ≤ ∑ j ∈ S, ‖A i j * z j‖ := by rw [eig i il]; exact norm_sum_le _ _
    _ ≤ ∑ j ∈ S, (entry v.length i j : ℝ) * w j * r := by
      apply Finset.sum_le_sum
      intro j hj
      have d := dom i il j (Finset.mem_range.mp hj)
      rw [norm_mul,mul_assoc,mul_comm (w j)]
      exact mul_le_mul d ((div_le_iff₀ (pos j hj)).mp (b j hj)) (norm_nonneg _) ((norm_nonneg _).trans d)
    _ < _ := by
      rw [← Finset.sum_mul,mul_comm r,← mul_assoc]
      exact mul_lt_mul_of_pos_right rowlt pr

#print axioms bound
end
end NativeSlotSpectrum
