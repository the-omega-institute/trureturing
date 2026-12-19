/- GID: D5/S3/QuantumBounds/CountableRayTailProducts
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/CountableRayTailProducts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Squared Fubini–Study angles classify positive amplitude and Born fidelity tails. -/

import D5.S3.Topology.InfiniteProducts.TailProducts
import D5.S3.QuantumBounds.FubiniStudyRecordTime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The squared Fubini–Study angle classifies positive tails of countable
product-ray overlaps. Born fidelities have the same threshold. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuantumBounds.CountableRayTailProducts

open Omega.Analysis.TailProducts
open D5.S3.QuantumBounds.FubiniStudyRecordTime

private theorem arccos_sq_bounds {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    1 - r ^ 2 ≤ Real.arccos r ^ 2 ∧
      Real.arccos r ^ 2 ≤ (Real.pi / 2) ^ 2 * (1 - r ^ 2) := by
  let θ := Real.arccos r
  have hθ₀ : 0 ≤ θ := Real.arccos_nonneg r
  have hθ₁ : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hr.1
  have hs := Real.sin_sq_add_cos_sq θ
  rw [show Real.cos θ = r from Real.cos_arccos (by linarith [hr.1]) hr.2] at hs
  have hlo := Real.mul_le_sin hθ₀ hθ₁
  have hscaled : θ ≤ Real.pi / 2 * Real.sin θ := by
    calc
      θ = (Real.pi / 2) * ((2 / Real.pi) * θ) := by field_simp [Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo Real.pi_div_two_pos.le
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀
    (hθ₁.trans (by linarith [Real.pi_pos]))
  constructor
  · have h := pow_le_pow_left₀ hsin (Real.sin_le hθ₀) 2
    linarith
  · have h := pow_le_pow_left₀ hθ₀ hscaled 2
    rwa [mul_pow, show Real.sin θ ^ 2 = 1 - r ^ 2 by linarith] at h

theorem summable_deficit_iff_summable_arccos_sq (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun k => 1 - r k) ↔ Summable (fun k => Real.arccos (r k) ^ 2) := by
  have hcompare (k : ℕ) : 1 - r k ≤ 1 - r k ^ 2 ∧
      1 - r k ^ 2 ≤ 2 * (1 - r k) := by
    constructor
    · nlinarith [mul_nonneg (hr k).1 (sub_nonneg.mpr (hr k).2)]
    · nlinarith [sq_nonneg (1 - r k)]
  constructor
  · intro h
    apply Summable.of_nonneg_of_le (fun k => sq_nonneg _) _
      (h.mul_left ((Real.pi / 2) ^ 2 * 2))
    intro k
    calc
      Real.arccos (r k) ^ 2 ≤ (Real.pi / 2) ^ 2 * (1 - r k ^ 2) :=
        (arccos_sq_bounds (hr k)).2
      _ ≤ (Real.pi / 2) ^ 2 * (2 * (1 - r k)) :=
        mul_le_mul_of_nonneg_left (hcompare k).2 (sq_nonneg _)
      _ = _ := by ring
  · intro h
    exact Summable.of_nonneg_of_le (fun k => sub_nonneg.mpr (hr k).2)
      (fun k => (hcompare k).1.trans (arccos_sq_bounds (hr k)).1) h

theorem exists_tailProduct_pos_iff_summable_arccos_sq (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Set.Icc (0 : ℝ) 1) :
    (∃ s, 0 < tailProduct r s) ↔ Summable (fun k => Real.arccos (r k) ^ 2) := by
  classical
  rw [← summable_deficit_iff_summable_arccos_sq r hr, ← not_iff_not, not_exists,
    ← all_tail_products_zero_iff r hr]
  exact forall_congr' fun s => by
    rw [not_lt, le_antisymm_iff, and_iff_left (tailProduct_nonneg r hr s)]

theorem tailProduct_pos_iff (r : ℕ → ℝ)
    (hr : ∀ k, r k ∈ Set.Icc (0 : ℝ) 1) (s : ℕ) :
    (0 < tailProduct r s) ↔
      (∀ k, r (s + k) ≠ 0) ∧ Summable (fun k => Real.arccos (r k) ^ 2) := by
  have hshift : tailProduct r s = tailProduct (fun k => r (s + k)) 0 := by
    simp [tailProduct, tailPrefix]
  have hsum : Summable (fun k => 1 - r (s + k)) ↔ Summable (fun k => 1 - r k) := by
    simpa only [Nat.add_comm s] using (summable_nat_add_iff (f := fun k => 1 - r k) s)
  rw [← summable_deficit_iff_summable_arccos_sq r hr, hshift,
    lt_iff_le_and_ne, and_iff_right (tailProduct_nonneg _ (fun k => hr (s + k)) 0), ne_comm,
    ← hsum]
  classical
  simpa only [ne_eq, not_or, not_exists, not_not] using
    not_congr (tailProduct_zero_iff _ (fun k => hr (s + k)))

theorem tailProduct_sq (r : ℕ → ℝ) (hr : ∀ k, r k ∈ Set.Icc (0 : ℝ) 1) (s : ℕ) :
    tailProduct (fun k => r k ^ 2) s = tailProduct r s ^ 2 := by
  have hrSq (k : ℕ) : r k ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by simpa using pow_le_pow_left₀ (hr k).1 (hr k).2 2⟩
  have hprefix (n : ℕ) :
      tailPrefix (fun k => r k ^ 2) s n = tailPrefix r s n ^ 2 := by
    simp only [tailPrefix, Finset.prod_pow]
  refine tendsto_nhds_unique (tailPrefix_tendsto _ hrSq s) ?_
  rw [show tailPrefix (fun k => r k ^ 2) s = (fun n => tailPrefix r s n ^ 2) from
    funext hprefix]
  exact (tailPrefix_tendsto r hr s).pow 2

theorem exists_ray_tailProduct_pos_iff_summable_fsAngle_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a b : ℕ → E)
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) :
    (∃ s, 0 < tailProduct (fun k => ‖inner ℂ (a k) (b k)‖) s) ↔
      Summable (fun k => fsAngle (a k) (b k) ^ 2) := by
  apply exists_tailProduct_pos_iff_summable_arccos_sq
  intro k
  refine ⟨norm_nonneg _, ?_⟩
  simpa only [ha k, hb k, mul_one] using norm_inner_le_norm (𝕜 := ℂ) (a k) (b k)

theorem inner_norm_smul_phases {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a b : E)
    (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖inner ℂ (u • a) (v • b)‖ = ‖inner ℂ a b‖ := by
  simp [inner_smul_left, inner_smul_right, hu, hv]

/-- Squaring each absolute overlap gives the same positive-tail criterion. -/
theorem exists_ray_fidelityTail_pos_iff_summable_fsAngle_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a b : ℕ → E)
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) :
    (∃ s, 0 < tailProduct (fun k => ‖inner ℂ (a k) (b k)‖ ^ 2) s) ↔
      Summable (fun k => fsAngle (a k) (b k) ^ 2) := by
  have hr (k : ℕ) : ‖inner ℂ (a k) (b k)‖ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨norm_nonneg _, ?_⟩
    simpa only [ha k, hb k, mul_one] using norm_inner_le_norm (𝕜 := ℂ) (a k) (b k)
  rw [← exists_ray_tailProduct_pos_iff_summable_fsAngle_sq a b ha hb]
  apply exists_congr
  intro s
  rw [tailProduct_sq _ hr]
  constructor
  · intro h
    exact lt_of_le_of_ne (tailProduct_nonneg _ hr s) (by
      intro hn
      rw [← hn, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
      exact (lt_irrefl 0) h)
  · intro h
    exact pow_pos h 2

end D5.S3.QuantumBounds.CountableRayTailProducts
