/- GID: D5/S3/Analytic/BanachGeometry/FiniteCircularSharpRoot
   generality: G
   mirror-B: D5/B/S3/Analytic/BanachGeometry/FiniteCircularSharpRoot
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An equally sized consecutive block maximizes the modulus of a sum of roots of unity. -/

import D5.S3.Analytic.BanachGeometry.FiniteCircularProfile
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Group.Fin.Basic

open Finset
open scoped BigOperators
namespace FiniteCircular

private theorem threshold_sum_le {ι : Type*} [DecidableEq ι] (A B : Finset ι)
    (hcard : A.card = B.card) (f : ι → ℝ) (t : ℝ)
    (hin : ∀ i ∈ B, t ≤ f i) (hout : ∀ i ∈ A, i ∉ B → f i ≤ t) :
    ∑ i ∈ A, f i ≤ ∑ i ∈ B, f i := by
  have h₁ := sum_sdiff (f := f) (inter_subset_left (s₁ := A) (s₂ := B))
  have h₂ := sum_sdiff (f := f) (inter_subset_right (s₁ := A) (s₂ := B))
  have hcount : (A \ (A ∩ B)).card = (B \ (A ∩ B)).card := by
    rw [card_sdiff_of_subset inter_subset_left, card_sdiff_of_subset inter_subset_right, hcard]
  have h₃ : ∑ i ∈ A \ (A ∩ B), f i ≤ (A \ (A ∩ B)).card • t :=
    sum_le_card_nsmul _ _ _ fun i hi => by
      have ⟨hA, hnot⟩ := mem_sdiff.mp hi
      exact hout i hA (fun hB => hnot (mem_inter.mpr ⟨hA, hB⟩))
  have h₄ : (B \ (A ∩ B)).card • t ≤ ∑ i ∈ B \ (A ∩ B), f i :=
    card_nsmul_le_sum _ _ _ fun i hi => hin i (mem_sdiff.mp hi).1
  rw [hcount] at h₃
  linarith

private theorem cos_ge_of_closed_arc {x t : ℝ} (ht : t ≤ Real.pi)
    (hx : -t ≤ x) (hx' : x ≤ t) : Real.cos t ≤ Real.cos x := by
  have h : |x| ≤ t := abs_le.mpr ⟨hx, hx'⟩
  rw [← Real.cos_abs x]
  exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg x, h.trans ht⟩
    ⟨(abs_nonneg x).trans h, ht⟩ h

private theorem cos_le_of_complementary_arc {x t : ℝ} (ht : 0 ≤ t)
    (hx : t ≤ x) (hx' : x ≤ 2 * Real.pi - t) : Real.cos x ≤ Real.cos t := by
  by_cases h : x ≤ Real.pi
  · exact Real.strictAntiOn_cos.antitoneOn ⟨ht, hx.trans h⟩ ⟨ht.trans hx, h⟩ hx
  · rw [← Real.cos_two_pi_sub x]
    have h₂ : t ≤ 2 * Real.pi - x := by linarith
    have h₃ : 2 * Real.pi - x ≤ Real.pi := by linarith
    exact Real.strictAntiOn_cos.antitoneOn ⟨ht, h₂.trans h₃⟩ ⟨ht.trans h₂, h₃⟩ h₂

private theorem cis_re (x : ℝ) : (cis x).re = Real.cos x := by
  unfold cis
  rw [Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re]

/-- The sharp upper bound for a subset of a regular polygon's vertices. -/
theorem norm_root_subset_sum_le {m : ℕ} (hm : 2 ≤ m) (A : Finset (Fin m)) :
    ‖∑ k ∈ A, root m ^ (k : ℕ)‖ ≤ profile m A.card := by
  classical
  let : NeZero m := ⟨by omega⟩
  let s := A.card
  have hs : s ≤ m := by simpa [s] using card_le_univ A
  let S := ∑ k ∈ A, root m ^ (k : ℕ)
  -- Shift by one revolution so the selected block can start at a natural index.
  let θ := Complex.arg S + 2 * Real.pi
  let z := θ / (2 * α m) - (s : ℝ) / 2 + 1
  have hα := alpha_pos hm
  have hπ : (m : ℝ) * α m = Real.pi := by unfold α; field_simp
  have hθ : Real.pi ≤ θ := by have := (Complex.arg_mem_Ioc S).1; dsimp [θ]; linarith
  have hsπ : (s : ℝ) * α m ≤ Real.pi := mul_alpha_le_pi hm hs
  have hz : 0 ≤ z := by
    dsimp [z]
    have he : (s : ℝ) / 2 ≤ θ / (2 * α m) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    linarith
  -- Round the ideal starting index for a block centered on the projection direction.
  let a := (⌊z⌋ : ℤ).toNat
  have ha_cast : (a : ℝ) = (⌊z⌋ : ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hz)
  let c := 2 * α m * a - θ
  have hcl : -(s : ℝ) * α m ≤ c := by
    have h := Int.lt_floor_add_one z
    rw [← ha_cast] at h
    dsimp [z] at h
    have h' := (div_lt_iff₀ (show 0 < 2 * α m by positivity)).mp
      (show θ / (2 * α m) < a + (s : ℝ) / 2 by linarith)
    dsimp [c]
    nlinarith
  have hcu : c ≤ (2 - (s : ℝ)) * α m := by
    have h := Int.floor_le z
    rw [← ha_cast] at h
    dsimp [z] at h
    have h' := (le_div_iff₀ (show 0 < 2 * α m by positivity)).mp
      (show (a : ℝ) + s / 2 - 1 ≤ θ / (2 * α m) by linarith)
    dsimp [c]
    nlinarith
  let e := Equiv.addRight (Fin.ofNat m a)
  let A' := A.map e.symm.toEmbedding
  let B : Finset (Fin m) := univ.filter fun k => (k : ℕ) < s
  have hBmap : B.map Fin.valEmbedding = range s := by
    ext k
    simp only [mem_map, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (mem_filter.mp hi).2
    · intro hk
      exact ⟨⟨k, hk.trans_le hs⟩, mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩
  have hB : B.card = s := by rw [← card_map Fin.valEmbedding, hBmap, card_range]
  have hpow (k : Fin m) :
      root m ^ (e k : ℕ) = root m ^ a * root m ^ (k : ℕ) := by
    change root m ^ ((k + (Fin.ofNat m a) : Fin m) : ℕ) = _
    rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
    have hp (b : ℕ) : root m ^ (b % m) = root m ^ b := by
      conv_rhs => rw [← Nat.mod_add_div b m, pow_add, pow_mul, root_pow_period hm, one_pow, mul_one]
    rw [hp, pow_add, mul_comm]
  have hpoint (k : Fin m) :
      cis (-θ) * root m ^ (e k : ℕ) = cis c * root m ^ (k : ℕ) := by
    rw [hpow, ← mul_assoc, root_pow m a, ← cis_add]
    congr 2
    dsimp [c]
    ring
  let f : Fin m → ℝ := fun k => (cis c * root m ^ (k : ℕ)).re
  have hf (k : Fin m) : f k = Real.cos (c + 2 * α m * k.val) := by
    dsimp [f]
    rw [root_pow, ← cis_add, cis_re]
  -- The weak comparisons allow either choice at a tied endpoint of the arc.
  have hin (k : Fin m) (hk : k ∈ B) : Real.cos (s * α m) ≤ f k := by
    have hks : (k : ℕ) < s := (mem_filter.mp hk).2
    have hkn : (k.val : ℝ) + 1 ≤ s := by exact_mod_cast hks
    rw [hf]
    apply cos_ge_of_closed_arc hsπ
    · nlinarith [show 0 ≤ (k.val : ℝ) * α m by positivity]
    · nlinarith [mul_le_mul_of_nonneg_right hkn hα.le]
  have hout (k : Fin m) (hk : k ∉ B) : f k ≤ Real.cos (s * α m) := by
    have hks : s ≤ (k : ℕ) := by simpa [B] using hk
    have hkn : (s : ℝ) ≤ k.val := by exact_mod_cast hks
    have hkm : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
    rw [hf]
    apply cos_le_of_complementary_arc (by positivity)
    · nlinarith [mul_le_mul_of_nonneg_right hkn hα.le]
    · nlinarith [mul_le_mul_of_nonneg_right hkm hα.le]
  have hnorm : (cis (-θ) * S).re = ‖S‖ := by
    have hpolar : (‖S‖ : ℂ) * cis θ = S := by
      have hp : cis (2 * Real.pi) = 1 := by simp [cis]
      rw [show θ = Complex.arg S + 2 * Real.pi from rfl, cis_add, hp, mul_one]
      exact Complex.norm_mul_exp_arg_mul_I S
    conv_lhs => rw [← hpolar]
    rw [mul_left_comm, cis_neg_mul, mul_one, Complex.ofReal_re]
  have hproj : (cis (-θ) * S).re = ∑ k ∈ A', f k := by
    dsimp [S, A']
    rw [mul_sum, sum_map]
    change Complex.reLm (∑ k ∈ A, cis (-θ) * root m ^ (k : ℕ)) = _
    rw [map_sum]
    apply sum_congr rfl
    intro k _
    change (cis (-θ) * root m ^ (k : ℕ)).re = f (e.symm k)
    rw [show k = e (e.symm k) by simp]
    rw [hpoint]
    simp [f]
  have hblock : ∑ k ∈ B, f k = (∑ k ∈ range s, (cis c * root m ^ k)).re := by
    change (∑ k ∈ B, f k) = Complex.reLm (∑ k ∈ range s, cis c * root m ^ k)
    rw [map_sum]
    symm
    rw [← hBmap, sum_map]
    rfl
  calc
    ‖S‖ = ∑ k ∈ A', f k := hnorm.symm.trans hproj
    _ ≤ ∑ k ∈ B, f k :=
      threshold_sum_le _ _ (by simp [A', hB, s]) f _ hin (fun k _ => hout k)
    _ ≤ profile m s := by
      rw [hblock, ← norm_consecutive_sum hm hs c]
      exact Complex.re_le_norm _

end FiniteCircular
