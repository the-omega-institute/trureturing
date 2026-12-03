/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/FrameTransfer
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transfer of a chordal fit through the directional approximation by a frame. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Transfer from a frame norm -/

namespace KLLChordalGap

open Finset
open scoped BigOperators

private theorem dot_sub_left' {d : ℕ} (x y z : Fin d → ℝ) :
    dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

private theorem dot_linear' {d : ℕ} (x y z a : Fin d → ℝ) :
    dot a (x + y - z) = dot a x + dot a y - dot a z := by
  simp only [dot, Pi.sub_apply, Pi.add_apply, mul_add, mul_sub, sum_add_distrib,
    sum_sub_distrib]

private theorem dot_smul' {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    dot x (c • y) = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- A coordinate dot product is bounded by the product of the Euclidean lengths. -/
theorem dot_abs_le_mul_sqrt {d : ℕ} (x y : Fin d → ℝ) :
    |dot x y| ≤ Real.sqrt (dot x x) * Real.sqrt (dot y y) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d)) x y
  have hx : 0 ≤ dot x x := sum_nonneg fun k _ => mul_self_nonneg (x k)
  have hy : 0 ≤ dot y y := sum_nonneg fun k _ => mul_self_nonneg (y k)
  have hs : (Real.sqrt (dot x x) * Real.sqrt (dot y y))^2 = dot x x * dot y y := by
    rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  rw [← pow_two, ← pow_two, sq_abs, hs]
  simpa only [dot, pow_two] using h

/-- A conserved directional measure can be tested against a nearby frame fit.
Each averaged curl evaluation has cap γ, and each signed direction incurs only
its distance from the associated frame vector in the final pairing. -/
theorem trace_le_of_frame_fit {d : ℕ} {V I J : Type*} [Fintype I] [Fintype J]
    {G : SimpleGraph V} (g : V → V → Fin d → ℝ)
    (s t : I → V) (he : ∀ i, G.Adj (s i) (t i))
    (u q : I → Fin d → ℝ) (τ : I → ℝ)
    (hτ : ∀ i, 0 ≤ τ i) (htotal : ∑ i, τ i ≤ 1)
    (hbal : ∀ a : V → Fin d → ℝ, ∑ i, τ i * dot (u i) (a (s i) - a (t i)) = 0)
    (v Y : J → Fin d → ℝ) (L D e γ C : ℝ)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (he' : 0 ≤ e) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hden : 0 < 1 - L * e)
    (hcover : ∀ x : Fin d → ℝ, ∃ j, Real.sqrt (dot x x) ≤ L * |dot (v j) x|)
    (hq : ∀ i, q i = 0 ∨ ∃ j, q i = v j ∨ q i = -v j)
    (hD' : (∑ i, τ i * Real.sqrt (dot (u i - q i) (u i - q i))) ≤ D)
    (hmean : ∀ j, Real.sqrt (dot (v j - Y j) (v j - Y j)) ≤ e)
    (hcurl : ∀ j x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      |dot (Y j) (g x y + g y z - g x z)| ≤ γ)
    (hfit : ∀ f : V → V → Fin d → ℝ,
      (∀ x y, G.Adj x y → f y x = -f x y) →
      (∀ j x y z, G.Adj x y → G.Adj y z → G.Adj x z →
        |dot (v j) (f x y + f y z - f x z)| ≤ 1) →
      ∃ a : V → Fin d → ℝ, ∀ j x y, G.Adj x y →
        |dot (v j) (f x y + a x - a y)| ≤ C)
    (hrev : ∀ x y, G.Adj x y → g y x = -g x y) :
    (∑ i, τ i * dot (u i) (g (s i) (t i))) ≤
      C * (1 + L * D) * (γ / (1 - L * e)) := by
  classical
  let B : ℝ := γ / (1 - L * e)
  have hB : 0 < B := div_pos hγ hden
  have hcb (j : J) (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z)
      (hxz : G.Adj x z) : |dot (v j) (g x y + g y z - g x z)| ≤ B := by
    let w := g x y + g y z - g x z
    obtain ⟨k, hk, hmax⟩ := exists_max_image univ (fun k : J => |dot (v k) w|)
      ⟨j, mem_univ _⟩
    obtain ⟨k', hk'⟩ := hcover w
    have hc := hk'.trans (mul_le_mul_of_nonneg_left (hmax k' (mem_univ _)) hL)
    have hshift (k : J) : |dot (v k) w| ≤ γ + e * Real.sqrt (dot w w) := by
      rw [show dot (v k) w = dot (Y k) w + dot (v k - Y k) w by
        rw [dot_sub_left']; ring]
      exact (abs_add_le _ _).trans (add_le_add (hcurl k x y z hxy hyz hxz)
        ((dot_abs_le_mul_sqrt _ _).trans (mul_le_mul_of_nonneg_right (hmean k) (Real.sqrt_nonneg _))))
    have ht := (hshift k).trans (add_le_add_right (mul_le_mul_of_nonneg_left hc he') γ)
    have hp : |dot (v k) w| * (1 - L * e) ≤ γ := by nlinarith only [ht]
    exact (hmax j (mem_univ _)).trans ((le_div_iff₀ hden).mpr hp)
  let f (x y : V) := B⁻¹ • g x y
  have hfrev (x y : V) (hxy : G.Adj x y) : f y x = -f x y := by
    simp only [f, hrev x y hxy, smul_neg]
  have hfcb (j : J) (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z)
      (hxz : G.Adj x z) : |dot (v j) (f x y + f y z - f x z)| ≤ 1 := by
    rw [show f x y + f y z - f x z = B⁻¹ • (g x y + g y z - g x z) by
      simp [f, smul_add, smul_sub], dot_smul', abs_mul, abs_of_nonneg (inv_nonneg.mpr hB.le)]
    exact (mul_le_mul_of_nonneg_left (hcb j x y z hxy hyz hxz) (inv_nonneg.mpr hB.le)).trans_eq
      (inv_mul_cancel₀ hB.ne')
  obtain ⟨a, ha⟩ := hfit f hfrev hfcb
  let b (x : V) := B • a x
  let r (i : I) := g (s i) (t i) + b (s i) - b (t i)
  have hre (i : I) (j : J) : |dot (v j) (r i)| ≤ B * C := by
    have hscale : r i = B • (f (s i) (t i) + a (s i) - a (t i)) := by
      simp [r, b, f, smul_add, smul_sub, smul_smul, hB.ne']
    rw [hscale, dot_smul', abs_mul, abs_of_pos hB]
    exact mul_le_mul_of_nonneg_left (ha j _ _ (he i)) hB.le
  have hrnorm (i : I) : Real.sqrt (dot (r i) (r i)) ≤ L * (B * C) := by
    obtain ⟨j, hj⟩ := hcover (r i)
    exact hj.trans (mul_le_mul_of_nonneg_left (hre i j) hL)
  have hqpair (i : I) : dot (q i) (r i) ≤ B * C := by
    rcases hq i with hi | ⟨j, hj | hj⟩
    · rw [hi]
      simpa [dot] using mul_nonneg hB.le hC
    · rw [hj]
      exact (le_abs_self _).trans (hre i j)
    · rw [hj]
      have hneg : dot (-v j) (r i) = -dot (v j) (r i) := by
        simp only [dot, Pi.neg_apply, neg_mul, sum_neg_distrib]
      rw [hneg]
      exact (neg_le_abs _).trans (hre i j)
  have hpoint (i : I) :
      dot (u i) (r i) ≤ B * C +
        (L * (B * C)) * Real.sqrt (dot (u i - q i) (u i - q i)) := by
    have hshift : dot (u i) (r i) = dot (q i) (r i) + dot (u i - q i) (r i) := by
      rw [dot_sub_left']; ring
    rw [hshift]
    apply add_le_add (hqpair i)
    refine (le_abs_self _).trans ((dot_abs_le_mul_sqrt _ _).trans ?_)
    rw [mul_comm (L * (B * C))]
    exact mul_le_mul_of_nonneg_left (hrnorm i) (Real.sqrt_nonneg _)
  have hsum : (∑ i, τ i * dot (u i) (r i)) = ∑ i, τ i * dot (u i) (g (s i) (t i)) := by
    have hp (i : I) :
        dot (u i) (r i) = dot (u i) (g (s i) (t i)) + dot (u i) (b (s i) - b (t i)) := by
      change dot (u i) (g (s i) (t i) + b (s i) - b (t i)) = _
      rw [dot_linear']
      simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]
      ring
    simp only [hp, mul_add, sum_add_distrib, hbal b, add_zero]
  rw [← hsum]
  calc
    _ ≤ ∑ i, τ i * (B * C +
        (L * (B * C)) * Real.sqrt (dot (u i - q i) (u i - q i))) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hτ i)
    _ = (∑ i, τ i) * (B * C) +
        (L * (B * C)) * (∑ i, τ i * Real.sqrt (dot (u i - q i) (u i - q i))) := by
      simp_rw [mul_add, sum_add_distrib, sum_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    _ ≤ 1 * (B * C) + (L * (B * C)) * D :=
      add_le_add (mul_le_mul_of_nonneg_right htotal (mul_nonneg hB.le hC))
        (mul_le_mul_of_nonneg_left hD' (by positivity))
    _ = _ := by change _ = C * (1 + L * D) * B; ring

end KLLChordalGap
