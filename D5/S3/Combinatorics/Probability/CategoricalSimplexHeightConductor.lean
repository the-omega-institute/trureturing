/- GID: D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor
   mirror-E: none(waiver:integral-simplex-height-conductor)
   anchors: []
   utility: none
   digest: Integer simplex residue representatives, exact height completion and actual categorical grid lift. -/
import D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalSimplexHeightConductor
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- Ambient integer representative obtained by flooring every real ray coefficient. -/
def floorRepresentative (R : ι → Fin (k+1) → ℤ) (z : Fin (k+1) → ℤ)
    (α : ι → ℝ) (c : Fin (k+1)) : ℤ :=
  z c - ∑ i, (⌊α i⌋ : ℤ)*R i c

/-- Exact fundamental-parallelepiped representation for an arbitrary ambient
integer vector, including negative initial ray coefficients. -/
theorem floor_representative_exact (R : ι → Fin (k+1) → ℤ)
    (z : Fin (k+1) → ℤ) (α : ι → ℝ)
    (hα : ∀ c, (z c : ℝ) = ∑ i, α i*(R i c : ℝ)) :
    ∀ c, (floorRepresentative R z α c : ℝ) =
      ∑ i, (α i-(⌊α i⌋ : ℤ))*(R i c : ℝ) := by
  intro c
  unfold floorRepresentative
  push_cast
  rw [hα c, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem fractional_bounds (α : ℝ) :
    0 ≤ α-(⌊α⌋ : ℤ) ∧ α-(⌊α⌋ : ℤ) < 1 := by
  exact ⟨sub_nonneg.mpr (Int.floor_le α), by linarith [Int.lt_floor_add_one α]⟩

/-- In any residue class, an integer ambient vector produces a nonnegative
height representative strictly below the sum of the positive ray heights,
and the represented height differs from the input by a multiple of their divisor. -/
theorem residue_height_representative [Nonempty ι]
    (R : ι → Fin (k+1) → ℤ) (h : ℤ)
    (hd : ∀ i, 0 < R i 0) (hdiv : ∀ i, h ∣ R i 0)
    (z : Fin (k+1) → ℤ) (α : ι → ℝ)
    (hα : ∀ c, (z c : ℝ) = ∑ i, α i*(R i c : ℝ)) :
    ∃ p : Fin (k+1) → ℤ, ∃ β : ι → ℝ,
      (∀ i, 0 ≤ β i ∧ β i < 1) ∧
      (∀ c, (p c : ℝ) = ∑ i, β i*(R i c : ℝ)) ∧
      0 ≤ p 0 ∧ p 0 < ∑ i, R i 0 ∧ h ∣ z 0-p 0 := by
  let p := floorRepresentative R z α
  let β := fun i => α i-(⌊α i⌋ : ℤ)
  have hβ : ∀ i, 0 ≤ β i ∧ β i<1 := fun i => fractional_bounds (α i)
  have hp : ∀ c, (p c : ℝ) = ∑ i, β i*(R i c : ℝ) :=
    floor_representative_exact R z α hα
  refine ⟨p,β,hβ,hp,?_,?_,?_⟩
  · have H : 0 ≤ (p 0 : ℝ) := by
      rw [hp]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hβ i).1 (by exact_mod_cast (hd i).le))
    exact_mod_cast H
  · have H : (p 0 : ℝ) < ∑ i, (R i 0 : ℝ) := by
      rw [hp]
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      have hh : (0 : ℝ) < R i 0 := by exact_mod_cast hd i
      simpa only [one_mul] using mul_lt_mul_of_pos_right (hβ i).2 hh
    exact_mod_cast H
  · dsimp [p, floorRepresentative]
    rw [show z 0 - (z 0 - ∑ i, (⌊α i⌋ : ℤ)*R i 0) =
      ∑ i, (⌊α i⌋ : ℤ)*R i 0 by ring]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hdiv i) _

/-- Exact height completion from a coin threshold on the shared divisor.
The all-negative-coefficient case is handled by the same floor reduction. -/
theorem simplex_height_completion [Nonempty ι]
    (R : ι → Fin (k+1) → ℤ) (h C m : ℤ) (hh : 0 < h)
    (hd : ∀ i, 0 < R i 0) (hdiv : ∀ i, h ∣ R i 0)
    (hspan : ∀ z : Fin (k+1) → ℤ, ∃ α : ι → ℝ,
      ∀ c, (z c : ℝ) = ∑ i, α i*(R i c : ℝ))
    (hcoin : ∀ a : ℤ, h ∣ a → h*C ≤ a →
      ∃ n : ι → ℤ, (∀ i, 0 ≤ n i) ∧ ∑ i, n i*R i 0=a)
    (hm : (∑ i, R i 0)+h*(C-1) ≤ m) :
    ∃ p : Fin (k+1) → ℤ, p 0=m ∧ ∃ β : ι → ℝ,
      (∀ i, 0 ≤ β i) ∧ ∀ c, (p c : ℝ) = ∑ i, β i*(R i c : ℝ) := by
  let z : Fin (k+1) → ℤ := Fin.cons m (fun _ => 0)
  obtain ⟨α,hα⟩ := hspan z
  obtain ⟨p,β,hβ,hp,_,hpSum,hpDiv⟩ :=
    residue_height_representative R h hd hdiv z α hα
  have hdiv' : h ∣ m-p 0 := by simpa [z] using hpDiv
  have hge : h*C ≤ m-p 0 := by
    obtain ⟨a,ha⟩ := hdiv'
    have hstrict : h*(C-1) < m-p 0 := by linarith
    by_contra! hbad
    have haLt : a < C := by
      by_contra! haGe
      have H := mul_le_mul_of_nonneg_left haGe hh.le
      linarith
    have H := mul_le_mul_of_nonneg_left (show a≤C-1 by omega) hh.le
    linarith
  obtain ⟨n,hn,hN⟩ := hcoin (m-p 0) hdiv' hge
  let p' := fun c => p c+∑ i,n i*R i c
  let β' := fun i => β i+(n i : ℝ)
  refine ⟨p',?_,β',?_,?_⟩
  · dsimp [p']; rw [hN]; ring
  · intro i
    exact add_nonneg (hβ i).1 (by exact_mod_cast hn i)
  · intro c
    dsimp [p',β']
    push_cast
    rw [hp, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- A real nonnegative ray combination with integral ambient coordinates at
height m is an exact integer numerator in any common stripe chamber. -/
theorem stripe_grid_of_ray_combination {I : Type*}
    (g : I → Fin k → ℤ) (l : I → ℤ) (R : ι → Fin (k+1) → ℤ)
    (hR : ∀ a, StripeGrid g l (R a 0) (Fin.tail (R a)))
    (p : Fin (k+1) → ℤ) (β : ι → ℝ) (hβ : ∀ a, 0 ≤ β a)
    (hp : ∀ c, (p c : ℝ) = ∑ a, β a*(R a c : ℝ)) :
    StripeGrid g l (p 0) (Fin.tail p) := by
  intro i
  have hdot : ((g i ⬝ᵥ Fin.tail p : ℤ) : ℝ) =
      ∑ a, β a * ((g i ⬝ᵥ Fin.tail (R a) : ℤ) : ℝ) := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Fin.tail]
    simp_rw [hp, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hlow : (p 0 : ℝ)*(l i : ℝ) ≤ ((g i ⬝ᵥ Fin.tail p : ℤ) : ℝ) := by
    rw [hp, hdot, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have h := (hR a i).1
    have hh : (R a 0 : ℝ)*(l i : ℝ) ≤ ((g i ⬝ᵥ Fin.tail (R a) : ℤ) : ℝ) := by
      exact_mod_cast h
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (hβ a)
  have hupp : ((g i ⬝ᵥ Fin.tail p : ℤ) : ℝ) ≤ (p 0 : ℝ)*((l i : ℝ)+1) := by
    rw [hp, hdot, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have h := (hR a i).2
    have hh : ((g i ⬝ᵥ Fin.tail (R a) : ℤ) : ℝ) ≤ (R a 0 : ℝ)*((l i : ℝ)+1) := by
      exact_mod_cast h
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (hβ a)
  exact ⟨by exact_mod_cast hlow, by exact_mod_cast hupp⟩

/-- Exact simplex residue conductor in the integer grid of the actual stripe
chamber, conditional on integral ray heights, ambient spanning and a coin threshold. -/
theorem stripe_grid_simplex_height_bound [Nonempty ι] {I : Type*}
    (g : I → Fin k → ℤ) (l : I → ℤ) (R : ι → Fin (k+1) → ℤ)
    (hR : ∀ a, StripeGrid g l (R a 0) (Fin.tail (R a)))
    (h C m : ℤ) (hh : 0 < h)
    (hd : ∀ i, 0 < R i 0) (hdiv : ∀ i, h ∣ R i 0)
    (hspan : ∀ z : Fin (k+1) → ℤ, ∃ α : ι → ℝ,
      ∀ c, (z c : ℝ) = ∑ i, α i*(R i c : ℝ))
    (hcoin : ∀ a : ℤ, h ∣ a → h*C ≤ a →
      ∃ n : ι → ℤ, (∀ i, 0 ≤ n i) ∧ ∑ i, n i*R i 0=a)
    (hm : (∑ i, R i 0)+h*(C-1) ≤ m) :
    ∃ q : Fin k → ℤ, StripeGrid g l m q := by
  obtain ⟨p,hp,β,hβ,hrep⟩ := simplex_height_completion R h C m hh hd hdiv hspan hcoin hm
  exact ⟨Fin.tail p, hp ▸ stripe_grid_of_ray_combination g l R hR p β hβ hrep⟩

/-- A nonsingular square panel of integral lifted rays really does span every
integer ambient vector over the reals; no separate basis hypothesis is needed. -/
theorem integer_ray_span_of_det_ne_zero
    (R : Fin (k+1) → Fin (k+1) → ℤ)
    (hdet : (Matrix.of (fun c i => R i c) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det ≠ 0) :
    ∀ z : Fin (k+1) → ℤ, ∃ α : Fin (k+1) → ℝ,
      ∀ c, (z c : ℝ) = ∑ i, α i*(R i c : ℝ) := by
  intro z
  let M : Matrix (Fin (k+1)) (Fin (k+1)) ℤ := Matrix.of (fun c i => R i c)
  let B : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := M.map (Int.castRingHom ℝ)
  have hB : B.det ≠ 0 := by
    have H := (Int.castRingHom ℝ).map_det M
    change (M.det : ℝ)=B.det at H
    rw [← H]
    exact_mod_cast hdet
  let u : Fin (k+1) → ℝ := fun c => (z c : ℝ)
  let α := B⁻¹ *ᵥ u
  have hBu : B *ᵥ α = u := by
    dsimp [α]
    rw [mulVec_mulVec, mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), one_mulVec]
  refine ⟨α,fun c => ?_⟩
  have H := congrFun hBu c
  change (∑ i, (R i c : ℝ)*α i) = (z c : ℝ) at H
  simpa only [mul_comm] using H.symm

/-- Determinant-grid simplex residue conductor for a square independent lifted
ray panel. The coin threshold remains an explicit separate hypothesis. -/
theorem stripe_grid_simplex_height_bound_of_det {I : Type*}
    (g : I → Fin k → ℤ) (l : I → ℤ) (R : Fin (k+1) → Fin (k+1) → ℤ)
    (hR : ∀ a, StripeGrid g l (R a 0) (Fin.tail (R a)))
    (h C m : ℤ) (hh : 0 < h)
    (hd : ∀ i, 0 < R i 0) (hdiv : ∀ i, h ∣ R i 0)
    (hdet : (Matrix.of (fun c i => R i c) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det ≠ 0)
    (hcoin : ∀ a : ℤ, h ∣ a → h*C ≤ a →
      ∃ n : Fin (k+1) → ℤ, (∀ i, 0 ≤ n i) ∧ ∑ i, n i*R i 0=a)
    (hm : (∑ i, R i 0)+h*(C-1) ≤ m) :
    ∃ q : Fin k → ℤ, StripeGrid g l m q :=
  stripe_grid_simplex_height_bound g l R hR h C m hh hd hdiv
    (integer_ray_span_of_det_ne_zero R hdet) hcoin hm

/-- Compose the determinant-grid simplex certificate with the earlier actual
categorical facet lift, obtaining a scaled capped integer table and all literal
marginals. Each ray is certified in the projected stripe carrier. -/
theorem actual_capped_marginal_simplex_lift {I : Type*} [Fintype I] {C : Type*}
    {A : C → Type*} [∀ c, DecidableEq (A c)] (lab : ∀ c, I → A c)
    (g : I → Fin (k+1) → ℤ) (T : Matrix (Fin (k+1)) (Fin (k+1)) ℤ)
    (z₀ l U : I → ℤ) (m b : ℤ) (hm : 0 ≤ m)
    (hlo : ∀ i, 0 ≤ z₀ i+l i) (hhi : ∀ i, z₀ i+l i+1 ≤ U i)
    (hker : ∀ c a v, marginal (lab c) (fun i => g i a) v = 0)
    (R : Fin (k+1) → Fin (k+1) → ℤ)
    (hR : ∀ a, StripeGrid (projected g T) (restrictedLower g T l b) (R a 0) (Fin.tail (R a)))
    (h B : ℤ) (hh : 0 < h) (hd : ∀ i, 0 < R i 0) (hdiv : ∀ i, h ∣ R i 0)
    (hdet : (Matrix.of (fun c i => R i c) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det ≠ 0)
    (hcoin : ∀ a : ℤ, h ∣ a → h*B ≤ a →
      ∃ n : Fin (k+1) → ℤ, (∀ i, 0 ≤ n i) ∧ ∑ i, n i*R i 0=a)
    (hheight : (∑ i, R i 0)+h*(B-1) ≤ m) :
    ∃ z : I → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ m*U i) ∧
      ∀ c v, marginal (lab c) z v=m*marginal (lab c) z₀ v := by
  obtain ⟨q,hq⟩ := stripe_grid_simplex_height_bound_of_det
    (projected g T) (restrictedLower g T l b) R hR h B m hh hd hdiv hdet hcoin hheight
  exact actual_capped_marginal_facet_lift lab g T z₀ l U m b hm hlo hhi hker q hq

/-- The large-determinant arithmetic bound, without division or a real convexity
argument: (h-2)(h W²-2) is the exact endpoint comparison certificate. -/
theorem large_determinant_height_bound (Δ h W j₀ : ℤ) (hh : 2 ≤ h)
    (hW : 2 ≤ W) (hj : 2 ≤ j₀) (hScale : h*W ≤ Δ)
    (hΔ : 2*j₀+2 ≤ Δ) :
    h*(W^2+(j₀-2)*W+1) ≤ (Δ-1)*(Δ-2) := by
  have hpos : 0 ≤ h*W := by positivity
  have hsq : (h*W)^2 ≤ Δ^2 := by
    exact (sq_le_sq₀ hpos (by linarith)).2 hScale
  have hprod : 0 ≤ (h-2)*(h*W^2-2) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ h-2 by linarith) (sq_nonneg W), sq_nonneg (W-2)]
  have hlin := mul_le_mul_of_nonneg_left hScale (show 0≤j₀-2 by linarith)
  have hlast := mul_nonneg (show 0 ≤ Δ by linarith) (show 0 ≤ Δ-(2*j₀+2) by linarith)
  nlinarith

/-- All large determinant stripe grids pass at the sharp numerical threshold
in the h,W≥2 branch, given the normalized coin threshold and independent ray
panel. The arithmetic proof is consumed by the actual integer-grid theorem. -/
theorem stripe_grid_large_determinant_height {I : Type*}
    (g : I → Fin k → ℤ) (l : I → ℤ) (R : Fin (k+1) → Fin (k+1) → ℤ)
    (hR : ∀ a, StripeGrid g l (R a 0) (Fin.tail (R a)))
    (Δ h W j₀ m : ℤ) (hh : 2 ≤ h) (hW : 2 ≤ W) (hj : 2 ≤ j₀)
    (hdim : (k : ℤ) ≤ j₀) (hScale : h*W ≤ Δ) (hΔ : 2*j₀+2 ≤ Δ)
    (hd : ∀ i, 0 < R i 0) (hdiv : ∀ i, h ∣ R i 0) (hcap : ∀ i, R i 0 ≤ h*W)
    (hdet : (Matrix.of (fun c i => R i c) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det ≠ 0)
    (hcoin : ∀ a : ℤ, h ∣ a → h*((W-1)*(W-2)) ≤ a →
      ∃ n : Fin (k+1) → ℤ, (∀ i, 0 ≤ n i) ∧ ∑ i, n i*R i 0=a)
    (hm : (Δ-1)*(Δ-2) ≤ m) :
    ∃ q : Fin k → ℤ, StripeGrid g l m q := by
  have hSum : (∑ i, R i 0) ≤ ((k : ℤ)+1)*(h*W) := by
    calc
      _ ≤ ∑ _i : Fin (k+1), h*W := Finset.sum_le_sum fun i _ => hcap i
      _ = _ := by simp
  have hSum' := hSum.trans (mul_le_mul_of_nonneg_right
    (show (k : ℤ)+1≤j₀+1 by linarith) (show 0≤h*W by positivity))
  have hA := large_determinant_height_bound Δ h W j₀ hh hW hj hScale hΔ
  have hheight : (∑ i, R i 0)+h*((W-1)*(W-2)-1) ≤ m := by
    linarith [show (j₀+1)*(h*W)+h*((W-1)*(W-2)-1)=h*(W^2+(j₀-2)*W+1) by ring]
  exact stripe_grid_simplex_height_bound_of_det g l R hR h ((W-1)*(W-2)) m
    (by linarith) hd hdiv hdet hcoin hheight

/-- Complete large-determinant height comparison, including the coprime
and equal-height branches. Only the normalized coin theorem is supplied;
there is no assumed simplex grid or spanning witness. -/
theorem stripe_grid_large_determinant_all_heights {I : Type*}
    (g : I → Fin k → ℤ) (l : I → ℤ) (R : Fin (k+1) → Fin (k+1) → ℤ)
    (hR : ∀ a, StripeGrid g l (R a 0) (Fin.tail (R a)))
    (Δ h W j₀ m : ℤ) (hh : 1 ≤ h) (hW : 1 ≤ W) (hj : 2 ≤ j₀)
    (hdim : (k : ℤ) ≤ j₀) (hScale : h*W ≤ Δ) (hΔ : 2*j₀+2 ≤ Δ)
    (hd : ∀ i, 0 < R i 0) (hdiv : ∀ i, h ∣ R i 0) (hcap : ∀ i, R i 0 ≤ h*W)
    (hdet : (Matrix.of (fun c i => R i c) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det ≠ 0)
    (hcoin : ∀ a : ℤ, h ∣ a → h*((W-1)*(W-2)) ≤ a →
      ∃ n : Fin (k+1) → ℤ, (∀ i, 0 ≤ n i) ∧ ∑ i, n i*R i 0=a)
    (hm : (Δ-1)*(Δ-2) ≤ m) :
    ∃ q : Fin k → ℤ, StripeGrid g l m q := by
  by_cases h1 : h=1
  · have hWΔ : W≤Δ := by simpa [h1] using hScale
    have hCW : (W-1)*(W-2)≤(Δ-1)*(Δ-2) := by
      by_cases hW1 : W=1
      · rw [hW1]; norm_num; exact mul_nonneg (by linarith) (by linarith)
      · exact mul_le_mul (by linarith) (by linarith) (by omega) (by linarith)
    have hm' : h*((W-1)*(W-2))≤m := by rw [h1, one_mul]; exact hCW.trans hm
    have hdivm : h ∣ m := by rw [h1]; exact one_dvd m
    obtain ⟨n,hn,hN⟩ := hcoin m hdivm hm'
    let p := fun c => ∑ i, n i*R i c
    let β := fun i => (n i : ℝ)
    have hp : ∀ c, (p c : ℝ)=∑ i, β i*(R i c : ℝ) := by intro c; simp [p,β]
    exact ⟨Fin.tail p, hN ▸ stripe_grid_of_ray_combination g l R hR p β
      (fun i => by change 0 ≤ (n i : ℝ); exact_mod_cast hn i) hp⟩
  · by_cases hW1 : W=1
    · have hhΔ : h≤Δ := by simpa [hW1] using hScale
      have hSum : (∑ i, R i 0)≤((k : ℤ)+1)*h := by
        calc
          _ ≤ ∑ _i : Fin (k+1), h := Finset.sum_le_sum fun i _ => by simpa [hW1] using hcap i
          _ = _ := by simp
      have hs := hSum.trans (mul_le_mul_of_nonneg_right
        (show (k : ℤ)+1≤j₀+1 by linarith) (show 0≤h by linarith))
      have hJ := mul_le_mul_of_nonneg_left hhΔ (show 0≤j₀ by linarith)
      have hJΔ := mul_le_mul_of_nonneg_right (show j₀≤Δ-3 by linarith)
        (show 0≤Δ by linarith)
      have hheight : (∑ i, R i 0)+h*((W-1)*(W-2)-1)≤m := by
        rw [hW1]; nlinarith
      exact stripe_grid_simplex_height_bound_of_det g l R hR h ((W-1)*(W-2)) m
        (by linarith) hd hdiv hdet hcoin hheight
    · exact stripe_grid_large_determinant_height g l R hR Δ h W j₀ m
        (by omega) (by omega) hj hdim hScale hΔ hd hdiv hcap hdet hcoin hm

#print axioms residue_height_representative
#print axioms simplex_height_completion
#print axioms stripe_grid_simplex_height_bound_of_det
#print axioms actual_capped_marginal_simplex_lift
#print axioms large_determinant_height_bound
#print axioms stripe_grid_large_determinant_height
#print axioms stripe_grid_large_determinant_all_heights

end D5.S3.Combinatorics.Probability.CategoricalSimplexHeightConductor
