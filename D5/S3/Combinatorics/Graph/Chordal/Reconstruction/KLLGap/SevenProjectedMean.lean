/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenProjectedMean
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An invertible linear image of the exact frame lies close to the cluster means. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.FrameAlignment
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenMeanBounds
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFrame

/-! # Projection of the dimension-seven cluster means -/

namespace KLLChordalGap

open Matrix Finset
open scoped BigOperators

/-- Changing coordinates by an invertible linear map preserves the constants
in a fit defined by finitely many evaluations. -/
theorem frame_fit_mulVec {d : ℕ} {V J : Type*} {G : SimpleGraph V}
    (L : Matrix (Fin d) (Fin d) ℝ) (v : J → Fin d → ℝ)
    (hsur : Function.Surjective Lᵀ.mulVec) (C : ℝ)
    (hfit : ∀ f : V → V → Fin d → ℝ,
      (∀ x y, G.Adj x y → f y x = -f x y) →
      (∀ j x y z, G.Adj x y → G.Adj y z → G.Adj x z →
        |dot (v j) (f x y + f y z - f x z)| ≤ 1) →
      ∃ a : V → Fin d → ℝ, ∀ j x y, G.Adj x y →
        |dot (v j) (f x y + a x - a y)| ≤ C)
    (g : V → V → Fin d → ℝ)
    (hrev : ∀ x y, G.Adj x y → g y x = -g x y)
    (hcurl : ∀ j x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      |dot (L *ᵥ v j) (g x y + g y z - g x z)| ≤ 1) :
    ∃ b : V → Fin d → ℝ, ∀ j x y, G.Adj x y →
      |dot (L *ᵥ v j) (g x y + b x - b y)| ≤ C := by
  let T := Lᵀ.mulVecLin
  have hpair (j : J) (x : Fin d → ℝ) : dot (v j) (T x) = dot (L *ᵥ v j) x := by
    change dotProduct (v j) (Lᵀ *ᵥ x) = dotProduct (L *ᵥ v j) x
    rw [dotProduct_transpose_mulVec, dotProduct_comm x]
  obtain ⟨a, ha⟩ := hfit (fun x y => T (g x y))
    (fun x y hxy => by rw [hrev x y hxy, map_neg])
    (fun j x y z hxy hyz hxz => by
      rw [← map_add, ← map_sub, hpair]
      exact hcurl j x y z hxy hyz hxz)
  choose b hb using fun x => hsur (a x)
  refine ⟨b, fun j x y hxy => ?_⟩
  rw [← hpair, map_sub, map_add]
  change |dot (v j) (T (g x y) + Lᵀ *ᵥ b x - Lᵀ *ᵥ b y)| ≤ C
  rw [hb, hb]
  exact ha j x y hxy

/-- The projected centroids retain the frame's norm up to a change of coordinates
and have explicit squared approximation bounds. -/
theorem seven_projected_mean_bound {I : Type*} [Fintype I]
    (x : I → Fin 7 → ℝ) (τ : I → ℝ) (w : Fin 28 → I → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1) (hτ : ∀ i, 0 ≤ τ i)
    (hw : ∀ a i, 0 ≤ w a i) (htotal : ∀ i, (∑ a, w a i) ≤ τ i)
    (hmin : ∀ a, (71/2000 : ℝ) ≤ ∑ i, w a i)
    (hmax : ∀ a, (∑ i, w a i) ≤ 73/2000)
    (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ a, dot (v a) (v a) = 1)
    (hoff : ∀ a b, a ≠ b → |dot (v a) (v b)| = 1/3)
    (htight : ∀ i j, (∑ a, v a i * v a j) = if i = j then 4 else 0)
    (Q : I → I → ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (hpair : ∀ a b i j, 0 < w a i → 0 < w b j →
      (86/100 : ℝ) * (dot (x i) (x j) - dot (v a) (v b))^2 ≤ Q i j)
    (hvar : ∀ a i j, 0 < w a i → 0 < w a j →
      (94/100 : ℝ) * (1 - dot (x i) (x j)) ≤ Q i j)
    {b : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hE : ∑ i, ∑ j, τ i * τ j * Q i j ≤ b^2 / ((699/100 : ℝ)*4800^2)) :
    let Y := fun a => frameMean (fun i => w a i / (∑ j, w a j)) x
    ∃ L : Matrix (Fin 7) (Fin 7) ℝ,
      let Z := fun a => L *ᵥ v a
      Function.Surjective Lᵀ.mulVec ∧
      (∀ y : Fin 7 → ℝ, ∃ a, Real.sqrt (dot y y) ≤ (7/4 : ℝ) * |dot (Z a) y|) ∧
      (∀ a, Real.sqrt (dot (Y a-Z a) (Y a-Z a)) ≤ (17/20000 : ℝ)*b) ∧
      (∑ a, ∑ i, w a i * dot (x i-Z a) (x i-Z a)) ≤ ((12/25000 : ℝ)*b)^2 := by
  classical
  dsimp only
  let Y (a : Fin 28) := frameMean (fun i => w a i / (∑ j, w a j)) x
  let U : Matrix (Fin 7) (Fin 28) ℝ := of fun i a => Y a i
  let V : Matrix (Fin 7) (Fin 28) ℝ := of fun i a => v a i
  let L : Matrix (Fin 7) (Fin 7) ℝ := (4 : ℝ)⁻¹ • (U * Vᵀ)
  let Z (a : Fin 28) := L *ᵥ v a
  have hV : V * Vᵀ = (4 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
    ext i j
    change (∑ a, v a i * v a j) = _
    rw [htight]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hG := seven_mean_gram_bound x τ w hτ hw htotal hmin (fun a b => dot (v a) (v b)) Q hQ hpair
  dsimp only at hG
  change (86/100 : ℝ)*(71/2000)^2 * (∑ i, ∑ j, ((Uᵀ*U-Vᵀ*V) i j)^2) ≤ _ at hG
  have hG' : (∑ i, ∑ j, ((Uᵀ*U-Vᵀ*V) i j)^2) ≤ ((3/1250 : ℝ)*b)^2 := by
    nlinarith only [hG, hE, sq_nonneg b]
  have hB : (99/100 : ℝ)^2 ≤ 1 - (3/1250 : ℝ)*b/4 := by linarith only [hb₁]
  obtain ⟨hsur, hlen⟩ := frame_alignment_lower U V (T := 4) (g := (3/1250 : ℝ)*b)
    (m := 99/100) (by norm_num) (by positivity) (by norm_num) hB hV hG'
  have hY := frame_projection_error U V (T := 4) (by norm_num) hV
  dsimp only at hY
  have hYZ : (∑ a, dot (Y a-Z a) (Y a-Z a)) ≤ ((17/20000 : ℝ)*b)^2 := by
    have he : (∑ i, ∑ j, ((U - L*V) i j)^2) =
        ∑ a, dot (Y a-Z a) (Y a-Z a) := by
      rw [sum_comm]
      simp only [dot, pow_two, Pi.sub_apply]
      rfl
    change (∑ i, ∑ j, ((U - L*V) i j)^2) ≤ _ at hY
    rw [he] at hY
    nlinarith only [hY, hG', sq_nonneg b]
  refine ⟨L, hsur, ?_, ?_, ?_⟩
  · intro y
    have hly : (99/100 : ℝ) * Real.sqrt (dot y y) ≤
        Real.sqrt (dot (Lᵀ *ᵥ y) (Lᵀ *ᵥ y)) := hlen y
    obtain ⟨a, ha⟩ := seven_exact_frame_cover v hv hoff htight (Lᵀ *ᵥ y)
    have he : dot (v a) (Lᵀ *ᵥ y) = dot (Z a) y := by
      change dotProduct (v a) (Lᵀ *ᵥ y) = dotProduct (L *ᵥ v a) y
      rw [dotProduct_transpose_mulVec, dotProduct_comm y]
    rw [he] at ha
    have hsqrt : Real.sqrt 3 ≤ (99/100 : ℝ) * (7/4) := by
      rw [Real.sqrt_le_iff]
      norm_num
    have h := mul_le_mul_of_nonneg_right hsqrt (abs_nonneg (dot (Z a) y))
    exact ⟨a, by linarith only [hly.trans (ha.trans h)]⟩
  · intro a
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    exact (single_le_sum (fun a _ => show 0 ≤ dot (Y a-Z a) (Y a-Z a) from
      sum_nonneg fun i _ => mul_self_nonneg _) (mem_univ a)).trans hYZ
  · have h := seven_mean_distance_bound x τ w hx hτ hw htotal hmin hmax Z Q hQ hvar
    dsimp only at h
    change (∑ a, ∑ i, w a i * dot (x i-Z a) (x i-Z a)) ≤
      (∑ i, ∑ j, τ i * τ j * Q i j) / ((94/100 : ℝ)*(71/2000)) +
      (73/2000 : ℝ) * (∑ a, dot (Y a-Z a) (Y a-Z a)) at h
    change (∑ a, ∑ i, w a i * dot (x i-Z a) (x i-Z a)) ≤ _
    apply h.trans
    have hE' := div_le_div_of_nonneg_right hE (by norm_num : 0 ≤ (94/100:ℝ)*(71/2000))
    have hYZ' := mul_le_mul_of_nonneg_left hYZ (by norm_num : 0 ≤ (73/2000 : ℝ))
    apply (add_le_add hE' hYZ').trans
    norm_num
    nlinarith only [sq_nonneg b]

end KLLChordalGap
