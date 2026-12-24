/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSeventhPrefix
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveSeventhPrefix
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: A third product zero gives a gap in the seventh covariance prefix near the sixth endpoint. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix NormedSpace
open scoped BigOperators InnerProductSpace RealInnerProductSpace

open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum
  (five_by_five_tail_prefix_bounds productInput productInput_inner dot_self_eq_norm_sq
    exists_orthonormal_product_zeros product_input_unit productBilinear
    norm_sq_le_of_diagonal_covariance residual_energy_le five_by_five_sixth_tail_compression_data)

namespace P7PrefixRoute

private theorem contradiction_of_energy_bounds (q a b : ℝ)
    (hThree : a ^ 2 ≤ 3 / 4) (hOp : a ^ 2 ≤ (4 / 3) * q)
    (hResidual : b ^ 2 ≤ (1 - q) / 25) (hUnit : 1 ≤ a + b) : False := by
  have hWeighted :
      (15 / 13 : ℝ) * a ^ 2 + (15 / 2 : ℝ) * b ^ 2 ≤ 2073 / 2080 := by
    by_cases hq : q ≤ 9 / 16
    · linarith only [hOp, hResidual, hq]
    · have hq' : 9 / 16 ≤ q := le_of_lt (lt_of_not_ge hq)
      linarith only [hThree, hResidual, hq']
  have hUnitSq : 1 ≤ (a + b) ^ 2 :=
    by simpa using (sq_le_sq₀ zero_le_one (zero_le_one.trans hUnit)).mpr hUnit
  nlinarith only [hWeighted, hUnitSq, sq_nonneg (2 * a - 13 * b)]

private theorem high_overlap_energy_bound (a c t : ℝ)
    (ha : a ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1 - t ^ 2) (ht : 1 / 2 ≤ t) :
    (a * c) ^ 2 ≤ 3 / 4 := by
  have htSq : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 :=
    (sq_le_sq₀ (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht)).mpr ht
  have hmul := mul_le_mul_of_nonneg_right ha (sq_nonneg c)
  rw [mul_pow]
  nlinarith only [hmul, hc, htSq]

private theorem low_overlap_energy_bound
    (a c₁ c₂ t k X Y : ℝ) (ha : a ^ 2 ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (hk0 : 0 ≤ k) (hk : k ≤ 1 / 3)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hBessel : X + Y ≤ 1)
    (hPlus : (c₁ + c₂) ^ 2 = 2 * (1 + t) * X)
    (hMinus : (c₁ - c₂) ^ 2 = 2 * (1 - t) * Y) :
    a ^ 2 * (c₁ ^ 2 + c₂ ^ 2 - 2 * k * c₁ * c₂) ≤ 3 / 4 := by
  have hPlusWeight : (1 - k) * (1 + t) ≤ 3 / 2 := by
    nlinarith only [ht, hk0, mul_nonneg hk0 ht0]
  have hMinusWeight : (1 + k) * (1 - t) ≤ 3 / 2 := by
    nlinarith only [hk, ht0, mul_nonneg hk0 ht0]
  have hPlusBound := mul_le_mul_of_nonneg_right hPlusWeight hX
  have hMinusBound := mul_le_mul_of_nonneg_right hMinusWeight hY
  have hForm : c₁ ^ 2 + c₂ ^ 2 - 2 * k * c₁ * c₂ ≤ 3 / 2 := by
    have hEq : c₁ ^ 2 + c₂ ^ 2 - 2 * k * c₁ * c₂ =
        (1 - k) * (1 + t) * X + (1 + k) * (1 - t) * Y := by
      calc
        _ = ((1 - k) * (c₁ + c₂) ^ 2 + (1 + k) * (c₁ - c₂) ^ 2) / 2 := by ring
        _ = _ := by rw [hPlus, hMinus]; ring
    linarith only [hEq, hPlusBound, hMinusBound, hBessel]
  calc
    _ ≤ a ^ 2 * (3 / 2) := mul_le_mul_of_nonneg_left hForm (sq_nonneg a)
    _ ≤ _ := by linarith only [ha]

end P7PrefixRoute

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix

open D5.S3.Topology.Antipodal.HopfStiefelLowDimensions
  (product_zero_obstruction_4_5_7)
open scoped Matrix.Norms.L2Operator

private abbrev RealCoordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev V5 := RealCoordinates 5
private abbrev V7 := RealCoordinates 7
private abbrev V25 := EuclideanSpace ℝ (Fin 5 × Fin 5)

private theorem product_zero_in_kernel (B : V5 →ₗ[ℝ] V5 →ₗ[ℝ] V7)
    (f : V5 →ₗ[ℝ] ℝ) :
    ∃ x y, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ f x = 0 ∧ B x y = 0 := by
  have hr := f.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin] at hr
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := f.range.subtype) Subtype.val_injective
  rw [Module.finrank_self] at hle
  obtain ⟨g, hg⟩ := finrank_le_iff_exists_linearMap.mp
    (show Module.finrank ℝ (RealCoordinates 4) ≤ Module.finrank ℝ f.ker by
      rw [finrank_euclideanSpace_fin]
      omega)
  let j := f.ker.subtype.comp g
  have hj : Function.Injective j := Subtype.val_injective.comp hg
  obtain ⟨x, y, hx, hy, hz⟩ := product_zero_obstruction_4_5_7 (B.comp j)
  have hkill : B (j x) y = 0 := hz
  have hfx : f (j x) = 0 := (g x).property
  have hne : j x ≠ 0 := fun h => hx (hj (h.trans j.map_zero.symm))
  refine ⟨normalize (j x), normalize y, norm_normalize hne, norm_normalize hy, ?_, ?_⟩
  · simp [NormedSpace.normalize, hfx]
  · simp [NormedSpace.normalize, hkill]

private theorem inner_sq_le_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u y : E} (hy : ‖y‖ = 1) :
    ⟪u, y⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h := abs_real_inner_le_norm u y
  rw [hy, mul_one] at h
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h

private theorem orthogonal_inner_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v₁ v₂ y : E} (hv₁ : ‖v₁‖ = 1)
    (hv₂ : ‖v₂‖ = 1) (hy : ‖y‖ = 1) (hz : ⟪v₁, y⟫_ℝ = 0) :
    ⟪v₂, y⟫_ℝ ^ 2 ≤ 1 - ⟪v₁, v₂⟫_ℝ ^ 2 := by
  let t := ⟪v₁, v₂⟫_ℝ
  let w := v₂ - t • v₁
  have hw : ‖w‖ ^ 2 = 1 - t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv₂, norm_smul, hv₁, mul_one, Real.norm_eq_abs, sq_abs]
    rw [real_inner_comm v₁ v₂]
    change 1 ^ 2 - t * t - (t * t - t ^ 2) = 1 - t ^ 2
    ring
  have h := inner_sq_le_norm_sq (u := w) hy
  rw [hw] at h
  simpa [w, hz, inner_sub_left, real_inner_smul_left] using h

private theorem two_right_coordinates {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v₁ v₂ y : E} (hv₁ : ‖v₁‖ = 1)
    (hv₂ : ‖v₂‖ = 1) (hy : ‖y‖ = 1) (ht0 : 0 ≤ ⟪v₁, v₂⟫_ℝ)
    (ht : ⟪v₁, v₂⟫_ℝ ≤ 1 / 2) :
    let t := ⟪v₁, v₂⟫_ℝ
    let c₁ := ⟪v₁, y⟫_ℝ
    let c₂ := ⟪v₂, y⟫_ℝ
    ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ X + Y ≤ 1 ∧
      (c₁ + c₂) ^ 2 = 2 * (1 + t) * X ∧ (c₁ - c₂) ^ 2 = 2 * (1 - t) * Y := by
  let t := ⟪v₁, v₂⟫_ℝ
  let s := v₁ + v₂
  let d := v₁ - v₂
  have hs : ‖s‖ ^ 2 = 2 * (1 + t) := by
    rw [norm_add_sq_real, hv₁, hv₂]
    ring
  have hd : ‖d‖ ^ 2 = 2 * (1 - t) := by
    rw [norm_sub_sq_real, hv₁, hv₂]
    ring
  have hs₀ : ‖s‖ ≠ 0 := by
    intro h
    rw [h] at hs
    nlinarith only [hs, ht0]
  have hd₀ : ‖d‖ ≠ 0 := by
    intro h
    rw [h] at hd
    nlinarith only [hd, ht]
  have hsd : ⟪s, d⟫_ℝ = 0 := by
    simp [s, d, inner_add_left, inner_sub_right, hv₁, hv₂, real_inner_comm v₂ v₁]
    ring
  let e : Fin 2 → E := ![normalize s, normalize d]
  have he : Orthonormal ℝ e := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact norm_normalize (norm_ne_zero_iff.mp hs₀)
      · exact norm_normalize (norm_ne_zero_iff.mp hd₀)
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp [e, NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right, hsd]
      · have hds : ⟪d, s⟫_ℝ = 0 := (real_inner_comm s d).trans hsd
        simp [e, NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right, hds]
      · exact (hij rfl).elim
  let X := ⟪normalize s, y⟫_ℝ ^ 2
  let Y := ⟪normalize d, y⟫_ℝ ^ 2
  refine ⟨X, Y, sq_nonneg _, sq_nonneg _, ?_, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, e, Matrix.cons_val_zero,
      Matrix.cons_val_one, hy, one_pow] using he.sum_inner_products_le (s := Finset.univ) y
  · change (⟪v₁, y⟫_ℝ + ⟪v₂, y⟫_ℝ) ^ 2 = 2 * (1 + t) * X
    rw [← inner_add_left, ← hs]
    change ⟪s, y⟫_ℝ ^ 2 = ‖s‖ ^ 2 * X
    simp only [X, NormedSpace.normalize, real_inner_smul_left]
    field_simp
  · change (⟪v₁, y⟫_ℝ - ⟪v₂, y⟫_ℝ) ^ 2 = 2 * (1 - t) * Y
    rw [← inner_sub_left, ← hd]
    change ⟪d, y⟫_ℝ ^ 2 = ‖d‖ ^ 2 * Y
    simp only [Y, NormedSpace.normalize, real_inner_smul_left]
    field_simp

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix

namespace P7PrefixRoute

open scoped Matrix.Norms.L2Operator

private theorem two_vector_compression_rows {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (M : Matrix κ ι ℝ) (e : Fin 2 → EuclideanSpace ℝ ι)
    (he : Orthonormal ℝ e) (heM : ∀ i, ‖M.toEuclideanLin (e i)‖ = 1)
    (z : EuclideanSpace ℝ ι) (hz : ‖z‖ = 1) (hzM : ‖M.toEuclideanLin z‖ = 1)
    (ε : ℝ) (htr : (M * Mᵀ).trace ≤ 2 + ε)
    (t : ℝ) (hop : ‖M‖ ^ 2 ≤ t)
    (hsmall : ‖M.toEuclideanLin (∑ i, ⟪e i, z⟫_ℝ • e i)‖ ^ 2 ≤ 3 / 4)
    : ∃ q a b : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ a ^ 2 ≤ 3 / 4 ∧ a ^ 2 ≤ t * q ∧
      b ^ 2 ≤ ε * (1 - q) ∧ 1 ≤ a + b := by
  let a (i : Fin 2) := ⟪e i, z⟫_ℝ
  let q := ∑ i, a i ^ 2
  let p := ∑ i, a i • e i
  let f := z - p
  have hep (i : Fin 2) : ⟪e i, p⟫_ℝ = a i := he.inner_right_fintype a i
  have hef (i : Fin 2) : ⟪e i, f⟫_ℝ = 0 := by
    rw [show f = z - p by rfl, inner_sub_right, hep, sub_self]
  have hp : ‖p‖ ^ 2 = q := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [p, q, starRingEnd_apply, star_trivial, pow_two] using he.inner_sum a a Finset.univ
  have hpf : ⟪p, f⟫_ℝ = 0 := by
    simp only [p, sum_inner, real_inner_smul_left, hef, mul_zero, Finset.sum_const_zero]
  have hzpf : p + f = z := by simp [f]
  have hf : ‖f‖ ^ 2 = 1 - q := by
    have h := norm_add_sq_real p f
    rw [hzpf, hz, hp, hpf] at h
    linarith
  have hpM : ‖M.toEuclideanLin p‖ ^ 2 ≤ t * q := by
    have h : ‖M.toEuclideanLin p‖ ≤ ‖M‖ * ‖p‖ := M.l2_opNorm_mulVec p
    calc
      _ ≤ (‖M‖ * ‖p‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
      _ = ‖M‖ ^ 2 * q := by rw [mul_pow, hp]
      _ ≤ _ := mul_le_mul_of_nonneg_right hop (hp ▸ sq_nonneg _)
  have hfM : ‖M.toEuclideanLin f‖ ^ 2 ≤ ε * (1 - q) := by
    rw [← hf]
    exact residual_energy_le M e he heM f hef ε (by simpa using htr)
  have hunit : 1 ≤ ‖M.toEuclideanLin p‖ + ‖M.toEuclideanLin f‖ := by
    have h := norm_add_le (M.toEuclideanLin p) (M.toEuclideanLin f)
    rwa [← map_add, hzpf, hzM] at h
  exact ⟨q, _, _, hp ▸ sq_nonneg _, by linarith [hf, sq_nonneg ‖f‖],
    hsmall, hpM, hfM, hunit⟩

end P7PrefixRoute

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix

open scoped Matrix.Norms.L2Operator

private theorem op_energy_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ (Fin 5 × Fin 5) ℝ) (hop : ‖M‖ ^ 2 ≤ 4 / 3) (w : V25) :
    ‖M.toEuclideanLin w‖ ^ 2 ≤ (4 / 3) * ‖w‖ ^ 2 := by
  have h := (sq_le_sq₀ (norm_nonneg (M.toEuclideanLin w))
    (mul_nonneg (norm_nonneg M) (norm_nonneg w))).mpr (M.l2_opNorm_mulVec w)
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right hop (sq_nonneg _))

private theorem third_zero_of_oriented_frame {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : V5 →ₗ[ℝ] V5 →ₗ[ℝ] V7) (M : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hop : ‖M‖ ^ 2 ≤ 4 / 3) (u v : Fin 2 → V5)
    (hu : Orthonormal ℝ u) (hv : ∀ i, ‖v i‖ = 1)
    (ht0 : 0 ≤ ⟪v 0, v 1⟫_ℝ)
    (hunit : ∀ i, ‖M.toEuclideanLin (productInput (u i) (v i))‖ = 1) :
    ∃ x y, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ B x y = 0 ∧
      ‖M.toEuclideanLin (∑ i, ⟪productInput (u i) (v i), productInput x y⟫_ℝ •
        productInput (u i) (v i))‖ ^ 2 ≤ 3 / 4 := by
  let w (i : Fin 2) := productInput (u i) (v i)
  let T := M.toEuclideanLin
  let t := ⟪v 0, v 1⟫_ℝ
  let h := ⟪T (w 0), T (w 1)⟫_ℝ
  have hw (i : Fin 2) : ‖w i‖ = 1 := product_input_unit _ _ (hu.norm_eq_one i) (hv i)
  have hw01 : ⟪w 0, w 1⟫_ℝ = 0 := by
    simp only [w, productInput_inner, hu.inner_eq_zero (show (0 : Fin 2) ≠ 1 by decide), zero_mul]
  have hplus := op_energy_le M hop (w 0 + w 1)
  have hminus := op_energy_le M hop (w 0 - w 1)
  change ‖T (w 0 + w 1)‖ ^ 2 ≤ (4 / 3) * ‖w 0 + w 1‖ ^ 2 at hplus
  change ‖T (w 0 - w 1)‖ ^ 2 ≤ (4 / 3) * ‖w 0 - w 1‖ ^ 2 at hminus
  rw [map_add, norm_add_sq_real, norm_add_sq_real, hw, hw, hunit 0, hunit 1, hw01] at hplus
  rw [map_sub, norm_sub_sq_real, norm_sub_sq_real, hw, hw, hunit 0, hunit 1, hw01] at hminus
  have hh : |h| ≤ 1 / 3 := abs_le.mpr ⟨by linarith only [hminus], by linarith only [hplus]⟩
  have hEnergy (x y : V5) :
      ‖T (∑ i, ⟪w i, productInput x y⟫_ℝ • w i)‖ ^ 2 =
        (⟪u 0, x⟫_ℝ * ⟪v 0, y⟫_ℝ) ^ 2 + (⟪u 1, x⟫_ℝ * ⟪v 1, y⟫_ℝ) ^ 2 +
          2 * (⟪u 0, x⟫_ℝ * ⟪v 0, y⟫_ℝ) * (⟪u 1, x⟫_ℝ * ⟪v 1, y⟫_ℝ) * h := by
    rw [Fin.sum_univ_two, map_add, norm_add_sq_real, map_smul, map_smul]
    have hc (i : Fin 2) : ⟪w i, productInput x y⟫_ℝ =
        ⟪u i, x⟫_ℝ * ⟪v i, y⟫_ℝ := productInput_inner _ _ _ _
    have hT (i : Fin 2) : ‖T (w i)‖ = 1 := hunit i
    simp only [hc, norm_smul, Real.norm_eq_abs, hT, mul_one, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    change _ = _ + _ + _ * ⟪T (w 0), T (w 1)⟫_ℝ
    ring
  by_cases ht : 1 / 2 ≤ t
  · obtain ⟨y, x, hy, hx, hzero, hB⟩ := product_zero_in_kernel B.flip (innerₗ V5 (v 0))
    change ⟪v 0, y⟫_ℝ = 0 at hzero
    refine ⟨x, y, hx, hy, hB, ?_⟩
    change ‖T (∑ i, ⟪w i, productInput x y⟫_ℝ • w i)‖ ^ 2 ≤ _
    rw [hEnergy, hzero]
    simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero]
    refine P7PrefixRoute.high_overlap_energy_bound _ _ t ?_ ?_ ht
    · simpa only [hu.norm_eq_one 1, one_pow] using inner_sq_le_norm_sq (u := u 1) hx
    · exact orthogonal_inner_sq_le (hv 0) (hv 1) hy hzero
  · let σ : ℝ := if 0 ≤ h then -1 else 1
    have hσ : σ ^ 2 = 1 := by
      dsimp only [σ]
      split <;> norm_num
    have hσh : σ * h = -|h| := by
      dsimp only [σ]
      split
      · simp [abs_of_nonneg, *]
      · simp [abs_of_neg (lt_of_not_ge ‹¬ 0 ≤ h›)]
    obtain ⟨x, y, hx, hy, hzero, hB⟩ := product_zero_in_kernel B
      (innerₗ V5 (u 1) - σ • innerₗ V5 (u 0))
    have hu₁ : ⟪u 1, x⟫_ℝ = σ * ⟪u 0, x⟫_ℝ := by
      change ⟪u 1, x⟫_ℝ - σ * ⟪u 0, x⟫_ℝ = 0 at hzero
      exact sub_eq_zero.mp hzero
    have ha : ⟪u 0, x⟫_ℝ ^ 2 ≤ 1 / 2 := by
      have hb := hu.sum_inner_products_le (s := Finset.univ) x
      rw [Fin.sum_univ_two] at hb
      simp only [Real.norm_eq_abs, sq_abs, hx, one_pow, hu₁, mul_pow, hσ, one_mul] at hb
      linarith only [hb]
    obtain ⟨X, Y, hX, hY, hBessel, hPlus, hMinus⟩ :=
      two_right_coordinates (hv 0) (hv 1) hy ht0 (le_of_not_ge ht)
    have hb := P7PrefixRoute.low_overlap_energy_bound _ _ _ t |h| X Y ha ht0
      (le_of_not_ge ht) (abs_nonneg _) hh hX hY hBessel hPlus hMinus
    refine ⟨x, y, hx, hy, hB, ?_⟩
    change ‖T (∑ i, ⟪w i, productInput x y⟫_ℝ • w i)‖ ^ 2 ≤ _
    rw [hEnergy, hu₁]
    calc
      _ = ⟪u 0, x⟫_ℝ ^ 2 * (⟪v 0, y⟫_ℝ ^ 2 + ⟪v 1, y⟫_ℝ ^ 2 +
          2 * (σ * h) * ⟪v 0, y⟫_ℝ * ⟪v 1, y⟫_ℝ) := by
        rw [mul_pow (σ * ⟪u 0, x⟫_ℝ), mul_pow σ, hσ, one_mul]
        ring
      _ ≤ _ := by rw [hσh]; linarith only [hb]

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector normalized_gram_density_iff)
open D5.S3.Topology.Antipodal.HopfStiefelLowDimensions (product_zero_obstruction_4_5_7)
open scoped Matrix.Norms.L2Operator

private theorem tail_rows_of_unit_readouts {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : V5 →ₗ[ℝ] V5 →ₗ[ℝ] V7) (M : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hunit : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → B x y = 0 →
      ‖M.toEuclideanLin (productInput x y)‖ = 1)
    (η : ℝ) (htrace : (M * Mᵀ).trace ≤ 2 + η)
    (t : ℝ) (hop : ‖M‖ ^ 2 ≤ t) (htop : t ≤ 4 / 3) :
    ∃ q a b : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ a ^ 2 ≤ 3 / 4 ∧ a ^ 2 ≤ t * q ∧
      b ^ 2 ≤ η * (1 - q) ∧ 1 ≤ a + b := by
  obtain ⟨u, v, hu, hv, hB⟩ := exists_orthonormal_product_zeros (r := 2)
    product_zero_obstruction_4_5_7 (by decide) B
  obtain ⟨v, hv, hB, ht⟩ : ∃ v : Fin 2 → V5,
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, B (u i) (v i) = 0) ∧ 0 ≤ ⟪v 0, v 1⟫_ℝ := by
    by_cases ht : 0 ≤ ⟪v 0, v 1⟫_ℝ
    · exact ⟨v, hv, hB, ht⟩
    let v' : Fin 2 → V5 := ![v 0, -v 1]
    refine ⟨v', ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hv 0
      · simpa [v'] using hv 1
    · intro i
      fin_cases i
      · exact hB 0
      · simpa [v'] using hB 1
    · simp only [v', Matrix.cons_val_zero, Matrix.cons_val_one, inner_neg_right]
      exact neg_nonneg.mpr (le_of_not_ge ht)
  have hframe (i : Fin 2) : ‖M.toEuclideanLin (productInput (u i) (v i))‖ = 1 :=
    hunit _ _ (hu.norm_eq_one i) (hv i) (hB i)
  obtain ⟨x, y, hx, hy, hBxy, hsmall⟩ := third_zero_of_oriented_frame B M (hop.trans htop) u v hu hv ht hframe
  let w (i : Fin 2) := productInput (u i) (v i)
  have hw : Orthonormal ℝ w := by
    refine ⟨fun i => product_input_unit _ _ (hu.norm_eq_one i) (hv i), ?_⟩
    intro i j hij
    change ⟪productInput (u i) (v i), productInput (u j) (v j)⟫_ℝ = 0
    rw [productInput_inner, hu.inner_eq_zero hij, zero_mul]
  exact P7PrefixRoute.two_vector_compression_rows M w hw hframe (productInput x y)
    (product_input_unit x y hx hy) (hunit x y hx hy hBxy) η htrace t hop hsmall

private theorem compressed_covariance_seven {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hflat : ∀ x y, (A *ᵥ productVector x y) ⬝ᵥ (A *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (e : Fin (Fintype.card κ) ≃ κ) (hk : 7 ≤ Fintype.card κ)
    (d : κ → ℝ) (hCov : A * Aᵀ = diagonal d)
    (ε t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 4 / 3)
    (htr : (∑ i : κ, if (e.symm i).val < 7 then 0 else d i) ≤ 2 + ε)
    (hd : ∀ i, 7 ≤ (e.symm i).val → |d i| ≤ t) :
    ∃ q a b : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ a ^ 2 ≤ 3 / 4 ∧ a ^ 2 ≤ t * q ∧
      b ^ 2 ≤ ε * (1 - q) ∧ 1 ≤ a + b := by
  let j (i : Fin 7) : κ := e (Fin.castLE (by omega) i)
  let B := productBilinear (A.submatrix j id)
  let mask (i : κ) : ℝ := if (e.symm i).val < 7 then 0 else 1
  let M := diagonal mask * A
  have hdiag : M * Mᵀ = diagonal (fun i => if (e.symm i).val < 7 then 0 else d i) := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc _ A,
      ← Matrix.mul_assoc A Aᵀ, hCov, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : (e.symm i).val < 7 <;> simp [mask, h]
  have htrace : (M * Mᵀ).trace ≤ 2 + ε := by
    rwa [hdiag, Matrix.trace_diagonal]
  have hop : ‖M‖ ^ 2 ≤ t := by
    apply norm_sq_le_of_diagonal_covariance M _ _ hdiag ht
    intro i
    split
    · simpa using ht
    · exact hd i (by omega)
  have hunit (x y : RealCoordinates 5) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
      (hB : B x y = 0) : ‖M.toEuclideanLin (productInput x y)‖ = 1 := by
    have hM : M.toEuclideanLin (productInput x y) = A.toEuclideanLin (productInput x y) := by
      apply WithLp.ofLp_injective
      change (diagonal mask * A) *ᵥ productVector x.ofLp y.ofLp
        = A *ᵥ productVector x.ofLp y.ofLp
      rw [← Matrix.mulVec_mulVec]
      funext i
      rw [Matrix.mulVec_diagonal]
      change mask i * (A *ᵥ productVector x.ofLp y.ofLp) i =
        (A *ᵥ productVector x.ofLp y.ofLp) i
      by_cases hi : (e.symm i).val < 7
      · let k : Fin 7 := ⟨(e.symm i).val, hi⟩
        have hj : j k = i := e.apply_symm_apply i
        have hz := congrArg (fun w : RealCoordinates 7 => w.ofLp k) hB
        change (A *ᵥ productVector x.ofLp y.ofLp) (j k) = 0 at hz
        rw [hj] at hz
        rw [hz, mul_zero]
      · simp [mask, hi]
    rw [hM]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← dot_self_eq_norm_sq]
    change (A *ᵥ productVector x.ofLp y.ofLp) ⬝ᵥ
      (A *ᵥ productVector x.ofLp y.ofLp) = (1 : ℝ) ^ 2
    rw [hflat, dot_self_eq_norm_sq, dot_self_eq_norm_sq, hx, hy]
    norm_num
  exact tail_rows_of_unit_readouts B M hunit ε htrace t hop htop

private theorem five_by_five_covariance_seventh_rows {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ (Fin 5 × Fin 5) ℝ) (hC : (G * Gᵀ).IsHermitian)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (hk : 7 ≤ Fintype.card κ)
    (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 4 / 3)
    (hfrom7 : hC.eigenvalues₀ (Fin.castLE hk (Fin.last 6)) ≤ t) :
    let p₇ := ∑ i : Fin 7, hC.eigenvalues₀ (Fin.castLE hk i)
    ∃ q a b : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ a ^ 2 ≤ 3 / 4 ∧ a ^ 2 ≤ t * q ∧
      b ^ 2 ≤ (23 - p₇) * (1 - q) ∧ 1 ≤ a + b := by
  classical
  let e : Fin (Fintype.card κ) ≃ κ := Fintype.equivOfCardEq (Fintype.card_fin _)
  let p₇ := ∑ i : Fin 7, hC.eigenvalues₀ (Fin.castLE hk i)
  let η := 23 - p₇
  change ∃ q a b : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ a ^ 2 ≤ 3 / 4 ∧ a ^ 2 ≤ t * q ∧
    b ^ 2 ≤ η * (1 - q) ∧ 1 ≤ a + b
  let U : Matrix.orthogonalGroup κ ℝ := hC.eigenvectorUnitary
  let A := U.valᵀ * G
  have hU : U.val * U.valᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp U.property
  have hflatA (x y : Fin 5 → ℝ) :
      (A *ᵥ productVector x y) ⬝ᵥ (A *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    dsimp only [A]
    rw [← Matrix.mulVec_mulVec,
      ← Matrix.dotProduct_transpose_mulVec U.valᵀ (G *ᵥ productVector x y),
      Matrix.mulVec_mulVec, Matrix.transpose_transpose, hU, Matrix.one_mulVec, hflat]
  have hCov : A * Aᵀ = diagonal hC.eigenvalues := by
    have hSpectral := hC.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hSpectral
    dsimp only [A]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simpa [Matrix.mul_assoc] using hSpectral
  have htotal : (A * Aᵀ).trace = 25 := by
    have h := ((normalized_gram_density_iff A).mpr hflatA).2.1
    rw [Matrix.trace_smul, smul_eq_mul] at h
    norm_num at h
    rw [Matrix.trace_mul_comm]
    linarith
  have hPSD : (G * Gᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose G
  apply compressed_covariance_seven A hflatA e hk _ hCov η t ht htop
  · let s := Finset.univ.filter (fun i : κ => (e.symm i).val < 7)
    have hhead : (∑ i ∈ s, hC.eigenvalues i) = p₇ := by
      refine Finset.sum_bij (fun i hi => (⟨(e.symm i).val, (Finset.mem_filter.mp hi).2⟩ : Fin 7))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i hi j hj hij
        apply e.symm.injective
        exact Fin.ext (congrArg (fun k : Fin 7 => k.val) hij)
      · intro j _
        refine ⟨e (Fin.castLE (by omega) j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa only [Equiv.symm_apply_apply, Fin.val_castLE] using j.isLt
        · simp
      · intro i _
        rfl
    rw [hCov, Matrix.trace_diagonal] at htotal
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : κ => (e.symm i).val < 7) hC.eigenvalues
    change (∑ i ∈ s, hC.eigenvalues i) + _ = _ at hsplit
    rw [hhead, htotal] at hsplit
    dsimp only [η]
    linarith only [hsplit]
  · intro i hi
    rw [abs_of_nonneg (hPSD.eigenvalues_nonneg i)]
    change hC.eigenvalues₀ (e.symm i) ≤ _
    exact (hC.eigenvalues₀_antitone (show Fin.castLE hk (Fin.last 6) ≤ e.symm i from Nat.le_of_lt hi)).trans hfrom7

private theorem five_by_five_covariance_prefix_seven_conditional {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ (Fin 5 × Fin 5) ℝ) (hC : (G * Gᵀ).IsHermitian)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (hk : 7 ≤ Fintype.card κ) :
    let p₆ := ∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (by omega) i)
    let p₇ := ∑ i : Fin 7, hC.eigenvalues₀ (Fin.castLE hk i)
    65 / 3 ≤ p₆ → p₇ < 574 / 25 := by
  let p₆ := ∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (by omega) i)
  let p₇ := ∑ i : Fin 7, hC.eigenvalues₀ (Fin.castLE hk i)
  change 65 / 3 ≤ p₆ → p₇ < 574 / 25
  intro hp₆
  by_contra! hp₇
  obtain ⟨_, h7⟩ := five_by_five_tail_prefix_bounds G hC hflat hk
  have hfrom7 : hC.eigenvalues₀ (Fin.castLE hk (Fin.last 6)) ≤ 4 / 3 := by
    rw [Fin.sum_univ_castSucc] at h7
    change p₆ + hC.eigenvalues₀ (Fin.castLE hk (Fin.last 6)) ≤ _ at h7
    linarith only [h7, hp₆]
  obtain ⟨q, a, b, _, hq, ha, hb, hres, hunit⟩ :=
    five_by_five_covariance_seventh_rows G hC hflat hk (4 / 3) (by norm_num) le_rfl hfrom7
  have hη : 23 - p₇ ≤ 1 / 25 := by linarith only [hp₇]
  have hres' : b ^ 2 ≤ (1 - q) / 25 := by
    change b ^ 2 ≤ (23 - p₇) * (1 - q) at hres
    linarith only [hres, mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr hq)]
  exact P7PrefixRoute.contradiction_of_energy_bounds q a b ha hb hres' hunit

open scoped MatrixOrder in
theorem raw_flat_five_by_five_prefix_seven_conditional
    (C : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hC : C.PosSemidef)
    (hflat : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    (65 / 3 ≤ ∑ i : Fin 6, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) →
      (∑ i : Fin 7, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) < 574 / 25 := by
  let G := CFC.sqrt C
  have hG : G.PosSemidef := (CFC.sqrt_nonneg C).posSemidef
  have ht : Gᵀ = G := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hs : G * G = C := by simpa only [G, pow_two] using CFC.sq_sqrt C hC.nonneg
  have hrow : G * Gᵀ = C := by rw [ht, hs]
  have hcol : Gᵀ * G = C := by rw [ht, hs]
  have hGflat (x y : Fin 5 → ℝ) :
      (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hcol, hflat]
  have hHerm : (G * Gᵀ).IsHermitian := hrow.symm ▸ hC.isHermitian
  have h := five_by_five_covariance_prefix_seven_conditional G hHerm hGflat (by decide)
  revert h
  generalize (G * Gᵀ) = A at hHerm hrow
  subst A
  exact id

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix

open scoped Matrix.Norms.L2Operator

namespace PrefixSixJoint

/-- Exact rational infeasibility certificate for the coupled sixth and seventh
prefix scalar compression rows. The squared operator cap is t = λ₇. -/
private theorem joint_prefix_rational_certificate (ε η t x y A B q a b : ℝ)
    (_hε : 0 ≤ ε) (hη : 0 ≤ η) (ht : t = 1 + ε - η)
    (hxy : x ^ 2 + y ^ 2 = 1) (hx : x ^ 2 ≤ 1 / 3)
    (hAB : A ^ 2 + B ^ 2 ≤ t) (hB : B ^ 2 ≤ ε)
    (hu : 1 ≤ x * A + y * B)
    (_hq : 0 ≤ q) (_hq1 : q ≤ 1) (ha : a ^ 2 ≤ 3 / 4)
    (haq : a ^ 2 ≤ t * q) (hb : b ^ 2 ≤ η * (1 - q))
    (hv : 1 ≤ a + b) : 3563 / 12500 < ε := by
  by_contra! he
  have hcoords : (22 / 13 : ℝ) * x ^ 2 + (17 / 26 : ℝ) * y ^ 2 ≤ 1 := by
    linarith only [hxy, hx]
  have hsum : 1 ≤ (13 / 22 : ℝ) * A ^ 2 + (26 / 17 : ℝ) * B ^ 2 := by
    nlinarith only [hcoords, hu, sq_nonneg (A - (22 / 13 : ℝ) * x),
      sq_nonneg (B - (17 / 26 : ℝ) * y)]
  have ht0 : (3424387 / 2762500 : ℝ) ≤ t := by
    linarith only [hsum, hAB, hB, he]
  have ht1 : (1 : ℝ) ≤ t := by linarith only [ht0]
  have hηcap : η ≤ 1 + (3563 / 12500 : ℝ) - t := by linarith only [ht, he]
  have hweights : 0 ≤ (15 / 13 : ℝ) * t - (15 / 2 : ℝ) * η := by
    linarith only [ht0, hηcap]
  have huv : 1 ≤ (a + b) ^ 2 := by nlinarith only [hv, sq_nonneg (a + b - 1)]
  have hw : 1 ≤ (15 / 13 : ℝ) * a ^ 2 + (15 / 2 : ℝ) * b ^ 2 := by
    nlinarith only [huv, sq_nonneg (2 * a - 13 * b)]
  have hweighted : t ≤ (15 / 13 : ℝ) * (3 / 4) * t + (15 / 2 : ℝ) * η * (t - 3 / 4) := by
    have hnonneg : 0 ≤ t := by linarith only [ht1]
    have hwt := mul_le_mul_of_nonneg_right hw hnonneg
    have hbt := mul_le_mul_of_nonneg_right hb hnonneg
    by_cases hsplit : t * q ≤ 3 / 4
    · have hat := mul_le_mul_of_nonneg_right haq hnonneg
      have hprod := mul_nonneg (sub_nonneg.mpr hsplit) hweights
      nlinarith only [hwt, hbt, hat, hprod]
    · have hat := mul_le_mul_of_nonneg_right ha hnonneg
      have hprod := mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hsplit))) hη
      nlinarith only [hwt, hbt, hat, hprod]
  let l : ℝ := 3424387 / 2762500
  let D : ℝ := 1 + 3563 / 12500
  let K : ℝ := (D - l) * (1 - (3 / 4) / l)
  have hl : l ≤ t := ht0
  have hD : η ≤ D - t := hηcap
  have hprod := mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ t - (3 / 4) * D / l by dsimp [D, l]; linarith only [ht1])
  have hbound : (D - t) * (t - 3 / 4) ≤ K * t := by
    dsimp [D, l, K] at hprod ⊢
    norm_num at hprod ⊢
    nlinarith only [hprod]
  have hc := mul_le_mul_of_nonneg_right hD (show 0 ≤ t - 3 / 4 by linarith only [ht1])
  have hstrict : (15 / 13 : ℝ) * (3 / 4) + (15 / 2 : ℝ) * K < 1 := by
    norm_num [K, D, l]
  have hfinal := mul_lt_mul_of_pos_right hstrict (show 0 < t by linarith only [ht1])
  nlinarith only [hweighted, hc, hbound, hfinal]

/-- Orthogonal decomposition of the adjoint tail output. The residual estimate
is the existing residual_energy_le lemma applied to an arbitrary orthogonal vector. -/
private theorem dual_energy {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (M : Matrix κ ι ℝ) (e : Fin 3 → EuclideanSpace ℝ ι)
    (he : Orthonormal ℝ e) (z : EuclideanSpace ℝ ι)
    (hz : ‖z‖ = 1) (hzM : ‖M.toEuclideanLin z‖ = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (hres : ∀ f : EuclideanSpace ℝ ι, (∀ i, ⟪e i, f⟫_ℝ = 0) →
      ‖M.toEuclideanLin f‖ ^ 2 ≤ ε * ‖f‖ ^ 2)
    (t : ℝ) (hop : ‖M‖ ^ 2 ≤ t)
    (hq : (∑ i, ⟪e i, z⟫_ℝ ^ 2) ≤ 1 / 3) :
    ∃ x y A B : ℝ, x ^ 2 + y ^ 2 = 1 ∧ x ^ 2 ≤ 1 / 3 ∧
      A ^ 2 + B ^ 2 ≤ t ∧ B ^ 2 ≤ ε ∧
      1 ≤ x * A + y * B := by
  let P (v : EuclideanSpace ℝ ι) := ∑ i, ⟪e i, v⟫_ℝ • e i
  have hP (v : EuclideanSpace ℝ ι) (i : Fin 3) :
      ⟪e i, P v⟫_ℝ = ⟪e i, v⟫_ℝ := he.inner_right_fintype _ i
  have hperp (v : EuclideanSpace ℝ ι) (i : Fin 3) :
      ⟪e i, v - P v⟫_ℝ = 0 := by rw [inner_sub_right, hP, sub_self]
  have horth (u v : EuclideanSpace ℝ ι) : ⟪P u, v - P v⟫_ℝ = 0 := by
    simp only [P, sum_inner, real_inner_smul_left, hperp, mul_zero, Finset.sum_const_zero]
  have hnorm (v : EuclideanSpace ℝ ι) :
      ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h := norm_add_sq_real (P v) (v - P v)
    rw [horth, show P v + (v - P v) = v by abel] at h
    linarith only [h]
  have hproj : ‖P z‖ ^ 2 = ∑ i, ⟪e i, z⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [P, starRingEnd_apply, star_trivial, pow_two] using
      he.inner_sum (fun i => ⟪e i, z⟫_ℝ) (fun i => ⟪e i, z⟫_ℝ) Finset.univ
  let w := Mᵀ.toEuclideanLin (M.toEuclideanLin z)
  have hadj (v : EuclideanSpace ℝ ι) : ⟪v, w⟫_ℝ = ⟪M.toEuclideanLin v, M.toEuclideanLin z⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    change (Mᵀ *ᵥ (M *ᵥ z.ofLp)) ⬝ᵥ v.ofLp = (M *ᵥ z.ofLp) ⬝ᵥ (M *ᵥ v.ofLp)
    rw [dotProduct_comm (Mᵀ *ᵥ (M *ᵥ z.ofLp)), Matrix.dotProduct_transpose_mulVec]
  have hw : ‖w‖ ^ 2 ≤ t := by
    have h := Mᵀ.l2_opNorm_mulVec (M.toEuclideanLin z)
    have htranspose : ‖Mᵀ‖ = ‖M‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using M.l2_opNorm_conjTranspose
    rw [hzM, mul_one, htranspose] at h
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h).trans hop
  let f := w - P w
  have hfw : ⟪f, w⟫_ℝ = ‖f‖ ^ 2 := by
    have h := horth w w
    rw [real_inner_comm] at h
    calc
      _ = ⟪f, P w + f⟫_ℝ := by rw [show P w + f = w by simp [f]]
      _ = ‖f‖ ^ 2 := by rw [inner_add_right, h, zero_add, real_inner_self_eq_norm_sq]
  have hB : ‖f‖ ^ 2 ≤ ε := by
    have hn := hres f (hperp w)
    have hi := abs_real_inner_le_norm (M.toEuclideanLin f) (M.toEuclideanLin z)
    rw [← hadj, hfw, abs_of_nonneg (sq_nonneg _), hzM, mul_one] at hi
    have hsq := (sq_le_sq₀ (sq_nonneg ‖f‖) (norm_nonneg _)).mpr hi
    by_cases hf : f = 0
    · simpa [hf] using hε
    · have hpos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
      by_contra! hbad
      have hmul := mul_pos hpos (sub_pos.mpr hbad)
      nlinarith only [hmul, hn, hsq]
  refine ⟨‖P z‖, ‖z - P z‖, ‖P w‖, ‖f‖, ?_, hproj.symm ▸ hq, ?_, hB, ?_⟩
  · rw [hnorm, hz, one_pow]
  · exact (hnorm w).trans_le hw
  · have hzinner : ⟪z, w⟫_ℝ = 1 := by rw [hadj, real_inner_self_eq_norm_sq, hzM, one_pow]
    have hsplit : ⟪z, w⟫_ℝ = ⟪P z, P w⟫_ℝ + ⟪z - P z, f⟫_ℝ := by
      nth_rw 1 [show z = P z + (z - P z) by abel, show w = P w + f by simp [f]]
      rw [inner_add_left, inner_add_right, inner_add_right, horth]
      have h := horth w z
      rw [real_inner_comm] at h
      rw [h]
      ring
    have h₁ := real_inner_le_norm (P z) (P w)
    have h₂ := real_inner_le_norm (z - P z) f
    linarith only [hzinner, hsplit, h₁, h₂]

end PrefixSixJoint
namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open scoped Matrix.Norms.L2Operator

private theorem five_by_five_prefix_six_rational {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ (Fin 5 × Fin 5) ℝ) (hC : (G * Gᵀ).IsHermitian)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (hk : 7 ≤ Fintype.card κ) :
    let p₆ := ∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (by omega) i)
    p₆ < 271437 / 12500 := by
  classical
  let p₆ := ∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (by omega) i)
  let p₇ := ∑ i : Fin 7, hC.eigenvalues₀ (Fin.castLE hk i)
  let ε := 22 - p₆
  let η := 23 - p₇
  let t := hC.eigenvalues₀ (Fin.castLE hk (Fin.last 6))
  change p₆ < 271437 / 12500
  by_contra! hbound
  obtain ⟨h6, h7⟩ := five_by_five_tail_prefix_bounds G hC hflat hk
  have hε : 0 ≤ ε := sub_nonneg.mpr h6
  have hη : 0 ≤ η := sub_nonneg.mpr h7
  have ht : t = 1 + ε - η := by
    have hsplit : p₇ = p₆ + t := by
      dsimp only [p₇, p₆, t]
      rw [Fin.sum_univ_castSucc]
      rfl
    dsimp [ε, η]
    linarith only [hsplit]
  have hPSD : (G * Gᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose G
  let e : Fin (Fintype.card κ) ≃ κ := Fintype.equivOfCardEq (Fintype.card_fin _)
  have ht0 : 0 ≤ t := by
    simpa only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply, t, e]
      using hPSD.eigenvalues_nonneg (e (Fin.castLE hk (Fin.last 6)))
  have htcap : t ≤ 4 / 3 := by
    dsimp [ε] at ht
    linarith only [ht, hη, hbound]
  obtain ⟨M, w, z, hw, hz, hwM, hzM, htrace, hop, hproj⟩ :=
    five_by_five_sixth_tail_compression_data G hC hflat hk t ht0 le_rfl
  have hres (f : EuclideanSpace ℝ (Fin 5 × Fin 5)) (hf : ∀ i, ⟪w i, f⟫_ℝ = 0) :
      ‖M.toEuclideanLin f‖ ^ 2 ≤ ε * ‖f‖ ^ 2 :=
    residual_energy_le M w hw hwM f hf ε (by simpa using htrace)
  obtain ⟨x, y, A, B, hxy, hx, hAB, hB, hu⟩ :=
    PrefixSixJoint.dual_energy M w hw z hz hzM ε hε hres t hop hproj
  obtain ⟨q, a, b, hq, hq1, ha, haq, hb, hv⟩ :=
    five_by_five_covariance_seventh_rows G hC hflat hk t ht0 htcap le_rfl
  have hgap := PrefixSixJoint.joint_prefix_rational_certificate ε η t x y A B q a b hε hη ht
    hxy hx hAB hB hu hq hq1 ha haq hb hv
  dsimp [ε] at hgap
  linarith only [hgap, hbound]

open scoped MatrixOrder in
/-- A strict rational upper bound on the sixth descending eigenvalue prefix. -/
theorem raw_flat_five_by_five_prefix_six_rational
    (C : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hC : C.PosSemidef)
    (hflat : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    (∑ i : Fin 6, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) < 271437 / 12500 := by
  let G := CFC.sqrt C
  have hG : G.PosSemidef := (CFC.sqrt_nonneg C).posSemidef
  have ht : Gᵀ = G := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hs : G * G = C := by simpa only [G, pow_two] using CFC.sq_sqrt C hC.nonneg
  have hrow : G * Gᵀ = C := by rw [ht, hs]
  have hcol : Gᵀ * G = C := by rw [ht, hs]
  have hGflat (x y : Fin 5 → ℝ) :
      (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hcol, hflat]
  have hHerm : (G * Gᵀ).IsHermitian := hrow.symm ▸ hC.isHermitian
  have h := five_by_five_prefix_six_rational G hHerm hGflat (by decide)
  revert h
  generalize (G * Gᵀ) = A at hHerm hrow
  subst A
  exact id

open scoped MatrixOrder in
/-- The improved sixth descending eigenvalue prefix for the raw real Gram. -/
theorem raw_flat_five_by_five_prefix_six_joint
    (C : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hC : C.PosSemidef)
    (hflat : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    (∑ i : Fin 6, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) ≤
      (1001 + 60 * Real.sqrt 2) / 50 := by
  have hs : (707 : ℝ) / 500 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith only [raw_flat_five_by_five_prefix_six_rational C hC hflat, hs]

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSeventhPrefix
