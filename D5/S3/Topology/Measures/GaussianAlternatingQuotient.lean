/- GID: D5/S3/Topology/Measures/GaussianAlternatingQuotient
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/GaussianAlternatingQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Expected joint energy quotient of Gaussian alternating bilinear maps. -/

import D5.S3.Topology.Measures.NormalizedGaussianFourthMoment

/-! The normalized fourth moment integrates the homogeneous quotient for
alternating bilinear maps under independent equal-scale Gaussian sampling. -/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace D5.S3.Topology.Measures.GaussianAlternatingQuotient

open NormalizedGaussianFourthMoment

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {ρ ι V W : Type*} [Fintype ρ] [Fintype ι] [Nonempty ρ] [Nonempty ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Gaussian matrix-block assembly in an orthonormal basis of the source space. -/
def assemble (b : OrthonormalBasis ι ℝ V) (z : EuclideanSpace ℝ (ρ × ι)) (r : ρ) : V :=
  ∑ i, z (r,i) • b i

/-- Sum of ordered alternating-map squared norms divided by squared total input energy. -/
def quotient (b : OrthonormalBasis ι ℝ V) (T : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (z : EuclideanSpace ℝ (ρ × ι)) : ℝ :=
  (∑ r, ∑ s, ‖T (assemble b z r) (assemble b z s)‖^2) /
    (∑ r, ‖assemble b z r‖^2)^2

omit [Fintype ρ] [Nonempty ρ] [Nonempty ι] in
private theorem assemble_smul (b : OrthonormalBasis ι ℝ V)
    (c : ℝ) (z : EuclideanSpace ℝ (ρ × ι)) (r : ρ) :
    assemble b (c • z) r = c • assemble b z r := by
  simp [assemble, Finset.smul_sum, smul_smul]

omit [Nonempty ρ] [Nonempty ι] in
private theorem sum_input_energy (b : OrthonormalBasis ι ℝ V)
    (z : EuclideanSpace ℝ (ρ × ι)) :
    ∑ r, ‖assemble b z r‖^2 = ‖z‖^2 := by
  classical
  have h (r : ρ) (i : ι) : ⟪b i, assemble b z r⟫ = z (r,i) := by
    simp [assemble, inner_sum, real_inner_smul_right, b.inner_eq_ite]
  simp_rw [← b.sum_sq_inner_right (assemble b z _), h, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type]

omit [Nonempty ρ] [Nonempty ι] in
private theorem normalized_quotient (b : OrthonormalBasis ι ℝ V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] W) (z : EuclideanSpace ℝ (ρ × ι)) :
    quotient b T z = ∑ r, ∑ s, ‖T (assemble b (direction z) r)
      (assemble b (direction z) s)‖^2 := by
  rw [quotient, sum_input_energy]
  simp_rw [direction, assemble_smul, map_smul, LinearMap.smul_apply, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  have he (r s : ρ) :
      (‖z‖⁻¹ * (‖z‖⁻¹ * ‖T (assemble b z r) (assemble b z s)‖))^2 =
        ‖T (assemble b z r) (assemble b z s)‖^2 / (‖z‖^2)^2 := by
    ring
  simp_rw [he, Finset.sum_div]

omit [Nonempty ρ] [Nonempty ι] in
private theorem quotient_scale (b : OrthonormalBasis ι ℝ V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] W) (z : EuclideanSpace ℝ (ρ × ι))
    {c : ℝ} (hc : 0 < c) :
    quotient b T (c • z) = quotient b T z := by
  have h : direction (c • z) = direction z := by
    by_cases hz : z = 0
    · simp [hz, direction]
    · simp only [direction, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
      congr 1
      field_simp [hc.ne', norm_ne_zero_iff.mpr hz]
  rw [normalized_quotient, normalized_quotient, h]

omit [Fintype ρ] [Nonempty ρ] [Nonempty ι] in
private theorem map_assembly (b : OrthonormalBasis ι ℝ V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] W) (z : EuclideanSpace ℝ (ρ × ι)) (r s : ρ) :
    T (assemble b z r) (assemble b z s) =
      ∑ i, ∑ j, (z (r,i) * z (s,j)) • T (b i) (b j) := by
  simp [assemble, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [mul_comm]

omit [Fintype ρ] [Nonempty ρ] [Nonempty ι] in
private theorem energy_expand (b : OrthonormalBasis ι ℝ V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] W) (z : EuclideanSpace ℝ (ρ × ι)) (r s : ρ) :
    ‖T (assemble b z r) (assemble b z s)‖^2 =
      ∑ i, ∑ j, ∑ k, ∑ l, (z (r,i) * z (s,j) * z (r,k) * z (s,l)) *
        ⟪T (b i) (b j), T (b k) (b l)⟫ := by
  rw [← real_inner_self_eq_norm_sq, map_assembly]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [real_inner_comm (T (b k) (b l)) (T (b i) (b j))]
  ring

omit [Nonempty ρ] [Nonempty ι] in
private theorem integrable_energy (b : OrthonormalBasis ι ℝ V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] W) (r s : ρ) :
    Integrable (fun z : EuclideanSpace ℝ (ρ × ι) =>
      ‖T (assemble b (direction z) r) (assemble b (direction z) s)‖^2) (stdGaussian _) := by
  classical
  simp_rw [energy_expand]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  apply integrable_finsetSum
  intro k _
  apply integrable_finsetSum
  intro l _
  simpa only [EuclideanSpace.basisFun_inner] using
    (integrable_four (EuclideanSpace.basisFun (ρ × ι) ℝ (r,i))
      (EuclideanSpace.basisFun (ρ × ι) ℝ (s,j))
      (EuclideanSpace.basisFun (ρ × ι) ℝ (r,k))
      (EuclideanSpace.basisFun (ρ × ι) ℝ (s,l))).mul_const ⟪T (b i) (b j), T (b k) (b l)⟫

private theorem pair_expectation (b : OrthonormalBasis ι ℝ V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] W) (r s : ρ) (hrs : r ≠ s) :
    (∫ z : EuclideanSpace ℝ (ρ × ι),
      ‖T (assemble b (direction z) r) (assemble b (direction z) s)‖^2 ∂stdGaussian _) =
      (∑ i, ∑ j, ‖T (b i) (b j)‖^2) /
        ((Fintype.card (ρ × ι) : ℝ) * (Fintype.card (ρ × ι) + 2)) := by
  classical
  let N : ℝ := Fintype.card (ρ × ι)
  let e := EuclideanSpace.basisFun (ρ × ι) ℝ
  have hI (i j k l : ι) : Integrable (fun z : EuclideanSpace ℝ (ρ × ι) =>
      ((direction z) (r,i) * (direction z) (s,j) * (direction z) (r,k) *
        (direction z) (s,l)) * ⟪T (b i) (b j), T (b k) (b l)⟫) (stdGaussian _) := by
    simpa only [e, EuclideanSpace.basisFun_inner] using
      (integrable_four (e (r,i)) (e (s,j)) (e (r,k)) (e (s,l))).mul_const
        ⟪T (b i) (b j), T (b k) (b l)⟫
  have hm (i j k l : ι) :
      (∫ z : EuclideanSpace ℝ (ρ × ι), ((direction z) (r,i) * (direction z) (s,j) *
        (direction z) (r,k) * (direction z) (s,l)) *
          ⟪T (b i) (b j), T (b k) (b l)⟫ ∂stdGaussian _) =
      (if i = k ∧ j = l then 1 else 0) / (N*(N+2)) *
          ⟪T (b i) (b j), T (b k) (b l)⟫ := by
    rw [integral_mul_const]
    congr 1
    have h := fourth_orthonormal e (r,i) (s,j) (r,k) (s,l)
    simp only [fourth, e, EuclideanSpace.basisFun_inner] at h
    simpa [N, Prod.mk.injEq, hrs] using h
  simp_rw [energy_expand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hI i j k l))))]
  simp_rw [integral_finsetSum _ (fun j _ =>
    integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hI _ j k l))),
    integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hI _ _ k l)),
    integral_finsetSum _ (fun l _ => hI _ _ _ l), hm]
  simp only [ite_div, zero_div, ite_mul, zero_mul, ite_and]
  simp [N, Finset.sum_ite_irrel, Finset.sum_ite_eq, div_eq_mul_inv, mul_comm, Finset.mul_sum]

/-- Expected energy quotient for independent equal-scale Gaussian input blocks.
The basis tensor energy is counted over ordered pairs. -/
theorem expectation (b : OrthonormalBasis ι ℝ V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] W) (halt : ∀ x, T x x = 0)
    (σ : ℝ) (hσ : 0 < σ) :
    (∫ z : EuclideanSpace ℝ (ρ × ι), quotient b T (σ • z) ∂stdGaussian _) =
      (Fintype.card ρ : ℝ) * (Fintype.card ρ - 1) *
        (∑ i, ∑ j, ‖T (b i) (b j)‖^2) /
        ((Fintype.card (ρ × ι) : ℝ) * (Fintype.card (ρ × ι) + 2)) := by
  classical
  simp_rw [quotient_scale b T _ hσ, normalized_quotient]
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ (fun s _ =>
    integrable_energy b T r s))]
  simp_rw [integral_finsetSum _ (fun s _ => integrable_energy b T _ s)]
  have hp (r s : ρ) :
      (∫ z : EuclideanSpace ℝ (ρ × ι),
        ‖T (assemble b (direction z) r) (assemble b (direction z) s)‖^2 ∂stdGaussian _) =
      if r = s then 0 else (∑ i, ∑ j, ‖T (b i) (b j)‖^2) /
        ((Fintype.card (ρ × ι) : ℝ) * (Fintype.card (ρ × ι) + 2)) := by
    split_ifs with h
    · subst s
      simp [halt]
    · exact pair_expectation b T r s h
  simp_rw [hp]
  have hsum (r : ρ) :
      (∑ s : ρ, if r = s then 0 else (∑ i, ∑ j, ‖T (b i) (b j)‖^2) /
        ((Fintype.card (ρ × ι) : ℝ) * (Fintype.card (ρ × ι) + 2))) =
      (Fintype.card ρ - 1 : ℝ) * ((∑ i, ∑ j, ‖T (b i) (b j)‖^2) /
        ((Fintype.card (ρ × ι) : ℝ) * (Fintype.card (ρ × ι) + 2))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    rw [Finset.sum_congr rfl (fun s hs => ite_eq_right (Ne.symm (Finset.mem_erase.mp hs).1))]
    simp [Finset.card_erase_of_mem, Nat.cast_sub (Fintype.card_pos (α := ρ))]
  simp_rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end

end D5.S3.Topology.Measures.GaussianAlternatingQuotient
