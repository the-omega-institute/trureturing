/- GID: D5/S3/Quantum/AURICOmega/Products/TensorReadingFeatureRank
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/TensorReadingFeatureRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Tensor reading of N >= 1 unit-quaternion cells: least feature dimension 1 + 4^N. -/

import D5.S3.Quantum.AURICOmega.QuaternionComparisonModel

/-! Least feature dimension of the tensor reading of several unit-quaternion cells.

For `N` cells the tensor reading is `(1 + ∏ₐ nₐ) / 2` with `nₐ = ⟪xₐ, yₐ⟫`. It is the Gram kernel
of `x ↦ (1 / √2) (1, x₁ ⊗ ⋯ ⊗ x_N)` in Euclidean `1 + 4 ^ N`-space. For `N ≥ 1` no smaller real
Euclidean space carries a feature map: the `4 ^ N` grid configurations over `1, i, j, k` together
with one configuration that has one cell equal to `-1` and the other cells equal to `1` have
linearly independent feature vectors. The hypothesis `N ≥ 1` is needed: for `N = 0` the reading
is constantly one and the least dimension is `1`, not `2`. -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open Quaternion (equivTuple equivTuple_apply)

/-- The tensor reading of `N` unit-quaternion cells: `(1 + ∏ₐ ⟪xₐ, yₐ⟫) / 2`. -/
def tensorReading (N : ℕ) (x y : Fin N → unitary ℍ[ℝ]) : ℝ :=
  (1 + ∏ a, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ) / 2

/-- The product of the overlaps is the sum over all coordinate choices of the coordinate
products. -/
private theorem prod_inner_eq_sum {N : ℕ} (x y : Fin N → unitary ℍ[ℝ]) :
    ∏ a, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ =
      ∑ z : Fin N → Fin 4,
        ∏ a, equivTuple ℝ (x a : ℍ[ℝ]) (z a) * equivTuple ℝ (y a : ℍ[ℝ]) (z a) := by
  have h : ∀ a, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ =
      ∑ k, equivTuple ℝ (x a : ℍ[ℝ]) k * equivTuple ℝ (y a : ℍ[ℝ]) k := by
    intro a
    rw [inner_eq_components]
    simp [Fin.sum_univ_four, equivTuple_apply]
  simp_rw [h]
  exact Fintype.prod_sum _

/-- The tensor reading is the Gram kernel of a map into Euclidean `1 + 4 ^ N`-space. -/
private theorem exists_feature (N : ℕ) :
    ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin (1 + 4 ^ N)),
      ∀ x y, tensorReading N x y = ⟪φ x, φ y⟫_ℝ := by
  classical
  let e : Option (Fin N → Fin 4) ≃ Fin (1 + 4 ^ N) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_option, add_comm])
  let v : (Fin N → unitary ℍ[ℝ]) → Option (Fin N → Fin 4) → ℝ := fun x o =>
    (Real.sqrt 2)⁻¹ * o.elim 1 fun z => ∏ a, equivTuple ℝ (x a : ℍ[ℝ]) (z a)
  refine ⟨fun x => WithLp.toLp 2 fun j => v x (e.symm j), fun x y => ?_⟩
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  rw [e.symm.sum_comp (fun o => v y o * v x o), Fintype.sum_option, tensorReading,
    prod_inner_eq_sum]
  have k0 : v y none * v x none = 1 / 2 := by
    simp only [v, Option.elim]
    linear_combination h2
  have key : ∑ z, v y (some z) * v x (some z) =
      1 / 2 * ∑ z : Fin N → Fin 4,
        ∏ a, equivTuple ℝ (x a : ℍ[ℝ]) (z a) * equivTuple ℝ (y a : ℍ[ℝ]) (z a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [v, Option.elim, Finset.prod_mul_distrib]
    linear_combination
      ((∏ a, equivTuple ℝ (x a : ℍ[ℝ]) (z a)) *
        ∏ a, equivTuple ℝ (y a : ℍ[ℝ]) (z a)) * h2
  rw [k0, key]
  ring

/-- The unit quaternions `1, i, j, k`. -/
def basis4 : Fin 4 → unitary ℍ[ℝ] := ![1, unitI, unitJ, unitI * unitJ]

/-- The unit quaternions `1, i, j, k` are orthonormal. -/
theorem inner_basis4 (i j : Fin 4) :
    ⟪(basis4 i : ℍ[ℝ]), (basis4 j : ℍ[ℝ])⟫_ℝ = if i = j then 1 else 0 := by
  rw [inner_eq_components]
  fin_cases i <;> fin_cases j <;>
    norm_num [basis4, unitI, unitJ, OneMemClass.coe_one,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-- The grid configuration with cells `1, i, j, k` selected by `e`. -/
private def grid {N : ℕ} (e : Fin N → Fin 4) : Fin N → unitary ℍ[ℝ] := fun a => basis4 (e a)

/-- The configuration with cell `a₀` equal to `-1` and all other cells equal to `1`. -/
private def flipAt {N : ℕ} (a₀ : Fin N) : Fin N → unitary ℍ[ℝ] :=
  fun a => if a = a₀ then -1 else 1

/-- The tensor reading is symmetric. -/
private theorem tensorReading_comm {N : ℕ} (x y : Fin N → unitary ℍ[ℝ]) :
    tensorReading N x y = tensorReading N y x := by
  simp only [tensorReading, real_inner_comm]

/-- Every configuration has tensor reading one with itself. -/
private theorem tensorReading_self {N : ℕ} (x : Fin N → unitary ℍ[ℝ]) :
    tensorReading N x x = 1 := by
  simp only [tensorReading, real_inner_self_eq_norm_sq, CStarRing.norm_coe_unitary]
  norm_num

/-- Two grid configurations have tensor reading one when they agree and one half otherwise. -/
private theorem tensorReading_grid {N : ℕ} (e e' : Fin N → Fin 4) :
    tensorReading N (grid e) (grid e') = 1 / 2 + if e = e' then 1 / 2 else 0 := by
  simp only [tensorReading, grid, inner_basis4, Finset.prod_boole, Finset.mem_univ,
    forall_const]
  by_cases h : e = e'
  · subst h
    norm_num
  · have h' : ¬ ∀ a, e a = e' a := fun h' => h (funext h')
    simp only [h, h', ite_false]
    norm_num

/-- The flipped configuration has tensor reading zero against the all-ones grid configuration and
one half against every other grid configuration. -/
private theorem tensorReading_flipAt_grid {N : ℕ} (a₀ : Fin N) (e : Fin N → Fin 4) :
    tensorReading N (flipAt a₀) (grid e) = 1 / 2 - if e = 0 then 1 / 2 else 0 := by
  have hf : ∀ a, ⟪(flipAt a₀ a : ℍ[ℝ]), (grid e a : ℍ[ℝ])⟫_ℝ =
      (if a = a₀ then -1 else 1) * ⟪(basis4 0 : ℍ[ℝ]), (basis4 (e a) : ℍ[ℝ])⟫_ℝ := by
    intro a
    have h1 : (basis4 0 : ℍ[ℝ]) = 1 := by simp [basis4]
    rw [h1]
    unfold flipAt grid
    split_ifs <;> simp [Unitary.coe_neg, inner_neg_left]
  simp only [tensorReading, hf, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
    ite_true, inner_basis4, Finset.prod_boole, forall_const]
  by_cases h : e = 0
  · subst h
    norm_num
  · have h' : ¬ ∀ a, (0 : Fin 4) = e a := fun h' => h (funext fun a => (h' a).symm)
    simp only [h, h', ite_false]
    norm_num

/-- The `4 ^ N` grid configurations and the flipped configuration have linearly independent
images under any feature map. -/
private theorem le_of_feature {N : ℕ} (hN : 1 ≤ N) {r : ℕ}
    {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)}
    (hφ : ∀ x y, tensorReading N x y = ⟪φ x, φ y⟫_ℝ) : 1 + 4 ^ N ≤ r := by
  classical
  let a₀ : Fin N := ⟨0, hN⟩
  let sample : Option (Fin N → Fin 4) → Fin N → unitary ℍ[ℝ] :=
    fun o => o.elim (flipAt a₀) grid
  have hli : LinearIndependent ℝ (fun o => φ (sample o)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpair : ∀ t, ∑ u, c u * tensorReading N (sample u) (sample t) = 0 := by
      intro t
      have h := congrArg (fun w => ⟪w, φ (sample t)⟫_ℝ) hc
      simpa only [sum_inner, real_inner_smul_left, inner_zero_left, ← hφ] using h
    set A := ∑ e, c (some e) with hA
    have hsome : ∀ e₀, c none * (1 / 2 - if e₀ = 0 then 1 / 2 else 0) + A / 2 +
        c (some e₀) / 2 = 0 := by
      intro e₀
      have h := hpair (some e₀)
      simp only [Fintype.sum_option, sample, Option.elim, tensorReading_flipAt_grid,
        tensorReading_grid, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul] at h
      rw [← hA] at h
      linarith
    have hnone : c none + A / 2 - c (some 0) / 2 = 0 := by
      have h := hpair none
      simp only [Fintype.sum_option, sample, Option.elim, tensorReading_self,
        tensorReading_comm _ (flipAt a₀), tensorReading_flipAt_grid, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_mul] at h
      rw [← hA] at h
      linarith
    have h0 := hsome 0
    simp only [ite_true] at h0
    have hstar : c none = c (some 0) := by linarith
    have hother : ∀ e, e ≠ 0 → c (some e) = 0 := by
      intro e he
      have h := hsome e
      simp only [he, ite_false] at h
      linarith
    have hA0 : A = c (some 0) :=
      Finset.sum_eq_single 0 (fun e _ he => hother e he) (fun h => absurd (Finset.mem_univ _) h)
    have hc0 : c (some 0) = 0 := by linarith
    intro u
    cases u with
    | none => rw [hstar, hc0]
    | some e =>
      by_cases he : e = 0
      · rw [he, hc0]
      · exact hother e he
  have hb := hli.fintype_card_le_finrank
  simpa only [Fintype.card_option, Fintype.card_fun, Fintype.card_fin, finrank_euclideanSpace,
    add_comm] using hb

/-- For `N ≥ 1` cells the least dimension of a real Euclidean space carrying a feature map of the
tensor reading is `1 + 4 ^ N`. -/
theorem tensorReading_least_feature_rank {N : ℕ} (hN : 1 ≤ N) :
    IsLeast {r : ℕ | ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r),
      ∀ x y, tensorReading N x y = ⟪φ x, φ y⟫_ℝ} (1 + 4 ^ N) :=
  ⟨exists_feature N, fun _ ⟨_, hφ⟩ => le_of_feature hN hφ⟩

end D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
