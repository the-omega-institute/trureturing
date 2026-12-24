/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingFeatureRank
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingFeatureRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mixture of cell-overlap products, weights >= 0: least feature rank sum of 4^|S|. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
import D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank

/-! Least feature dimension of a weighted mixture of products of cell overlaps.

For nonnegative weights `c` on the sets of `N` unit-quaternion cells, the least dimension of a
real Euclidean space carrying a feature map of
`mixture c x y = ∑ S, c S * ∏ a ∈ S, ⟪x a, y a⟫` is `∑ S with 0 < c S, 4 ^ |S|`. The map sends
`x` to the vector with coordinates `√(c S) * ∏ a ∈ S, (x a)_(i a)`, one for each set `S` of
positive weight and each choice `i` of a quaternion coordinate in every cell of `S`. For the
lower bound the `5 ^ N` grid configurations over `-1, 1, i, j, k` suffice: the coordinate matrix
of these five unit quaternions, with an extra constant coordinate, is invertible, so suitable
combinations of the grid feature vectors are orthonormal. The grid over `1, i, j, k` cannot give
the bound in general: it has only `4 ^ N` points, fewer than `5 ^ N` when all weights are
positive. No fairness condition on the weights is needed, and every `N` is allowed.

A feature map exists exactly for nonnegative weights: a feature map makes every Gram form of the
mixture nonnegative, hence `c ≥ 0` by `MarginalReadingClassification.gram_nonneg_mixture_iff`;
conversely `least_feature_rank` provides one. -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
open Quaternion (equivTuple equivTuple_apply)

variable {N : ℕ}

/-- The coordinates `(1, re q, imI q, imJ q, imK q)` of a quaternion. -/
private def coord (q : ℍ[ℝ]) : Fin 5 → ℝ := Matrix.vecCons 1 (equivTuple ℝ q)

/-- The cells where a coordinate choice is not the constant coordinate. -/
private def supp (k : Fin N → Fin 5) : Finset (Fin N) := {a | k a ≠ 0}

/-- The admissible coordinates in one cell for coordinate choices with support `S`. -/
private def blocks (S : Finset (Fin N)) (a : Fin N) : Finset (Fin 5) :=
  if a ∈ S then Finset.univ.erase 0 else {0}

/-- The coordinate choices with support `S` are the choices admissible in every cell. -/
private theorem filter_supp_eq (S : Finset (Fin N)) :
    ({k | supp k = S} : Finset (Fin N → Fin 5)) = Fintype.piFinset (blocks S) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff,
    supp]
  refine forall_congr' fun a => ?_
  by_cases h : a ∈ S <;> simp [blocks, h]

/-- There are `4 ^ |S|` coordinate choices with support `S`. -/
private theorem card_filter_supp (S : Finset (Fin N)) :
    ({k | supp k = S} : Finset (Fin N → Fin 5)).card = 4 ^ S.card := by
  rw [filter_supp_eq, Fintype.card_piFinset]
  simp only [blocks, apply_ite Finset.card, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- The admissible coordinate products in one cell sum to the overlap on `S` and to one
elsewhere. -/
private theorem sum_blocks (S : Finset (Fin N)) (a : Fin N) (u v : ℍ[ℝ]) :
    ∑ m ∈ blocks S a, coord u m * coord v m = if a ∈ S then ⟪u, v⟫_ℝ else 1 := by
  unfold blocks
  split_ifs
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), inner_eq_components]
    simp [coord, Fin.sum_univ_five, equivTuple_apply]
    ring
  · simp [coord]

/-- The mixture as a weighted sum over all coordinate choices of products of coordinates. -/
private theorem mixture_eq_sum (c : Finset (Fin N) → ℝ) (x y : Fin N → unitary ℍ[ℝ]) :
    mixture c x y = ∑ k : Fin N → Fin 5,
      c (supp k) * ∏ a, (coord (x a : ℍ[ℝ]) (k a) * coord (y a : ℍ[ℝ]) (k a)) := by
  rw [← Finset.sum_fiberwise Finset.univ supp]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2], ← Finset.mul_sum,
    filter_supp_eq, ← Finset.prod_univ_sum (t := blocks S)
      (f := fun a m => coord (x a : ℍ[ℝ]) m * coord (y a : ℍ[ℝ]) m)]
  simp only [sum_blocks, Finset.prod_ite_mem, Finset.univ_inter]

/-- A kernel that is a finite sum of products of real functions is the Gram kernel of a map
into Euclidean space of dimension the number of summands. -/
private theorem exists_feature_of_sum {X ι : Type*} [Fintype ι] {r : ℕ}
    (hr : Fintype.card ι = r) (K : X → X → ℝ) (g : ι → X → ℝ)
    (hK : ∀ x y, K x y = ∑ t, g t x * g t y) :
    ∃ φ : X → EuclideanSpace ℝ (Fin r), ∀ x y, K x y = ⟪φ x, φ y⟫_ℝ := by
  let e : ι ≃ Fin r := Fintype.equivFinOfCardEq hr
  refine ⟨fun x => WithLp.toLp 2 fun j => g (e.symm j) x, fun x y => ?_⟩
  rw [hK, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  rw [← e.symm.sum_comp]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- If a kernel is a finite sum of products of real functions `g t` and finitely many sample
points carry combinations dual to these functions, every feature map of the kernel has
dimension at least the number of summands. -/
private theorem card_le_of_dual {X ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {K : X → X → ℝ} (g : ι → X → ℝ) (hK : ∀ x y, K x y = ∑ t, g t x * g t y) (p : J → X)
    (E : ι → J → ℝ) (hE : ∀ t u, ∑ j, E t j * g u (p j) = if t = u then 1 else 0) {r : ℕ}
    {φ : X → EuclideanSpace ℝ (Fin r)} (hφ : ∀ x y, K x y = ⟪φ x, φ y⟫_ℝ) :
    Fintype.card ι ≤ r := by
  let w : ι → EuclideanSpace ℝ (Fin r) := fun t => ∑ j, E t j • φ (p j)
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro t s
    have h1 : ⟪w t, w s⟫_ℝ =
        ∑ i, ∑ j, ∑ u, E s i * g u (p i) * (E t j * g u (p j)) := by
      simp only [w, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ← hφ,
        hK, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun u _ => by ring
    have h2 : ∑ i, ∑ j, ∑ u, E s i * g u (p i) * (E t j * g u (p j)) =
        ∑ u, (∑ i, E s i * g u (p i)) * (∑ j, E t j * g u (p j)) := by
      calc _ = ∑ i, ∑ u, ∑ j, E s i * g u (p i) * (E t j * g u (p j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ u, ∑ i, ∑ j, E s i * g u (p i) * (E t j * g u (p j)) := Finset.sum_comm
        _ = _ := by simp only [Finset.sum_mul_sum]
    rw [h1, h2]
    simp only [hE, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using
    hw.linearIndependent.fintype_card_le_finrank

/-- The five sample quaternions `-1, 1, i, j, k`. -/
private def points : Fin 5 → unitary ℍ[ℝ] := Matrix.vecCons (-1) basis4

/-- A left inverse of the coordinate matrix of the five sample quaternions. -/
private def coordInv : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1 / 2, 1 / 2, 0, 0, 0; -1 / 2, 1 / 2, 0, 0, 0; -1 / 2, -1 / 2, 1, 0, 0;
    -1 / 2, -1 / 2, 0, 1, 0; -1 / 2, -1 / 2, 0, 0, 1]

/-- `coordInv` is a left inverse of the coordinate matrix of `-1, 1, i, j, k`. -/
private theorem coordInv_mul_coord (m m' : Fin 5) :
    ∑ s, coordInv m s * coord (points s : ℍ[ℝ]) m' = if m = m' then 1 else 0 := by
  have hP : ∀ s l, coord (points s : ℍ[ℝ]) l = !![1, -1, 0, 0, 0; 1, 1, 0, 0, 0;
      1, 0, 1, 0, 0; 1, 0, 0, 1, 0; 1, 0, 0, 0, 1] s l := by
    intro s l
    fin_cases s <;> fin_cases l <;>
      norm_num [coord, equivTuple_apply, points, basis4, unitI, unitJ, Unitary.coe_neg,
        OneMemClass.coe_one, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul]
  simp only [hP, Fin.sum_univ_five]
  fin_cases m <;> fin_cases m' <;> norm_num [coordInv]

/-- The number of coordinate choices whose support has positive weight. -/
private theorem card_pos_choices (c : Finset (Fin N) → ℝ) [DecidablePred fun S => 0 < c S] :
    Fintype.card {k : Fin N → Fin 5 // 0 < c (supp k)} = ∑ S with 0 < c S, 4 ^ S.card := by
  classical
  rw [Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise (f := supp)
    (t := ({S | 0 < c S} : Finset (Finset (Fin N)))) (by intro k hk; simpa using hk)]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.filter_filter, ← card_filter_supp S]
  congr 1
  refine Finset.filter_congr fun k _ => ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [h]
  simpa using hS

/-- The feature coordinates: `√(c S) * ∏ a, coord (x a) (k a)` for a coordinate choice `k` with
support `S`. -/
private def feat (c : Finset (Fin N) → ℝ) (k : Fin N → Fin 5) (x : Fin N → unitary ℍ[ℝ]) : ℝ :=
  Real.sqrt (c (supp k)) * ∏ a, coord (x a : ℍ[ℝ]) (k a)

/-- For nonnegative weights the mixture is the sum of the products of the feature coordinates
over the coordinate choices whose support has positive weight. -/
private theorem mixture_eq_sum_feat {c : Finset (Fin N) → ℝ} (hc : ∀ S, 0 ≤ c S)
    (x y : Fin N → unitary ℍ[ℝ]) :
    mixture c x y = ∑ t : {k : Fin N → Fin 5 // 0 < c (supp k)}, feat c t x * feat c t y := by
  classical
  have h0 : ∀ k : Fin N → Fin 5,
      c (supp k) * ∏ a, (coord (x a : ℍ[ℝ]) (k a) * coord (y a : ℍ[ℝ]) (k a)) =
        if 0 < c (supp k) then feat c k x * feat c k y else 0 := by
    intro k
    split_ifs with h
    · simp only [feat, Finset.prod_mul_distrib]
      linear_combination (-((∏ a, coord (x a : ℍ[ℝ]) (k a)) * ∏ a, coord (y a : ℍ[ℝ]) (k a))) *
        Real.mul_self_sqrt (hc (supp k))
    · rw [le_antisymm (not_lt.mp h) (hc _), zero_mul]
  rw [mixture_eq_sum, Finset.sum_congr rfl fun k _ => h0 k, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) fun k => feat c k x * feat c k y

/-- For nonnegative weights the mixture is the Gram kernel of a map into Euclidean
`∑ S with 0 < c S, 4 ^ |S|`-space. -/
private theorem exists_feature {c : Finset (Fin N) → ℝ} (hc : ∀ S, 0 ≤ c S) :
    ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin (∑ S with 0 < c S, 4 ^ S.card)),
      ∀ x y, mixture c x y = ⟪φ x, φ y⟫_ℝ := by
  classical
  exact exists_feature_of_sum (card_pos_choices c) (mixture c)
    (fun t : {k : Fin N → Fin 5 // 0 < c (supp k)} => feat c t) (mixture_eq_sum_feat hc)

/-- For nonnegative weights every feature map of the mixture has dimension at least
`∑ S with 0 < c S, 4 ^ |S|`. -/
private theorem le_of_feature {c : Finset (Fin N) → ℝ} (hc : ∀ S, 0 ≤ c S) {r : ℕ}
    {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)}
    (hφ : ∀ x y, mixture c x y = ⟪φ x, φ y⟫_ℝ) : ∑ S with 0 < c S, 4 ^ S.card ≤ r := by
  classical
  rw [← card_pos_choices c]
  let E : {k : Fin N → Fin 5 // 0 < c (supp k)} → (Fin N → Fin 5) → ℝ :=
    fun t f => (Real.sqrt (c (supp t.1)))⁻¹ * ∏ a, coordInv (t.1 a) (f a)
  refine card_le_of_dual (fun t => feat c t.1) (mixture_eq_sum_feat hc)
    (fun f a => points (f a)) E (fun t u => ?_) hφ
  have hsum : ∑ f : Fin N → Fin 5, (∏ a, coordInv (t.1 a) (f a)) *
      ∏ a, coord (points (f a) : ℍ[ℝ]) (u.1 a) = if t = u then 1 else 0 := by
    have h := (Fintype.prod_sum fun a s =>
      coordInv (t.1 a) s * coord (points s : ℍ[ℝ]) (u.1 a)).symm
    simp only [Finset.prod_mul_distrib, coordInv_mul_coord, Finset.prod_boole, Finset.mem_univ,
      forall_const] at h
    rw [h]
    exact if_congr (funext_iff.symm.trans Subtype.ext_iff.symm) rfl rfl
  have h1 : ∑ f, E t f * feat c u.1 (fun a => points (f a)) =
      (Real.sqrt (c (supp t.1)))⁻¹ * Real.sqrt (c (supp u.1)) *
        ∑ f : Fin N → Fin 5, (∏ a, coordInv (t.1 a) (f a)) *
          ∏ a, coord (points (f a) : ℍ[ℝ]) (u.1 a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by simp only [E, feat]; ring
  rw [h1, hsum]
  split_ifs with htu
  · subst htu
    rw [mul_one, inv_mul_cancel₀ (Real.sqrt_pos.mpr t.2).ne']
  · rw [mul_zero]

/-- For nonnegative weights on the sets of `N` unit-quaternion cells, the least dimension of a
real Euclidean space carrying a feature map of the mixture `∑ S, c S * ∏ a ∈ S, ⟪x a, y a⟫` is
`∑ S with 0 < c S, 4 ^ |S|`. -/
theorem least_feature_rank {c : Finset (Fin N) → ℝ} (hc : ∀ S, 0 ≤ c S) :
    IsLeast {r : ℕ | ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r),
      ∀ x y, mixture c x y = ⟪φ x, φ y⟫_ℝ} (∑ S with 0 < c S, 4 ^ S.card) :=
  ⟨exists_feature hc, fun _ ⟨_, hφ⟩ => le_of_feature hc hφ⟩

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
