/- GID: D5/S3/Quantum/Foundation/RealGramFeatureMap
   generality: G
   mirror-B: D5/B/S3/Quantum/Foundation/RealGramFeatureMap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite rank bound gives a Euclidean representation of a real Gram kernel. -/

import Mathlib.Analysis.InnerProductSpace.GramMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace

namespace D5.S3.Quantum.Foundation.RealGramFeatureMap

/-- A map into Euclidean `e`-space is carried, with the same Gram kernel, into Euclidean
`r`-space for any `r ≥ e` by appending zero coordinates. -/
private theorem exists_euclidean_of_le {M : Type*} {e r : ℕ}
    (v : M → EuclideanSpace ℝ (Fin e)) (h : e ≤ r) :
    ∃ φ : M → EuclideanSpace ℝ (Fin r), ∀ x y : M, ⟪φ x, φ y⟫_ℝ = ⟪v x, v y⟫_ℝ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨fun y => WithLp.toLp 2 (Fin.append (v y).ofLp 0), fun x y => ?_⟩
  simp only [PiLp.inner_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, add_zero]

/-- If all finite Gram matrices of a map into a real inner product space have rank at most `r`,
the same Gram kernel is realized by a map into Euclidean `r`-space. -/
theorem exists_euclidean_of_gram_rank_le {M E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ψ : M → E) (r : ℕ)
    (hrank : ∀ (n : ℕ) (x : Fin n → M), (Matrix.gram ℝ (ψ ∘ x)).rank ≤ r) :
    ∃ φ : M → EuclideanSpace ℝ (Fin r),
      let gramPair := fun (f : M → EuclideanSpace ℝ (Fin r)) (x y : M) => ⟪f x, f y⟫_ℝ
      ∀ x y : M, gramPair φ x y = ⟪ψ x, ψ y⟫_ℝ := by
  classical
  have hbound : ∀ (n : ℕ) (x : Fin n → M), LinearIndependent ℝ (ψ ∘ x) → n ≤ r := by
    intro n x hx
    have hdet := (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).mpr hx
    have hunit : IsUnit (Matrix.gram ℝ (ψ ∘ x)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    simpa [Matrix.rank_of_isUnit _ hunit] using hrank n x
  let P : ℕ → Prop := fun d => ∃ x : Fin d → M, LinearIndependent ℝ (ψ ∘ x)
  have hP0 : P 0 := ⟨Fin.elim0, linearIndependent_empty_type⟩
  obtain ⟨xs, hxs⟩ : P (Nat.findGreatest P r) := Nat.findGreatest_spec (Nat.zero_le r) hP0
  have hspan : ∀ y : M, ψ y ∈ Submodule.span ℝ (Set.range (ψ ∘ xs)) := by
    intro y
    by_contra hy
    have hli : LinearIndependent ℝ (ψ ∘ Fin.snoc xs y) := by
      rw [Fin.comp_snoc]
      exact linearIndependent_finSnoc.mpr ⟨hxs, hy⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbound _ _ hli) ⟨_, hli⟩
  set U := Submodule.span ℝ (Set.range (ψ ∘ xs))
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hU : Module.finrank ℝ U ≤ r :=
    (finrank_range_le_card (R := ℝ) (ψ ∘ xs)).trans
      ((Fintype.card_fin _).trans_le (Nat.findGreatest_le r))
  let b := stdOrthonormalBasis ℝ U
  obtain ⟨φ, hφ⟩ := exists_euclidean_of_le (fun y => b.repr ⟨ψ y, hspan y⟩) hU
  refine ⟨φ, fun x y => ?_⟩
  change ⟪φ x, φ y⟫_ℝ = ⟪ψ x, ψ y⟫_ℝ
  rw [hφ, b.repr.inner_map_map, Submodule.coe_inner]

end D5.S3.Quantum.Foundation.RealGramFeatureMap
