/- GID: D5/S3/Geometry/FiniteGeometry/SphericalSimplexPolar
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/SphericalSimplexPolar
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Self-polar spherical simplexes have orthonormal vertices. -/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.LinearAlgebra.Basis.Basic

/-! Point-set polar duality for spherical simplexes. -/

public section

open scoped BigOperators InnerProductSpace

namespace SphericalSimplexPolar

variable {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit vectors satisfying all inward-facet inequalities. -/
def simplex (n : ι → E) : Set E :=
  {x | ‖x‖ = 1 ∧ ∀ i, 0 ≤ ⟪n i, x⟫_ℝ}

/-- Restrict the inward dual cone of a set of directions to the unit sphere. -/
noncomputable def polar (s : Set E) : Set E :=
  {x | ‖x‖ = 1 ∧ x ∈ PointedCone.dual (innerₗ E) s}

omit [Finite ι] in
private theorem expand_pairing [Fintype ι] (b : Module.Basis ι ℝ E) (x y : E) :
    ⟪x, y⟫_ℝ = ∑ k, b.repr x k * ⟪b k, y⟫_ℝ := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [sum_inner, real_inner_smul_left]

private theorem facet_pairing (b : Module.Basis ι ℝ E) (n : ι → E)
    (hz : ∀ i j, j ≠ i → ⟪n i, b j⟫_ℝ = 0) (x : E) (i : ι) :
    ⟪n i, x⟫_ℝ = b.repr x i * ⟪n i, b i⟫_ℝ := by
  classical
  let _ := Fintype.ofFinite ι
  rw [real_inner_comm, expand_pairing b]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_comm]
  · intro k _ hk
    rw [real_inner_comm, hz i k hk, mul_zero]
  · simp

/-- A basis of unit vertices with positively oriented unit opposite-facet normals
cuts out a spherical simplex. Its inward polar is the same point set precisely
when each facet normal equals its corresponding vertex. -/
theorem self_polar_iff (b : Module.Basis ι ℝ E) (n : ι → E)
    (hb : ∀ i, ‖b i‖ = 1) (hn : ∀ i, ‖n i‖ = 1)
    (hz : ∀ i j, j ≠ i → ⟪n i, b j⟫_ℝ = 0)
    (hp : ∀ i, 0 < ⟪n i, b i⟫_ℝ) :
    polar (simplex n) = simplex n ↔ (∀ i, n i = b i) ∧ Orthonormal ℝ b := by
  classical
  let _ := Fintype.ofFinite ι
  have vertex_mem (i : ι) : b i ∈ simplex n := by
    refine ⟨hb i, fun j => ?_⟩
    by_cases hij : i = j
    · subst j
      exact (hp i).le
    · rw [hz j i hij]
  have normal_polar (i : ι) : n i ∈ polar (simplex n) := by
    refine ⟨hn i, PointedCone.mem_dual.mpr ?_⟩
    intro x hx
    change 0 ≤ ⟪x, n i⟫_ℝ
    rw [real_inner_comm]
    exact hx.2 i
  constructor
  · intro equality
    have normals_eq (i : ι) : n i = b i := by
      have normal_mem : n i ∈ simplex n := equality ▸ normal_polar i
      have nonnegative (k : ι) : 0 ≤ b.repr (n i) k := by
        have h := normal_mem.2 k
        rw [facet_pairing b n hz] at h
        exact nonneg_of_mul_nonneg_left h (hp k)
      have vertex_pairing (k j : ι) : 0 ≤ ⟪b k, b j⟫_ℝ := by
        have h : b j ∈ polar (simplex n) := equality.symm ▸ vertex_mem j
        exact PointedCone.mem_dual.mp h.2 (vertex_mem k)
      have coeff_zero (j : ι) (hj : j ≠ i) : b.repr (n i) j = 0 := by
        have sum_zero := hz i j hj
        rw [expand_pairing b] at sum_zero
        have term_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
          mul_nonneg (nonnegative k) (vertex_pairing k j)).mp sum_zero j (Finset.mem_univ j)
        simpa [real_inner_self_eq_norm_sq, hb] using term_zero
      have normal_repr : n i = b.repr (n i) i • b i := by
        rw [← Finset.sum_eq_single i (s := Finset.univ) (f := fun j => b.repr (n i) j • b j)]
        · exact (b.sum_repr (n i)).symm
        · intro j _ hj
          rw [coeff_zero j hj, zero_smul]
        · simp
      have coeff_one := hn i
      rw [normal_repr, norm_smul, hb i, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (nonnegative i)] at coeff_one
      exact normal_repr.trans (by rw [coeff_one, one_smul])
    refine ⟨normals_eq, ⟨hb, ?_⟩⟩
    intro i j hij
    change ⟪b i, b j⟫_ℝ = 0
    rw [← normals_eq i, hz i j hij.symm]
  · rintro ⟨eq, _⟩
    ext x
    constructor
    · intro hx
      refine ⟨hx.1, fun i => ?_⟩
      rw [eq i]
      exact PointedCone.mem_dual.mp hx.2 (vertex_mem i)
    · intro hx
      refine ⟨hx.1, PointedCone.mem_dual.mpr ?_⟩
      intro y hy
      change 0 ≤ ⟪y, x⟫_ℝ
      rw [expand_pairing b]
      refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
      · have h := hy.2 i
        rw [facet_pairing b n hz] at h
        exact nonneg_of_mul_nonneg_left h (hp i)
      · rw [← eq i]
        exact hx.2 i

end SphericalSimplexPolar
