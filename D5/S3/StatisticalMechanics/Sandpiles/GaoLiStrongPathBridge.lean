/- GID: D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Graph/Products/LatticeRouting, mathlib/module/Mathlib.Combinatorics.SimpleGraph.LapMatrix, mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: Strong path adjacency, exact integer sink equations and total-mass annihilation. -/
import D5.S3.Combinatorics.Graph.Products.LatticeRouting
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic.Ring

/-!
# Gao–Li's complete maximal identity for strong products of paths

In arXiv:2008.10079v1, Definition 2.1 gives the maximal stable vector,
and Lemma 3.1 identifies the identity at a sink with integer firing
equivalence to zero. The reduced matrix deletes the sink row and column.
The complete property quantifies over every sink, as in Conjecture 6.2.
-/

open scoped BigOperators Matrix
open Finset Matrix

namespace GaoLiStrongPath

open D5.S3.Combinatorics.Graph.Products.LatticeRouting (strongProduct)

/-- The strong product of the two paths on zero-based vertices. -/
abbrev kingGraph (i j : ℕ) : SimpleGraph (Fin i × Fin j) :=
  strongProduct (SimpleGraph.pathGraph i) (SimpleGraph.pathGraph j)

theorem kingGraph_adj {i j : ℕ} (v w : Fin i × Fin j) :
    (kingGraph i j).Adj v w ↔
      v ≠ w ∧ |(v.1.val : ℤ) - w.1.val| ≤ 1 ∧ |(v.2.val : ℤ) - w.2.val| ≤ 1 := by
  rcases v with ⟨a, b⟩
  rcases w with ⟨x, y⟩
  simp only [kingGraph, strongProduct, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj, ne_eq, Prod.mk.injEq, Fin.ext_iff, abs_le]
  omega

/-- The full integer Laplacian. -/
abbrev laplacian (i j : ℕ) : Matrix (Fin i × Fin j) (Fin i × Fin j) ℤ :=
  (kingGraph i j).lapMatrix ℤ

/-- The maximal stable configuration, indexed here by all vertices. -/
def maximalStable {i j : ℕ} (v : Fin i × Fin j) : ℤ :=
  ((kingGraph i j).degree v : ℤ) - 1

/-- The matrix obtained by grounding the chosen sink. -/
abbrev reducedLaplacian {i j : ℕ} (s : Fin i × Fin j) :
    Matrix {v : Fin i × Fin j // v ≠ s} {v : Fin i × Fin j // v ≠ s} ℤ :=
  (laplacian i j).submatrix Subtype.val Subtype.val

/-- Identity at a sink means zero class in the integer reduced Laplacian cokernel. -/
def maximalIdentityAt {i j : ℕ} (s : Fin i × Fin j) : Prop :=
  (fun v : {v : Fin i × Fin j // v ≠ s} => maximalStable v.val) ∈
    LinearMap.range (reducedLaplacian s).mulVecLin

/-- Gao–Li's complete maximal identity property. -/
def CMIP (i j : ℕ) : Prop :=
  ∀ s : Fin i × Fin j, maximalIdentityAt s

/-- The full source statement, with the widths ordered as in Conjecture 6.2. -/
def conjecture62 : Prop :=
  ∀ i j : ℕ, 2 ≤ i → i ≤ j →
    (CMIP i j ↔ i = 2 ∧ (j = 2 ∨ j % 3 = 1))

/-- The one-dimensional closed neighborhood. -/
def closedPath {n : ℕ} (a : Fin n) : Finset (Fin n) :=
  insert a ((SimpleGraph.pathGraph n).neighborFinset a)

/-- The one-dimensional degree plus one, as an integer. -/
def pathWeight {n : ℕ} (a : Fin n) : ℤ :=
  (closedPath a).card

theorem path_neighbors {n : ℕ} (a : Fin n) :
    (SimpleGraph.pathGraph n).neighborFinset a =
      (if h : 0 < a.val then {⟨a.val - 1, by omega⟩} else ∅) ∪
      (if h : a.val + 1 < n then {⟨a.val + 1, h⟩} else ∅) := by
  ext b
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_union]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem pathWeight_eq {n : ℕ} (a : Fin n) :
    pathWeight a = 1 + (if 0 < a.val then 1 else 0) + (if a.val + 1 < n then 1 else 0) := by
  rw [pathWeight, closedPath, card_insert_of_notMem (by simp), path_neighbors]
  split_ifs <;> simp [Finset.card_insert_of_notMem, Fin.ext_iff]

theorem closedNeighbors_kingGraph {i j : ℕ} (v : Fin i × Fin j) :
    insert v ((kingGraph i j).neighborFinset v) = (closedPath v.1) ×ˢ (closedPath v.2) := by
  ext w
  rcases v with ⟨a, b⟩
  rcases w with ⟨x, y⟩
  simp only [closedPath, mem_insert, mem_product]
  simp only [SimpleGraph.mem_neighborFinset]
  simp only [kingGraph, strongProduct, SimpleGraph.boxProd_adj, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | (⟨hx, hby⟩ | ⟨hy, hax⟩) | ⟨hx, hy⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr hx, Or.inl hby.symm⟩
    · exact ⟨Or.inl hax.symm, Or.inr hy⟩
    · exact ⟨Or.inr hx, Or.inr hy⟩
  · rintro ⟨rfl | hx, rfl | hy⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl (Or.inr ⟨hy, rfl⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨hx, rfl⟩))
    · exact Or.inr (Or.inr ⟨hx, hy⟩)

theorem degree_add_one_kingGraph {i j : ℕ} (v : Fin i × Fin j) :
    ((kingGraph i j).degree v : ℤ) + 1 = pathWeight v.1 * pathWeight v.2 := by
  have h := congrArg Finset.card (closedNeighbors_kingGraph v)
  rw [card_insert_of_notMem (by simp), card_product] at h
  simpa only [SimpleGraph.degree, pathWeight, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    using congrArg (Nat.cast : ℕ → ℤ) h

/-- Closed-neighborhood row formula for the full Laplacian. -/
theorem laplacian_apply {i j : ℕ} (f : Fin i × Fin j → ℤ) (v : Fin i × Fin j) :
    (laplacian i j *ᵥ f) v =
      pathWeight v.1 * pathWeight v.2 * f v -
        ∑ a ∈ closedPath v.1, ∑ b ∈ closedPath v.2, f (a, b) := by
  have h := congrArg (fun S : Finset (Fin i × Fin j) => ∑ w ∈ S, f w)
    (closedNeighbors_kingGraph v)
  change (∑ w ∈ insert v ((kingGraph i j).neighborFinset v), f w) =
    (∑ w ∈ closedPath v.1 ×ˢ closedPath v.2, f w) at h
  rw [sum_insert (by simp), sum_product] at h
  rw [SimpleGraph.lapMatrix_mulVec_apply, ← degree_add_one_kingGraph, ← h]
  ring

theorem maximalStable_eq {i j : ℕ} (v : Fin i × Fin j) :
    maximalStable v = pathWeight v.1 * pathWeight v.2 - 2 := by
  rw [← degree_add_one_kingGraph, maximalStable]
  omega

/-- Total maximal stable mass before the sink is deleted. -/
def mass (i j : ℕ) : ℤ :=
  ∑ v : Fin i × Fin j, maximalStable v

theorem sum_pathWeight (n : ℕ) (hn : 1 ≤ n) :
    ∑ a : Fin n, pathWeight a = 3 * (n : ℤ) - 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hl : ∑ a : Fin (k + 1), (if 0 < a.val then 1 else 0 : ℤ) = k := by
    rw [Fin.sum_univ_succ]
    simp
  have hr : ∑ a : Fin (k + 1), (if a.val + 1 < k + 1 then 1 else 0 : ℤ) = k := by
    rw [Fin.sum_univ_castSucc]
    simp
  simp only [pathWeight_eq, Finset.sum_add_distrib, hl, hr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem mass_eq {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    mass i j = 7 * (i : ℤ) * j - 6 * i - 6 * j + 4 := by
  simp only [mass, maximalStable_eq, Finset.sum_sub_distrib, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_pathWeight i hi, sum_pathWeight j hj,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul]
  ring

/-- Integer unit vector at a vertex. -/
def spike {i j : ℕ} (s : Fin i × Fin j) (v : Fin i × Fin j) : ℤ :=
  if v = s then 1 else 0

theorem sum_laplacian_eq_zero {i j : ℕ} (f : Fin i × Fin j → ℤ) :
    ∑ v, (laplacian i j *ᵥ f) v = 0 := by
  have h := Matrix.dotProduct_transpose_mulVec (laplacian i j) f (1 : Fin i × Fin j → ℤ)
  rw [((kingGraph i j).isSymm_lapMatrix ℤ).eq, (kingGraph i j).lapMatrix_mulVec_one_eq_zero ℤ] at h
  simpa only [dotProduct_zero, one_dotProduct] using h.symm

private theorem reduced_mulVec_of_grounded {i j : ℕ} {s : Fin i × Fin j}
    {f : Fin i × Fin j → ℤ} (hf : f s = 0) (v : {v : Fin i × Fin j // v ≠ s}) :
    (reducedLaplacian s *ᵥ (fun w => f w.val)) v = (laplacian i j *ᵥ f) v.val := by
  symm
  change (∑ w, laplacian i j v.val w * f w) = _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ s, hf, mul_zero, zero_add]
  rfl

private theorem ground_solution {i j : ℕ} (s : Fin i × Fin j)
    (f : Fin i × Fin j → ℤ) :
    ∃ g : Fin i × Fin j → ℤ, g s = 0 ∧ laplacian i j *ᵥ g = laplacian i j *ᵥ f := by
  let c : Fin i × Fin j → ℤ := f s • (1 : Fin i × Fin j → ℤ)
  refine ⟨f - c, by simp [c], ?_⟩
  have hc : laplacian i j *ᵥ c = 0 := by
    change laplacian i j *ᵥ (f s • (1 : Fin i × Fin j → ℤ)) = 0
    rw [Matrix.mulVec_smul, (kingGraph i j).lapMatrix_mulVec_one_eq_zero ℤ, smul_zero]
  rw [Matrix.mulVec_sub, hc, sub_zero]

/-- The missing sink equation is determined by the zero column sums of the full matrix. -/
theorem maximalIdentityAt_iff_grounded {i j : ℕ} (s : Fin i × Fin j) :
    maximalIdentityAt s ↔ ∃ f : Fin i × Fin j → ℤ, f s = 0 ∧
      ∀ v, (laplacian i j *ᵥ f) v =
        maximalStable v - (if v = s then mass i j else 0) := by
  constructor
  · rintro ⟨g, hg⟩
    let f : Fin i × Fin j → ℤ := fun v => if hv : v = s then 0 else g ⟨v, hv⟩
    have hf : f s = 0 := by simp [f]
    have hr (v : Fin i × Fin j) (hv : v ≠ s) :
        (laplacian i j *ᵥ f) v = maximalStable v := by
      change ∑ w, laplacian i j v w * f w = _
      rw [Fintype.sum_eq_add_sum_subtype_ne _ s, hf, mul_zero, zero_add]
      have hgv := congrFun hg ⟨v, hv⟩
      change (∑ w : {w : Fin i × Fin j // w ≠ s}, laplacian i j v w.val * g w) = _ at hgv
      rw [← hgv]
      exact sum_congr rfl fun w _ => by rw [show f w.val = g w by simp [f, w.property]]
    have hz := sum_laplacian_eq_zero f
    refine ⟨f, hf, fun v => ?_⟩
    by_cases hv : v = s
    · subst v
      rw [ite_eq_left rfl, mass, Fintype.sum_eq_add_sum_subtype_ne _ s]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ s] at hz
      have ht : (∑ v : {v : Fin i × Fin j // v ≠ s}, (laplacian i j *ᵥ f) v.val) =
          ∑ v : {v : Fin i × Fin j // v ≠ s}, maximalStable v.val :=
        sum_congr rfl fun v _ => hr v.val v.property
      rw [ht] at hz
      linarith
    · simpa [hv] using hr v hv
  · rintro ⟨f, hf, heq⟩
    refine ⟨fun v => f v.val, funext fun v => ?_⟩
    rw [Matrix.mulVecLin_apply, reduced_mulVec_of_grounded hf v, heq v.val,
      ite_eq_right v.property, sub_zero]

/-- A full solution can always be grounded by subtracting its sink entry. -/
theorem maximalIdentityAt_iff_full {i j : ℕ} (s : Fin i × Fin j) :
    maximalIdentityAt s ↔ ∃ f : Fin i × Fin j → ℤ,
      ∀ v, (laplacian i j *ᵥ f) v =
        maximalStable v - (if v = s then mass i j else 0) := by
  rw [maximalIdentityAt_iff_grounded]
  constructor
  · rintro ⟨f, _, hf⟩
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg, hgf⟩ := ground_solution s f
    exact ⟨g, hg, fun v => by rw [hgf, hf v]⟩

/-- All-sink identity forces the mass times every vertex difference into the full image. -/
theorem mass_vertex_difference_mem_range {i j : ℕ} (h : CMIP i j)
    (s t : Fin i × Fin j) :
    mass i j • (spike t - spike s) ∈ LinearMap.range (laplacian i j).mulVecLin := by
  obtain ⟨f, hf⟩ := (maximalIdentityAt_iff_full s).mp (h s)
  obtain ⟨g, hg⟩ := (maximalIdentityAt_iff_full t).mp (h t)
  refine ⟨f - g, funext fun v => ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_sub]
  simp only [Pi.sub_apply, hf, hg, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, spike]
  split_ifs <;> ring

/-- Equivalently, the mass annihilates the critical group presented by
the zero-sum integer lattice modulo the full Laplacian image. -/
theorem mass_annihilation {i j : ℕ} (h : CMIP i j) (s : Fin i × Fin j)
    (z : Fin i × Fin j → ℤ) (hz : ∑ v, z v = 0) :
    mass i j • z ∈ LinearMap.range (laplacian i j).mulVecLin := by
  have hgen : (∑ t, z t • (spike t - spike s)) = z := by
    ext v
    simp [Finset.sum_apply, zsmul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      hz, spike, mul_ite]
  rw [← hgen, smul_sum]
  apply Submodule.sum_mem
  intro t _
  rw [smul_comm (mass i j) (z t)]
  exact Submodule.smul_mem _ _ (mass_vertex_difference_mem_range h s t)

/-- The same annihilation statement in the reduced cokernel at any sink. -/
theorem mass_annihilation_reduced {i j : ℕ} (h : CMIP i j) (s : Fin i × Fin j)
    (z : {v : Fin i × Fin j // v ≠ s} → ℤ) :
    mass i j • z ∈ LinearMap.range (reducedLaplacian s).mulVecLin := by
  let lift (v : Fin i × Fin j) : ℤ :=
    if hv : v = s then -(∑ w, z w) else z ⟨v, hv⟩
  have hrestrict (v : {v : Fin i × Fin j // v ≠ s}) : lift v.val = z v := by
    simp [lift, v.property]
  have hz : ∑ v, lift v = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ s]
    have ht : (∑ v : {v : Fin i × Fin j // v ≠ s}, lift v.val) = ∑ v, z v :=
      sum_congr rfl fun v _ => hrestrict v
    rw [ht]
    simp [lift]
  obtain ⟨f, hf⟩ := mass_annihilation h s lift hz
  obtain ⟨g, hg, hgf⟩ := ground_solution s f
  refine ⟨fun v => g v.val, funext fun v => ?_⟩
  rw [Matrix.mulVecLin_apply, reduced_mulVec_of_grounded hg v, hgf,
    ← Matrix.mulVecLin_apply, hf, Pi.smul_apply, Pi.smul_apply, hrestrict]

end GaoLiStrongPath
