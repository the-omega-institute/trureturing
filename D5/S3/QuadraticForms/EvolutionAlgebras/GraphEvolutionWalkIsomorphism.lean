/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/GraphEvolutionWalkIsomorphism
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/GraphEvolutionWalkIsomorphism
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Graph and walk evolution algebra isomorphism characterizes regularity or biregularity. -/

/-
admission_basis: open-problem-resolution (#35855; Proved target).
result: proof_shape: content.
Escape audit unfinished: https://github.com/the-omega-institute/trureturing/issues/35874
escape_witness: Arbitrary isomorphisms transport equal-neighborhood blocks and force
positive vertex scales satisfying c(j) = c(i)^2 / degree(i) on each oriented edge.
Direct frozen dependencies:
D5/S3/QuadraticForms/EvolutionAlgebras/RationalHassePrinciple
  sha256:fbb8a998d5e04549e0778102469299b700ecff2c931b48dde57a3df700d1bb45
D5/S3/QuadraticForms/EvolutionAlgebras/NaturalBasisDerivationEquations
  sha256:7fad0934c48e63918cffd6e91ed63a10b09f6bcd2c0e0c56b54bdbf6a106b2b5
-/

import OmegaBuild.Commands
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import D5.S3.QuadraticForms.EvolutionAlgebras.NaturalBasisDerivationEquations
import D5.S3.QuadraticForms.EvolutionAlgebras.RationalHassePrinciple

/-! The real graph and random-walk evolution algebras of a finite simple graph. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuadraticForms.EvolutionAlgebras.GraphEvolutionWalkIsomorphism

open RationalHassePrinciple (Product Isomorphic)
open NondegenerateDerivationBlocks.Equations (mul_basis_left mul_basis_right)
open scoped BigOperators Matrix

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The evolution product whose vertex squares are adjacency rows. -/
def graphProduct : Product ℝ (V → ℝ) :=
  (LinearMap.mul ℝ (V → ℝ)).compr₂ (Matrix.toLin' (G.adjMatrix ℝ)ᵀ)

/-- The evolution product whose vertex squares are degree-normalized adjacency rows. -/
def randomWalkProduct : Product ℝ (V → ℝ) :=
  (LinearMap.mul ℝ (V → ℝ)).compr₂
    (Matrix.toLin' (Matrix.of fun j i => G.adjMatrix ℝ i j / (G.degree i : ℝ)))

local notation "b" => Pi.basisFun ℝ V

private theorem graph_apply (x y : V → ℝ) (j : V) :
    graphProduct G x y j = ∑ i, G.adjMatrix ℝ i j * (x i * y i) := by
  simp [graphProduct, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, G.adj_comm]

private theorem walk_apply (x y : V → ℝ) (j : V) :
    randomWalkProduct G x y j =
      ∑ i, (G.adjMatrix ℝ i j / (G.degree i : ℝ)) * (x i * y i) := by
  simp only [randomWalkProduct, LinearMap.compr₂_apply, LinearMap.mul_apply',
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.mul_apply]

private theorem graph_basis (i j : V) :
    graphProduct G (b i) (b j) = if i = j then G.adjMatrix ℝ i else 0 := by
  funext k
  rw [graph_apply, Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h]
  · intro l _ h
    simp [Pi.single_apply, h]
  · simp

private theorem walk_basis (i j : V) :
    randomWalkProduct G (b i) (b j) =
      if i = j then fun k => G.adjMatrix ℝ i k / (G.degree i : ℝ) else 0 := by
  funext k
  rw [walk_apply, Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h]
  · intro l _ h
    simp [Pi.single_apply, h]
  · simp

omit [DecidableEq V] in
private theorem adj_row_sum (i : V) :
    (∑ j, G.adjMatrix ℝ i j) = (G.degree i : ℝ) := by
  simpa [Matrix.mulVec, dotProduct] using
    (SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (α := ℝ) (a := 1) (v := i))

private theorem walk_sum (degreePos : ∀ i, 0 < G.degree i) (x y : V → ℝ) :
    (∑ k, randomWalkProduct G x y k) = x ⬝ᵥ y := by
  simp only [walk_apply]
  rw [Finset.sum_comm]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, ← Finset.sum_div, adj_row_sum, div_self, one_mul]
  exact_mod_cast (degreePos i).ne'

omit [DecidableEq V] in
private theorem degree_of_row_eq {i j : V} (h : G.adjMatrix ℝ i = G.adjMatrix ℝ j) :
    G.degree i = G.degree j := by
  exact_mod_cast (adj_row_sum G i).symm.trans
    ((congrArg (fun x : V → ℝ => ∑ k, x k) h).trans (adj_row_sum G j))

omit [Fintype V] [DecidableEq V] in
/-- Nonzero scalar multiples with equal adjacency support determine the same row. -/
private theorem row_eq_of_scale {i j : V} {a d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (h : a • G.adjMatrix ℝ i = d • G.adjMatrix ℝ j) :
    G.adjMatrix ℝ i = G.adjMatrix ℝ j := by
  funext k
  have hk := congr_fun h k
  simp only [Pi.smul_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply] at hk ⊢
  by_cases hi : G.Adj i k <;> by_cases hj : G.Adj j k <;> simp_all

omit [DecidableEq V] in
/-- A Leibniz term of the invertible coordinate matrix matches each column to a nonzero entry. -/
private theorem exists_supported_perm (F : (V → ℝ) ≃ₗ[ℝ] (V → ℝ)) :
    ∃ σ : Equiv.Perm V, ∀ i, F (b i) (σ i) ≠ 0 := by
  classical
  let M := LinearMap.toMatrix b b F.toLinearMap
  have hM : M.det ≠ 0 := by
    change (LinearMap.toMatrix b b F.toLinearMap).det ≠ 0
    rw [LinearMap.det_toMatrix, ← LinearEquiv.coe_det]
    exact Units.ne_zero _
  rw [Matrix.det_apply] at hM
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
  refine ⟨σ, ?_⟩
  intro i hi
  apply hσ
  rw [Finset.prod_eq_zero (Finset.mem_univ i), smul_zero]
  simpa [M, LinearMap.toMatrix_apply] using hi

/-- Inverse multiplication by a coordinate vector identifies the target row of each
nonzero coefficient of an isomorphism column. -/
private theorem image_row
    (degreePos : ∀ i, 0 < G.degree i) (F : (V → ℝ) ≃ₗ[ℝ] (V → ℝ))
    (hF : ∀ x y, F (graphProduct G x y) = randomWalkProduct G (F x) (F y))
    {i k : V} (hs : F (b i) k ≠ 0) :
    F (G.adjMatrix ℝ i) =
      ((F (b i) ⬝ᵥ F (b i)) / (G.degree k : ℝ)) • G.adjMatrix ℝ k := by
  let p := F (b i)
  let u := F.symm (b k) i
  let w : V → ℝ := fun l => G.adjMatrix ℝ k l / (G.degree k : ℝ)
  have hleft := mul_basis_left (graphProduct G) b
    (fun j l h => by rw [graph_basis, ite_eq_right h]) (F.symm (b k)) i
  have hright := mul_basis_right (randomWalkProduct G) b
    (fun j l h => by rw [walk_basis, ite_eq_right h]) p k
  rw [graph_basis, ite_eq_left rfl, Pi.basisFun_repr] at hleft
  rw [walk_basis, ite_eq_left rfl, Pi.basisFun_repr] at hright
  have hproduct := hF (b i) (F.symm (b k))
  rw [hleft, map_smul, F.apply_symm_apply, hright] at hproduct
  change u • F (G.adjMatrix ℝ i) = p k • w at hproduct
  have hsq : F (G.adjMatrix ℝ i) = randomWalkProduct G p p := by
    simpa only [graph_basis, ite_self, ite_true, eq_self] using hF (b i) (b i)
  have hdk : (G.degree k : ℝ) ≠ 0 := by exact_mod_cast (degreePos k).ne'
  have hw : ∑ l, w l = 1 := by
    simp only [w, ← Finset.sum_div, adj_row_sum, div_self hdk]
  have hsum := congrArg (fun x : V → ℝ => ∑ l, x l) hproduct
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsq, walk_sum G degreePos,
    hw, mul_one] at hsum
  change u * (p ⬝ᵥ p) = p k at hsum
  have hu : u ≠ 0 := by
    intro h
    exact hs (by simpa [h, p] using hsum.symm)
  funext l
  have hcoord := congr_fun hproduct l
  simp only [Pi.smul_apply, smul_eq_mul] at hcoord ⊢
  change u * F (G.adjMatrix ℝ i) l = p k * (G.adjMatrix ℝ k l / (G.degree k : ℝ)) at hcoord
  rw [← hsum, mul_assoc] at hcoord
  have hh := mul_left_cancel₀ hu hcoord
  rw [hh]
  change (p ⬝ᵥ p) * (G.adjMatrix ℝ k l / (G.degree k : ℝ)) = _
  ring

omit [DecidableEq V] in
private theorem dot_sum_squares {ι : Type*} (s : Finset ι) (p : ι → V → ℝ)
    (ho : ∀ i j, i ≠ j → p i ⬝ᵥ p j = 0) :
    (∑ i ∈ s, p i) ⬝ᵥ (∑ i ∈ s, p i) = ∑ i ∈ s, p i ⬝ᵥ p i := by
  classical
  rw [sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · intro j _ hji
    exact ho i j hji.symm
  · exact fun h => (h hi).elim

/-- The unrestricted isomorphism forces the edge scaling law in the source graph. -/
private theorem edge_scaling (degreePos : ∀ i, 0 < G.degree i)
    (F : (V → ℝ) ≃ₗ[ℝ] (V → ℝ))
    (hF : ∀ x y, F (graphProduct G x y) = randomWalkProduct G (F x) (F y)) :
    ∃ c : V → ℝ, (∀ i, 0 < c i) ∧
      ∀ i j, G.Adj i j → c j = c i ^ 2 / (G.degree i : ℝ) := by
  classical
  let A := G.adjMatrix ℝ
  let p : V → V → ℝ := fun i => F (b i)
  let q : V → ℝ := fun i => p i ⬝ᵥ p i
  have hp (i : V) : p i ≠ 0 := by
    intro h
    exact (Pi.basisFun ℝ V).linearIndependent.ne_zero i (F.injective (by simpa [p] using h))
  have hq (i : V) : 0 < q i := by
    refine lt_of_le_of_ne (Finset.sum_nonneg (fun k _ => mul_self_nonneg (p i k))) ?_
    exact fun h => hp i (dotProduct_self_eq_zero.mp h.symm)
  have ho (i j : V) (hij : i ≠ j) : p i ⬝ᵥ p j = 0 := by
    rw [← walk_sum G degreePos]
    have h := hF (b i) (b j)
    rw [graph_basis, ite_eq_right hij, map_zero] at h
    change ∑ k, randomWalkProduct G (F (b i)) (F (b j)) k = 0
    rw [← h]
    simp
  obtain ⟨σ, hσ⟩ := exists_supported_perm F
  let a : V → ℝ := fun i => q i / (G.degree (σ i) : ℝ)
  have ha (i : V) : 0 < a i := div_pos (hq i) (by exact_mod_cast degreePos (σ i))
  have hrow (i : V) : F (A i) = a i • A (σ i) :=
    image_row G degreePos F hF (hσ i)
  have hsupport (i k : V) (h : p i k ≠ 0) : A k = A (σ i) := by
    have hpos : 0 < q i / (G.degree k : ℝ) := div_pos (hq i) (by exact_mod_cast degreePos k)
    apply row_eq_of_scale G hpos.ne' (ha i).ne'
    exact (image_row G degreePos F hF h).symm.trans (hrow i)
  have hclass (i j : V) : A i = A j ↔ A (σ i) = A (σ j) := by
    constructor
    · intro h
      apply row_eq_of_scale G (ha i).ne' (ha j).ne'
      rw [← hrow i, ← hrow j, h]
    · intro h
      have hh : a j • F (A i) = a i • F (A j) := by
        rw [hrow i, hrow j, h, smul_smul, smul_smul, mul_comm (a j)]
      have hh' : a j • A i = a i • A j := by
        apply F.injective
        simpa only [map_smul] using hh
      exact row_eq_of_scale G (ha j).ne' (ha i).ne' hh'
  have ha_class {i j : V} (h : A i = A j) : a i = a j := by
    have ht := (hclass i j).mp h
    have he := congrArg (fun x : V → ℝ => ∑ k, x k) (congrArg F h)
    rw [hrow i, hrow j, ht] at he
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, A, adj_row_sum] at he
    exact mul_right_cancel₀ (by exact_mod_cast (degreePos (σ j)).ne') he
  have hq_class {i j : V} (h : A i = A j) : q i = q j := by
    have he := ha_class h
    change q i / (G.degree (σ i) : ℝ) = q j / (G.degree (σ j) : ℝ) at he
    rw [degree_of_row_eq G ((hclass i j).mp h)] at he
    exact (div_left_inj' (by exact_mod_cast (degreePos (σ j)).ne')).mp he
  -- The classes are represented as filters. The permutation restricts to a bijection on each.
  let C := fun j => Finset.univ.filter (fun l => A l = A j)
  let χ : V → V → ℝ := fun j k => if k ∈ C j then 1 else 0
  have hcard (j : V) : (C j).card = (C (σ j)).card := by
    have he : (C j).map σ.toEmbedding = C (σ j) := by
      ext k
      obtain ⟨l, rfl⟩ := σ.surjective k
      simp [C, hclass l j]
    rw [← he, Finset.card_map]
  have hχsum (j : V) : χ j = ∑ k ∈ C j, b k := by
    funext l
    simp [χ, Finset.sum_apply, Pi.single_apply]
  have hFχ (j : V) : F (χ j) = ∑ k ∈ C j, p k := by
    rw [hχsum, map_sum]
  have hzero {k l : V} (h : A k ≠ A (σ l)) : p l k = 0 :=
    not_not.mp (fun hne => h (hsupport l k hne))
  have hblock (i j : V) :
      (if G.Adj i j then F (χ j) else 0) =
        if G.Adj (σ i) (σ j) then a i • χ (σ j) else 0 := by
    funext k
    by_cases hk : k ∈ C (σ j)
    · have hkrow : A k = A (σ j) := (Finset.mem_filter.mp hk).2
      have htarget : A (σ i) k = A (σ i) (σ j) := by
        simpa only [A, SimpleGraph.adjMatrix_apply, G.adj_comm (σ i)] using
          congr_fun hkrow (σ i)
      have hsource : F (A i) k = if G.Adj i j then F (χ j) k else 0 := by
        have hsum : F (A i) k = ∑ l, A i l * p l k := by
          have h := congr_fun (congrArg F ((Pi.basisFun ℝ V).sum_repr (A i)).symm) k
          simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Pi.basisFun_repr, p] using h
        rw [hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => A l = A j)]
        have hout : ∑ l ∈ Finset.univ.filter (fun l => ¬ A l = A j), A i l * p l k = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          have hne : A k ≠ A (σ l) := fun he =>
            (Finset.mem_filter.mp hl).2 ((hclass l j).mpr (he.symm.trans hkrow))
          rw [hzero hne, mul_zero]
        rw [hout, add_zero]
        rw [hFχ, Finset.sum_apply]
        have he (l : V) (hl : l ∈ C j) : A i l = A i j := by
          simpa only [A, SimpleGraph.adjMatrix_apply, G.adj_comm i] using
            congr_fun (Finset.mem_filter.mp hl).2 i
        change (∑ l ∈ C j, A i l * p l k) = _
        rw [Finset.sum_congr rfl (fun l hl => by rw [he l hl]), ← Finset.mul_sum]
        by_cases hij : G.Adj i j <;> simp [A, SimpleGraph.adjMatrix_apply, hij]
      have hcoord := congr_fun (hrow i) k
      simp only [Pi.smul_apply, smul_eq_mul, hsource, htarget] at hcoord
      by_cases hij : G.Adj i j <;> by_cases ht : G.Adj (σ i) (σ j) <;>
        simpa [χ, hk, A, SimpleGraph.adjMatrix_apply, hij, ht] using hcoord
    · have hFχzero : F (χ j) k = 0 := by
        rw [hFχ, Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro l hl
        apply hzero
        intro he
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          he.trans ((hclass l j).mp (Finset.mem_filter.mp hl).2)⟩)
      by_cases h₁ : G.Adj i j <;> by_cases h₂ : G.Adj (σ i) (σ j) <;>
        simp [h₁, h₂, χ, hk, hFχzero]
  have hχnz (j : V) : χ j ≠ 0 := by
    intro h
    have hj := congr_fun h j
    simp [χ, C] at hj
  have hadj (i j : V) : G.Adj i j ↔ G.Adj (σ i) (σ j) := by
    constructor
    · intro hij
      by_contra ht
      have h := hblock i j
      rw [ite_eq_left hij, ite_eq_right ht] at h
      exact hχnz j (F.injective (by simpa using h))
    · intro ht
      by_contra hij
      have h := hblock i j
      rw [ite_eq_right hij, ite_eq_left ht] at h
      exact (smul_ne_zero (ha i).ne' (hχnz (σ j))) h.symm
  have hdegree (i : V) : G.degree (σ i) = G.degree i := by
    have hsum := Equiv.sum_comp σ (fun k => A (σ i) k)
    simp only [adj_row_sum, A] at hsum
    have he : (∑ k, A (σ i) (σ k)) = ∑ k, A i k := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [A, SimpleGraph.adjMatrix_apply, ← hadj i k]
    rw [he, adj_row_sum] at hsum
    exact_mod_cast hsum.symm
  have hnorm (j : V) : F (χ j) ⬝ᵥ F (χ j) = (C j).card * q j := by
    rw [hFχ, dot_sum_squares _ _ ho]
    change (∑ k ∈ C j, q k) = _
    calc
      ∑ k ∈ C j, q k = ∑ _k ∈ C j, q j := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hq_class (Finset.mem_filter.mp hk).2
      _ = _ := by simp
  have hχnorm (j : V) : χ j ⬝ᵥ χ j = (C j).card := by
    unfold dotProduct
    simp [χ]
  refine ⟨fun i => Real.sqrt (q i), fun i => Real.sqrt_pos.mpr (hq i), ?_⟩
  intro i j hij
  have he := hblock i j
  rw [ite_eq_left hij, ite_eq_left ((hadj i j).mp hij)] at he
  have hn := hnorm j
  rw [he, smul_dotProduct, dotProduct_smul, hχnorm, ← hcard] at hn
  have hc : (0 : ℝ) < (C j).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨j, by simp [C]⟩
  have hqj : q j = (a i) ^ 2 := by
    apply mul_left_cancel₀ hc.ne'
    simpa only [smul_eq_mul, pow_two, mul_assoc, mul_left_comm, mul_comm] using hn.symm
  change Real.sqrt (q j) = Real.sqrt (q i) ^ 2 / (G.degree i : ℝ)
  rw [hqj, Real.sqrt_sq (ha i).le, Real.sq_sqrt (hq i).le]
  simp [a, hdegree]

omit [DecidableEq V] in
private theorem degree_classification [Nontrivial V] (hconn : G.Connected)
    (c : V → ℝ) (hc : ∀ i, 0 < c i)
    (hedge : ∀ i j, G.Adj i j → c j = c i ^ 2 / (G.degree i : ℝ)) :
    (∃ d : ℕ, G.IsRegularOfDegree d) ∨
      (∃ s t : Set V, s.Nonempty ∧ t.Nonempty ∧ s ∪ t = Set.univ ∧
        G.IsBipartiteWith s t ∧
        (∃ r : ℕ, ∀ v ∈ s, G.degree v = r) ∧
        (∃ q : ℕ, ∀ v ∈ t, G.degree v = q)) := by
  classical
  have hpos (v : V) : 0 < G.degree v := hconn.preconnected.degree_pos_of_nontrivial v
  have htwo {v w x : V} (hvw : G.Adj v w) (hvx : G.Adj v x) : c w = c x :=
    (hedge v w hvw).trans (hedge v x hvx).symm
  have hstep {v w x y : V} (hvw : G.Adj v w) (hxy : G.Adj x y)
      (hvx : c v = c x) (hwy : c w = c y) : G.degree v = G.degree x := by
    have hv := (eq_div_iff (by exact_mod_cast (hpos v).ne')).mp (hedge v w hvw)
    have hx := (eq_div_iff (by exact_mod_cast (hpos x).ne')).mp (hedge x y hxy)
    rw [hvx, hwy, ← hx] at hv
    exact_mod_cast mul_left_cancel₀ (hc y).ne' hv
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (hpos v)
  -- Track an incoming neighbor along a walk, so the forced pair of values alternates.
  have labels (x : V) : ∃ y, G.Adj x y ∧
      ((c x = c v ∧ c y = c w) ∨ (c x = c w ∧ c y = c v)) := by
    obtain ⟨p⟩ := hconn v x
    have propagate {u z : V} (p : G.Walk u z)
        (hu : ∃ y, G.Adj u y ∧
          ((c u = c v ∧ c y = c w) ∨ (c u = c w ∧ c y = c v))) :
        ∃ y, G.Adj z y ∧
          ((c z = c v ∧ c y = c w) ∨ (c z = c w ∧ c y = c v)) := by
      induction p with
      | nil => exact hu
      | @cons u t z hut _ ih =>
        apply ih
        obtain ⟨y, huy, h⟩ := hu
        have he := htwo hut huy
        exact ⟨u, hut.symm, h.elim
          (fun h' => Or.inr ⟨he.trans h'.2, h'.1⟩)
          (fun h' => Or.inl ⟨he.trans h'.2, h'.1⟩)⟩
    exact propagate p ⟨w, hvw, Or.inl ⟨rfl, rfl⟩⟩
  by_cases he : c v = c w
  · left
    refine ⟨G.degree v, fun x => ?_⟩
    obtain ⟨y, hxy, h | h⟩ := labels x
    · exact hstep hxy hvw h.1 h.2
    · exact hstep hxy hvw (h.1.trans he.symm) (h.2.trans he)
  · right
    let s : Set V := {x | c x = c v}
    let t : Set V := {x | c x = c w}
    refine ⟨s, t, ⟨v, rfl⟩, ⟨w, rfl⟩, ?_, ?_, ⟨G.degree v, ?_⟩, ⟨G.degree w, ?_⟩⟩
    · ext x
      obtain ⟨_, _, h | h⟩ := labels x
      · simp [s, t, h.1]
      · simp [s, t, h.1]
    · refine ⟨Set.disjoint_left.mpr (fun x hs ht => he (hs.symm.trans ht)), ?_⟩
      intro x z hxz
      obtain ⟨y, hxy, h | h⟩ := labels x
      · exact Or.inl ⟨h.1, (htwo hxz hxy).trans h.2⟩
      · exact Or.inr ⟨h.1, (htwo hxz hxy).trans h.2⟩
    · intro x hx
      obtain ⟨y, hxy, h | h⟩ := labels x
      · exact hstep hxy hvw h.1 h.2
      · exact (he (hx.symm.trans h.1)).elim
    · intro x hx
      obtain ⟨y, hxy, h | h⟩ := labels x
      · exact (he (h.1.symm.trans hx)).elim
      · exact hstep hxy hvw.symm h.1 h.2

private theorem isomorphic_of_edge_scaling (c : V → ℝ) (hc : ∀ i, c i ≠ 0)
    (hedge : ∀ i j, G.Adj i j → c j = c i ^ 2 / (G.degree i : ℝ)) :
    Isomorphic (graphProduct G) (randomWalkProduct G) := by
  let F : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) :=
    LinearEquiv.piCongrRight (fun i => LinearEquiv.smulOfNeZero ℝ ℝ (c i) (hc i))
  have hF (x : V → ℝ) (j : V) : F x j = c j * x j := rfl
  refine ⟨F, fun x y => ?_⟩
  funext j
  simp only [hF, graph_apply, walk_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : G.Adj i j
  · simp only [SimpleGraph.adjMatrix_apply, ite_eq_left h, one_mul, hedge i j h]
    ring
  · simp [SimpleGraph.adjMatrix_apply, h]

/-- The real isomorphism equivalence of Question 26, including singular adjacency matrices. -/
theorem result {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    Isomorphic (graphProduct G) (randomWalkProduct G) ↔
      (∃ d : ℕ, G.IsRegularOfDegree d) ∨
      (∃ s t : Set V, s.Nonempty ∧ t.Nonempty ∧ s ∪ t = Set.univ ∧
        G.IsBipartiteWith s t ∧
        (∃ r : ℕ, ∀ v ∈ s, G.degree v = r) ∧
        (∃ q : ℕ, ∀ v ∈ t, G.degree v = q)) := by
  classical
  have degreePos (v : V) : 0 < G.degree v := hconn.preconnected.degree_pos_of_nontrivial v
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨c, hc, he⟩ := edge_scaling G degreePos F hF
    exact degree_classification G hconn c hc he
  · rintro (⟨d, hd⟩ | ⟨s, t, hs, ht, _, hpart, ⟨r, hr⟩, ⟨q, hq⟩⟩)
    · have hdpos : (0 : ℝ) < d := by
        obtain ⟨i⟩ := hconn.nonempty
        exact_mod_cast hd i ▸ degreePos i
      apply isomorphic_of_edge_scaling G (fun _ => (d : ℝ)) (fun _ => hdpos.ne')
      intro i j _
      rw [hd i]
      field_simp
    · obtain ⟨v, hv⟩ := hs
      obtain ⟨w, hw⟩ := ht
      have hrpos : (0 : ℝ) < r := by exact_mod_cast hr v hv ▸ degreePos v
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hq w hw ▸ degreePos w
      let a : ℝ := ((r : ℝ) ^ 2 * (q : ℝ)) ^ ((3 : ℝ)⁻¹)
      let d : ℝ := a ^ 2 / (r : ℝ)
      have habase : 0 < (r : ℝ) ^ 2 * (q : ℝ) := by positivity
      have ha : 0 < a := Real.rpow_pos_of_pos habase _
      have hd : 0 < d := div_pos (pow_pos ha _) hrpos
      have hacube : a ^ 3 = (r : ℝ) ^ 2 * (q : ℝ) := by
        simpa [a] using Real.rpow_inv_natCast_pow habase.le (n := 3) (by decide)
      have hreverse : d ^ 2 / (q : ℝ) = a := by
        change (a ^ 2 / (r : ℝ)) ^ 2 / (q : ℝ) = a
        have ha4 : (a ^ 2) ^ 2 = a * ((r : ℝ) ^ 2 * (q : ℝ)) := by
          rw [← hacube]
          ring
        field_simp
        nlinarith [hacube]
      let c : V → ℝ := fun i => if i ∈ s then a else d
      have hc (i : V) : c i ≠ 0 := by
        by_cases h : i ∈ s <;> simp [c, h, ha.ne', hd.ne']
      have hst : ∀ i ∈ t, i ∉ s :=
        fun i hi h => Set.disjoint_left.mp hpart.disjoint h hi
      apply isomorphic_of_edge_scaling G c hc
      intro i j hij
      rcases hpart.mem_of_adj hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · simp [c, hi, hst j hj, hr i hi, d]
      · simp [c, hst i hi, hj, hq i hi, hreverse]

end

end D5.S3.QuadraticForms.EvolutionAlgebras.GraphEvolutionWalkIsomorphism
