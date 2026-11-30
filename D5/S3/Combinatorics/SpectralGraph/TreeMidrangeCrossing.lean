/- GID: D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing
   mirror-E: none(waiver:noncomputational-theorem)
   anchors: []
   utility: none
   digest: The last midrange crossing of a tree has uniform first-order asymptotics. -/

import D5.S3.Combinatorics.SpectralGraph.BonettoSignature
import D5.S3.QuadraticForms.StructuredRankOneInertia
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.LeftRight

/-!
# The first-order law for the last midrange crossing of a tree

Barturén, Oliveira and Trevisan, arXiv:2611.36281v1, Section 7,
Conjecture 7.3. The degree-two forest includes every degree-two vertex and
every edge between such vertices.
-/

set_option autoImplicit false
noncomputable section

open Matrix RHLinalg Finset Unitary
open scoped BigOperators

namespace D5.S3.Combinatorics.SpectralGraph.TreeMidrangeCrossing

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The rank of the midrange eigenvalue, counted from one in increasing order. -/
def midrank (n : ℕ) : ℕ := (n + 1) / 2

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of degree-one vertices. -/
def leaves : ℕ := #{v : V | G.degree v = 1}

/-- The full induced graph on all vertices of degree two. -/
abbrev middleForest : SimpleGraph {v : V // G.degree v = 2} :=
  G.induce {v | G.degree v = 2}

/-- The real Nikiforov matrix. -/
def alphaMatrix (α : ℝ) : Matrix V V ℝ :=
  (1 - α) • G.adjMatrix ℝ + α • G.degMatrix ℝ

private theorem alphaMatrix_hermitian (α : ℝ) : (alphaMatrix G α).IsHermitian :=
  ((G.isHermitian_adjMatrix ℝ).smul (by simp [IsSelfAdjoint])).add
    ((G.isHermitian_degMatrix ℝ).smul (by simp [IsSelfAdjoint]))

private theorem alpha_mean (hT : G.IsTree) (hn : 0 < Fintype.card V) (α : ℝ) :
    (alphaMatrix G α).trace / (Fintype.card V : ℝ) =
      α * (2 - 2 / (Fintype.card V : ℝ)) := by
  classical
  have hE : (#G.edgeFinset : ℝ) + 1 = (Fintype.card V : ℝ) := by
    exact_mod_cast hT.card_edgeFinset
  have hD : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [alphaMatrix, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, (G.trace_adjMatrix (α := ℝ))]
  simp only [smul_zero, zero_add, smul_eq_mul, SimpleGraph.degMatrix, Matrix.trace_diagonal, hD]
  field_simp
  linear_combination 2 * α * hE

/-- The paper's set of successful parameters, using decreasing index n − k
for the one-based increasing rank k. -/
def crossings (hn : 0 < Fintype.card V) : Set ℝ :=
  {α | α ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    (alphaMatrix_hermitian G α).eigenvalues₀
      ⟨Fintype.card V - midrank (Fintype.card V), by unfold midrank; omega⟩ ≤
      (alphaMatrix G α).trace / (Fintype.card V : ℝ)}

/-- The forest rank is counted from one, with multiplicity. -/
def forestEigenvalue (j : ℕ) (hj : 0 < j)
    (hcard : j ≤ Fintype.card {v : V // G.degree v = 2}) : ℝ :=
  ((middleForest G).isHermitian_adjMatrix ℝ).eigenvalues₀
    ⟨Fintype.card {v : V // G.degree v = 2} - j, by omega⟩

private theorem leafDeficit_range (hT : G.IsTree) (hn : 5 ≤ Fintype.card V)
    (hp : leaves G < midrank (Fintype.card V)) :
    0 < midrank (Fintype.card V) - leaves G ∧
    midrank (Fintype.card V) - leaves G ≤ Fintype.card {v : V // G.degree v = 2} := by
  classical
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let hubs := #{v : V | 3 ≤ G.degree v}
  let middle := #{v : V | G.degree v = 2}
  have hd (v : V) : 0 < G.degree v :=
    hT.connected.preconnected.degree_pos_of_nontrivial v
  have hpoint (v : V) : 2 + (if 3 ≤ G.degree v then 1 else 0) ≤
      G.degree v + (if G.degree v = 1 then 1 else 0) := by
    split <;> split <;> have := hd v <;> omega
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) => hpoint v)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_boole] at hsum
  have he := hT.card_edgeFinset
  have hdegree := G.sum_degrees_eq_twice_card_edges
  have hh : hubs + 2 ≤ leaves G := by
    change Fintype.card V * 2 + hubs ≤ (∑ v, G.degree v) + leaves G at hsum
    omega
  have hpartition : leaves G + middle + hubs = Fintype.card V := by
    have hpoint' (v : V) :
        (if G.degree v = 1 then 1 else 0) +
        (if G.degree v = 2 then 1 else 0) +
        (if 3 ≤ G.degree v then 1 else 0) = (1 : ℕ) := by
      split <;> split <;> split <;> have := hd v <;> omega
    have hs := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hpoint' v)
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_id] at hs
    exact hs
  rw [Fintype.card_subtype]
  change 0 < midrank (Fintype.card V) - leaves G ∧
    midrank (Fintype.card V) - leaves G ≤ middle
  unfold midrank at hp ⊢
  omega

private theorem eig_le_zero_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ i ≤ 0 ↔ posIndex hA ≤ i.val := by
  rw [posIndex, card_eigenvalues_reindex hA (fun a => 0 < a)]
  simpa only [not_lt] using (not_congr
    (Tuple.lt_card_gt_iff_apply_gt_of_antitone (j := i) (a := (0 : ℝ))
      hA.eigenvalues₀_antitone)).symm

private theorem affine_hermitian {ι : Type} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (a b : ℝ) :
    (a • A + b • (1 : Matrix ι ι ℝ)).IsHermitian :=
  (hA.smul (by simp [IsSelfAdjoint])).add (isHermitian_one.smul (by simp [IsSelfAdjoint]))

private theorem eigenvalues_affine {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (a b : ℝ) (ha : 0 ≤ a)
    (i : Fin (Fintype.card ι)) :
    (affine_hermitian hA a b).eigenvalues₀ i = a * hA.eigenvalues₀ i + b := by
  classical
  let M : Matrix ι ι ℝ := a • A + b • 1
  let U := hA.eigenvectorUnitary
  let D := diagonal (fun j => a * hA.eigenvalues j + b)
  have hM : M = conjStarAlgAut ℝ _ U D := by
    change a • A + b • 1 = conjStarAlgAut ℝ _ U D
    rw [show D = a • diagonal hA.eigenvalues + b • 1 by
      ext j k
      by_cases h : j = k <;> simp [D, Matrix.diagonal_apply, Matrix.one_apply, h]]
    rw [map_add, map_smul, map_smul, map_one]
    congr 2
    simpa only [U, RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem
  have hc : M.charpoly = D.charpoly := by
    rw [hM, conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  have hr : M.charpoly.roots =
      Multiset.map (fun j => a * hA.eigenvalues₀ j + b) Finset.univ.val := by
    rw [hc, charpoly_diagonal, ← (eigEquiv (n := ι)).prod_comp]
    simp only [D, eigenvalues_eigEquiv]
    rw [Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)
  have hm : M.IsHermitian := affine_hermitian hA a b
  have ha' : Antitone (fun j => a * hA.eigenvalues₀ j + b) :=
    fun _ _ hj => add_le_add_left (mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hj) ha) b
  have hlist := hm.sort_roots_charpoly_eq_eigenvalues₀
  rw [hr] at hlist
  simp_rw [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    Function.comp_def, RCLike.re_to_real, Multiset.coe_sort] at hlist
  rw [List.mergeSort_of_pairwise (by
    simpa only [decide_eq_true_eq, ← List.sortedGE_iff_pairwise] using ha'.sortedGE_ofFn)] at hlist
  exact congrFun (List.ofFn_inj.mp hlist.symm) i

private abbrev Middle := {v : V // G.degree v = 2}
private abbrev Outside := {v : V // G.degree v ≠ 2}

private def splitVertices : Outside G ⊕ Middle G ≃ V :=
  (Equiv.sumComm (Outside G) (Middle G)).trans
    (Equiv.sumCompl (fun v : V => G.degree v = 2))

private def centered (s : ℝ) : Matrix V V ℝ :=
  s • G.adjMatrix ℝ + diagonal (fun v => (G.degree v : ℝ) - 2 + 2 / (Fintype.card V : ℝ))

private theorem centered_hermitian (s : ℝ) : (centered G s).IsHermitian :=
  ((G.isHermitian_adjMatrix ℝ).smul (by simp [IsSelfAdjoint])).add
    (isHermitian_diagonal _)

private def middleAdj : Matrix V V ℝ :=
  Matrix.of fun u v => if G.degree u = 2 ∧ G.degree v = 2 then G.adjMatrix ℝ u v else 0

private def budget (s : ℝ) (v : V) : ℝ :=
  if G.degree v = 2 then 3 * s ^ 2 else 1 / 3

private def comparison (s sign : ℝ) : Matrix V V ℝ :=
  s • middleAdj G + diagonal (fun v =>
    (G.degree v : ℝ) - 2 + 2 / (Fintype.card V : ℝ) + sign * (G.degree v : ℝ) * budget G s v)

private theorem comparison_hermitian (s sign : ℝ) : (comparison G s sign).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro u v
  simp only [comparison, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, middleAdj, Matrix.of_apply,
    star_trivial]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h : G.Adj u v
    · simp [h, h.symm, and_comm]
    · have hn : ¬ G.Adj v u := fun hr => h hr.symm
      simp [h, hn, and_comm]
  · simpa only [star_trivial] using
      (isHermitian_diagonal
        (fun v => (G.degree v : ℝ) - 2 + 2 / (Fintype.card V : ℝ) +
          sign * (G.degree v : ℝ) * budget G s v)).apply u v

private theorem edge_bound (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/3) (x : V → ℝ)
    (u v : V) :
    |(if G.degree u = 2 ∧ G.degree v = 2 then 0 else s * (x u * x v))| ≤
      (budget G s u * (x u)^2 + budget G s v * (x v)^2) / 2 := by
  have ht : 0 ≤ 3 * s^2 := by positivity
  by_cases hu : G.degree u = 2 <;> by_cases hv : G.degree v = 2
  · simp [hu, hv, budget, add_nonneg (mul_nonneg ht (sq_nonneg _))
      (mul_nonneg ht (sq_nonneg _))]
    positivity
  · simp only [hu, hv, and_false, ite_false, budget, ite_true]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x v + 3*s*x u), sq_nonneg (x v - 3*s*x u)]
  · simp only [hu, hv, false_and, ite_false, budget, ite_true]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x u + 3*s*x v), sq_nonneg (x u - 3*s*x v)]
  · simp only [hu, hv, false_and, ite_false, budget]
    rw [abs_mul, abs_of_nonneg hs]
    have hxy : |x u * x v| ≤ ((x u)^2 + (x v)^2) / 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (x u + x v), sq_nonneg (x u - x v)]
    calc
      s * |x u * x v| ≤ (1/3) * |x u * x v| :=
        mul_le_mul_of_nonneg_right hs' (abs_nonneg _)
      _ ≤ (1/3) * (((x u)^2 + (x v)^2) / 2) :=
        mul_le_mul_of_nonneg_left hxy (by norm_num)
      _ = _ := by ring

private theorem hermForm_diagonal_real {ι : Type} [Fintype ι] [DecidableEq ι]
    (d x : ι → ℝ) : hermForm (diagonal d) x = ∑ i, d i * (x i)^2 := by
  simp only [hermForm, RCLike.re_to_real, star_trivial, Matrix.mulVec_diagonal, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem hermForm_smul_real {ι : Type} [Fintype ι]
    (s : ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    hermForm (s • A) x = s * hermForm A x := by
  simp [hermForm, smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem adj_form_difference (s : ℝ) (x : V → ℝ) :
    s * hermForm (G.adjMatrix ℝ) x - s * hermForm (middleAdj G) x =
      ∑ u : V, ∑ v : V, if G.Adj u v then
        (if G.degree u = 2 ∧ G.degree v = 2 then 0 else s * (x u * x v)) else 0 := by
  simp only [hermForm, RCLike.re_to_real, star_trivial, Matrix.mulVec, dotProduct, middleAdj,
    Matrix.of_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  refine Finset.sum_congr rfl (fun v _ => ?_)
  by_cases hm : G.degree u = 2 ∧ G.degree v = 2 <;> by_cases ha : G.Adj u v <;>
    simp [hm, ha, SimpleGraph.adjMatrix_apply] <;> ring

private theorem budget_sum (f : V → ℝ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then (f u + f v) / 2 else 0) =
      ∑ u : V, (G.degree u : ℝ) * f u := by
  have hrow (u : V) (c : ℝ) :
      (∑ v : V, if G.Adj u v then c else 0) = (G.degree u : ℝ) * c := by
    rw [← Finset.sum_filter]
    simp [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hsplit (u v : V) :
      (if G.Adj u v then (f u + f v) / 2 else 0) =
        (if G.Adj u v then f u / 2 else 0) +
        (if G.Adj v u then f v / 2 else 0) := by
    by_cases h : G.Adj u v
    · simp [h, h.symm, add_div]
    · simp [h, show ¬ G.Adj v u from fun h' => h h'.symm]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => if G.Adj v u then f v / 2 else 0)]
  simp_rw [hrow, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun u _ => by ring)

private theorem comparison_forms (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/3) (x : V → ℝ) :
    hermForm (comparison G s (-1)) x ≤ hermForm (centered G s) x ∧
    hermForm (centered G s) x ≤ hermForm (comparison G s 1) x := by
  have hbound (sign : ℝ) (hsgn : |sign| ≤ 1) :
      sign * (s * hermForm (G.adjMatrix ℝ) x - s * hermForm (middleAdj G) x) ≤
        ∑ u : V, (G.degree u : ℝ) * (budget G s u * (x u)^2) := by
    rw [adj_form_difference, budget_sum G (fun u => budget G s u * (x u)^2) |>.symm]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
    by_cases h : G.Adj u v
    · simp only [h, ite_true]
      calc
        sign * _ ≤ |sign * (if G.degree u = 2 ∧ G.degree v = 2 then 0
            else s * (x u * x v))| := le_abs_self _
        _ ≤ |(if G.degree u = 2 ∧ G.degree v = 2 then 0
            else s * (x u * x v))| := by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) hsgn
        _ ≤ _ := edge_bound G s hs hs' x u v
    · simp [h]
  have hcomp (sign : ℝ) :
      hermForm (comparison G s sign) x =
        s * hermForm (middleAdj G) x +
        (∑ u : V, ((G.degree u : ℝ) - 2 + 2 / (Fintype.card V : ℝ)) * (x u)^2) +
        sign * (∑ u : V, (G.degree u : ℝ) * (budget G s u * (x u)^2)) := by
    rw [comparison, hermForm_add, hermForm_smul_real, hermForm_diagonal_real, add_assoc,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun u _ => by ring)
  rw [hcomp, hcomp, centered, hermForm_add, hermForm_smul_real, hermForm_diagonal_real]
  constructor
  · linarith [hbound (-1) (by norm_num)]
  · linarith [hbound 1 (by norm_num)]

private def outsideDiagonal (sign : ℝ) (v : Outside G) : ℝ :=
  (G.degree v : ℝ) - 2 + 2 / (Fintype.card V : ℝ) + sign * (G.degree v : ℝ) / 3

private theorem comparison_blocks (s sign : ℝ) :
    comparison G s sign =
      Matrix.reindex (splitVertices G) (splitVertices G)
        (fromBlocks (diagonal (outsideDiagonal G sign)) 0 0
          (s • (middleForest G).adjMatrix ℝ +
            (2 / (Fintype.card V : ℝ) + sign * (6 * s^2)) • 1)) := by
  ext i j
  obtain ⟨i, rfl⟩ := (splitVertices G).surjective i
  obtain ⟨j, rfl⟩ := (splitVertices G).surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · have hi : (splitVertices G) (Sum.inl i) = i.val := rfl
    have hj : (splitVertices G) (Sum.inl j) = j.val := rfl
    by_cases hij : i = j
    · subst j
      simp [comparison, middleAdj, outsideDiagonal, budget, hi, i.property]
      ring
    · have hv : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simp [comparison, middleAdj, hi, hj, i.property, hv, hij, Matrix.diagonal_apply]
  · have hi : (splitVertices G) (Sum.inl i) = i.val := rfl
    have hj : (splitVertices G) (Sum.inr j) = j.val := rfl
    have hv : i.val ≠ j.val := fun h => i.property (h ▸ j.property)
    simp [comparison, middleAdj, hi, hj, i.property, hv, Matrix.diagonal_apply]
  · have hi : (splitVertices G) (Sum.inr i) = i.val := rfl
    have hj : (splitVertices G) (Sum.inl j) = j.val := rfl
    have hv : i.val ≠ j.val := fun h => j.property (h ▸ i.property)
    simp [comparison, middleAdj, hi, hj, j.property, hv, Matrix.diagonal_apply]
  · have hi : (splitVertices G) (Sum.inr i) = i.val := rfl
    have hj : (splitVertices G) (Sum.inr j) = j.val := rfl
    have ha : (middleForest G).adjMatrix ℝ i j = G.adjMatrix ℝ i.val j.val := rfl
    by_cases hij : i = j
    · subst j
      simp [comparison, middleAdj, hi, ha, budget, i.property]
      ring
    · have hv : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simp [comparison, middleAdj, hi, hj, ha, i.property, j.property, hv, hij,
        Matrix.diagonal_apply, Matrix.one_apply]

open D5.S3.QuadraticForms.StructuredRankOneInertia in
private theorem comparison_count (hT : G.IsTree) (hn : 5 ≤ Fintype.card V)
    (s sign : ℝ) (hsgn : |sign| ≤ 1) :
    posIndex (comparison_hermitian G s sign) =
      Fintype.card (Outside G) - leaves G +
        posIndex (affine_hermitian ((middleForest G).isHermitian_adjMatrix ℝ) s
          (2 / (Fintype.card V : ℝ) + sign * (6 * s^2))) := by
  classical
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let B := (middleForest G).adjMatrix ℝ
  let M := s • B + (2 / (Fintype.card V : ℝ) + sign * (6 * s^2)) • 1
  let hM : M.IsHermitian :=
    affine_hermitian ((middleForest G).isHermitian_adjMatrix ℝ) s _
  have hN : (5 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hN' : (0 : ℝ) < Fintype.card V := by linarith
  have hc := Matrix.charpoly_reindex (splitVertices G)
    (fromBlocks (diagonal (outsideDiagonal G sign)) 0 0 M)
  rw [← comparison_blocks] at hc
  have hpos {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
      posIndex hA = A.charpoly.roots.countP (fun a : ℝ => 0 < a) := by
    rw [hA.roots_charpoly_eq_eigenvalues, Multiset.countP_map]
    rfl
  have hb : posIndex (comparison_hermitian G s sign) =
      posIndex (blockHermitian (isHermitian_diagonal (outsideDiagonal G sign)) hM) := by
    rw [hpos, hpos, hc]
  rw [hb, (block_counts (diagonal (outsideDiagonal G sign)) M
    (isHermitian_diagonal (outsideDiagonal G sign)) hM).1, (diagonal_counts _).1]
  have hsign := abs_le.mp hsgn
  have hdiag (v : Outside G) : 0 < outsideDiagonal G sign v ↔ G.degree v ≠ 1 := by
    have hd := hT.connected.preconnected.degree_pos_of_nontrivial v.val
    have htwothirds : 2 / (Fintype.card V : ℝ) < 2/3 := by
      rw [div_lt_iff₀ hN']
      linarith
    have hf : 0 < 2 / (Fintype.card V : ℝ) := by positivity
    unfold outsideDiagonal
    by_cases h : G.degree v = 1
    · simp only [h, Nat.cast_one, ne_eq, not_true_eq_false, iff_false, not_lt]
      linarith
    · have h3 : 3 ≤ G.degree v := by have := v.property; omega
      have h3' : (3 : ℝ) ≤ G.degree v := by exact_mod_cast h3
      have hh := mul_le_mul_of_nonneg_right hsign.1 (show (0 : ℝ) ≤ G.degree v by positivity)
      simp only [h, ne_eq, not_false_eq_true, iff_true]
      linarith
  simp_rw [hdiag]
  have hLeaves : Fintype.card {v : Outside G // G.degree v = 1} = leaves G := by
    rw [leaves, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun v => ⟨v.val.val, v.property⟩
        invFun := fun v => ⟨⟨v.val, by rw [v.property]; decide⟩, v.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_subtype_compl, hLeaves]

private theorem scalar_sign_comparisons (hT : G.IsTree) (hn : 5 ≤ Fintype.card V)
    (hp : leaves G < midrank (Fintype.card V))
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/3) :
    let n := Fintype.card V
    let j := midrank n - leaves G
    let theta := forestEigenvalue G j (leafDeficit_range G hT hn hp).1
      (leafDeficit_range G hT hn hp).2
    let index := ⟨n - midrank n, by unfold midrank; omega⟩
    (2 / (n : ℝ) + s * theta + 6*s^2 ≤ 0 →
      (centered_hermitian G s).eigenvalues₀ index ≤ 0) ∧
    ((centered_hermitian G s).eigenvalues₀ index ≤ 0 →
      2 / (n : ℝ) + s * theta - 6*s^2 ≤ 0) := by
  dsimp only
  have hj : midrank (Fintype.card V) - leaves G ≤ Fintype.card (Middle G) :=
    (leafDeficit_range G hT hn hp).2
  have hc : Fintype.card (Outside G) + Fintype.card (Middle G) = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (splitVertices G)
  have hpl : leaves G ≤ Fintype.card (Outside G) := by
    rw [leaves, ← Fintype.card_subtype]
    exact Fintype.card_le_of_injective
      (fun v : {v : V // G.degree v = 1} => (⟨v.val, by rw [v.property]; decide⟩ : Outside G))
      (fun _ _ h => Subtype.ext (congrArg (fun v : Outside G => v.val) h))
  have hcompare (sign : ℝ) (hsgn : |sign| ≤ 1) :
      posIndex (comparison_hermitian G s sign) ≤ Fintype.card V - midrank (Fintype.card V) ↔
        2 / (Fintype.card V : ℝ) +
          s * forestEigenvalue G (midrank (Fintype.card V) - leaves G)
            (leafDeficit_range G hT hn hp).1 hj + sign * (6*s^2) ≤ 0 := by
    rw [comparison_count G hT hn s sign hsgn]
    have hjpos := (leafDeficit_range G hT hn hp).1
    have hindex : Fintype.card (Middle G) - (midrank (Fintype.card V) - leaves G) <
        Fintype.card (Middle G) := by omega
    have he := eig_le_zero_iff
      (affine_hermitian ((middleForest G).isHermitian_adjMatrix ℝ) s
        (2 / (Fintype.card V : ℝ) + sign * (6 * s^2)))
      ⟨Fintype.card (Middle G) - (midrank (Fintype.card V) - leaves G), hindex⟩
    rw [eigenvalues_affine ((middleForest G).isHermitian_adjMatrix ℝ) s
      (2 / (Fintype.card V : ℝ) + sign * (6 * s ^ 2)) hs] at he
    have hi : Fintype.card V - midrank (Fintype.card V) =
        (Fintype.card (Outside G) - leaves G) +
        (Fintype.card (Middle G) - (midrank (Fintype.card V) - leaves G)) := by omega
    rw [hi, Nat.add_le_add_iff_left, ← he]
    let e := forestEigenvalue G (midrank (Fintype.card V) - leaves G) hjpos hj
    change (s * e + (2 / (Fintype.card V : ℝ) + sign * (6 * s ^ 2)) ≤ 0) ↔
      (2 / (Fintype.card V : ℝ) + s * e + sign * (6 * s ^ 2) ≤ 0)
    rw [← add_assoc, add_comm (s * e)]
  have hupper := D5.S3.Combinatorics.SpectralGraph.BonettoSignature.posIndex_le_of_form
    (centered_hermitian G s) (comparison_hermitian G s 1)
    (fun x hx => hx.trans_le (comparison_forms G s hs hs' x).2)
  have hlower := D5.S3.Combinatorics.SpectralGraph.BonettoSignature.posIndex_le_of_form
    (comparison_hermitian G s (-1)) (centered_hermitian G s)
    (fun x hx => hx.trans_le (comparison_forms G s hs hs' x).1)
  rw [eig_le_zero_iff]
  constructor
  · intro h
    exact hupper.trans ((hcompare 1 (by norm_num)).2 (by simpa using h))
  · intro h
    have h' := (hcompare (-1) (by norm_num)).1 (hlower.trans h)
    linarith

private theorem eigenvalue_mono {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hform : ∀ x, hermForm A x ≤ hermForm B x) (i : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  let b := -(hB.eigenvalues₀ i)
  let hA' := affine_hermitian hA 1 b
  let hB' := affine_hermitian hB 1 b
  have hB0 : hB'.eigenvalues₀ i ≤ 0 := by
    change (affine_hermitian hB 1 b).eigenvalues₀ i ≤ 0
    rw [eigenvalues_affine hB 1 b (by norm_num)]
    simp [b]
  have hidx := D5.S3.Combinatorics.SpectralGraph.BonettoSignature.posIndex_le_of_form
    hA' hB' (fun x hx => by
      change 0 < hermForm (1 • A + b • (1 : Matrix ι ι ℝ)) x at hx
      change 0 < hermForm (1 • B + b • (1 : Matrix ι ι ℝ)) x
      simp only [one_smul, hermForm_add] at hx ⊢
      exact hx.trans_le (add_le_add_left (hform x) (hermForm (b • (1 : Matrix ι ι ℝ)) x)))
  have ha0 := (eig_le_zero_iff hA' i).2 (hidx.trans ((eig_le_zero_iff hB' i).1 hB0))
  change (affine_hermitian hA 1 b).eigenvalues₀ i ≤ 0 at ha0
  rw [eigenvalues_affine hA 1 b (by norm_num), one_mul] at ha0
  exact sub_nonpos.mp ha0

private theorem finite_form_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |hermForm A x| ≤ C * ∑ i, ‖x i‖^2 := by
  let C := ∑ i, |hA.eigenvalues i|
  refine ⟨C, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro x
  have hAx : A *ᵥ x = specMap hA id *ᵥ x := by rw [specMap_id]
  unfold hermForm
  rw [hAx, hermForm_specMap hA id x, ← sum_normSq_unitary_mulVec hA x, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (a := ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ x) i‖ ^ 2) (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => abs_nonneg (hA.eigenvalues j)) hi) (sq_nonneg _)

private theorem centered_eigenvalue_continuous (i : Fin (Fintype.card V)) :
    Continuous (fun s : ℝ => (centered_hermitian G s).eigenvalues₀ i) := by
  obtain ⟨C, hC, hform⟩ := finite_form_bound (G.isHermitian_adjMatrix ℝ)
  have hdir (s t : ℝ) :
      (centered_hermitian G s).eigenvalues₀ i ≤
        (centered_hermitian G t).eigenvalues₀ i + C * |s - t| := by
    let hshift := affine_hermitian (centered_hermitian G t) 1 (C * |s-t|)
    have hlo := eigenvalue_mono (centered_hermitian G s) hshift (fun x => by
      have hh :
          (s-t) * hermForm (G.adjMatrix ℝ) x ≤
            C * |s-t| * ∑ v, ‖x v‖^2 := calc
        _ ≤ |(s-t) * hermForm (G.adjMatrix ℝ) x| := le_abs_self _
        _ = |s-t| * |hermForm (G.adjMatrix ℝ) x| := abs_mul _ _
        _ ≤ |s-t| * (C * ∑ v, ‖x v‖^2) :=
          mul_le_mul_of_nonneg_left (hform x) (abs_nonneg _)
        _ = _ := by ring
      change hermForm (centered G s) x ≤
        hermForm (1 • centered G t + (C * |s-t|) • (1 : Matrix V V ℝ)) x
      simp only [one_smul, centered, hermForm_add, hermForm_smul_real, hermForm_one]
      linarith) i
    change _ ≤ (affine_hermitian (centered_hermitian G t) 1 (C * |s-t|)).eigenvalues₀ i at hlo
    rwa [eigenvalues_affine _ _ _ (by norm_num), one_mul] at hlo
  let K : NNReal := ⟨C, hC⟩
  have hlip : LipschitzWith K (fun s : ℝ => (centered_hermitian G s).eigenvalues₀ i) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    change |_ - _| ≤ C * |s-t|
    have h₁ := hdir s t
    have h₂ := hdir t s
    rw [abs_sub_comm t s] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact hlip.continuous

private theorem alpha_centered (α : ℝ) (hα : 0 < α) (i : Fin (Fintype.card V)) :
    (alphaMatrix_hermitian G α).eigenvalues₀ i ≤ α * (2 - 2 / (Fintype.card V : ℝ)) ↔
    (centered_hermitian G ((1-α)/α)).eigenvalues₀ i ≤ 0 := by
  have hm : α • centered G ((1-α)/α) +
      (α * (2 - 2 / (Fintype.card V : ℝ))) • (1 : Matrix V V ℝ) = alphaMatrix G α := by
    ext u v
    by_cases huv : u = v
    · subst v
      simp [centered, alphaMatrix, SimpleGraph.degMatrix, mul_div_cancel₀, hα.ne']
      field_simp <;> ring
    · simp [centered, alphaMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply,
        Matrix.one_apply, huv]
      field_simp
  have he := eigenvalues_affine (centered_hermitian G ((1-α)/α)) α
    (α * (2 - 2 / (Fintype.card V : ℝ))) hα.le i
  have he' : (alphaMatrix_hermitian G α).eigenvalues₀ i =
      α * (centered_hermitian G ((1-α)/α)).eigenvalues₀ i +
        α * (2 - 2 / (Fintype.card V : ℝ)) := by
    rw [← he]
    have congr_eig (M N : Matrix V V ℝ) (e : M = N)
        (hM : M.IsHermitian) (hN : N.IsHermitian) :
        hN.eigenvalues₀ i = hM.eigenvalues₀ i := by subst N; rfl
    exact congr_eig _ _ hm _ _
  rw [he', add_le_iff_nonpos_left]
  exact ⟨fun h => nonpos_of_mul_nonpos_right h hα, mul_nonpos_of_nonneg_of_nonpos hα.le⟩

private theorem witness (n κ : ℝ) (hn : 0 < n) (hκ : 0 < κ)
    (h1 : 9 ≤ n * κ) (h2 : 54 ≤ n * κ^2) :
    let s := 3 / (n * κ)
    0 < s ∧ s ≤ 1/3 ∧ 2/n - κ*s + 6*s^2 ≤ 0 := by
  dsimp only
  have hprod := mul_pos hn hκ
  refine ⟨div_pos (by norm_num) hprod, (div_le_iff₀ hprod).mpr (by linarith), ?_⟩
  have hcancel : κ * (3 / (n * κ)) = 3/n := by field_simp
  rw [hcancel]
  have hq : 6 * (3 / (n * κ))^2 ≤ 1/n := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hprod) hn]
    nlinarith [mul_le_mul_of_nonneg_left h2 hn.le]
  calc
    _ ≤ 2/n - 3/n + 1/n := add_le_add_right hq _
    _ = 0 := by ring

/-- Quantitative first-order law at the actual largest successful parameter. -/
theorem quantitative (hT : G.IsTree) (hn : 5 ≤ Fintype.card V)
    (hp : leaves G < midrank (Fintype.card V)) :
    let n := Fintype.card V
    let j := midrank n - leaves G
    ∃ (hj : 0 < j) (hcard : j ≤ Fintype.card {v : V // G.degree v = 2}),
      let θ := forestEigenvalue G j hj hcard
      let κ := -θ
      0 < κ → 9 ≤ (n : ℝ) * κ → 54 ≤ (n : ℝ) * κ^2 →
      ∃ α₀, IsGreatest (crossings G (by omega)) α₀ ∧
        |(1-α₀) - 2/(2-(n : ℝ)*θ)| ≤ 54/(κ^3*(n : ℝ)^2) := by
  dsimp only
  obtain ⟨hj, hcard⟩ := leafDeficit_range G hT hn hp
  refine ⟨hj, hcard, ?_⟩
  let n : ℝ := Fintype.card V
  let θ := forestEigenvalue G (midrank (Fintype.card V) - leaves G) hj hcard
  let κ := -θ
  change 0 < κ → 9 ≤ n*κ → 54 ≤ n*κ^2 →
    ∃ α₀, IsGreatest (crossings G (by omega)) α₀ ∧ |(1-α₀)-2/(2-n*θ)| ≤ 54/(κ^3*n^2)
  intro hκ h1 h2
  have hn' : 0 < n := by dsimp [n]; positivity
  let i : Fin (Fintype.card V) := ⟨Fintype.card V - midrank (Fintype.card V), by
    unfold midrank; omega⟩
  let S : Set ℝ := Set.Icc 0 1 ∩ {s | (centered_hermitian G s).eigenvalues₀ i ≤ 0}
  let sPlus := 3 / (n*κ)
  obtain ⟨hspos, hsmax, hscalar⟩ := witness n κ hn' hκ h1 h2
  have hscalar' : 2/n + sPlus*θ + 6*sPlus^2 ≤ 0 := by
    dsimp only [sPlus, κ] at *
    linarith
  have hS : sPlus ∈ S :=
    ⟨⟨hspos.le, hsmax.trans (by norm_num)⟩,
      (scalar_sign_comparisons G hT hn hp sPlus hspos.le hsmax).1 hscalar'⟩
  have hc : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage (centered_eigenvalue_continuous G i))
  obtain ⟨s₀, hs₀, hleast⟩ := hc.exists_isLeast ⟨sPlus, hS⟩
  have h0 : 0 ≤ s₀ := hs₀.1.1
  have hsmall : s₀ ≤ sPlus := hleast hS
  have h13 : s₀ ≤ 1/3 := hsmall.trans hsmax
  have hcomp0 := scalar_sign_comparisons G hT hn hp s₀ h0 h13
  have hb_le : 2/n + s₀*θ - 6*s₀^2 ≤ 0 := hcomp0.2 hs₀.2
  have h0pos : 0 < s₀ := by
    refine h0.lt_of_ne' (fun hz => ?_)
    rw [hz] at hb_le
    simp at hb_le
    exact (div_pos (by norm_num) hn').not_ge hb_le
  have hb_ge : 0 ≤ 2/n + s₀*θ + 6*s₀^2 := by
    by_contra! h
    let U : Set ℝ := {s | 2/n + s*θ + 6*s^2 < 0}
    have hopen : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hmem : s₀ ∈ U ∩ Set.Ioi 0 := ⟨h, h0pos⟩
    have hnhds := (hopen.inter isOpen_Ioi).mem_nhds hmem
    obtain ⟨t, htlt, htu, htpos⟩ := Filter.Eventually.exists_lt hnhds
    have ht013 : t ≤ 1/3 := htlt.le.trans h13
    have htS : t ∈ S := ⟨⟨htpos.le, ht013.trans (by norm_num)⟩,
      (scalar_sign_comparisons G hT hn hp t htpos.le ht013).1 htu.le⟩
    exact htlt.not_ge (hleast htS)
  have hθneg : θ < 0 := by
    change 0 < -θ at hκ
    linarith
  have herror : |s₀ - 2/(n*κ)| ≤ 54/(κ^3*n^2) := by
    have he : |κ * (s₀ - 2/(n*κ))| ≤ 6*s₀^2 := by
      have heq : κ * (s₀ - 2/(n*κ)) = -(2/n + s₀*θ) := by
        dsimp only [κ]
        field_simp [hθneg.ne, hn'.ne']
        <;> ring
      rw [heq, abs_neg, abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hκ] at he
    have hsquare := pow_le_pow_left₀ h0 hsmall 2
    apply (le_div_iff₀ (by positivity : 0 < κ^3*n^2)).2
    have ht := mul_le_mul_of_nonneg_right he (show 0 ≤ κ^2*n^2 by positivity)
    have hts := mul_le_mul_of_nonneg_right hsquare
      (show 0 ≤ 6*(κ^2*n^2) by positivity)
    have hid : sPlus^2 * (6*(κ^2*n^2)) = 54 := by
      dsimp [sPlus]
      field_simp <;> ring
    nlinarith only [ht, hts, hid]
  let α₀ := 1/(1+s₀)
  have ha₀ : 0 < α₀ := by dsimp [α₀]; positivity
  have hparam : (1-α₀)/α₀ = s₀ := by
    dsimp [α₀]
    field_simp <;> ring
  have ha₀I : α₀ ∈ Set.Icc (1/2 : ℝ) 1 := by
    constructor
    · apply (le_div_iff₀ (by linarith : 0 < 1+s₀)).2
      linarith
    · exact (div_le_iff₀ (by linarith : 0 < 1+s₀)).2 (by linarith)
  refine ⟨α₀, ⟨⟨ha₀I, ?_⟩, ?_⟩, ?_⟩
  · change (alphaMatrix_hermitian G α₀).eigenvalues₀ i ≤
      (alphaMatrix G α₀).trace / (Fintype.card V : ℝ)
    rw [alpha_mean G hT (by omega)]
    exact (alpha_centered G α₀ ha₀ i).2 (by rw [hparam]; exact hs₀.2)
  · intro α hα
    have hαpos : 0 < α := lt_of_lt_of_le (by norm_num) hα.1.1
    let t := (1-α)/α
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hα.1.2) hαpos.le
    have ht1 : t ≤ 1 := (div_le_one hαpos).2 (by have := hα.1.1; linarith)
    have hh := hα.2
    change (alphaMatrix_hermitian G α).eigenvalues₀ i ≤
      (alphaMatrix G α).trace / (Fintype.card V : ℝ) at hh
    rw [alpha_mean G hT (by omega)] at hh
    have htS : t ∈ S := ⟨⟨ht0, ht1⟩, (alpha_centered G α hαpos i).1 hh⟩
    have ht := (le_div_iff₀ hαpos).1 (hleast htS)
    exact (le_div_iff₀ (by linarith : 0 < 1+s₀)).2 (by nlinarith)
  · let t := 2/(n*κ)
    have ht : 0 ≤ t := by positivity
    have hcal : 1-α₀ - 2/(2-n*θ) = (s₀-t)/((1+s₀)*(1+t)) := by
      have hnt : 0 < n * κ := mul_pos hn' hκ
      have heq : 2 - n * θ = 2 + n * κ := by
        dsimp only [κ]
        ring
      have ht' : 0 < 1 + t := by linarith
      have hs' : 0 < 1 + s₀ := by linarith
      have hd : 0 < 2 + n * κ := by linarith
      rw [heq]
      calc
        1 - α₀ - 2 / (2 + n * κ) =
            1 - 1 / (1 + s₀) - t / (1 + t) := by
          have hfrac : 2 / (2 + n * κ) = t / (1 + t) := by
            calc
              _ = t / (1 + 2 / (n * κ)) := by
                apply (div_eq_div_iff hd.ne' ht'.ne').2
                dsimp only [t]
                field_simp [hnt.ne']
                <;> ring
              _ = _ := rfl
          rw [hfrac]
        _ = _ := by field_simp [hs'.ne', ht'.ne']; ring
    rw [hcal, abs_div, abs_of_pos (by positivity : 0 < (1+s₀)*(1+t))]
    exact (div_le_self (abs_nonneg _)
      (by nlinarith [mul_nonneg h0 ht] : 1 ≤ (1+s₀)*(1+t))).trans herror

/-- The error is uniformly little-o of the reciprocal of the vertex count. -/
theorem result (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (T : SimpleGraph W) [DecidableRel T.Adj], T.IsTree →
      N ≤ Fintype.card W →
      leaves T < midrank (Fintype.card W) →
      ∃ (hj : 0 < midrank (Fintype.card W) - leaves T)
        (hcard : midrank (Fintype.card W) - leaves T ≤
          Fintype.card {v : W // T.degree v = 2}),
        let n := (Fintype.card W : ℝ)
        let θ := forestEigenvalue T (midrank (Fintype.card W) - leaves T) hj hcard
        θ ≤ -δ →
        ∃ (hn : 0 < Fintype.card W) (α₀ : ℝ), IsGreatest (crossings T hn) α₀ ∧
          |(1-α₀) - 2/(2-n*θ)| ≤ ε/n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 5 (max (9/δ) (max (54/δ^2) (54/(δ^3*ε)))))
  refine ⟨N, ?_⟩
  intro W _ _ T _ hT hNW hp
  let n := (Fintype.card W : ℝ)
  have hnN : (N : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hNW
  have hn5 : (5 : ℝ) ≤ n := ((le_max_left _ _).trans hN.le).trans hnN
  have hn5' : 5 ≤ Fintype.card W := by dsimp [n] at hn5; exact_mod_cast hn5
  have hn : 0 < n := by positivity
  obtain ⟨hj, hcard, hquant⟩ := quantitative T hT hn5' hp
  refine ⟨hj, hcard, ?_⟩
  dsimp only
  let θ := forestEigenvalue T (midrank (Fintype.card W) - leaves T) hj hcard
  let κ := -θ
  intro hθ
  have hκδ : δ ≤ κ := by dsimp [κ, θ]; linarith
  have hκ := hδ.trans_le hκδ
  have hthreshold := ((le_max_right _ _).trans hN.le).trans hnN
  have hthreshold' := (le_max_right (9/δ) _).trans hthreshold
  have h1 : 9 ≤ n * κ := by
    have h := (div_le_iff₀ hδ).1 ((le_max_left _ _).trans hthreshold)
    exact h.trans (mul_le_mul_of_nonneg_left hκδ hn.le)
  have h2 : 54 ≤ n * κ^2 := by
    have h := (div_le_iff₀ (sq_pos_of_pos hδ)).1 ((le_max_left _ _).trans hthreshold')
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hκδ 2) hn.le)
  obtain ⟨α₀, hα₀, herr⟩ := hquant hκ h1 h2
  have hden := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hκδ 3)
    (sq_nonneg n)
  have herrδ : |(1-α₀)-2/(2-n*θ)| ≤ 54/(δ^3*n^2) := by
    refine herr.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
  refine ⟨by omega, α₀, hα₀, herrδ.trans ?_⟩
  have hε' : 54 ≤ n*(δ^3*ε) :=
    (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hthreshold')
  rw [div_le_div_iff₀ (by positivity) hn]
  nlinarith only [mul_le_mul_of_nonneg_left hε' hn.le]



end D5.S3.Combinatorics.SpectralGraph.TreeMidrangeCrossing

