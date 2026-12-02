/- GID: D5/S3/Combinatorics/Graph/SecondZagreb/BookModel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SecondZagreb/BookModel
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: [mathlib/module/Mathlib.Basic.Real.Basic, mathlib/module/Mathlib.Combinatorics.SimpleGraph.AdjMatrix, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Analysis.Matrix.PosDef, mathlib/module/Mathlib.Combinatorics.SimpleGraph.DegreeSum, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: The degree-product matrix and the order and cyclomatic number of the balanced book. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! The degree-product matrix and the order and cyclomatic number of the balanced book. -/

namespace WangNewtonWang

section Localization

open Matrix Finset

variable {V : Type*}

/-- The weight at an edge is the product of its endpoint masses. -/
noncomputable def weightedAdj (G : SimpleGraph V) (x : V → ℝ) : Matrix V V ℝ :=
  letI := Classical.decRel G.Adj
  fun i j => if G.Adj i j then x i * x j else 0

theorem weightedAdj_nonneg (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (i j : V) :
    0 ≤ weightedAdj G x i j := by
  classical
  simp [weightedAdj, apply_ite (fun y : ℝ => 0 ≤ y), mul_nonneg (hx i) (hx j)]

variable [Fintype V]

private theorem weightedAdj_row_bound (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) (i : V) :
    ∑ j, weightedAdj G x i j ≤ x i * (1 - x i) := by
  classical
  calc
    _ ≤ ∑ j, if j = i then 0 else x i * x j := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hji : j = i
      · subst j
        simp [weightedAdj]
      · by_cases h : G.Adj i j <;> simp [weightedAdj, h, hji, mul_nonneg (hx i) (hx j)]
    _ = x i * (1 - x i) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [ite_true, add_zero]
      have h := Finset.sum_erase_add Finset.univ x (mem_univ i)
      rw [hsum] at h
      have hei : ∑ j ∈ Finset.univ.erase i, (if j = i then (0 : ℝ) else x i * x j) =
          ∑ j ∈ Finset.univ.erase i, x i * x j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [(Finset.mem_erase.mp hj).1]
      rw [hei, ← Finset.mul_sum, (eq_sub_of_add_eq h)]

/-- A nonzero eigenvector of a nonnegative matrix certifies a row sum
at least as large as the modulus of the eigenvalue. -/
private theorem exists_row_ge_eigenvalue {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {z : V → ℝ} (hz : z ≠ 0) {r : ℝ} (he : A *ᵥ z = r • z) :
    ∃ i, |r| ≤ ∑ j, A i j := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |z i|)
    ⟨j, Finset.mem_univ j⟩
  have hi0 : 0 < |z i| := (abs_pos.mpr hj).trans_le (hi j (mem_univ j))
  refine ⟨i, le_of_mul_le_mul_right ?_ hi0⟩
  calc
    |r| * |z i| = |∑ j, A i j * z j| := by
      have h := congrFun he i
      change (∑ j, A i j * z j) = r * z i at h
      rw [h, abs_mul]
    _ ≤ ∑ j, |A i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ j, A i j) * |z i| := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (hA i j)]
      exact mul_le_mul_of_nonneg_left (hi j hj) (hA i j)

/-- Quantitative localization on an edge from a lower bound on a positive
eigenvalue of the mass-weighted adjacency matrix. -/
theorem exists_adj_sq_sub_half_le (G : SimpleGraph V) {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1)
    {z : V → ℝ} (hz : z ≠ 0) {r : ℝ} (hr : r ≠ 0)
    (he : weightedAdj G x *ᵥ z = r • z) :
    ∃ u v, G.Adj u v ∧ (x u - 1/2)^2 ≤ 1/4 - 4*r^2 ∧
                         (x v - 1/2)^2 ≤ 1/4 - 4*r^2 := by
  classical
  let A := weightedAdj G x
  let R : V → ℝ := fun i => ∑ j, A i j
  have hA (i j : V) : 0 ≤ A i j := weightedAdj_nonneg G hx i j
  have hR (i : V) : R i ≤ 1/4 - (x i-1/2)^2 := by
    have h := weightedAdj_row_bound G hx hsum i
    change R i ≤ x i * (1-x i) at h
    convert h using 1
    ring
  have hRmax (i : V) : R i ≤ 1/4 := by linarith [hR i, sq_nonneg (x i-1/2)]
  have he₂ : (A*A) *ᵥ z = r^2 • z := by
    rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he, smul_smul, pow_two]
  obtain ⟨u, hu⟩ := exists_row_ge_eigenvalue
    (fun i j => Finset.sum_nonneg (fun k _ => mul_nonneg (hA i k) (hA k j))) hz he₂
  have hsum₂ : ∑ j, (A*A) u j = ∑ k, A u k * R k := by
    simp only [Matrix.mul_apply, R, Finset.mul_sum]
    exact Finset.sum_comm
  change |r ^ 2| ≤ ∑ j, (A * A) u j at hu
  rw [hsum₂, abs_of_nonneg (sq_nonneg r)] at hu
  have bound (c : ℝ) (hc : ∀ k, G.Adj u k → R k ≤ c) :
      ∑ k, A u k * R k ≤ R u * c := by
    dsimp [R]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : G.Adj u k
    · exact mul_le_mul_of_nonneg_left (hc k hk) (hA u k)
    · simp [A, weightedAdj, hk]
  have hurow : 4*r^2 ≤ R u := by linarith [hu.trans (bound (1/4) (fun k _ => hRmax k))]
  have hgood : ∃ v, G.Adj u v ∧ 4*r^2 ≤ R v := by
    by_contra! h
    have hrpos : 0 < r^2 := sq_pos_of_ne_zero hr
    have hadj : ∃ v, G.Adj u v := by
      by_contra! hn
      have hzero : R u = 0 := by simp [R, A, weightedAdj, hn]
      linarith
    obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image (Finset.univ.filter (G.Adj u)) R
      (by simpa [Finset.Nonempty] using hadj : (Finset.univ.filter (G.Adj u)).Nonempty)
    have hvadj := (Finset.mem_filter.mp hv).2
    have hv0 : 0 ≤ R v := Finset.sum_nonneg (fun k _ => hA v k)
    have hu' := hu.trans (bound (R v) (fun k hk => hvmax k (by simp [hk])))
    have huv := mul_le_mul_of_nonneg_right (hRmax u) hv0
    linarith [h v hvadj]
  obtain ⟨v, hv, hvrow⟩ := hgood
  exact ⟨u,v,hv, by linarith [hR u], by linarith [hR v]⟩

end Localization

section Model

open Matrix Finset
open scoped ENNReal

variable {V : Type*} [Fintype V]

/-- Real-valued degree of a vertex. -/
noncomputable def degree (G : SimpleGraph V) (v : V) : ℝ :=
  letI := Classical.decRel G.Adj
  G.degree v

/-- Second Zagreb matrix. -/
noncomputable def zagreb (G : SimpleGraph V) : Matrix V V ℝ :=
  weightedAdj G (degree G)

/-- Cyclomatic number as an edge-vertex count for connected graphs. -/
noncomputable def graphExcess (G : SimpleGraph V) : ℤ :=
  letI := Classical.decRel G.Adj
  (G.edgeFinset.card : ℤ) - Fintype.card V + 1

/-- The spectral radius of the Zagreb matrix, using the complex spectrum. -/
noncomputable def zagrebRadius (G : SimpleGraph V) [DecidableEq V] : ℝ :=
  (spectralRadius ℂ ((zagreb G).map (algebraMap ℝ ℂ))).toReal

private theorem zagreb_eq_DAD [DecidableEq V] (G : SimpleGraph V) :
    zagreb G = diagonal (degree G) *
      (letI := Classical.decRel G.Adj; G.adjMatrix ℝ) * diagonal (degree G) := by
  classical
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j <;> simp [zagreb, weightedAdj, h]

/-- Two hubs, then common neighbours, then the two groups of leaves. -/
abbrev HubVertex (q a b : ℕ) := Fin 2 ⊕ (Fin q ⊕ (Fin a ⊕ Fin b))

/-- The two-hub graph with q common neighbours and a,b private leaves. -/
def hubGraph (q a b : ℕ) : SimpleGraph (HubVertex q a b) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inl _ => True
    | .inl i, .inr (.inr (.inl _)) => i = 0
    | .inr (.inr (.inl _)), .inl i => i = 0
    | .inl i, .inr (.inr (.inr _)) => i = 1
    | .inr (.inr (.inr _)), .inl i => i = 1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (i | w) (j | z)
    · exact Ne.symm
    · rcases z with z | (z | z) <;> exact id
    · rcases w with w | (w | w) <;> exact id
    · rcases w with w | (w | w) <;> rcases z with z | (z | z) <;> exact id⟩
  loopless := ⟨by
    rintro (i | w)
    · exact fun h => h rfl
    · rcases w with w | (w | w) <;> exact id⟩

abbrev lowerLeaves (n q : ℕ) := (n - q - 2) / 2
abbrev upperLeaves (n q : ℕ) := (n - q - 2 + 1) / 2

/-- The explicit balanced book graph from Conjecture 6.1. -/
def balancedHubGraph (n q : ℕ) : SimpleGraph (HubVertex q (upperLeaves n q) (lowerLeaves n q)) :=
  hubGraph q (upperLeaves n q) (lowerLeaves n q)

private theorem card_balancedHubVertex {n q : ℕ} (hn : q+2 ≤ n) :
    Fintype.card (HubVertex q (upperLeaves n q) (lowerLeaves n q)) = n := by
  simp [HubVertex, upperLeaves, lowerLeaves]
  omega

end Model

section Counting

open Matrix Finset

open scoped Classical in
private theorem degree_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    degree G v = ∑ j, if G.Adj v j then (1 : ℝ) else 0 := by
  classical
  simpa [degree, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply] using
    (G.adjMatrix_mulVec_const_apply (a := (1 : ℝ)) (v := v)).symm

private theorem hubGraph_connected (q a b : ℕ) : (hubGraph q a b).Connected := by
  apply (hubGraph q a b).connected_iff_exists_forall_reachable.mpr
  refine ⟨Sum.inl 0, ?_⟩
  have he : (hubGraph q a b).Adj (Sum.inl 0) (Sum.inl 1) := by change (0 : Fin 2) ≠ 1; decide
  rintro (i | (i | (i | i)))
  · fin_cases i
    · exact SimpleGraph.Reachable.refl _
    · exact he.reachable
  · exact SimpleGraph.Adj.reachable (show (hubGraph q a b).Adj _ _ from trivial)
  · exact SimpleGraph.Adj.reachable (show (hubGraph q a b).Adj _ _ from rfl)
  · exact he.reachable.trans (SimpleGraph.Adj.reachable (show (hubGraph q a b).Adj _ _ from rfl))

@[simp] theorem hubGraph_degree_zero (q a b : ℕ) :
    degree (hubGraph q a b) (Sum.inl 0) = q + a + 1 := by
  classical
  rw [degree_eq_sum]
  simp [Fintype.sum_sum_type, Fin.sum_univ_two, hubGraph]
  ring

@[simp] theorem hubGraph_degree_one (q a b : ℕ) :
    degree (hubGraph q a b) (Sum.inl 1) = q + b + 1 := by
  classical
  rw [degree_eq_sum]
  simp [Fintype.sum_sum_type, Fin.sum_univ_two, hubGraph]
  ring

@[simp] theorem hubGraph_degree_common (q a b : ℕ) (i : Fin q) :
    degree (hubGraph q a b) (.inr (.inl i)) = 2 := by
  classical
  rw [degree_eq_sum]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
  norm_num [hubGraph]

@[simp] theorem hubGraph_degree_left (q a b : ℕ) (i : Fin a) :
    degree (hubGraph q a b) (.inr (.inr (.inl i))) = 1 := by
  classical
  rw [degree_eq_sum]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
  norm_num [hubGraph]

@[simp] theorem hubGraph_degree_right (q a b : ℕ) (i : Fin b) :
    degree (hubGraph q a b) (.inr (.inr (.inr i))) = 1 := by
  classical
  rw [degree_eq_sum]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
  norm_num [hubGraph]

private theorem sum_degree_eq_twice_card_edges {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ i, degree G i = 2 * (letI := Classical.decRel G.Adj; (G.edgeFinset.card : ℝ)) := by
  classical
  unfold degree
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private theorem hubGraph_card_edgeFinset (q a b : ℕ) :
    letI := Classical.decRel (hubGraph q a b).Adj
    (hubGraph q a b).edgeFinset.card = 1 + 2*q + a + b := by
  classical
  let G := hubGraph q a b
  have hs := sum_degree_eq_twice_card_edges G
  dsimp [G] at hs
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, hubGraph_degree_zero, hubGraph_degree_one,
    hubGraph_degree_common, hubGraph_degree_left, hubGraph_degree_right, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have he : ((hubGraph q a b).edgeFinset.card : ℝ) = 1+2*(q : ℝ)+a+b := by linarith
  exact_mod_cast he

theorem hubGraph_excess (q a b : ℕ) : graphExcess (hubGraph q a b) = q := by
  classical
  unfold graphExcess
  rw [hubGraph_card_edgeFinset]
  simp [HubVertex]
  omega

theorem balancedHubGraph_feasible {n q : ℕ} (hn : q+2 ≤ n) :
    Fintype.card (HubVertex q (upperLeaves n q) (lowerLeaves n q)) = n ∧
    (balancedHubGraph n q).Connected ∧ graphExcess (balancedHubGraph n q) = q :=
  ⟨card_balancedHubVertex hn, hubGraph_connected _ _ _, hubGraph_excess _ _ _⟩

private theorem balancedHubGraph_card_edgeFinset {n q : ℕ} (hn : q+2 ≤ n) :
    letI := Classical.decRel (balancedHubGraph n q).Adj
    (balancedHubGraph n q).edgeFinset.card = n+q-1 := by
  classical
  change (hubGraph q (upperLeaves n q) (lowerLeaves n q)).edgeFinset.card = n+q-1
  rw [hubGraph_card_edgeFinset]
  dsimp [upperLeaves, lowerLeaves]
  omega

end Counting

end WangNewtonWang
