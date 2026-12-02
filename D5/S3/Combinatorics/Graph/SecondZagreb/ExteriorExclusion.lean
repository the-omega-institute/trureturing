/- GID: D5/S3/Combinatorics/Graph/SecondZagreb/ExteriorExclusion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SecondZagreb/ExteriorExclusion
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: [mathlib/module/Mathlib.Data.Matrix.Block, mathlib/module/Mathlib.Combinatorics.SimpleGraph.DeleteEdges, mathlib/module/Mathlib.Algebra.Order.BigOperators.Ring.Finset]
   utility: none
   digest: A competitor at least as good as the balanced book has an edge meeting every edge. -/

import D5.S3.Combinatorics.Graph.SecondZagreb.CompetitorLocalization
import Mathlib.Data.Matrix.Block
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A competitor at least as good as the balanced book has an edge meeting every edge. -/

namespace WangNewtonWang

section BlockBound

open Matrix Finset

private theorem dotProduct_self_nonneg {I : Type*} [Fintype I] (x : I → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  sum_nonneg (fun i _ => mul_self_nonneg (x i))

/-- The quadratic form of a symmetric nonnegative matrix is bounded above
by a uniform row bound times the squared norm. -/
private theorem rayleigh_le_of_row_bound {I : Type*} [Fintype I] {M : Matrix I I ℝ} {R : ℝ}
    (hs : ∀ i j, M i j = M j i) (hn : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ R) (x : I → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ R * (x ⬝ᵥ x) := by
  have hquad : x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, M i j * (x i * x j) := by
    simp only [dotProduct, mulVec, mul_sum]
    congr with i
    congr with j
    ring
  have hswap : (∑ i, ∑ j, M i j * (x j*x j)) = ∑ i, ∑ j, M i j * (x i*x i) := by
    rw [sum_comm]
    simp_rw [hs]
  have hpair (i j : I) : M i j * (x i*x j) ≤
      (M i j * (x i*x i) + M i j * (x j*x j))/2 := by
    nlinarith only [mul_nonneg (hn i j) (sq_nonneg (x i-x j))]
  calc
    _ = _ := hquad
    _ ≤ ∑ i, ∑ j, (M i j * (x i*x i) + M i j * (x j*x j))/2 :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => hpair i j))
    _ = ∑ i, (∑ j, M i j) * (x i*x i) := by
      simp_rw [← sum_div, sum_add_distrib]
      rw [hswap]
      simp_rw [← sum_mul]
      ring
    _ ≤ ∑ i, R * (x i*x i) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hr i) (mul_self_nonneg _))
    _ = _ := by rw [dotProduct, mul_sum]

private theorem cross_quadratic_le {I J : Type*} [Fintype I] [Fintype J]
    (W : Matrix I J ℝ) {δ : ℝ} (hδ : 0 < δ) (x : I → ℝ) (y : J → ℝ) :
    2 * (x ⬝ᵥ (W *ᵥ y)) ≤ (x ⬝ᵥ ((W * Wᵀ) *ᵥ x))/δ + δ*(y ⬝ᵥ y) := by
  let w := Wᵀ *ᵥ x
  have hcross : x ⬝ᵥ (W *ᵥ y) = y ⬝ᵥ w := by
    exact (Matrix.dotProduct_transpose_mulVec W y x).symm
  have hgram : x ⬝ᵥ ((W * Wᵀ) *ᵥ x) = w ⬝ᵥ w := by
    rw [← Matrix.mulVec_mulVec]
    exact (Matrix.dotProduct_transpose_mulVec W w x).symm
  rw [hcross, hgram, ← mul_le_mul_iff_right₀ hδ]
  have hs : 0 ≤ ∑ i, (w i-δ*y i)^2 := sum_nonneg fun i _ => sq_nonneg _
  have hsum : (∑ i, (w i-δ*y i)^2) = (w ⬝ᵥ w) - 2*δ*(y ⬝ᵥ w) + δ^2*(y ⬝ᵥ y) := by
    simp only [dotProduct, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hsum] at hs
  field_simp
  nlinarith only [hs]

/-- Block Rayleigh upper bound with the positive gap δ = p - C₀. -/
private theorem block_rayleigh_le {I J : Type*} [Fintype I] [Fintype J]
    (B : Matrix I I ℝ) (W : Matrix I J ℝ) (C : Matrix J J ℝ) {p C₀ R : ℝ}
    (hδ : 0 < p-C₀) (hR : 0 ≤ R)
    (hB : ∀ x, x ⬝ᵥ (B *ᵥ x) ≤ p*(x ⬝ᵥ x))
    (hC : ∀ y, y ⬝ᵥ (C *ᵥ y) ≤ C₀*(y ⬝ᵥ y))
    (hW : ∀ x, x ⬝ᵥ ((W * Wᵀ) *ᵥ x) ≤ R*(x ⬝ᵥ x))
    (z : I ⊕ J → ℝ) :
    z ⬝ᵥ (fromBlocks B W Wᵀ C *ᵥ z) ≤ (p+R/(p-C₀))*(z ⬝ᵥ z) := by
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have hz : z = Sum.elim x y := by ext i; cases i <;> rfl
  have hs : z ⬝ᵥ z = x ⬝ᵥ x + y ⬝ᵥ y := by
    calc
      _ = Sum.elim x y ⬝ᵥ Sum.elim x y := congrArg (fun t => t ⬝ᵥ t) hz
      _ = _ := sumElim_dotProduct_sumElim x x y y
  have ht : z ⬝ᵥ (fromBlocks B W Wᵀ C *ᵥ z) =
      x ⬝ᵥ (B *ᵥ x) + 2*(x ⬝ᵥ (W *ᵥ y)) + y ⬝ᵥ (C *ᵥ y) := by
    rw [fromBlocks_mulVec]
    change z ⬝ᵥ Sum.elim (B *ᵥ x + W *ᵥ y) (Wᵀ *ᵥ x + C *ᵥ y) = _
    calc
      _ = Sum.elim x y ⬝ᵥ Sum.elim (B *ᵥ x + W *ᵥ y) (Wᵀ *ᵥ x + C *ᵥ y) :=
        congrArg (fun t => t ⬝ᵥ _) hz
      _ = _ := by
        rw [sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add, dotProduct_transpose_mulVec]
        ring
  have hW' : (x ⬝ᵥ ((W * Wᵀ) *ᵥ x))/(p-C₀) ≤ (R/(p-C₀))*(x ⬝ᵥ x) := calc
    _ ≤ (R*(x ⬝ᵥ x))/(p-C₀) := div_le_div_of_nonneg_right (hW x) hδ.le
    _ = _ := by ring
  have hcross := cross_quadratic_le W hδ x y
  have hy := mul_nonneg (div_nonneg hR hδ.le) (dotProduct_self_nonneg y)
  rw [hs, ht]
  linarith only [hB x, hC y, hW', hcross, hy]

end BlockBound

section Exterior

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices other than the two hubs. -/
def outsideVertices (u v : V) : Finset V := (univ.erase u).erase v

/-- The number of edges with both endpoints outside the hubs. -/
noncomputable def exteriorEdges (G : SimpleGraph V) (u v : V) : ℕ := by
  classical
  exact ((G.deleteIncidenceSet u).deleteIncidenceSet v).edgeFinset.card

/-- The total degree excess of the vertices outside the hubs. -/
private noncomputable def exteriorExcess (G : SimpleGraph V) (u v : V) : ℝ :=
  ∑ i ∈ outsideVertices u v, (degree G i - 1)

theorem mem_outsideVertices {u v i : V} :
    i ∈ outsideVertices u v ↔ i ≠ u ∧ i ≠ v := by
  simp [outsideVertices, and_comm]

private theorem neighborFinset_deleteIncidenceSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (h : v ≠ u) :
    (G.deleteIncidenceSet u).neighborFinset v = (G.neighborFinset v).erase u := by
  ext i
  simp [SimpleGraph.deleteIncidenceSet_adj, h, and_comm]

private theorem exteriorEdges_degree_sum (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    letI := Classical.decRel G.Adj
    exteriorEdges G u v + G.degree u + G.degree v = G.edgeFinset.card + 1 := by
  classical
  have hdegree : (G.deleteIncidenceSet u).degree v = G.degree v - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_deleteIncidenceSet G huv.ne.symm,
      card_erase_of_mem (G.mem_neighborFinset v u |>.2 huv.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hpos : 1 ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨u, G.mem_neighborFinset v u |>.2 huv.symm⟩
  have hu := G.degree_le_card_edgeFinset u
  have hv := (G.deleteIncidenceSet u).degree_le_card_edgeFinset v
  rw [G.card_edgeFinset_deleteIncidenceSet u, hdegree] at hv
  unfold exteriorEdges
  rw [SimpleGraph.card_edgeFinset_deleteIncidenceSet, G.card_edgeFinset_deleteIncidenceSet u,
    hdegree]
  omega

theorem exteriorEdges_eq_zero_iff (G : SimpleGraph V) (u v : V) :
    exteriorEdges G u v = 0 ↔
      ∀ i ∈ outsideVertices u v, ∀ j ∈ outsideVertices u v, ¬ G.Adj i j := by
  classical
  unfold exteriorEdges
  rw [card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
  simp only [SimpleGraph.eq_bot_iff_forall_not_adj, SimpleGraph.deleteIncidenceSet_adj,
    mem_outsideVertices]
  constructor
  · rintro h i ⟨hiu, hiv⟩ j ⟨hju, hjv⟩ hij
    exact h i j ⟨⟨hij, hiu, hju⟩, hiv, hjv⟩
  · rintro h i j ⟨⟨hij, hiu, hju⟩, hiv, hjv⟩
    exact h i ⟨hiu, hiv⟩ j ⟨hju, hjv⟩ hij

private theorem exterior_accounting {n q : ℕ} (G : SimpleGraph (Fin n))
    (he : graphExcess G = (q : ℤ)) {u v : Fin n} (huv : G.Adj u v) :
    (exteriorEdges G u v : ℝ) + degree G u + degree G v = n + (q : ℝ) ∧
    exteriorExcess G u v = (q : ℝ) + exteriorEdges G u v := by
  classical
  let a := degree G u
  let b := degree G v
  let h := exteriorEdges G u v
  have hm : (G.edgeFinset.card : ℝ) + 1 = n + (q : ℝ) := by
    unfold graphExcess at he
    simp only [Fintype.card_fin] at he
    have h' : (G.edgeFinset.card : ℤ) + 1 = (n : ℤ) + q := by omega
    exact_mod_cast h'
  have hdeg : (h : ℝ) + a + b = n + (q : ℝ) := by
    have hd : (h : ℝ) + a + b = (G.edgeFinset.card : ℝ) + 1 := by
      dsimp [a, b, degree, h]
      exact_mod_cast exteriorEdges_degree_sum G huv
    exact hd.trans hm
  refine ⟨hdeg, ?_⟩
  have hs := sum_erase_add (s := (univ : Finset (Fin n)).erase u)
    (f := fun i => degree G i - 1) (mem_erase.mpr ⟨huv.ne.symm, mem_univ v⟩)
  have ht := sum_erase_add (s := (univ : Finset (Fin n)))
    (f := fun i => degree G i - 1) (mem_univ u)
  have hall : ∑ i : Fin n, (degree G i - 1) = 2 * (G.edgeFinset.card : ℝ) - (n : ℝ) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    congr 1
    simp only [degree, ← Nat.cast_sum]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  change exteriorExcess G u v + (b - 1) = _ at hs
  change _ = (q : ℝ) + h
  linarith only [hs, ht, hall, hm, hdeg]

end Exterior

section ExteriorRows

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev OutsideVertex (u v : V) := ↥(outsideVertices u v)

def hubVertex (u v : V) : Fin 2 → V := ![u, v]

/-- The outside block of the Zagreb matrix, with degrees taken in the full graph. -/
private noncomputable def exteriorBlock (G : SimpleGraph V) (u v : V) :
    Matrix (OutsideVertex u v) (OutsideVertex u v) ℝ :=
  (zagreb G).submatrix Subtype.val Subtype.val

/-- The block from the first and second hubs to the outside vertices. -/
private noncomputable def hubOutsideBlock (G : SimpleGraph V) (u v : V) :
    Matrix (Fin 2) (OutsideVertex u v) ℝ :=
  (zagreb G).submatrix (hubVertex u v) Subtype.val

private theorem outside_degree_increment (G : SimpleGraph V) (u v : V)
    (hdeg : ∀ i ∈ outsideVertices u v, 1 ≤ degree G i) :
    ∑ i ∈ outsideVertices u v, (degree G i ^ 2 - 1) ≤
      exteriorExcess G u v ^ 2 + 2 * exteriorExcess G u v := by
  have hsq := sum_sq_le_sq_sum_of_nonneg (s := outsideVertices u v)
    (f := fun i => degree G i - 1) (fun i hi => sub_nonneg.mpr (hdeg i hi))
  unfold exteriorExcess
  calc
    _ = (∑ i ∈ outsideVertices u v, (degree G i - 1)^2) +
        2 * ∑ i ∈ outsideVertices u v, (degree G i - 1) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := add_le_add_left hsq _

private theorem exteriorBlock_row_le (G : SimpleGraph V) (u v : V)
    (hdeg : ∀ i ∈ outsideVertices u v, 1 ≤ degree G i)
    (hk : 3 ≤ exteriorExcess G u v)
    (hhk : (exteriorEdges G u v : ℝ) ≤ exteriorExcess G u v)
    (i : OutsideVertex u v) :
    ∑ j, exteriorBlock G u v i j ≤ 3 * exteriorExcess G u v ^ 2 := by
  classical
  let D := (G.deleteIncidenceSet u).deleteIncidenceSet v
  let k := exteriorExcess G u v
  let neighbors := D.neighborFinset i.val
  have hmem := mem_outsideVertices.mp i.property
  have hnbr (j : V) : j ∈ neighbors ↔ j ∈ outsideVertices u v ∧ G.Adj i.val j := by
    simp only [neighbors, D, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteIncidenceSet_adj,
      mem_outsideVertices]
    tauto
  have hsub : neighbors ⊆ outsideVertices u v := fun j hj => ((hnbr j).mp hj).1
  have hsum : ∑ j ∈ neighbors, (degree G j - 1) ≤ k :=
    sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => sub_nonneg.mpr (hdeg j hj))
  have hi : degree G i.val ≤ 1+k := by
    have h := single_le_sum (f := fun j => degree G j - 1)
      (fun j hj => sub_nonneg.mpr (hdeg j hj)) i.property
    change degree G i.val - 1 ≤ k at h
    linarith
  have hcard : (neighbors.card : ℝ) ≤ exteriorEdges G u v := by
    exact_mod_cast D.degree_le_card_edgeFinset i.val
  have hmass : ∑ j ∈ neighbors, degree G j ≤ (exteriorEdges G u v : ℝ) + k := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum
    linarith only [hsum, hcard]
  have hrow : ∑ j, exteriorBlock G u v i j =
      degree G i.val * ∑ j ∈ neighbors, degree G j := by
    have hfilter : (outsideVertices u v).filter (G.Adj i.val) = neighbors := by
      ext j
      rw [hnbr, mem_filter]
    rw [← hfilter, sum_filter, mul_sum]
    rw [Finset.sum_subtype (outsideVertices u v) (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro j _
    by_cases h : G.Adj i.val j <;> simp [exteriorBlock, zagreb, weightedAdj, h]
  rw [hrow]
  have h := mul_le_mul hi hmass
    (sum_nonneg fun j hj => (by norm_num : (0:ℝ) ≤ 1).trans (hdeg j (hsub hj)))
    (by change 0 ≤ 1 + exteriorExcess G u v; linarith only [hk])
  have hu := mul_le_mul_of_nonneg_left (add_le_add_right hhk k)
    (show 0 ≤ 1+k by change 0 ≤ 1 + exteriorExcess G u v; linarith only [hk])
  have hkk : 2*k ≤ k^2 := by
    have : 0 ≤ k*(k-2) := mul_nonneg (by dsimp [k]; linarith only [hk])
      (by dsimp [k]; linarith only [hk])
    nlinarith only [this]
  change _ ≤ 3*k^2
  nlinarith only [h,hu,hkk]

open scoped Classical in
private theorem outside_neighbor_card (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    ((outsideVertices u v).filter (G.Adj u)).card = G.degree u - 1 := by
  classical
  have heq : (outsideVertices u v).filter (G.Adj u) = (G.neighborFinset u).erase v := by
    ext i
    simp only [mem_filter, mem_outsideVertices, mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨⟨_, hiv⟩, hi⟩ => ⟨hiv, hi⟩, fun ⟨hiv, hi⟩ => ⟨⟨hi.ne.symm,hiv⟩,hi⟩⟩
  rw [heq, card_erase_of_mem (G.mem_neighborFinset u v |>.2 huv),
    SimpleGraph.card_neighborFinset_eq_degree]

private theorem outsideVertices_comm (u v : V) : outsideVertices u v = outsideVertices v u := by
  ext i
  simp [mem_outsideVertices, and_comm]

open scoped Classical in
private theorem neighbor_degree_sq_le (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (hd : ∀ i ∈ outsideVertices u v, 1 ≤ degree G i) :
    ∑ i ∈ (outsideVertices u v).filter (G.Adj u), degree G i ^ 2 ≤
      degree G u - 1 + (exteriorExcess G u v ^ 2 + 2 * exteriorExcess G u v) := by
  classical
  have hu : 1 ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨v, G.mem_neighborFinset u v |>.2 huv⟩
  have hc : (((outsideVertices u v).filter (G.Adj u)).card : ℝ) = degree G u - 1 := by
    rw [outside_neighbor_card G huv, degree, Nat.cast_sub hu, Nat.cast_one]
  have hsum := sum_le_sum_of_subset_of_nonneg
    (f := fun i => degree G i ^ 2 - 1)
    (filter_subset (G.Adj u) (outsideVertices u v))
    (fun i hi _ => by nlinarith only [hd i hi, sq_nonneg (degree G i - 1)])
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hc] at hsum
  linarith only [hsum, outside_degree_increment G u v hd]

open scoped Classical in
private theorem common_degree_sq_le (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (hd : ∀ i ∈ outsideVertices u v, 1 ≤ degree G i) :
    ∑ i ∈ (outsideVertices u v).filter (fun i => G.Adj u i ∧ G.Adj v i), degree G i ^ 2 ≤
      exteriorExcess G u v ^ 2 + 3 * exteriorExcess G u v := by
  classical
  let s := (outsideVertices u v).filter (fun i => G.Adj u i ∧ G.Adj v i)
  have hsub : s ⊆ outsideVertices u v := filter_subset _ _
  have hd2 (i : V) (hi : i ∈ s) : 2 ≤ degree G i := by
    have h := (mem_filter.mp hi).2
    have hpair : ({u,v} : Finset V) ⊆ G.neighborFinset i := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with hj | hj
      · subst j
        exact (G.mem_neighborFinset i u).2 h.1.symm
      · subst j
        exact (G.mem_neighborFinset i v).2 h.2.symm
    have hh := card_le_card hpair
    rw [card_pair huv.ne, SimpleGraph.card_neighborFinset_eq_degree] at hh
    unfold degree
    exact_mod_cast hh
  have hcard : (s.card : ℝ) ≤ exteriorExcess G u v := calc
    _ = ∑ i ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ s, (degree G i - 1) := sum_le_sum (fun i hi => by linarith only [hd2 i hi])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => sub_nonneg.mpr (hd i hi))
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun i => degree G i ^ 2 - 1)
    hsub (fun i hi _ => by nlinarith only [hd i hi, sq_nonneg (degree G i - 1)])
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum
  change ∑ i ∈ s, degree G i ^ 2 ≤ _
  linarith only [hcard, hsum, outside_degree_increment G u v hd]

open scoped Classical in
private theorem hubOutside_gram_apply (G : SimpleGraph V) (u v : V) (r t : Fin 2) :
    (hubOutsideBlock G u v * (hubOutsideBlock G u v)ᵀ) r t =
      degree G (hubVertex u v r) * degree G (hubVertex u v t) *
        ∑ i ∈ (outsideVertices u v).filter
          (fun i => G.Adj (hubVertex u v r) i ∧ G.Adj (hubVertex u v t) i), degree G i ^ 2 := by
  classical
  rw [Matrix.mul_apply, sum_filter, mul_sum]
  rw [Finset.sum_subtype (outsideVertices u v) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro i _
  by_cases hr : G.Adj (hubVertex u v r) i <;> by_cases ht : G.Adj (hubVertex u v t) i <;>
    simp [hubOutsideBlock, zagreb, weightedAdj, hr, ht]
  ring

private theorem gram_row_bound_scalar {a b k A : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ A) (hb : b ≤ A) (hk : 3 ≤ k) :
    a*a*(a-1+(k^2+2*k)) + a*b*(k^2+3*k) ≤ A^3+(11/3)*A^2*k^2 := by
  have hA := ha0.trans ha
  have hdiag := mul_le_mul ha ha ha0 hA
  have hoff := mul_le_mul ha hb hb0 hA
  have h₁ := mul_le_mul hdiag
    (show a-1+(k^2+2*k) ≤ A+(k^2+2*k) by linarith only [ha])
    (by nlinarith only [ha0, hk, sq_nonneg k]) (mul_nonneg hA hA)
  have h₂ := mul_le_mul_of_nonneg_right hoff
    (show 0 ≤ k^2+3*k by nlinarith only [hk, sq_nonneg k])
  have h₃ : 0 ≤ k*(k-3) := mul_nonneg (by linarith only [hk]) (sub_nonneg.mpr hk)
  have h₄ := mul_nonneg (sq_nonneg A) h₃
  nlinarith only [h₁,h₂,h₄]

private theorem hubOutside_gram_row_le (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (hd : ∀ i ∈ outsideVertices u v, 1 ≤ degree G i)
    (hk : 3 ≤ exteriorExcess G u v) (r : Fin 2) :
    let A := max (degree G u) (degree G v)
    let k := exteriorExcess G u v
    ∑ t, (hubOutsideBlock G u v * (hubOutsideBlock G u v)ᵀ) r t ≤
      A^3+(11/3)*A^2*k^2 := by
  classical
  let A := max (degree G u) (degree G v)
  have hdu : 0 ≤ degree G u := by unfold degree; positivity
  have hdv : 0 ≤ degree G v := by unfold degree; positivity
  have huA : degree G u ≤ A := le_max_left _ _
  have hvA : degree G v ≤ A := le_max_right _ _
  have hdU := neighbor_degree_sq_le G huv hd
  have hdV := neighbor_degree_sq_le G huv.symm (by rwa [← outsideVertices_comm u v])
  have hkcomm : exteriorExcess G v u = exteriorExcess G u v := by
    unfold exteriorExcess
    rw [outsideVertices_comm v u]
  rw [hkcomm, ← outsideVertices_comm u v] at hdV
  have hUV := common_degree_sq_le G huv hd
  have hVU := common_degree_sq_le G huv.symm (by rwa [← outsideVertices_comm u v])
  rw [hkcomm, ← outsideVertices_comm u v] at hVU
  dsimp only
  rw [Fin.sum_univ_two]
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl
  · simp only [hubOutside_gram_apply, hubVertex, Matrix.cons_val_zero, Matrix.cons_val_one,
      and_self]
    exact (add_le_add (mul_le_mul_of_nonneg_left hdU (mul_nonneg hdu hdu))
        (mul_le_mul_of_nonneg_left hUV (mul_nonneg hdu hdv))).trans
      (gram_row_bound_scalar hdu hdv huA hvA hk)
  · simp only [hubOutside_gram_apply, hubVertex, Matrix.cons_val_zero, Matrix.cons_val_one,
      and_self]
    rw [add_comm]
    exact (add_le_add (mul_le_mul_of_nonneg_left hdV (mul_nonneg hdv hdv))
        (mul_le_mul_of_nonneg_left hVU (mul_nonneg hdv hdu))).trans
      (gram_row_bound_scalar hdv hdu hvA huA hk)

end ExteriorRows

section ExclusionScalar

/-- Rounded constants in the block spectral bound, with A = max(a,b). -/
private theorem exterior_correction_le {N a b k A : ℝ}
    (hN : 0 < N) (ha : 49*N/100 ≤ a) (hb : 49*N/100 ≤ b)
    (hk : 0 ≤ k) (hkN : k ≤ 22*N/1000)
    (hA0 : 0 ≤ A) (hA : A ≤ 51*N/100) :
    0 < a*b-3*k^2 ∧
    (A^3+(11/3)*A^2*k^2)/(a*b-3*k^2) ≤ 3*N/5+5*k^2 := by
  have hprod := mul_le_mul ha hb (by positivity : 0 ≤ 49*N/100)
    ((by positivity : 0 ≤ 49*N/100).trans ha)
  have hk2 := pow_le_pow_left₀ hk hkN 2
  have hdelta : 23*N^2/100 ≤ a*b-3*k^2 := by nlinarith only [hprod, hk2, sq_nonneg N]
  have hd : 0 < a*b-3*k^2 := (by positivity : 0 < 23*N^2/100).trans_le hdelta
  refine ⟨hd, (div_le_iff₀ hd).2 ?_⟩
  have hA3 := pow_le_pow_left₀ hA0 hA 3
  have hA2 := pow_le_pow_left₀ hA0 hA 2
  have hAk := mul_le_mul_of_nonneg_right hA2 (sq_nonneg k)
  have hdn := mul_le_mul_of_nonneg_right hdelta (show 0 ≤ 3*N/5+5*k^2 by positivity)
  nlinarith only [hA3, hAk, hdn, pow_nonneg hN.le 3, mul_nonneg (sq_nonneg N) (sq_nonneg k)]

/-- The real-valued product loss from the integer balanced product. -/
private theorem exterior_product_loss {n q : ℕ} {a b h : ℝ}
    (hh : 0 ≤ h) (hs : a+b+h = (n : ℝ)+q)
    (hhN : h ≤ 21*(n : ℝ)/1000) :
    49*(n : ℝ)*h/100 - 1 ≤ (((n+q)^2/4 : ℕ) : ℝ)-a*b := by
  have hfloor : ((n : ℝ)+q)^2/4 - 1 ≤ (((n+q)^2/4 : ℕ) : ℝ) := by
    have hd : ((n+q)^2 : ℕ) < ((n+q)^2/4)*4+4 := by omega
    have hdR : ((n : ℝ)+q)^2 < (((n+q)^2/4 : ℕ) : ℝ)*4+4 := by exact_mod_cast hd
    linarith
  have hab : 4*a*b ≤ (a+b)^2 := by nlinarith only [sq_nonneg (a-b)]
  have heq : (a+b)^2 = ((n : ℝ)+q-h)^2 := by rw [show a+b = (n : ℝ)+q-h by linarith only [hs]]
  have hh2 := mul_le_mul_of_nonneg_right hhN hh
  have hqh : 0 ≤ (q : ℝ)*h := by positivity
  nlinarith only [hfloor, hab, heq, hh2, hqh, mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hh]

/-- Under the explicit threshold, the reviewed spectral upper bound excludes every
positive integer exterior-edge count. -/
private theorem exterior_eq_zero_of_radius_bounds {n q h : ℕ} {a b L : ℝ}
    (hq : 3 ≤ q) (hn : 10^14*(q+1)^2 ≤ n)
    (ha : 49*(n : ℝ)/100 ≤ a) (hb : 49*(n : ℝ)/100 ≤ b)
    (hs : a+b+(h : ℝ) = (n : ℝ)+q)
    (hLlo : (((n+q)^2/4 : ℕ) : ℝ)+2*(n : ℝ)/5 < L)
    (hLup : L ≤ a*b+3*(n : ℝ)/5+5*((q : ℝ)+h)^2) : h = 0 := by
  let N : ℝ := n
  let Q : ℝ := q
  let H : ℝ := h
  have hnR : 10^14*(Q+1)^2 ≤ N := by dsimp [N,Q]; exact_mod_cast hn
  have hqR : 3 ≤ Q := by dsimp [Q]; exact_mod_cast hq
  have hN : 0 ≤ N := Nat.cast_nonneg n
  have hH : 0 ≤ H := Nat.cast_nonneg h
  have hQN : Q ≤ N/1000 := by nlinarith only [hnR, hqR, sq_nonneg Q]
  have hhN : H ≤ 21*N/1000 := by linarith only [ha,hb,hs,hQN]
  have hsmall : 10*Q^2+1 ≤ N/100 := by nlinarith only [hnR,hqR,sq_nonneg Q]
  by_contra! hne
  have hH1 : 1 ≤ H := by
    have hh : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hne
    dsimp [H]; exact_mod_cast hh
  have hloss := exterior_product_loss hH hs hhN
  have hh2 := mul_le_mul_of_nonneg_right hhN hH
  have hcross : 5*(Q+H)^2 ≤ 10*Q^2+10*H^2 := by nlinarith only [sq_nonneg (Q-H)]
  have hNH := mul_le_mul_of_nonneg_left hH1 hN
  nlinarith only [hloss,hLlo,hLup,hsmall,hh2,hcross,hNH,hN]

end ExclusionScalar

section ExteriorExclusion

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

/-- Reindex the graph by its two hubs followed by all outside vertices. -/
noncomputable def hubOutsideEquiv {u v : V} (huv : u ≠ v) :
    Fin 2 ⊕ OutsideVertex u v ≃ V := by
  apply Equiv.ofBijective (Sum.elim (hubVertex u v) Subtype.val)
  constructor
  · rintro (i | i) (j | j) h
    · congr 1
      rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
        simp_all [hubVertex]
    · rcases fin_two_cases i with rfl | rfl
      · exact ((mem_outsideVertices.mp j.property).1 h.symm).elim
      · exact ((mem_outsideVertices.mp j.property).2 h.symm).elim
    · rcases fin_two_cases j with rfl | rfl
      · exact ((mem_outsideVertices.mp i.property).1 h).elim
      · exact ((mem_outsideVertices.mp i.property).2 h).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro i
    by_cases hi : i = u
    · exact ⟨Sum.inl 0, hi.symm⟩
    by_cases hj : i = v
    · exact ⟨Sum.inl 1, hj.symm⟩
    exact ⟨Sum.inr ⟨i, mem_outsideVertices.mpr ⟨hi, hj⟩⟩, rfl⟩

/-- The Zagreb matrix in hub/outside coordinates. -/
private theorem zagreb_submatrix_hubOutsideEquiv (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    let B := (zagreb G).submatrix (hubVertex u v) (hubVertex u v)
    let W := hubOutsideBlock G u v
    let C := exteriorBlock G u v
    (zagreb G).submatrix (hubOutsideEquiv huv.ne) (hubOutsideEquiv huv.ne) =
      fromBlocks B W Wᵀ C := by
  dsimp only
  ext (i | i) (j | j)
  · rfl
  · rfl
  · change zagreb G i.val (hubVertex u v j) = zagreb G (hubVertex u v j) i.val
    classical
    simp [zagreb, weightedAdj, G.adj_comm (hubVertex u v j), mul_comm]
  · rfl

/-- The spectral upper bound for any graph with the reviewed hub-degree and
exterior-excess bounds. -/
private theorem zagrebRadius_le_of_hub_bounds [Nonempty V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) (hd : ∀ i, 1 ≤ degree G i)
    {N : ℝ} (hN : 0 < N)
    (hu : 49*N/100 ≤ degree G u ∧ degree G u ≤ 51*N/100)
    (hv : 49*N/100 ≤ degree G v ∧ degree G v ≤ 51*N/100)
    (hk : 3 ≤ exteriorExcess G u v)
    (hhk : (exteriorEdges G u v : ℝ) ≤ exteriorExcess G u v)
    (hkN : exteriorExcess G u v ≤ 22*N/1000) :
    zagrebRadius G ≤ degree G u * degree G v + 3*N/5 + 5*exteriorExcess G u v^2 := by
  classical
  let a := degree G u
  let b := degree G v
  let k := exteriorExcess G u v
  let A := max a b
  let p := a*b
  let C₀ := 3*k^2
  let R := A^3+(11/3)*A^2*k^2
  let e := hubOutsideEquiv huv.ne
  let B := (zagreb G).submatrix (hubVertex u v) (hubVertex u v)
  let W := hubOutsideBlock G u v
  let C := exteriorBlock G u v
  have hnonneg (i j : V) : 0 ≤ zagreb G i j :=
    weightedAdj_nonneg G (fun i => (by norm_num : (0:ℝ) ≤ 1).trans (hd i)) i j
  have hsymm (i j : V) : zagreb G i j = zagreb G j i := by
    simp [zagreb, weightedAdj, G.adj_comm j i, mul_comm]
  have hA0 : 0 ≤ A := (by linarith only [hd u] : 0 ≤ a).trans (le_max_left _ _)
  have hA : A ≤ 51*N/100 := max_le hu.2 hv.2
  have hk0 : 0 ≤ k := by linarith only [hk]
  obtain ⟨hgap, hcorrection⟩ := exterior_correction_le hN hu.1 hv.1 hk0 hkN hA0 hA
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hBrow (i : Fin 2) : ∑ j, B i j = p := by
    rw [Fin.sum_univ_two]
    rcases fin_two_cases i with rfl | rfl <;>
      simp [B, p, a, b, hubVertex, zagreb, weightedAdj, huv, huv.symm, mul_comm]
  have hB := rayleigh_le_of_row_bound
    (M := B) (fun i j => hsymm _ _) (fun i j => hnonneg _ _) (fun i => (hBrow i).le)
  have hC := rayleigh_le_of_row_bound
    (M := C) (fun i j => hsymm _ _) (fun i j => hnonneg _ _)
    (exteriorBlock_row_le G u v (fun i _ => hd i) hk hhk)
  have hWnonneg (i : Fin 2) (j : OutsideVertex u v) : 0 ≤ W i j := hnonneg _ _
  have hW := rayleigh_le_of_row_bound (M := W * Wᵀ)
    (fun i j => by simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm])
    (fun i j => sum_nonneg (fun t _ => mul_nonneg (hWnonneg i t) (hWnonneg j t)))
    (hubOutside_gram_row_le G huv (fun i _ => hd i) hk)
  obtain ⟨L, z, hL, hz, hZ, hrad, _⟩ := spectralRadius_exists_rayleigh
    (weightedAdj_hermitian G (degree G)) hnonneg
  have hLeq : zagrebRadius G = L := by
    unfold zagrebRadius zagreb
    rw [hrad, ENNReal.toReal_ofReal hL]
  let w := z ∘ e
  have hw : w ≠ 0 := by
    intro h
    apply hz
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact congrFun h j
  have hreindex : (zagreb G).submatrix e e = fromBlocks B W Wᵀ C :=
    zagreb_submatrix_hubOutsideEquiv G huv
  have heigen : fromBlocks B W Wᵀ C *ᵥ w = L • w := by
    rw [← hreindex, Matrix.submatrix_mulVec_equiv]
    have hcomp : w ∘ e.symm = z := by
      ext i
      simp [w]
    rw [hcomp]
    change (zagreb G *ᵥ z) ∘ e = _
    rw [show zagreb G *ᵥ z = L • z from hZ]
    rfl
  have hupper := block_rayleigh_le B W C hgap hR hB hC hW w
  rw [heigen, dotProduct_smul, smul_eq_mul] at hupper
  have hfinal : L ≤ p + R/(p-C₀) := le_of_mul_le_mul_right hupper (dotProduct_self_pos hw)
  rw [hLeq]
  change L ≤ p + 3*N/5 + 5*k^2
  linarith only [hfinal, hcorrection]

/-- Every competitor at least as good as the balanced book has two adjacent
hubs in the localized degree interval and no edges outside those hubs. -/
theorem exists_adj_degree_bounds_exteriorEdges_eq_zero_of_balanced_radius_le {n q : ℕ}
    (hq : 3 ≤ q) (hn : 10^14*(q+1)^2 ≤ n)
    (G : SimpleGraph (Fin n)) (hc : G.Connected) (he : graphExcess G = (q : ℤ))
    (hcompare : zagrebRadius (balancedHubGraph n q) ≤ zagrebRadius G) :
    ∃ u v, G.Adj u v ∧
      (49*(n : ℝ)/100 ≤ degree G u ∧ degree G u ≤ 51*(n : ℝ)/100) ∧
      (49*(n : ℝ)/100 ≤ degree G v ∧ degree G v ≤ 51*(n : ℝ)/100) ∧
      exteriorEdges G u v = 0 := by
  classical
  obtain ⟨u, v, huv, hu, hv⟩ :=
    exists_adj_degree_bounds_of_balanced_radius_le hq hn G hc he hcompare
  let N : ℝ := n
  let Q : ℝ := q
  let h := exteriorEdges G u v
  let k := exteriorExcess G u v
  have hnR : 10^14*(Q+1)^2 ≤ N := by dsimp [N,Q]; exact_mod_cast hn
  have hqR : 3 ≤ Q := by dsimp [Q]; exact_mod_cast hq
  have hN2 : 2 ≤ N := by nlinarith only [hnR, hqR, sq_nonneg Q]
  have hn2 : 2 ≤ n := by dsimp [N] at hN2; exact_mod_cast hN2
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
  have hN : 0 < N := by linarith only [hN2]
  have hQN : Q ≤ N/1000 := by nlinarith only [hnR, hqR, sq_nonneg Q]
  obtain ⟨hs, hk⟩ := exterior_accounting G he huv
  have hh0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have hhN : (h : ℝ) ≤ 21*N/1000 := by linarith only [hu.1,hv.1,hs,hQN]
  have hk3 : 3 ≤ k := by linarith only [hk,hqR,hh0]
  have hhk : (h : ℝ) ≤ k := by linarith only [hk,hqR]
  have hkN : k ≤ 22*N/1000 := by linarith only [hk,hhN,hQN]
  have hd (i : Fin n) : 1 ≤ degree G i := by
    unfold degree
    exact_mod_cast hc.preconnected.degree_pos_of_nontrivial i
  have hupper := zagrebRadius_le_of_hub_bounds G huv hd hN hu hv hk3 hhk hkN
  rw [hk] at hupper
  refine ⟨u,v,huv,hu,hv,exterior_eq_zero_of_radius_bounds hq hn hu.1 hv.1 ?_ ?_ hupper⟩
  · linarith only [hs]
  · exact (balancedHubGraph_rayleigh_lower hq hn).trans_le hcompare

end ExteriorExclusion

end WangNewtonWang
