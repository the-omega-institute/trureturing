/- GID: D5/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic, mathlib/module/Mathlib.Combinatorics.SimpleGraph.DegreeSum, mathlib/module/Mathlib.Analysis.Real.Sqrt]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation.claim; result=D5/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation.result; claim=D5/S3/Combinatorics/Graph/BoundedDegree/AkhterApexRandicRefutation.claim
   digest: Connected k-apex trees of order 4k - 1 exceed the conjectured Randić upper bound for every k ≥ 2. -/

/-
   result
   proof_shape: content
   escape_witness: survivor_edge_excess, used by graph_isKApexTree to rule out
     every smaller vertex deletion in the witness consumed by result.
   admission_basis: open-problem-resolution
   Direct frozen dependencies: []
   Private predicate definitions: attaches, adj, IsKApexTree, HasEqualityProfile.
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Akhter–Jamil–Tomescu, Conjecture 1 (arXiv:1512.02127v1)

The parameter `t` is `k - 2`. Path and apex vertices have separate tags.
The graph is the construction recorded in issue #44934.
-/

open Finset SimpleGraph
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.BoundedDegree.AkhterApexRandicRefutation

private abbrev PathVertex (t : ℕ) := Fin (3 * t + 5)
private abbrev ApexVertex (t : ℕ) := Fin (t + 2)
private abbrev Vertex (t : ℕ) := PathVertex t ⊕ ApexVertex t

private def first (t : ℕ) : PathVertex t := ⟨0, by omega⟩
private def last (t : ℕ) : PathVertex t := ⟨3 * t + 4, by omega⟩
private def apex (t : ℕ) : ApexVertex t := ⟨0, by omega⟩
private def second (t : ℕ) : ApexVertex t := ⟨1, by omega⟩

/-- Each endpoint meets the first two apices. The interiors attach in blocks of
sizes two, one and then three. All indices are zero-based. -/
private def attaches {t : ℕ} (p : PathVertex t) (a : ApexVertex t) : Prop :=
  ((p.val = 0 ∨ p.val = 3 * t + 4) ∧ (a.val = 0 ∨ a.val = 1)) ∨
  (a.val = 0 ∧ (p.val = 1 ∨ p.val = 2)) ∨
  (a.val = 1 ∧ p.val = 3) ∨
  (2 ≤ a.val ∧ 3 * a.val - 2 ≤ p.val ∧ p.val ≤ 3 * a.val)

private instance {t : ℕ} (p : PathVertex t) (a : ApexVertex t) : Decidable (attaches p a) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def adj {t : ℕ} : Vertex t → Vertex t → Prop
  | .inl p, .inl q => (pathGraph (3 * t + 5)).Adj p q
  | .inl p, .inr a => attaches p a
  | .inr a, .inl p => attaches p a
  | .inr _, .inr _ => False

private def graph (t : ℕ) : SimpleGraph (Vertex t) where
  Adj := adj
  symm := ⟨by
    intro u v
    cases u <;> cases v
    · exact (pathGraph _).adj_symm
    · exact id
    · exact id
    · exact id⟩
  loopless := ⟨by
    intro u
    cases u with
    | inl p => exact (pathGraph _).irrefl
    | inr _ => exact fun h => h⟩

private instance (t : ℕ) : DecidableRel (graph t).Adj := fun u v => by
  unfold graph
  dsimp only
  cases u <;> cases v <;> simp only [adj] <;> infer_instance

private theorem fin_eq_iff {n : ℕ} {x y : Fin n} : x = y ↔ x.val = y.val :=
  Fin.ext_iff

private theorem interior_attaches {t : ℕ} (p : PathVertex t)
    (h0 : 0 < p.val) (hl : p.val < 3 * t + 4) :
    ∃ a : ApexVertex t, ∀ b, attaches p b ↔ b = a := by
  have hp := p.isLt
  by_cases h2 : p.val ≤ 2
  · refine ⟨apex t, fun b => ?_⟩
    have hb := b.isLt
    simp only [attaches, fin_eq_iff, apex]
    omega
  · by_cases h3 : p.val = 3
    · refine ⟨second t, fun b => ?_⟩
      have hb := b.isLt
      simp only [attaches, fin_eq_iff, second]
      omega
    · refine ⟨⟨(p.val + 2) / 3, by omega⟩, fun b => ?_⟩
      have hb := b.isLt
      simp only [attaches, fin_eq_iff]
      omega

private theorem degree_of_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (s : Finset V)
    (h : ∀ w, G.Adj v w ↔ w ∈ s) : G.degree v = s.card := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  exact G.mem_neighborFinset v w |>.trans (h w)

private theorem degree_path (t : ℕ) (p : PathVertex t) :
    (graph t).degree (.inl p) = 3 := by
  classical
  have hp := p.isLt
  by_cases h0 : p.val = 0
  · let q : PathVertex t := ⟨1, by omega⟩
    rw [degree_of_neighbors (graph t) (.inl p)
      {Sum.inl q, Sum.inr (apex t), Sum.inr (second t)}]
    · simp [apex, second]
    · intro w
      cases w with
      | inl r =>
        change (pathGraph _).Adj p r ↔ _
        simp only [pathGraph_adj, mem_insert, mem_singleton, Sum.inl.injEq,
          reduceCtorEq, or_false, fin_eq_iff, q]
        omega
      | inr b =>
        change attaches p b ↔ _
        simp only [attaches, mem_insert, mem_singleton, reduceCtorEq, false_or,
          Sum.inr.injEq, fin_eq_iff, apex, second]
        omega
  · by_cases hl : p.val = 3 * t + 4
    · let q : PathVertex t := ⟨3 * t + 3, by omega⟩
      rw [degree_of_neighbors (graph t) (.inl p)
        {Sum.inl q, Sum.inr (apex t), Sum.inr (second t)}]
      · simp [apex, second]
      · intro w
        cases w with
        | inl r =>
          change (pathGraph _).Adj p r ↔ _
          simp only [pathGraph_adj, mem_insert, mem_singleton, Sum.inl.injEq,
            reduceCtorEq, or_false, fin_eq_iff, q]
          omega
        | inr b =>
          have hb := b.isLt
          change attaches p b ↔ _
          simp only [attaches, mem_insert, mem_singleton, reduceCtorEq, false_or,
            Sum.inr.injEq, fin_eq_iff, apex, second]
          omega
    · obtain ⟨a, ha⟩ := interior_attaches p (by omega) (by omega)
      let q : PathVertex t := ⟨p.val - 1, by omega⟩
      let r : PathVertex t := ⟨p.val + 1, by omega⟩
      have hqr : q ≠ r := by simp only [ne_eq, fin_eq_iff, q, r]; omega
      rw [degree_of_neighbors (graph t) (.inl p) {Sum.inl q, Sum.inl r, Sum.inr a}]
      · simp [hqr]
      · intro w
        cases w with
        | inl w =>
          change (pathGraph _).Adj p w ↔ _
          simp only [pathGraph_adj, mem_insert, mem_singleton, Sum.inl.injEq,
            reduceCtorEq, or_false, fin_eq_iff, q, r]
          omega
        | inr b =>
          change attaches p b ↔ _
          simpa using ha b

private theorem degree_apex (t : ℕ) (a : ApexVertex t) :
    (graph t).degree (.inr a) = if a = apex t then 4 else 3 := by
  classical
  have ha := a.isLt
  by_cases h0 : a.val = 0
  · let p₁ : PathVertex t := ⟨1, by omega⟩
    let p₂ : PathVertex t := ⟨2, by omega⟩
    rw [degree_of_neighbors (graph t) (.inr a)
      {Sum.inl (first t), Sum.inl (last t), Sum.inl p₁, Sum.inl p₂}]
    · simp [first, last, p₁, p₂, apex, fin_eq_iff, h0]
    · intro w
      cases w with
      | inl p =>
        change attaches p a ↔ _
        simp only [attaches, mem_insert, mem_singleton, Sum.inl.injEq, fin_eq_iff,
          first, last, p₁, p₂]
        omega
      | inr b =>
        change False ↔ _
        simp
  · by_cases h1 : a.val = 1
    · let p₃ : PathVertex t := ⟨3, by omega⟩
      rw [degree_of_neighbors (graph t) (.inr a)
        {Sum.inl (first t), Sum.inl (last t), Sum.inl p₃}]
      · simp [first, last, p₃, apex, fin_eq_iff, h0]
      · intro w
        cases w with
        | inl p =>
          change attaches p a ↔ _
          simp only [attaches, mem_insert, mem_singleton, Sum.inl.injEq, fin_eq_iff,
            first, last, p₃]
          omega
        | inr b =>
          change False ↔ _
          simp
    · let p₀ : PathVertex t := ⟨3 * a.val - 2, by omega⟩
      let p₁ : PathVertex t := ⟨3 * a.val - 1, by omega⟩
      let p₂ : PathVertex t := ⟨3 * a.val, by omega⟩
      have d01 : p₀ ≠ p₁ := by simp only [ne_eq, fin_eq_iff, p₀, p₁]; omega
      have d02 : p₀ ≠ p₂ := by simp only [ne_eq, fin_eq_iff, p₀, p₂]; omega
      have d12 : p₁ ≠ p₂ := by simp only [ne_eq, fin_eq_iff, p₁, p₂]; omega
      rw [degree_of_neighbors (graph t) (.inr a) {Sum.inl p₀, Sum.inl p₁, Sum.inl p₂}]
      · simp [d01, d02, d12, apex, fin_eq_iff, h0]
      · intro w
        cases w with
        | inl p =>
          change attaches p a ↔ _
          simp only [attaches, mem_insert, mem_singleton, Sum.inl.injEq, fin_eq_iff, p₀, p₁, p₂]
          omega
        | inr b =>
          change False ↔ _
          simp

private def designated (t : ℕ) : Vertex t := .inr (apex t)

private theorem degree_graph (t : ℕ) (v : Vertex t) :
    (graph t).degree v = if v = designated t then 4 else 3 := by
  cases v with
  | inl p => simpa [designated] using degree_path t p
  | inr a => simpa [designated] using degree_apex t a

private theorem card_vertex (t : ℕ) : Fintype.card (Vertex t) = 4 * (t + 2) - 1 := by
  simp only [Vertex, PathVertex, ApexVertex, Fintype.card_sum, Fintype.card_fin]
  omega

private theorem sum_degree_removed (t : ℕ) (S : Finset (Vertex t)) :
    (∑ v ∈ S, (graph t).degree v) =
      3 * S.card + (if designated t ∈ S then 1 else 0) := by
  have hd (v : Vertex t) : (graph t).degree v = 3 + if v = designated t then 1 else 0 := by
    rw [degree_graph]
    split <;> rfl
  simp_rw [hd, Finset.sum_add_distrib]
  simp [Nat.mul_comm]

private theorem card_edge (t : ℕ) : (graph t).edgeFinset.card = 6 * (t + 2) - 1 := by
  classical
  have hs := (graph t).sum_degrees_eq_twice_card_edges
  rw [sum_degree_removed, Finset.card_univ, card_vertex] at hs
  simp at hs
  omega

/-- The ambient graph is connected: every apex has a path neighbor. -/
private theorem graph_connected (t : ℕ) : (graph t).Connected := by
  let embed : pathGraph (3 * t + 5) →g graph t :=
    ⟨Sum.inl, fun h => h⟩
  have reach (p : PathVertex t) : (graph t).Reachable (.inl (first t)) (.inl p) :=
    ((preconnected_pathGraph _) (first t) p).map embed
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl (first t), fun v => ?_⟩
  cases v with
  | inl p => exact reach p
  | inr a =>
    have hd := degree_graph t (.inr a)
    have hp : 0 < (graph t).degree (.inr a) := by rw [hd]; split <;> decide
    obtain ⟨w, hw⟩ := ((graph t).degree_pos_iff_exists_adj (.inr a)).mp hp
    cases w with
    | inl p => exact (reach p).trans hw.reachable.symm
    | inr b => exact False.elim hw

section Deletion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex deletion is the induced graph on the complement of the removed set. -/
private abbrev delete (G : SimpleGraph V) (removed : Finset V) :=
  G.induce (↑(removedᶜ) : Set V)

private def deletedApex (t : ℕ) : Finset (Vertex t) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

private def pathAfterDeletingApex (t : ℕ) :
    pathGraph (3 * t + 5) ≃g delete (graph t) (deletedApex t) where
  toEquiv :=
    { toFun := fun p => ⟨.inl p, by simp [deletedApex]⟩
      invFun := fun v =>
        match v with
        | ⟨.inl p, _⟩ => p
        | ⟨.inr a, ha⟩ => False.elim (by simp [deletedApex] at ha)
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨p | a, h⟩
        · rfl
        · exact False.elim (by simp [deletedApex] at h) }
  map_rel_iff' := by intros; rfl

private theorem delete_apex_isTree (t : ℕ) :
    (deletedApex t).card = t + 2 ∧ (delete (graph t) (deletedApex t)).IsTree := by
  refine ⟨by simp [deletedApex], (pathAfterDeletingApex t).isTree_iff.mp ?_⟩
  exact isTree_pathGraph.mpr (by omega)

/-- For each edge, the two sides count the number of its deleted endpoints.
An edge wholly in the deleted set is counted twice. -/
private theorem edge_removed_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (∑ v ∈ S, if v ∈ e then 1 else 0 : ℕ) +
      (if e.toFinset ⊆ Sᶜ then 1 else 0) =
    1 + (if e.toFinset ⊆ S then 1 else 0) := by
  obtain ⟨u, v⟩ := e
  have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp he : G.Adj u v).ne
  have terms (w : V) : (if w ∈ s(u, v) then 1 else 0 : ℕ) =
      (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
    simp only [Sym2.mem_iff]
    by_cases hwu : w = u
    · subst w
      simp [huv]
    · simp [hwu]
  simp_rw [terms]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.mem_compl]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

private theorem deletion_edge_count (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ v ∈ S, G.degree v) + (delete G S).edgeFinset.card =
      G.edgeFinset.card + (G.induce (↑S : Set V)).edgeFinset.card := by
  classical
  have degree_sum : (∑ v ∈ S, G.degree v) =
      ∑ e ∈ G.edgeFinset, ∑ v ∈ S, if v ∈ e then 1 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    rfl
  have induced_count (T : Finset V) :
      (G.induce (↑T : Set V)).edgeFinset.card =
        ∑ e ∈ G.edgeFinset, if e.toFinset ⊆ T then 1 else 0 := by
    rw [← G.card_filter_edgeFinset_toFinset_subset, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  dsimp only [delete]
  rw [degree_sum, induced_count Sᶜ, induced_count S, ← Finset.sum_add_distrib]
  rw [show G.edgeFinset.card = ∑ _e ∈ G.edgeFinset, 1 by simp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun e he => edge_removed_count G S e he)

/-- The survivor's edge count minus its order, with internal deleted edges
added back once. This identity also holds for deletion sets of size at least
`t + 2`. -/
private theorem survivor_edge_difference (t : ℕ) (S : Finset (Vertex t)) :
    ((delete (graph t) S).edgeFinset.card : ℤ) -
        (Fintype.card (↑(Sᶜ) : Set (Vertex t)) : ℤ) =
      2 * (t + 2 : ℤ) - 2 * (S.card : ℤ) - (if designated t ∈ S then 1 else 0) +
        ((graph t).induce (↑S : Set (Vertex t))).edgeFinset.card := by
  have h := deletion_edge_count (graph t) S
  rw [sum_degree_removed, card_edge] at h
  have hV := Finset.card_add_card_compl S
  rw [card_vertex] at hV
  change ((delete (graph t) S).edgeFinset.card : ℤ) -
      (Fintype.card (↥(Sᶜ : Finset (Vertex t))) : ℤ) = _
  rw [Fintype.card_coe]
  by_cases ha : designated t ∈ S <;> simp only [ha, ite_true, ite_false] at h ⊢ <;> omega

/-- Every deletion of fewer than `t + 2` vertices leaves more edges than vertices. -/
private theorem survivor_edge_excess (t : ℕ) (S : Finset (Vertex t)) (hS : S.card < t + 2) :
    Fintype.card (↑(Sᶜ) : Set (Vertex t)) < (delete (graph t) S).edgeFinset.card := by
  have h := survivor_edge_difference t S
  split at h <;> omega

/-- The source paper's deletion-minimality condition. -/
private def IsKApexTree (G : SimpleGraph V) (k : ℕ) : Prop :=
  (∃ S : Finset V, S.card = k ∧ (delete G S).IsTree) ∧
    ∀ S : Finset V, S.card < k → ¬ (delete G S).IsTree

private theorem graph_isKApexTree (t : ℕ) : IsKApexTree (graph t) (t + 2) := by
  classical
  refine ⟨⟨deletedApex t, delete_apex_isTree t⟩, fun S hS ht => ?_⟩
  have h := ht.card_edgeFinset
  have hex := survivor_edge_excess t S hS
  omega

end Deletion

section Randic

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each unordered edge contributes the reciprocal square root of the product
of its endpoint degrees. -/
private noncomputable def edgeWeight : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v),
    fun u v => by dsimp only; rw [mul_comm]⟩

private noncomputable def randic : ℝ :=
  ∑ e ∈ G.edgeFinset, edgeWeight G e

private noncomputable def conjecturedBound (n : ℕ) : ℝ :=
  (n : ℝ) / 2 - (5 - 2 * Real.sqrt 6) / 6

end Randic

private theorem graph_edgeWeight (t : ℕ) (e : Sym2 (Vertex t))
    (he : e ∈ (graph t).edgeFinset) :
    edgeWeight (graph t) e =
      if designated t ∈ e then 1 / Real.sqrt 12 else 1 / 3 := by
  obtain ⟨u, v⟩ := e
  have hadj : (graph t).Adj u v := by
    apply (SimpleGraph.mem_edgeSet (G := graph t) (v := u) (w := v)).mp
    exact SimpleGraph.mem_edgeFinset.mp he
  have huv := hadj.ne
  simp only [edgeWeight, Sym2.lift_mk, Sym2.mem_iff, degree_graph]
  by_cases hu : u = designated t
  · have hv : v ≠ designated t := fun hv => huv (hu.trans hv.symm)
    norm_num [hu, hv]
  · by_cases hv : v = designated t
    · norm_num [hu, hv]
    · norm_num [hu, hv, Ne.symm hu, Ne.symm hv]

private theorem graph_randic (t : ℕ) :
    randic (graph t) = ((6 * (t + 2) - 5 : ℕ) : ℝ) / 3 + 4 / Real.sqrt 12 := by
  classical
  let E := (graph t).edgeFinset
  let a := designated t
  have ha : (E.filter (a ∈ ·)).card = 4 := by
    change ((graph t).edgeFinset.filter (designated t ∈ ·)).card = 4
    rw [← (graph t).incidenceFinset_eq_filter, card_incidenceFinset_eq_degree, degree_graph]
    simp
  have ho : (E.filter (a ∉ ·)).card = 6 * (t + 2) - 5 := by
    have h := Finset.card_filter_add_card_filter_not (s := E) (a ∈ ·)
    have hE : E.card = 6 * (t + 2) - 1 := card_edge t
    omega
  unfold randic
  calc
    _ = ∑ e ∈ E, if a ∈ e then 1 / Real.sqrt 12 else 1 / 3 :=
      Finset.sum_congr rfl (graph_edgeWeight t)
    _ = _ := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, ha, ho]
      simp only [nsmul_eq_mul]
      ring

private noncomputable def excess : ℝ :=
  (2 * Real.sqrt 3 - 1 - Real.sqrt 6) / 3

private theorem excess_pos : 0 < excess := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have hn3 := Real.sqrt_nonneg (3 : ℝ)
  have hn6 := Real.sqrt_nonneg (6 : ℝ)
  have hs : 2 * Real.sqrt 6 < 5 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5 + 2 * Real.sqrt 6 by positivity)]
  have hlt : 1 + Real.sqrt 6 < 2 * Real.sqrt 3 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 1 + Real.sqrt 6 + 2 * Real.sqrt 3 by positivity)]
  unfold excess
  linarith

private theorem graph_excess (t : ℕ) :
    randic (graph t) - conjecturedBound (Fintype.card (Vertex t)) = excess := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h12 := Real.sq_sqrt (show (0 : ℝ) ≤ 12 by norm_num)
  have hn3 := Real.sqrt_nonneg (3 : ℝ)
  have hp12 : 0 < Real.sqrt (12 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt (12 : ℝ) = 2 * Real.sqrt 3 := by
    have he : (Real.sqrt 12 - 2 * Real.sqrt 3) *
        (Real.sqrt 12 + 2 * Real.sqrt 3) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))
  have hw : 4 / Real.sqrt (12 : ℝ) = 2 * Real.sqrt 3 / 3 := by
    apply (div_eq_iff (ne_of_gt hp12)).2
    rw [hs]
    linear_combination -(4 / 3) * h3
  rw [graph_randic, conjecturedBound, card_vertex, hw, excess]
  push_cast [Nat.cast_sub (show 5 ≤ 6 * (t + 2) by omega),
    Nat.cast_sub (show 1 ≤ 4 * (t + 2) by omega)]
  ring

/-- The equality profile in the paper, within the domain of connected
`k`-apex trees of the specified order. -/
private def HasEqualityProfile {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ v, G.degree v = 2 ∨ G.degree v = 3) ∧
    letI : DecidablePred (fun e : Sym2 V =>
      Sym2.lift ⟨fun u v => G.degree u ≠ G.degree v,
        fun _ _ => propext ne_comm⟩ e) := Classical.decPred _
    (G.edgeFinset.filter (Sym2.lift ⟨fun u v => G.degree u ≠ G.degree v,
      fun _ _ => propext ne_comm⟩)).card = 2

/-- The bound and equality characterization as stated in Conjecture 1. -/
def claim : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ), 2 ≤ k → 4 * k - 1 ≤ Fintype.card V →
    G.Connected → IsKApexTree G k →
    randic G ≤ conjecturedBound (Fintype.card V) ∧
      (randic G = conjecturedBound (Fintype.card V) ↔ HasEqualityProfile G)

/-- Every admissible parameter gives a counterexample at the conjectured
minimum order, with the same exact Randić excess. -/
private theorem counterexamples (k : ℕ) (hk : 2 ≤ k) :
    let t := k - 2
    let G := graph t
    Fintype.card (Vertex t) = 4 * k - 1 ∧
    G.Connected ∧ IsKApexTree G k ∧
    G.degree (designated t) = 4 ∧ (∀ v ≠ designated t, G.degree v = 3) ∧
    randic G - conjecturedBound (Fintype.card (Vertex t)) = excess ∧
    conjecturedBound (Fintype.card (Vertex t)) < randic G := by
  dsimp only
  have ht : k - 2 + 2 = k := Nat.sub_add_cancel hk
  refine ⟨?_, graph_connected _, ?_, ?_, ?_, graph_excess _, ?_⟩
  · rw [card_vertex, ht]
  · simpa only [ht] using graph_isKApexTree (k - 2)
  · simp [degree_graph]
  · intro v hv
    simp [degree_graph, hv]
  · exact sub_pos.mp ((graph_excess (k - 2)).symm ▸ excess_pos)

/-- The family at `k = 2` violates the proposed upper bound. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨hc, hconn, hapex, _, _, _, hstrict⟩ := counterexamples 2 (by decide)
  exact (not_le_of_gt hstrict) (h (Vertex 0) (graph 0) 2 (by decide) hc.ge hconn hapex).1

end D5.S3.Combinatorics.Graph.BoundedDegree.AkhterApexRandicRefutation
