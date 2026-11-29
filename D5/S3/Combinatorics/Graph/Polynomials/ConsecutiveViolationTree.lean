/- GID: D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree
   mirror-E: none(waiver:finite-symbolic-tree-construction)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: The labelled tree with two-edge arms and centrally attached seven-vertex paths. -/

import D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationPolynomial
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FinCases
import OmegaBuild.Commands

/-! The graph and independence-polynomial correspondence for the two-hub construction. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree

/-- The nonroot vertices are the second hub, the two vertices of each arm,
and the seven vertices in each copy of the path. -/
private abbrev Branch (l m : ℕ) := Option (Fin l × Bool) ⊕ (Fin m × Fin 7)

/-- The two hubs are `none` and `some (.inl none)`. -/
abbrev Vertex (l m : ℕ) := Option (Branch l m)

private def pathParent (j : Fin 7) : Fin 7 :=
  if j.val < 3 then j + 1 else j - 1

private def parent {l m : ℕ} : Branch l m → Vertex l m
  | .inl none => none
  | .inl (some (_, false)) => some (.inl none)
  | .inl (some (i, true)) => some (.inl (some (i, false)))
  | .inr (i, j) => if j = 3 then none else some (.inr (i, pathParent j))

private def depth {l m : ℕ} : Vertex l m → ℕ
  | none => 0
  | some (.inl none) => 1
  | some (.inl (some (_, false))) => 2
  | some (.inl (some (_, true))) => 3
  | some (.inr (_, j)) => if j.val ≤ 3 then 4 - j.val else j.val - 2

private theorem depth_parent {l m : ℕ} (b : Branch l m) :
    depth (parent b) < depth (some b) := by
  have h₀ : (0 : ℕ) < 1 := by decide
  have h₁ : (1 : ℕ) < 2 := by decide
  have h₂ : (2 : ℕ) < 3 := by decide
  have h₃ : (3 : ℕ) < 4 := by decide
  rcases b with (b | ⟨i, j⟩)
  · rcases b with (_ | ⟨i, b⟩)
    · exact h₀
    · cases b
      · exact h₁
      · exact h₂
  · fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃

private theorem child_ne_parent {l m : ℕ} (b : Branch l m) : some b ≠ parent b :=
  fun h => (depth_parent b).ne (congrArg depth h).symm

/-- The graph has one edge from each nonroot vertex to its parent. -/
def graph (l m : ℕ) : SimpleGraph (Vertex l m) where
  Adj x y := (∃ b, x = some b ∧ y = parent b) ∨ (∃ b, y = some b ∧ x = parent b)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨b, hx, hy⟩ | ⟨b, hx, hy⟩ <;> exact child_ne_parent b (hx.symm.trans hy)⟩

private theorem parent_adj {l m : ℕ} (b : Branch l m) :
    (graph l m).Adj (some b) (parent b) :=
  Or.inl ⟨b, rfl, rfl⟩

private theorem root_reachable {l m : ℕ} (x : Vertex l m) :
    (graph l m).Reachable x none := by
  generalize h : depth x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases x with
    | none => exact SimpleGraph.Reachable.refl _
    | some b =>
      exact (parent_adj b).reachable.trans (ih _ (h ▸ depth_parent b) _ rfl)

private def parentEdge {l m : ℕ} (b : Branch l m) : (graph l m).edgeSet :=
  ⟨s(some b, parent b), (graph l m).mem_edgeSet.mpr (parent_adj b)⟩

private theorem parentEdge_bijective (l m : ℕ) :
    Function.Bijective (@parentEdge l m) := by
  constructor
  · intro a b h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with h | h
    · exact Option.some.inj h.1
    · have hab := depth_parent a
      have hba := depth_parent b
      rw [h.2] at hab
      rw [← h.1] at hba
      exact (Nat.lt_asymm hab hba).elim
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases (graph l m).mem_edgeSet.mp he with ⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
      · exact ⟨b, rfl⟩
      · exact ⟨b, Subtype.ext (Sym2.eq_swap ..)⟩

/-- All arm and copy counts, including zero, give genuine trees. -/
theorem graph_isTree (l m : ℕ) : (graph l m).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨none, fun v => (root_reachable v).symm⟩
  · rw [← Nat.card_congr (Equiv.ofBijective parentEdge (parentEdge_bijective l m))]
    simp [Vertex, Nat.card_eq_fintype_card]

open Finset Polynomial
open scoped Polynomial

section Counting

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def independentSubsets (U : Finset V) : Finset (Finset V) :=
  U.powerset.filter (fun S => G.IsIndepSet (S : Set V))

private theorem mem_independentSubsets (U S : Finset V) :
    S ∈ independentSubsets G U ↔ S ⊆ U ∧ G.IsIndepSet (S : Set V) := by
  simp [independentSubsets]

/-- The sum uses the actual finite independent sets of the induced domain. -/
private noncomputable def countPolynomial (U : Finset V) : ℚ[X] :=
  ∑ S ∈ independentSubsets G U, X ^ S.card

private theorem coeff_countPolynomial [Fintype V] (k : ℕ) :
    (countPolynomial G univ).coeff k = ((G.indepSetFinset k).card : ℚ) := by
  have hsets : ((independentSubsets G univ).filter fun S => k = S.card) =
      G.indepSetFinset k := by
    ext S
    simp only [mem_filter, mem_independentSubsets, subset_univ, true_and,
      SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  rw [← hsets]
  simp [countPolynomial]

private theorem countPolynomial_empty : countPolynomial G ∅ = 1 := by
  simp [countPolynomial, independentSubsets, SimpleGraph.isIndepSet_iff, filter_singleton]

private def away (U : Finset V) (v : V) : Finset V :=
  (U.erase v).filter fun u => ¬G.Adj v u

private theorem countPolynomial_delete (U : Finset V) {v : V} (hv : v ∈ U) :
    countPolynomial G U = countPolynomial G (U.erase v) + X * countPolynomial G (away G U v) := by
  have hout : (independentSubsets G U).filter (v ∉ ·) = independentSubsets G (U.erase v) := by
    ext S
    simp only [mem_filter, mem_independentSubsets, subset_erase]
    tauto
  have hmap :
      ∑ S ∈ (independentSubsets G U).filter (v ∈ ·), (X : ℚ[X]) ^ S.card =
        ∑ T ∈ independentSubsets G (away G U v), X ^ (T.card + 1) := by
    refine sum_nbij' (·.erase v) (insert v) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hs, hvs⟩ := mem_filter.mp hS
      obtain ⟨hsub, hi⟩ := (mem_independentSubsets G U S).mp hs
      refine (mem_independentSubsets G _ _).mpr ⟨?_, hi.mono (erase_subset _ _)⟩
      intro u hu
      obtain ⟨hne, huS⟩ := mem_erase.mp hu
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hsub huS⟩, hi hvs huS hne.symm⟩
    · intro T hT
      obtain ⟨hsub, hi⟩ := (mem_independentSubsets G _ _).mp hT
      have haway (u : V) (hu : u ∈ T) := mem_filter.mp (hsub hu)
      refine mem_filter.mpr ⟨(mem_independentSubsets G _ _).mpr ⟨?_, ?_⟩, mem_insert_self ..⟩
      · exact insert_subset_iff.mpr ⟨hv, fun u hu => mem_of_mem_erase (haway u hu).1⟩
      · rw [SimpleGraph.isIndepSet_iff, coe_insert, Set.pairwise_insert]
        exact ⟨hi, fun u hu _ => ⟨(haway u hu).2, fun h => (haway u hu).2 h.symm⟩⟩
    · exact fun S hS => insert_erase (mem_filter.mp hS).2
    · intro T hT
      exact erase_insert (fun h => (notMem_erase v U) (mem_filter.mp
        ((mem_independentSubsets G _ _).mp hT |>.1 h)).1)
    · intro S hS
      rw [card_erase_add_one (mem_filter.mp hS).2]
  unfold countPolynomial
  rw [← sum_filter_add_sum_filter_not (s := independentSubsets G U) (p := (v ∈ ·)),
    hout, hmap, add_comm, mul_sum]
  simp [pow_succ, mul_comm]

private theorem countPolynomial_union (U T : Finset V) (hd : Disjoint U T)
    (hn : ∀ x ∈ U, ∀ y ∈ T, ¬G.Adj x y) :
    countPolynomial G (U ∪ T) = countPolynomial G U * countPolynomial G T := by
  classical
  unfold countPolynomial
  rw [sum_mul_sum, ← sum_product (f := fun p : Finset V × Finset V =>
    (X : ℚ[X]) ^ p.1.card * X ^ p.2.card)]
  refine sum_nbij' (fun S => (S ∩ U, S ∩ T)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hi := ((mem_independentSubsets G _ _).mp hS).2
    exact mem_product.mpr ⟨
      (mem_independentSubsets G _ _).mpr ⟨inter_subset_right, hi.mono inter_subset_left⟩,
      (mem_independentSubsets G _ _).mpr ⟨inter_subset_right, hi.mono inter_subset_left⟩⟩
  · intro p hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    obtain ⟨hpu, hi₁⟩ := (mem_independentSubsets G _ _).mp h₁
    obtain ⟨hpt, hi₂⟩ := (mem_independentSubsets G _ _).mp h₂
    refine (mem_independentSubsets G _ _).mpr ⟨union_subset_union hpu hpt, ?_⟩
    rw [SimpleGraph.isIndepSet_iff, coe_union, Set.pairwise_union]
    exact ⟨hi₁, hi₂, fun x hx y hy _ => ⟨hn x (hpu hx) y (hpt hy),
      fun h => hn x (hpu hx) y (hpt hy) h.symm⟩⟩
  · intro S hS
    rw [← inter_union_distrib_left, inter_eq_left.mpr ((mem_independentSubsets G _ _).mp hS).1]
  · intro p hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    have hpu := ((mem_independentSubsets G _ _).mp h₁).1
    have hpt := ((mem_independentSubsets G _ _).mp h₂).1
    have hd₁ := disjoint_of_subset_left hpu hd
    have hd₂ := disjoint_of_subset_left hpt hd.symm
    exact Prod.ext
      (by change (p.1 ∪ p.2) ∩ U = p.1
          rw [union_inter_distrib_right, inter_eq_left.mpr hpu, disjoint_iff_inter_eq_empty.mp hd₂,
          union_empty])
      (by change (p.1 ∪ p.2) ∩ T = p.2
          rw [union_inter_distrib_right, inter_eq_left.mpr hpt, disjoint_iff_inter_eq_empty.mp hd₁,
          empty_union])
  · intro S hS
    have hsu : S ∩ U ∪ S ∩ T = S := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr ((mem_independentSubsets G _ _).mp hS).1]
    rw [← pow_add, ← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right), hsu]

private theorem countPolynomial_biUnion {I : Type*} (s : Finset I)
    (U : I → Finset V) (hd : (s : Set I).Pairwise fun i j => Disjoint (U i) (U j))
    (hn : (s : Set I).Pairwise fun i j => ∀ x ∈ U i, ∀ y ∈ U j, ¬G.Adj x y) :
    countPolynomial G (s.biUnion U) = ∏ i ∈ s, countPolynomial G (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [countPolynomial_empty]
  | @insert i s hi ih =>
    rw [coe_insert] at hd hn
    obtain ⟨hds, hdi⟩ := Set.pairwise_insert.mp hd
    obtain ⟨hns, hni⟩ := Set.pairwise_insert.mp hn
    rw [biUnion_insert, prod_insert hi, countPolynomial_union, ih hds hns]
    · rw [disjoint_left]
      intro x hxi hx
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
      exact disjoint_left.mp (hdi j hj (fun h => hi (h ▸ hj))).1 hxi hxj
    · intro x hx y hy
      obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hy
      exact (hni j hj (fun h => hi (h ▸ hj))).1 x hx y hyj

private theorem countPolynomial_map (H : SimpleGraph W) [DecidableRel H.Adj]
    (f : V ↪ W) (hf : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) (U : Finset V) :
    countPolynomial H (U.map f) = countPolynomial G U := by
  have hind (S : Finset V) :
      H.IsIndepSet (S.map f : Set W) ↔ G.IsIndepSet (S : Set V) := by
    constructor
    · intro h x hx y hy hne hxy
      exact h (mem_map_of_mem f hx) (mem_map_of_mem f hy)
        (fun h => hne (f.injective h)) ((hf x y).mpr hxy)
    · intro h x hx y hy hne hxy
      change x ∈ S.map f at hx
      change y ∈ S.map f at hy
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
      exact h ha hb (fun he => hne (congrArg f he)) ((hf a b).mp hxy)
  have hmem (S : Finset V) :
      S.map f ∈ independentSubsets H (U.map f) ↔ S ∈ independentSubsets G U := by
    simp only [mem_independentSubsets, map_subset_map, hind]
  symm
  unfold countPolynomial
  refine sum_nbij (·.map f) (fun S hS => (hmem S).mpr hS)
    (fun _ _ _ _ h => Finset.map_injective f h) ?_ (fun S _ => by rw [card_map])
  intro T hT
  obtain ⟨hTU, _⟩ := (mem_independentSubsets H _ _).mp hT
  have he : T ∈ (U.map f).powerset := mem_powerset.mpr hTU
  rw [map_eq_image, powerset_image] at he
  obtain ⟨S, _, hS⟩ := mem_image.mp he
  rw [← map_eq_image] at hS
  exact ⟨S, (hmem S).mp (hS ▸ hT), hS⟩

end Counting

section Components

open SimpleGraph

private instance graphDecidable (l m : ℕ) : DecidableRel (graph l m).Adj :=
  fun x y => inferInstanceAs (Decidable
    ((∃ b, x = some b ∧ y = parent b) ∨ (∃ b, y = some b ∧ x = parent b)))

private theorem adj_some {l m : ℕ} (x y : Branch l m) :
    (graph l m).Adj (some x) (some y) ↔ some y = parent x ∨ some x = parent y := by
  simp only [graph, Option.some.injEq, exists_eq_left']

private theorem adj_root {l m : ℕ} (x : Branch l m) :
    (graph l m).Adj none (some x) ↔ parent x = none := by
  change ((∃ b, none = some b ∧ some x = parent b) ∨
    (∃ b, some x = some b ∧ none = parent b)) ↔ _
  simp only [reduceCtorEq, false_and, exists_false, false_or, Option.some.injEq,
    exists_eq_left', eq_comm (a := none)]

private abbrev secondHub {l m : ℕ} : Vertex l m := some (.inl none)

private def armVertex {l m : ℕ} (i : Fin l) : Bool ↪ Vertex l m :=
  ⟨fun b => some (.inl (some (i, b))), fun _ _ h =>
    (Prod.mk.inj (Option.some.inj (Sum.inl.inj (Option.some.inj h)))).2⟩

private def pathVertex {l m : ℕ} (i : Fin m) : Fin 7 ↪ Vertex l m :=
  ⟨fun j => some (.inr (i, j)), fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Option.some.inj h))).2⟩

@[simp] private theorem armVertex_apply {l m : ℕ} (i : Fin l) (b : Bool) :
    (armVertex (m := m) i) b = some (.inl (some (i, b))) := rfl

@[simp] private theorem pathVertex_apply {l m : ℕ} (i : Fin m) (j : Fin 7) :
    (pathVertex (l := l) i) j = some (.inr (i, j)) := rfl

private theorem adj_arm {l m : ℕ} (i : Fin l) (b c : Bool) :
    (graph l m).Adj (armVertex i b) (armVertex i c) ↔ (⊤ : SimpleGraph Bool).Adj b c := by
  cases b <;> cases c <;> simp [adj_some, parent]

private theorem adj_path {l m : ℕ} (i : Fin m) (x y : Fin 7) :
    (graph l m).Adj (pathVertex i x) (pathVertex i y) ↔ (pathGraph 7).Adj x y := by
  have h (x y : Fin 7) :
      ((x ≠ 3 ∧ y = pathParent x) ∨ (y ≠ 3 ∧ x = pathParent y)) ↔
        (pathGraph 7).Adj x y := by
    revert x y
    decide
  rw [← h]
  by_cases hx : x = 3 <;> by_cases hy : y = 3 <;>
    simp [adj_some, parent, hx, hy]

private theorem not_adj_arms {l m : ℕ} {i j : Fin l} (h : i ≠ j) (b c : Bool) :
    ¬(graph l m).Adj (armVertex i b) (armVertex j c) := by
  cases b <;> cases c <;> simp [adj_some, parent, h, Ne.symm h]

private theorem not_adj_paths {l m : ℕ} {i j : Fin m} (h : i ≠ j) (x y : Fin 7) :
    ¬(graph l m).Adj (pathVertex i x) (pathVertex j y) := by
  by_cases hx : x = 3 <;> by_cases hy : y = 3 <;>
    simp [adj_some, parent, hx, hy, h, Ne.symm h]

private theorem not_adj_arm_path {l m : ℕ} (i : Fin l) (j : Fin m) (b : Bool) (x : Fin 7) :
    ¬(graph l m).Adj (armVertex i b) (pathVertex j x) := by
  by_cases hx : x = 3 <;> cases b <;> simp [adj_some, parent, hx]

private theorem not_adj_hub_path {l m : ℕ} (j : Fin m) (x : Fin 7) :
    ¬(graph l m).Adj secondHub (pathVertex j x) := by
  by_cases hx : x = 3 <;> simp [adj_some, parent, hx]

private def arms (l m : ℕ) (U : Finset Bool) : Finset (Vertex l m) :=
  (univ : Finset (Fin l)).biUnion fun i => U.map (armVertex i)

private def paths (l m : ℕ) (U : Finset (Fin 7)) : Finset (Vertex l m) :=
  (univ : Finset (Fin m)).biUnion fun j => U.map (pathVertex j)

private theorem mem_arms {l m : ℕ} (U : Finset Bool) (v : Vertex l m) :
    v ∈ arms l m U ↔ ∃ (i : Fin l) (b : Bool), b ∈ U ∧ some (.inl (some (i, b))) = v := by
  simp [arms, mem_biUnion, mem_map]

private theorem mem_paths {l m : ℕ} (U : Finset (Fin 7)) (v : Vertex l m) :
    v ∈ paths l m U ↔ ∃ (i : Fin m) (j : Fin 7), j ∈ U ∧ some (.inr (i, j)) = v := by
  simp [paths, mem_biUnion, mem_map]

private theorem poly_arms (l m : ℕ) (U : Finset Bool) :
    countPolynomial (graph l m) (arms l m U) = countPolynomial (⊤ : SimpleGraph Bool) U ^ l := by
  rw [arms, countPolynomial_biUnion]
  · have he (i : Fin l) := countPolynomial_map (⊤ : SimpleGraph Bool) (graph l m)
      (armVertex i) (adj_arm i) U
    simp only [he, prod_const, card_univ, Fintype.card_fin]
  · intro i hi j hj h
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hvi
    obtain ⟨y, hy, he⟩ := mem_map.mp hvj
    exact h (((Prod.mk.inj (Option.some.inj (Sum.inl.inj (Option.some.inj he)))).1).symm)
  · intro i hi j hj h x hx y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hy
    exact not_adj_arms h x y

private theorem poly_paths (l m : ℕ) (U : Finset (Fin 7)) :
    countPolynomial (graph l m) (paths l m U) = countPolynomial (pathGraph 7) U ^ m := by
  rw [paths, countPolynomial_biUnion]
  · have he (i : Fin m) := countPolynomial_map (pathGraph 7) (graph l m)
      (pathVertex i) (adj_path i) U
    simp only [he, prod_const, card_univ, Fintype.card_fin]
  · intro i hi j hj h
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hvi
    obtain ⟨y, hy, he⟩ := mem_map.mp hvj
    exact h (((Prod.mk.inj (Sum.inr.inj (Option.some.inj he))).1).symm)
  · intro i hi j hj h x hx y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hy
    exact not_adj_paths h x y

private theorem poly_arms_paths (l m : ℕ) (U : Finset Bool) (T : Finset (Fin 7)) :
    countPolynomial (graph l m) (arms l m U ∪ paths l m T) =
      countPolynomial (graph l m) (arms l m U) * countPolynomial (graph l m) (paths l m T) := by
  apply countPolynomial_union
  · rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨i, x, hx, rfl⟩ := (mem_arms _ _).mp hv
    simp [mem_paths] at hw
  · intro x hx y hy
    obtain ⟨i, b, hb, rfl⟩ := (mem_arms _ _).mp hx
    obtain ⟨j, k, hk, rfl⟩ := (mem_paths _ _).mp hy
    exact not_adj_arm_path i j b k

private theorem poly_hub_paths (l m : ℕ) (T : Finset (Fin 7)) :
    countPolynomial (graph l m) (insert secondHub (arms l m univ) ∪ paths l m T) =
      countPolynomial (graph l m) (insert secondHub (arms l m univ)) *
      countPolynomial (graph l m) (paths l m T) := by
  apply countPolynomial_union
  · rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨j, k, hk, rfl⟩ := (mem_paths _ _).mp hw
    simp [mem_arms] at hv
  · intro x hx y hy
    obtain ⟨j, k, hk, rfl⟩ := (mem_paths _ _).mp hy
    rcases mem_insert.mp hx with rfl | hx
    · exact not_adj_hub_path j k
    · obtain ⟨i, b, hb, rfl⟩ := (mem_arms _ _).mp hx
      exact not_adj_arm_path i j b k

private theorem erase_root (l m : ℕ) :
    (univ : Finset (Vertex l m)).erase none =
      insert secondHub (arms l m univ) ∪ paths l m univ := by
  ext v
  rcases v with (_ | (a | ⟨i, j⟩))
  · simp [mem_arms, mem_paths]
  · rcases a with (_ | ⟨i, b⟩)
    · simp [mem_arms, mem_paths]
    · cases b <;> simp [mem_arms, mem_paths]
  · simp [mem_arms, mem_paths]

private theorem away_root (l m : ℕ) :
    away (graph l m) univ none = arms l m univ ∪ paths l m (univ.erase 3) := by
  ext v
  rcases v with (_ | (a | ⟨i, j⟩))
  · simp [away, mem_arms, mem_paths]
  · rcases a with (_ | ⟨i, b⟩)
    · simp [away, mem_arms, mem_paths, adj_root, parent]
    · cases b <;> simp [away, mem_arms, mem_paths, adj_root, parent]
  · by_cases hj : j = 3 <;> simp [away, mem_arms, mem_paths, adj_root, parent, hj]

private theorem hub_erase (l m : ℕ) :
    (insert secondHub (arms l m univ)).erase secondHub = arms l m univ := by
  apply erase_insert
  simp [mem_arms]

private theorem hub_away (l m : ℕ) :
    away (graph l m) (insert secondHub (arms l m univ)) secondHub = arms l m {true} := by
  rw [away, hub_erase]
  ext v
  rcases v with (_ | (a | ⟨i, j⟩))
  · simp [mem_arms]
  · rcases a with (_ | ⟨i, b⟩)
    · simp [mem_arms]
    · cases b <;> simp [mem_arms, adj_some, parent]
  · simp [mem_arms]

end Components

section Reflection

open SimpleGraph ConsecutiveViolationPolynomial

private noncomputable def armFull : ℚ[X] := 1 + 2 * X
private noncomputable def armTip : ℚ[X] := 1 + X
private noncomputable def pathFull : ℚ[X] := 1 + 7 * X + 15 * X ^ 2 + 10 * X ^ 3 + X ^ 4
private noncomputable def pathCut : ℚ[X] := 1 + 6 * X + 11 * X ^ 2 + 6 * X ^ 3 + X ^ 4

private theorem coeff_countPolynomial_domain {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) :
    (countPolynomial G U).coeff k =
      (((independentSubsets G U).filter fun S => k = S.card).card : ℚ) := by
  simp [countPolynomial]

private theorem degree_countPolynomial_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (countPolynomial G U).natDegree ≤ U.card := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_countPolynomial_domain, filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero]
  intro S hS he
  have hle := card_le_card ((mem_independentSubsets G _ _).mp hS).1
  omega

private theorem armFull_degree : armFull.natDegree ≤ 1 := by
  unfold armFull
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [coeff_X, coeff_one, hk0, Ne.symm hk1]

private theorem armTip_degree : armTip.natDegree ≤ 1 := by
  unfold armTip
  exact natDegree_add_le_of_degree_le (by simp) natDegree_X_le

private theorem pathFull_degree : pathFull.natDegree ≤ 4 := by
  unfold pathFull
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  have hk2 : k ≠ 2 := by omega
  have hk3 : k ≠ 3 := by omega
  have hk4 : k ≠ 4 := by omega
  simp [coeff_X, coeff_one, coeff_X_pow, hk0, Ne.symm hk1, hk2, hk3, hk4]

private theorem pathCut_degree : pathCut.natDegree ≤ 4 := by
  unfold pathCut
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  have hk2 : k ≠ 2 := by omega
  have hk3 : k ≠ 3 := by omega
  have hk4 : k ≠ 4 := by omega
  simp [coeff_X, coeff_one, coeff_X_pow, hk0, Ne.symm hk1, hk2, hk3, hk4]

private theorem armFull_count :
    countPolynomial (⊤ : SimpleGraph Bool) univ = armFull := by
  ext k
  by_cases hk : k < 3
  · let j : Fin 3 := ⟨k, hk⟩
    change (countPolynomial (⊤ : SimpleGraph Bool) univ).coeff j.val = armFull.coeff j.val
    have h (i : Fin 3) :
        ((independentSubsets (⊤ : SimpleGraph Bool) univ).filter (i.val = ·.card)).card =
          (![1, 2, 0] : Fin 3 → ℕ) i := by
      revert i
      decide
    rw [coeff_countPolynomial_domain, h]
    have he (i : Fin 3) : ((![1, 2, 0] : Fin 3 → ℕ) i : ℚ) = armFull.coeff i.val := by
      fin_cases i <;> norm_num [armFull, coeff_one, coeff_X, coeff_X_pow]
    exact he j
  · have h₁ := degree_countPolynomial_le (⊤ : SimpleGraph Bool) univ
    have h₂ : (univ : Finset Bool).card = 2 := by decide
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (countPolynomial _ _).natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by have := armFull_degree; omega)]

private theorem armTip_count :
    countPolynomial (⊤ : SimpleGraph Bool) {true} = armTip := by
  ext k
  by_cases hk : k < 2
  · let j : Fin 2 := ⟨k, hk⟩
    change (countPolynomial (⊤ : SimpleGraph Bool) {true}).coeff j.val = armTip.coeff j.val
    have h (i : Fin 2) :
        ((independentSubsets (⊤ : SimpleGraph Bool) {true}).filter (i.val = ·.card)).card = 1 := by
      revert i
      decide
    rw [coeff_countPolynomial_domain, h]
    have he (i : Fin 2) : 1 = armTip.coeff i.val := by
      fin_cases i <;> norm_num [armTip, coeff_one, coeff_X, coeff_X_pow]
    exact he j
  · have h₁ := degree_countPolynomial_le (⊤ : SimpleGraph Bool) {true}
    rw [card_singleton] at h₁
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (countPolynomial _ _).natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by have := armTip_degree; omega)]

private theorem pathFull_count : countPolynomial (pathGraph 7) univ = pathFull := by
  ext k
  by_cases hk : k < 8
  · let j : Fin 8 := ⟨k, hk⟩
    change (countPolynomial (pathGraph 7) univ).coeff j.val = pathFull.coeff j.val
    have h (i : Fin 8) :
        ((independentSubsets (pathGraph 7) univ).filter (i.val = ·.card)).card =
          (![1, 7, 15, 10, 1, 0, 0, 0] : Fin 8 → ℕ) i := by
      revert i
      decide
    rw [coeff_countPolynomial_domain, h]
    have he (i : Fin 8) : ((![1, 7, 15, 10, 1, 0, 0, 0] : Fin 8 → ℕ) i : ℚ) = pathFull.coeff i.val := by
      fin_cases i <;> norm_num [pathFull, coeff_one, coeff_X, coeff_X_pow]
    exact he j
  · have h₁ := degree_countPolynomial_le (pathGraph 7) univ
    rw [card_univ, Fintype.card_fin] at h₁
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (countPolynomial _ _).natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by have := pathFull_degree; omega)]

private theorem pathCut_count : countPolynomial (pathGraph 7) (univ.erase 3) = pathCut := by
  ext k
  by_cases hk : k < 8
  · let j : Fin 8 := ⟨k, hk⟩
    change (countPolynomial (pathGraph 7) (univ.erase 3)).coeff j.val = pathCut.coeff j.val
    have h (i : Fin 8) :
        ((independentSubsets (pathGraph 7) (univ.erase 3)).filter (i.val = ·.card)).card =
          (![1, 6, 11, 6, 1, 0, 0, 0] : Fin 8 → ℕ) i := by
      revert i
      decide
    rw [coeff_countPolynomial_domain, h]
    have he (i : Fin 8) : ((![1, 6, 11, 6, 1, 0, 0, 0] : Fin 8 → ℕ) i : ℚ) = pathCut.coeff i.val := by
      fin_cases i <;> norm_num [pathCut, coeff_one, coeff_X, coeff_X_pow]
    exact he j
  · have h₁ := degree_countPolynomial_le (pathGraph 7) (univ.erase 3)
    have h₂ : ((univ : Finset (Fin 7)).erase 3).card ≤ 7 := by decide
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (countPolynomial _ _).natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by have := pathCut_degree; omega)]

private theorem countPolynomial_graph (l m : ℕ) :
    countPolynomial (graph l m) univ =
      (armFull ^ l + X * armTip ^ l) * pathFull ^ m + X * (armFull ^ l * pathCut ^ m) := by
  rw [countPolynomial_delete _ _ (mem_univ none), erase_root, away_root,
    poly_hub_paths, poly_arms_paths, countPolynomial_delete _ _ (mem_insert_self ..),
    hub_erase, hub_away]
  simp only [poly_arms, poly_paths,
    armFull_count, armTip_count, pathFull_count, pathCut_count]

private theorem reflect_pow_bound (p : ℚ[X]) (d : ℕ) (hd : p.natDegree ≤ d) (n : ℕ) :
    (p ^ n).reflect (n * d) = (p.reflect d) ^ n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ, reflect_mul _ _ (natDegree_pow_le_of_le n hd) hd, ih, pow_succ]

private theorem reflect_armFull : armFull.reflect 1 = 2 + X := by
  rw [armFull, reflect_add, reflect_one]
  change X ^ 1 + (C (2 : ℚ) * X).reflect 1 = _
  rw [reflect_C_mul, reflect_one_X, mul_one, pow_one, add_comm]
  rfl

private theorem reflect_armTip : armTip.reflect 1 = 1 + X := by
  rw [armTip, reflect_add, reflect_one, reflect_one_X, pow_one, add_comm]

private theorem reflect_pathFull :
    pathFull.reflect 4 = (1 + 10 * X + 15 * X ^ 2 + 7 * X ^ 3 + X ^ 4 : ℚ[X]) := by
  rw [show pathFull = 1 + C (7 : ℚ) * X ^ 1 + C 15 * X ^ 2 + C 10 * X ^ 3 + X ^ 4 by
    simp [pathFull, C_ofNat]]
  simp only [reflect_add, reflect_one, reflect_C_mul_X_pow, reflect_monomial,
    revAt_le (by decide : 1 ≤ 4), revAt_le (by decide : 2 ≤ 4),
    revAt_le (by decide : 3 ≤ 4), revAt_le (by decide : 4 ≤ 4)]
  change X ^ 4 + 7 * X ^ 3 + 15 * X ^ 2 + 10 * X ^ 1 + X ^ 0 = _
  ring

private theorem reflect_pathCut : pathCut.reflect 4 = pathCut := by
  conv_lhs =>
    rw [show pathCut = 1 + C (6 : ℚ) * X ^ 1 + C 11 * X ^ 2 + C 6 * X ^ 3 + X ^ 4 by
      simp [pathCut, C_ofNat]]
  unfold pathCut
  simp only [reflect_add, reflect_one, reflect_C_mul_X_pow, reflect_monomial,
    revAt_le (by decide : 1 ≤ 4), revAt_le (by decide : 2 ≤ 4),
    revAt_le (by decide : 3 ≤ 4), revAt_le (by decide : 4 ≤ 4)]
  change X ^ 4 + 6 * X ^ 3 + 11 * X ^ 2 + 6 * X ^ 1 + X ^ 0 = _
  ring

private theorem degree_graph_le (l m : ℕ) :
    (countPolynomial (graph l m) univ).natDegree ≤ l + 1 + 4 * m := by
  rw [countPolynomial_graph]
  have ha := natDegree_pow_le_of_le l armFull_degree
  have hb := natDegree_pow_le_of_le l armTip_degree
  have hc := natDegree_pow_le_of_le m pathFull_degree
  have hd := natDegree_pow_le_of_le m pathCut_degree
  have hX : (X : ℚ[X]).natDegree ≤ 1 := natDegree_X_le
  have hl : (armFull ^ l + X * armTip ^ l).natDegree ≤ 1 + l * 1 :=
    natDegree_add_le_of_degree_le (ha.trans (by omega)) (natDegree_mul_le_of_le hX hb)
  exact natDegree_add_le_of_degree_le ((natDegree_mul_le_of_le hl hc).trans (by omega))
    ((natDegree_mul_le_of_le hX (natDegree_mul_le_of_le ha hd)).trans (by omega))

private theorem reflect_graph (l m : ℕ) :
    (countPolynomial (graph l m) univ).reflect (l + 1 + 4 * m) = reflectedPolynomial l m := by
  have ha := natDegree_pow_le_of_le l armFull_degree
  have hb := natDegree_pow_le_of_le l armTip_degree
  have hc := natDegree_pow_le_of_le m pathFull_degree
  have hd := natDegree_pow_le_of_le m pathCut_degree
  have hX : (X : ℚ[X]).natDegree ≤ 1 := natDegree_X_le
  have hleft : (l + 1 + 4 * m : ℕ) = (1 + l * 1) + m * 4 := by omega
  have hright : (l + 1 + 4 * m : ℕ) = 1 + (l * 1 + m * 4) := by omega
  have hA :
      (armFull ^ l * pathFull ^ m).reflect (l + 1 + 4 * m) =
        X * (armFull ^ l).reflect (l * 1) * (pathFull ^ m).reflect (m * 4) := by
    have hshift := reflect_mul (1 : ℚ[X]) (armFull ^ l) (F := 1) (G := l * 1) (by simp) ha
    rw [one_mul, reflect_one, pow_one] at hshift
    rw [hleft, reflect_mul _ _ (ha.trans (by omega)) hc, hshift]
  have hB :
      (X * armTip ^ l * pathFull ^ m).reflect (l + 1 + 4 * m) =
        (armTip ^ l).reflect (l * 1) * (pathFull ^ m).reflect (m * 4) := by
    rw [hleft, reflect_mul _ _ (natDegree_mul_le_of_le hX hb) hc,
      reflect_mul _ _ hX hb, reflect_one_X, one_mul]
  have hC :
      (X * (armFull ^ l * pathCut ^ m)).reflect (l + 1 + 4 * m) =
        (armFull ^ l).reflect (l * 1) * (pathCut ^ m).reflect (m * 4) := by
    rw [hright, reflect_mul _ _ hX (natDegree_mul_le_of_le ha hd),
      reflect_mul _ _ ha hd, reflect_one_X, one_mul]
  rw [countPolynomial_graph, add_mul, reflect_add, reflect_add, hA, hB, hC]
  simp only [reflect_pow_bound _ _ armFull_degree, reflect_pow_bound _ _ armTip_degree,
    reflect_pow_bound _ _ pathFull_degree, reflect_pow_bound _ _ pathCut_degree,
    reflect_armFull, reflect_armTip, reflect_pathFull, reflect_pathCut]
  unfold reflectedPolynomial pathCut
  ring

/-- The independence number and the coefficient correspondence use the original
labelled graph and Mathlib's independent-set finsets. -/
theorem reflected_coefficients (l m : ℕ) :
    (graph l m).indepNum = l + 1 + 4 * m ∧
      ∀ r ≤ l + 1 + 4 * m,
        (reflectedPolynomial l m).coeff r =
          (((graph l m).indepSetFinset (l + 1 + 4 * m - r)).card : ℚ) := by
  let N := l + 1 + 4 * m
  have hc (r : ℕ) (hr : r ≤ N) :
      (reflectedPolynomial l m).coeff r = (((graph l m).indepSetFinset (N - r)).card : ℚ) := by
    rw [← reflect_graph, coeff_reflect, revAt_le hr, coeff_countPolynomial]
  have htop : 0 < (reflectedPolynomial l m).coeff 0 := by
    change 0 < constantCoeff (reflectedPolynomial l m)
    have hx : constantCoeff (X : ℚ[X]) = 0 := by
      change (X : ℚ[X]).coeff 0 = 0
      simp
    simp only [reflectedPolynomial, map_add, map_mul, map_pow, map_one, map_ofNat,
      hx, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0),
      zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero, add_zero, zero_mul, one_pow, mul_one]
    positivity
  refine ⟨le_antisymm ?_ ?_, hc⟩
  · by_contra! h
    have hzero := coeff_eq_zero_of_natDegree_lt ((degree_graph_le l m).trans_lt h)
    rw [coeff_countPolynomial] at hzero
    obtain ⟨s, hs⟩ := (graph l m).exists_isNIndepSet_indepNum
    have hp := card_pos.mpr ⟨s, mem_indepSetFinset_iff.mpr hs⟩
    exact (ne_of_gt (Nat.cast_pos.mpr hp : (0 : ℚ) < _)) hzero
  · have hpos : 0 < ((graph l m).indepSetFinset N).card := by
      rw [hc 0 (Nat.zero_le _), Nat.sub_zero] at htop
      exact_mod_cast htop
    obtain ⟨s, hs⟩ := card_pos.mp hpos
    have his := mem_indepSetFinset_iff.mp hs
    change N ≤ (graph l m).indepNum
    rw [← his.card_eq]
    exact his.isIndepSet.card_le_indepNum

open Filter in
/-- Bautista-Ramos, Guillén-Galván and Gómez-Salgado's consecutive-violation
assertion, with every index strictly between zero and the independence number. -/
theorem exists_tree_consecutive_violations (K : ℕ) (hK : 0 < K) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsTree ∧ ∃ b : ℕ, 0 < b ∧ b + K - 1 < G.indepNum ∧
        ∀ h : Fin K,
          ((G.indepSetFinset (b + h.val)).card)^2 <
            (G.indepSetFinset (b + h.val - 1)).card * (G.indepSetFinset (b + h.val + 1)).card := by
  obtain ⟨j, hj, he⟩ := eventually_consecutive_violations K hK
  obtain ⟨m, hm, hviol⟩ := ((eventually_ge_atTop (j + K)).and he).exists
  let l := 15 * 5 ^ K
  let N := l + 1 + 4 * m
  let b := N - (j + K - 1)
  have hN : j + K ≤ N := by dsimp only [N]; omega
  obtain ⟨hnum, hc⟩ := reflected_coefficients l m
  refine ⟨Vertex l m, inferInstance, inferInstance, graph l m, graphDecidable l m,
    graph_isTree l m, b, ?_, ?_, ?_⟩
  · dsimp only [b]; omega
  · rw [hnum]
    change b + K - 1 < N
    dsimp only [b]; omega
  · intro h
    let t : Fin K := ⟨K - 1 - h.val, by omega⟩
    have hv := hviol t
    change (reflectedPolynomial l m).coeff (j + t.val) ^ 2 <
      (reflectedPolynomial l m).coeff (j + t.val - 1) *
        (reflectedPolynomial l m).coeff (j + t.val + 1) at hv
    have ht : t.val = K - 1 - h.val := rfl
    have hmid : N - (j + t.val) = b + h.val := by dsimp only [b]; omega
    have hlo : N - (j + t.val - 1) = b + h.val + 1 := by dsimp only [b]; omega
    have hhi : N - (j + t.val + 1) = b + h.val - 1 := by dsimp only [b]; omega
    have hmid' := hc (j + t.val) (show j + t.val ≤ N by omega)
    have hlo' := hc (j + t.val - 1) (show j + t.val - 1 ≤ N by omega)
    have hhi' := hc (j + t.val + 1) (show j + t.val + 1 ≤ N by omega)
    change _ = (((graph l m).indepSetFinset (N - (j + t.val))).card : ℚ) at hmid'
    change _ = (((graph l m).indepSetFinset (N - (j + t.val - 1))).card : ℚ) at hlo'
    change _ = (((graph l m).indepSetFinset (N - (j + t.val + 1))).card : ℚ) at hhi'
    rw [hmid] at hmid'
    rw [hlo] at hlo'
    rw [hhi] at hhi'
    rw [hmid', hlo', hhi', mul_comm] at hv
    exact_mod_cast hv

end Reflection

#print axioms graph_isTree
#print axioms reflected_coefficients
#print axioms exists_tree_consecutive_violations

end D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree
