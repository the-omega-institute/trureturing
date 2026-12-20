/- GID: D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Every rational strictly between 4/5 and 23/27 occurs at exact cyclic connectivity three above every order bound. -/

import D5.S3.Combinatorics.Graph.CubicGraphs.EvenPrism
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.Field.Basic

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching

/-- Natural numerator and denominator form of the registered substitution. -/
private theorem scaled_parameters {p q s N : ℕ} (hq : 0 < q) (hrange : 4*q ≤ 5*p) (hpq : p < q)
    (hs : 4 ≤ s) (hsEven : Even s) (hN : N < s) :
    let a := s*(q-p)
    let t := s*(4*p-3*q)
    Even t ∧ 4 ≤ t ∧ 1 ≤ a ∧ a ≤ t ∧
      t+3*a = s*p ∧ t+4*a = s*q ∧ 2*t+8*a = 2*s*q ∧ N < 2*t+8*a := by
  dsimp only
  have ha : 1 ≤ q-p := by omega
  have ht : q-p ≤ 4*p-3*q := by omega
  have ht' : 1 ≤ 4*p-3*q := ha.trans ht
  have hsum3 : 4*p-3*q + 3*(q-p) = p := by omega
  have hsum4 : 4*p-3*q + 4*(q-p) = q := by omega
  have htotal3 : s*(4*p-3*q) + 3*(s*(q-p)) = s*p := by
    calc
      _ = s*((4*p-3*q) + 3*(q-p)) := by ring
      _ = _ := by rw [hsum3]
  have htotal4 : s*(4*p-3*q) + 4*(s*(q-p)) = s*q := by
    calc
      _ = s*((4*p-3*q) + 4*(q-p)) := by ring
      _ = _ := by rw [hsum4]
  have hOrder : 2*(s*(4*p-3*q)) + 8*(s*(q-p)) = 2*s*q := by
    rw [mul_assoc, ← htotal4]
    ring
  refine ⟨hsEven.mul_right _, hs.trans ?_, ?_, Nat.mul_le_mul_left _ ht,
    htotal3, htotal4, hOrder, ?_⟩
  · simpa using Nat.mul_le_mul_left s ht'
  · exact Nat.mul_pos (by omega) (by omega)
  · rw [hOrder]
    have hs_le : s ≤ s*q := by simpa using Nat.mul_le_mul_left s hq
    omega

/-- Every rational in the construction's full interval has admissible parameters
with abstract order above any prescribed bound. -/
private theorem rational_parameters (r : ℚ) (hLower : 4/5 ≤ r) (hUpper : r < 1) (N : ℕ) :
    ∃ t a : ℕ, Even t ∧ 4 ≤ t ∧ 1 ≤ a ∧ a ≤ t ∧ N < 2*t+8*a ∧
      ((t+3*a : ℕ) : ℚ) / ((t+4*a : ℕ) : ℚ) = r := by
  have hPositive : 0 < r := lt_of_lt_of_le (div_pos (by decide) (by decide) : (0 : ℚ) < 4/5) hLower
  let p := r.num.toNat
  let q := r.den
  have hp : (p : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hPositive).le
  have hq : 0 < q := r.den_pos
  have hqR : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have hr : (p : ℚ) / (q : ℚ) = r := by
    rw [← Int.cast_natCast, hp]
    exact Rat.num_div_den r
  have hRange : 4*q ≤ 5*p := by
    rw [← hr] at hLower
    have h := (div_le_div_iff₀ (by decide : (0 : ℚ) < 5) hqR).mp hLower
    rw [mul_comm 5 p]
    exact_mod_cast h
  have hpq : p < q := by
    rw [← hr] at hUpper
    have h := (div_lt_iff₀ hqR).mp hUpper
    simpa using (Nat.cast_lt (α := ℚ)).mp (by simpa using h)
  let s := 2*(N+2)
  have hs : 4 ≤ s := by dsimp [s]; omega
  have hsEven : Even s := ⟨N+2, by dsimp [s]; omega⟩
  have hN : N < s := by dsimp [s]; omega
  obtain ⟨htEven, ht, ha, hat, hnum, hden, _, horder⟩ :=
    scaled_parameters hq hRange hpq hs hsEven hN
  refine ⟨_, _, htEven, ht, ha, hat, horder, ?_⟩
  rw [hnum, hden]
  simp only [Nat.cast_mul]
  rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact hr

end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.Prism

open SimpleGraph PetersenReplacement

noncomputable def rootPorts : Fin 3 ≃ RootPort :=
  Fintype.equivOfCardEq (by
    change Fintype.card (Fin 3) = Fintype.card (Petersen.graph.neighborSet 0)
    rw [Fintype.card_fin, Petersen.graph.card_neighborSet_eq_degree, Petersen.cubic 0])

/-- The maximum three-perfect-matching coverage fraction in native graph carriers. -/
def HasMaximumCoverage {V : Type*} [Finite V] (G : SimpleGraph V) (r : ℚ) : Prop :=
  letI := Classical.decEq (Sym2 V)
  let coverage := fun (A B C : G.Subgraph) =>
    (((matchingEdges A ∪ matchingEdges B ∪ matchingEdges C).card : ℕ) : ℚ) /
      ((matchingEdges (⊤ : G.Subgraph)).card : ℚ)
  (∀ A B C : G.Subgraph, A.IsPerfectMatching → B.IsPerfectMatching → C.IsPerfectMatching →
    coverage A B C ≤ r) ∧
  ∃ A B C : G.Subgraph, A.IsPerfectMatching ∧ B.IsPerfectMatching ∧ C.IsPerfectMatching ∧
    coverage A B C = r

end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.Prism

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.CyclicCuts

open SimpleGraph PetersenReplacement

/-- An edge crosses a partition if its two endpoints belong to different sides. -/
noncomputable def Crosses {V : Type*} (Q : Set V) (e : Sym2 V) : Prop := by
  classical
  exact e.map (fun v => decide (v ∈ Q)) = s(true,false)

private theorem crosses_mk {V : Type*} {Q : Set V} {u v : V} :
    Crosses Q s(u,v) ↔ (u ∈ Q ∧ v ∉ Q) ∨ (u ∉ Q ∧ v ∈ Q) := by
  classical
  unfold Crosses
  simp [Sym2.map_mk]

noncomputable def boundary {V : Type*} [Finite V] (G : SimpleGraph V) (Q : Set V) :
    Finset (Sym2 V) := by
  classical
  exact (Set.toFinite G.edgeSet).toFinset.filter (Crosses Q)

@[simp] private theorem mem_boundary {V : Type*} [Finite V] {G : SimpleGraph V} {Q : Set V}
    {e : Sym2 V} : e ∈ boundary G Q ↔ e ∈ G.edgeSet ∧ Crosses Q e := by
  classical
  simp [boundary]

/-- The exact registered cyclic-cut clause in terms of induced cycles. -/
def HasCyclicEdgeConnectivityThree {V : Type*} [Finite V] (G : SimpleGraph V) : Prop :=
  (∀ Q : Set V, ¬ (G.induce Q).IsAcyclic → ¬ (G.induce Qᶜ).IsAcyclic → 3 ≤ (boundary G Q).card) ∧
  ∃ Q : Set V, ¬ (G.induce Q).IsAcyclic ∧ ¬ (G.induce Qᶜ).IsAcyclic ∧ (boundary G Q).card = 3

private theorem cycle_of_min_degree_two {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ∀ v, 2 ≤ G.degree v) : ¬ G.IsAcyclic := by
  classical
  intro hAcyclic
  let v : V := Classical.choice (inferInstance : Nonempty V)
  let C := G.connectedComponentMk v
  have hMem : v ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
  have hDegree (u : C) : C.toSimpleGraph.degree u = G.degree u.1 := by
    let e : C.toSimpleGraph.neighborSet u ≃ G.neighborSet u.1 := {
      toFun w := ⟨w.1.1,w.2⟩
      invFun w := ⟨⟨w.1,(C.mem_supp_congr_adj w.2).mp u.2⟩,w.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
    }
    rw [← C.toSimpleGraph.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
    exact Fintype.card_congr e
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj (v := v)).mp (by have := h v; omega)
  let : Nontrivial C := ⟨⟨⟨v,hMem⟩,⟨w,(C.mem_supp_congr_adj hw).mp hMem⟩,
    fun he => G.ne_of_adj hw (congrArg Subtype.val he)⟩⟩
  have hTree : C.toSimpleGraph.IsTree :=
    ⟨C.connected_toSimpleGraph, hAcyclic.comap C.toSimpleGraph_hom Subtype.val_injective⟩
  obtain ⟨u,hu⟩ := hTree.exists_vert_degree_one_of_nontrivial
  have hh := h u.1
  rw [hDegree] at hu
  omega

private theorem induced_compl_degree_ge_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Set V) (hCubic : G.IsRegularOfDegree 3)
    (hLost : ∀ {v u w}, v ∉ Q → u ∈ Q → w ∈ Q → G.Adj v u → G.Adj v w → u = w) :
    letI := Fintype.ofFinite (↥(Qᶜ))
    letI := Classical.decRel (G.induce Qᶜ).Adj
    ∀ v : (↑(Qᶜ) : Type _), 2 ≤ (G.induce Qᶜ).degree v := by
  classical
  let : Fintype (↥(Qᶜ)) := Fintype.ofFinite _
  let : DecidableRel (G.induce Qᶜ).Adj := Classical.decRel _
  intro v
  let p (u : G.neighborSet v.1) := u.1 ∈ Q
  let e : (G.induce Qᶜ).neighborSet v ≃ {u : G.neighborSet v.1 // ¬ p u} := {
    toFun u := ⟨⟨u.1.1,u.2⟩,u.1.2⟩
    invFun u := ⟨⟨u.1.1,u.2⟩,u.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  have hCard : Fintype.card {u : G.neighborSet v.1 // p u} ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro u w
    exact Subtype.ext (Subtype.ext (hLost v.2 u.2 w.2 u.1.2 w.1.2))
  have hDiff : Fintype.card {u : G.neighborSet v.1 // ¬ p u} =
      3 - Fintype.card {u : G.neighborSet v.1 // p u} := by
    rw [Fintype.card_subtype_compl p, G.card_neighborSet_eq_degree, hCubic v.1]
  calc
    2 ≤ Fintype.card {u : G.neighborSet v.1 // ¬ p u} := by omega
    _ = Fintype.card ((G.induce Qᶜ).neighborSet v) := Fintype.card_congr e.symm
    _ = _ := (G.induce Qᶜ).card_neighborSet_eq_degree v

section Replacement

variable {X Y : Type*} [DecidableEq X] (S : Finset X) (base : Base X Y)
  (ports : X → Fin 3 ≃ RootPort)

def side (x : X) : Set (Vertex (Y := Y) S) :=
  {v | ∃ u : Fiber S x, v = .inr ⟨x,u⟩}

private theorem inr_mem_side {x j : X} (u : Fiber S j) :
    Sum.inr ⟨j,u⟩ ∈ side (Y := Y) S x ↔ j = x := by
  constructor
  · rintro ⟨w,h⟩
    exact congrArg Sigma.fst (Sum.inr.inj h)
  · rintro rfl
    exact ⟨u,rfl⟩

private theorem inl_not_mem_side (x : X) (y : Y) :
    Sum.inl y ∉ side S x := by
  rintro ⟨_,h⟩
  cases h

private theorem block_boundary_three [Fintype X] [Fintype Y] (x : X) :
    (boundary (graph S base ports) (side S x)).card = 3 := by
  classical
  let f (i : Fin 3) : Sym2 (Vertex (Y := Y) S) :=
    s(Sum.inr ⟨x,endpoint S ports x i⟩, Sum.inl (base.mate i x))
  have hf : Function.Injective f := by
    intro i j h
    rcases Sym2.eq_iff.mp h with h | h
    · exact base.distinct x (Sum.inl.inj h.2)
    · cases h.1
  have hEq : boundary (graph S base ports) (side S x) = Finset.univ.image f := by
    ext e
    constructor
    · intro he
      obtain ⟨hEdge,hCut⟩ := mem_boundary.mp he
      induction e using Sym2.ind with
      | h u v =>
        have hAdj := (graph S base ports).mem_edgeSet.mp hEdge
        rw [crosses_mk] at hCut
        cases hAdj with
        | @internal j u v h =>
          simp [inr_mem_side S u, inr_mem_side S v] at hCut
        | @toOutside j u y h =>
          have hJ : j = x := by simpa [inr_mem_side S u, inl_not_mem_side S x y] using hCut
          subst j
          obtain ⟨i,rfl,rfl⟩ := h
          exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
        | @fromOutside j u y h =>
          have hJ : j = x := by simpa [inr_mem_side S u, inl_not_mem_side S x y] using hCut
          subst j
          obtain ⟨i,rfl,rfl⟩ := h
          exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Sym2.eq_swap⟩
    · intro he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      apply mem_boundary.mpr
      exact ⟨(graph S base ports).mem_edgeSet.mpr (.toOutside ⟨i,rfl,rfl⟩),
        crosses_mk.mpr (Or.inl ⟨⟨_,rfl⟩,inl_not_mem_side S x (base.mate i x)⟩)⟩
  rw [hEq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

private def innerVertex (i : Fin 5) : BlockClosure.Deleted (0 : Petersen.Vertex) :=
  ⟨⟨5+i.val, by omega⟩, by intro h; have hv := congrArg Fin.val h; simp at hv⟩

private def pentagon : (BlockClosure.interior Petersen.graph 0).Walk (innerVertex 0) (innerVertex 0) :=
  .cons (v := innerVertex 2) (by change Petersen.graph.Adj 5 7; decide)
    (.cons (v := innerVertex 4) (by change Petersen.graph.Adj 7 9; decide)
      (.cons (v := innerVertex 1) (by change Petersen.graph.Adj 9 6; decide)
        (.cons (v := innerVertex 3) (by change Petersen.graph.Adj 6 8; decide)
          (.cons (v := innerVertex 0) (by change Petersen.graph.Adj 8 5; decide) .nil))))

private theorem pentagon_cycle : pentagon.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  constructor
  · rw [Walk.isPath_def]
    change [innerVertex 2, innerVertex 4, innerVertex 1, innerVertex 3, innerVertex 0].Nodup
    decide
  · decide

private theorem block_contains_cycle {x : X} (hx : x ∈ S) :
    ¬ ((graph S base ports).induce (side S x)).IsAcyclic := by
  let f : BlockClosure.interior Petersen.graph 0 →g (graph S base ports).induce (side S x) := {
    toFun u :=
      let w : Fiber S x := ⟨u.1, by simpa [hx] using u.2⟩
      ⟨.inr ⟨x,w⟩, ⟨w,rfl⟩⟩
    map_rel' := fun h => BlockTransfer.Adj.internal h
  }
  have hf : Function.Injective f := by
    intro u v h
    have hv := Sum.inr.inj (congrArg Subtype.val h)
    have hh : HEq (⟨u.1, by simpa [hx] using u.2⟩ : Fiber S x)
        (⟨v.1, by simpa [hx] using v.2⟩ : Fiber S x) := (Sigma.mk.inj_iff.mp hv).2
    have heq := eq_of_heq hh
    exact Subtype.ext (congrArg (fun a : Fiber S x => a.1) heq)
  intro h
  exact h (pentagon.map f) (pentagon_cycle.map hf)

private theorem at_most_one_neighbor_in_block (x : X) {v u w : Vertex (Y := Y) S}
    (hv : v ∉ side S x) (hu : u ∈ side S x) (hw : w ∈ side S x)
    (hvu : (graph S base ports).Adj v u) (hvw : (graph S base ports).Adj v w) : u = w := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨w,rfl⟩ := hw
  cases v with
  | inl y =>
    obtain ⟨i,hi,hy⟩ := (adj_external S base ports).mp hvu.symm
    obtain ⟨j,hj,hz⟩ := (adj_external S base ports).mp hvw.symm
    have he := base.distinct x (hy.symm.trans hz)
    rw [hi,hj,he]
  | inr b =>
    obtain ⟨j,z⟩ := b
    have he : j = x := BlockTransfer.noInterblockEdges _ _ _ _ _ _ hvu
    exact (hv ((inr_mem_side S z).mpr he)).elim

private theorem complement_contains_cycle [Fintype X] [Fintype Y] [Nonempty Y] (x : X) :
    ¬ ((graph S base ports).induce (side S x)ᶜ).IsAcyclic := by
  classical
  let G := graph S base ports
  let Q := side (Y := Y) S x
  let : DecidableRel G.Adj := Classical.decRel _
  let y : Y := Classical.choice (inferInstance : Nonempty Y)
  let : Nonempty (Qᶜ : Set (Vertex (Y := Y) S)) := ⟨⟨.inl y,inl_not_mem_side S x y⟩⟩
  let : Fintype (↥(Qᶜ)) := Fintype.ofFinite _
  let : DecidableRel (G.induce Qᶜ).Adj := Classical.decRel _
  exact cycle_of_min_degree_two (G.induce Qᶜ)
    (induced_compl_degree_ge_two G Q PetersenReplacement.cubic
      (at_most_one_neighbor_in_block S base ports x))

/-- Isolating any selected block gives a three-edge partition with a cycle on each side. -/
private theorem exists_cyclic_three_cut [Fintype X] [Fintype Y] [Nonempty Y] (hS : S.Nonempty) :
    ∃ Q : Set (Vertex (Y := Y) S), ¬ ((graph S base ports).induce Q).IsAcyclic ∧
      ¬ ((graph S base ports).induce Qᶜ).IsAcyclic ∧ (boundary (graph S base ports) Q).card = 3 := by
  obtain ⟨x,hx⟩ := hS
  exact ⟨side S x, block_contains_cycle S base ports hx,
    complement_contains_cycle S base ports x, block_boundary_three S base ports x⟩

end Replacement
end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.CyclicCuts

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.Petersen

open SimpleGraph CyclicCuts

/-- Enumerate the two possible colors of each vertex. -/
private def colorings : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (colorings n).map (Fin.cons false) ++ (colorings n).map (Fin.cons true)

private theorem mem_colorings (n : ℕ) (c : Fin n → Bool) : c ∈ colorings n := by
  induction n with
  | zero =>
    have h : c = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [colorings, h]
  | succ n ih =>
    rw [colorings, List.mem_append]
    have h := Fin.cons_self_tail c
    cases hc : c 0 with
    | false =>
      exact Or.inl (List.mem_map.mpr ⟨Fin.tail c, ih _, hc ▸ h⟩)
    | true =>
      exact Or.inr (List.mem_map.mpr ⟨Fin.tail c, ih _, hc ▸ h⟩)

/-- The edges are oriented by increasing vertex index for the count. -/
private def orderedEdges : List (Vertex × Vertex) :=
  [(0,1), (1,2), (2,3), (3,4), (0,4),
   (5,7), (6,8), (7,9), (5,8), (6,9),
   (0,5), (1,6), (2,7), (3,8), (4,9)]

private theorem orderedEdges_nodup : orderedEdges.Nodup := by decide

private theorem orderedEdges_valid (p : Vertex × Vertex) (hp : p ∈ orderedEdges) :
    p.1 < p.2 ∧ graph.Adj p.1 p.2 := by
  have h : ∀ p : Vertex × Vertex, p ∈ orderedEdges → p.1 < p.2 ∧ graph.Adj p.1 p.2 := by
    decide
  exact h p hp

private def crossingPairs (c : Vertex → Bool) : List (Vertex × Vertex) :=
  orderedEdges.filter fun p => c p.1 != c p.2

private def checkColoring (c : Vertex → Bool) : Bool :=
  if (List.finRange 10).any c && (List.finRange 10).any (fun v => !c v) then
    decide (3 ≤ (crossingPairs c).length)
  else
    true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem checked_colorings : (colorings 10).all checkColoring = true := by
  decide

/-- Every nontrivial cut of the fixed native Petersen graph has at least three edges. -/
private theorem three_le_boundary (Q : Set Vertex) {u v : Vertex} (hu : u ∈ Q) (hv : v ∉ Q) :
    3 ≤ (boundary graph Q).card := by
  classical
  let c (w : Vertex) := decide (w ∈ Q)
  have hTrue : (List.finRange 10).any c = true :=
    List.any_eq_true.mpr ⟨u, by simp, by simp [c, hu]⟩
  have hFalse : (List.finRange 10).any (fun w => !c w) = true :=
    List.any_eq_true.mpr ⟨v, by simp, by simp [c, hv]⟩
  have hCheck := List.all_eq_true.mp checked_colorings c (mem_colorings 10 c)
  have hCount : 3 ≤ (crossingPairs c).length := by
    simpa [checkColoring, hTrue, hFalse] using hCheck
  let f (p : Vertex × Vertex) : Edge := s(p.1,p.2)
  have hOrdered {p} (hp : p ∈ (crossingPairs c).toFinset) :
      p.1 < p.2 ∧ graph.Adj p.1 p.2 :=
    orderedEdges_valid p (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
  have hInj : Set.InjOn f ↑(crossingPairs c).toFinset := by
    intro p hp q hq he
    have hp' := (hOrdered hp).1
    have hq' := (hOrdered hq).1
    rcases Sym2.eq_iff.mp he with h | h
    · exact Prod.ext h.1 h.2
    · rw [h.1, h.2] at hp'
      exact (lt_asymm hp' hq').elim
  have hSub : (crossingPairs c).toFinset.image f ⊆ boundary graph Q := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    refine mem_boundary.mpr ⟨graph.mem_edgeSet.mpr (hOrdered hp).2, crosses_mk.mpr ?_⟩
    have h := (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
    by_cases ha : p.1 ∈ Q <;> by_cases hb : p.2 ∈ Q <;> simp_all [c]
  have hNodup : (crossingPairs c).Nodup := orderedEdges_nodup.filter _
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_image_of_injOn hInj, List.toFinset_card_of_nodup hNodup] at hCard
  exact hCount.trans hCard


end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.Petersen

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.CyclicCuts

open SimpleGraph PetersenReplacement

section Transfer

variable {X Y : Type*} [DecidableEq X]
variable (S : Finset X) (B : Base X Y) (ports : X → Fin 3 ≃ RootPort)
variable (Q : Set (Vertex (Y := Y) S))

private def SplitFiber (x : X) : Prop :=
  ∃ u v : Fiber S x, Sum.inr ⟨x,u⟩ ∈ Q ∧ Sum.inr ⟨x,v⟩ ∉ Q

private theorem selected_of_split {x : X} (h : SplitFiber S Q x) : x ∈ S := by
  by_contra hx
  obtain ⟨u,v,hu,hv⟩ := h
  have hu0 : u.1 = 0 := by simpa [Fiber, hx] using u.2
  have hv0 : v.1 = 0 := by simpa [Fiber, hx] using v.2
  have he : u = v := Subtype.ext (hu0.trans hv0.symm)
  exact hv (he ▸ hu)

variable [Fintype X] [Fintype Y]

private noncomputable def internalBoundary (x : X) :
    Finset (Sym2 (Vertex (Y := Y) S)) := by
  classical
  exact (boundary (graph S B ports) Q).filter fun e => ∀ v ∈ e, v ∈ side S x

private theorem mem_internalBoundary {x : X} {e : Sym2 (Vertex (Y := Y) S)} :
    e ∈ internalBoundary S B ports Q x ↔
      e ∈ boundary (graph S B ports) Q ∧ ∀ v ∈ e, v ∈ side S x := by
  simp only [internalBoundary, Finset.mem_filter]

private theorem internalBoundary_subset (x : X) :
    internalBoundary S B ports Q x ⊆ boundary (graph S B ports) Q :=
  fun _ he => ((mem_internalBoundary S B ports Q).mp he).1

private theorem internalBoundary_disjoint {x z : X} (hxz : x ≠ z) :
    Disjoint (internalBoundary S B ports Q x) (internalBoundary S B ports Q z) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e hx hz
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨a, ha⟩ := ((mem_internalBoundary S B ports Q).mp hx).2 u (Sym2.mem_mk_left u v)
    obtain ⟨b, hb⟩ := ((mem_internalBoundary S B ports Q).mp hz).2 u (Sym2.mem_mk_left u v)
    exact hxz (congrArg Sigma.fst (Sum.inr.inj (ha.symm.trans hb)))

private noncomputable def disagreeingPorts (x : X) (rootIn : Prop) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter fun i : Fin 3 => ¬ (rootIn ↔ Sum.inr ⟨x,endpoint S ports x i⟩ ∈ Q)

omit [Fintype X] [Fintype Y] in
private theorem mem_disagreeingPorts {x : X} {rootIn : Prop} {i : Fin 3} :
    i ∈ disagreeingPorts S ports Q x rootIn ↔
      ¬ (rootIn ↔ Sum.inr ⟨x, endpoint S ports x i⟩ ∈ Q) := by
  simp only [disagreeingPorts, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Place the root on a chosen side and count the internal edges and the disagreeing ports. -/
private theorem restored_cut_bound {x : X} (hx : x ∈ S) (hSplit : SplitFiber S Q x)
    (rootIn : Prop) :
    3 ≤ (internalBoundary S B ports Q x).card +
      (disagreeingPorts S ports Q x rootIn).card := by
  classical
  let lift (v : Petersen.Vertex) : Vertex (Y := Y) S :=
    if h : v = 0 then .inl (B.mate 0 x) else .inr ⟨x,⟨v, by simpa [Fiber, hx] using h⟩⟩
  have hLift {v : Petersen.Vertex} (hv : v ≠ 0) :
      lift v = .inr ⟨x,⟨v, by simpa [Fiber, hx] using hv⟩⟩ := dite_eq_right hv
  let project : Vertex (Y := Y) S → Petersen.Vertex
    | .inl _ => 0
    | .inr u => u.2.1
  have hInj : Function.Injective lift := Function.LeftInverse.injective
    (g := project) (by
      intro v
      by_cases hv : v = 0
      · subst v
        simp [lift, project]
      · rw [hLift hv])
  let restored : Set Petersen.Vertex := {v | if v = 0 then rootIn else lift v ∈ Q}
  have hRestRoot : (0 : Petersen.Vertex) ∈ restored ↔ rootIn := by simp [restored]
  have hRest {v : Petersen.Vertex} (hv : v ≠ 0) :
      v ∈ restored ↔ lift v ∈ Q := by simp [restored, hv]
  have hFiber (u : Fiber S x) : u.1 ≠ 0 := by simpa [Fiber, hx] using u.2
  have hOriginal (u : Fiber S x) : lift u.1 = .inr ⟨x,u⟩ := hLift (hFiber u)
  obtain ⟨u,v,hu,hv⟩ := hSplit
  have hTotal : 3 ≤ (boundary Petersen.graph restored).card :=
    Petersen.three_le_boundary restored
      ((hRest (hFiber u)).mpr (by simpa only [hOriginal] using hu))
      (fun h => hv (by simpa only [hOriginal] using (hRest (hFiber v)).mp h))
  let edges := boundary Petersen.graph restored
  let rootEdges := edges.filter fun e => (0 : Petersen.Vertex) ∈ e
  let innerEdges := edges.filter fun e => (0 : Petersen.Vertex) ∉ e
  let badPorts := disagreeingPorts S ports Q x rootIn
  have hPartition : rootEdges.card + innerEdges.card = edges.card :=
    Finset.card_filter_add_card_filter_not _
  have hRoot : rootEdges.card ≤ badPorts.card := by
    let f (i : Fin 3) : Sym2 Petersen.Vertex := s(0,(ports x i).1)
    refine (Finset.card_le_card (t := badPorts.image f) ?_).trans Finset.card_image_le
    intro e he
    obtain ⟨he, hZero⟩ := Finset.mem_filter.mp he
    obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hZero
    obtain ⟨hAdj,hCross⟩ := mem_boundary.mp he
    have hAdj := Petersen.graph.mem_edgeSet.mp hAdj
    let i := (ports x).symm ⟨w,hAdj⟩
    have hi : (ports x i).1 = w := congrArg Subtype.val ((ports x).apply_symm_apply ⟨w,hAdj⟩)
    have hEndpoint : (endpoint S ports x i).1 = w :=
      (endpoint_val_of_mem S ports hx i).trans hi
    have hLiftW : lift w = .inr ⟨x,endpoint S ports x i⟩ := by
      rw [← hEndpoint]
      exact hOriginal _
    have hRestW := hRest ((Petersen.graph.ne_of_adj hAdj).symm)
    rw [hLiftW] at hRestW
    refine Finset.mem_image.mpr ⟨i, (mem_disagreeingPorts S ports Q).mpr ?_, ?_⟩
    · have hOpp := crosses_mk.mp hCross
      tauto
    · exact congrArg (fun w => s(0,w)) hi
  have hInner : innerEdges.card ≤ (internalBoundary S B ports Q x).card := by
    rw [← Finset.card_image_of_injective innerEdges (Sym2.map.injective hInj)]
    apply Finset.card_le_card
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hf,hNoRoot⟩ := Finset.mem_filter.mp hf
    obtain ⟨hAdj,hCross⟩ := mem_boundary.mp hf
    induction f using Sym2.ind with
    | h a b =>
      have ha : a ≠ 0 := fun h => hNoRoot (h ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ 0 := fun h => hNoRoot (h ▸ Sym2.mem_mk_right a b)
      have hCross := crosses_mk.mp hCross
      rw [hRest ha, hRest hb] at hCross
      rw [Sym2.map_mk]
      apply (mem_internalBoundary S B ports Q).mpr
      constructor
      · apply mem_boundary.mpr
        refine ⟨(graph S B ports).mem_edgeSet.mpr ?_, crosses_mk.mpr hCross⟩
        rw [hLift ha, hLift hb]
        exact BlockTransfer.Adj.internal (Petersen.graph.mem_edgeSet.mp hAdj)
      · rw [hLift ha, hLift hb]
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
  change 3 ≤ (internalBoundary S B ports Q x).card + badPorts.card
  change 3 ≤ edges.card at hTotal
  omega

private theorem two_le_internalBoundary {x : X} (hSplit : SplitFiber S Q x) :
    2 ≤ (internalBoundary S B ports Q x).card := by
  classical
  let p (i : Fin 3) := Sum.inr ⟨x,endpoint S ports x i⟩ ∈ Q
  let majority := (p 0 ∧ p 1) ∨ (p 0 ∧ p 2) ∨ (p 1 ∧ p 2)
  have hMajority : (disagreeingPorts S ports Q x majority).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    have hi' : ¬ (majority ↔ p i) := (mem_disagreeingPorts S ports Q).mp hi
    have hj' : ¬ (majority ↔ p j) := (mem_disagreeingPorts S ports Q).mp hj
    have casesFin : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    dsimp only [majority] at hi' hj'
    rcases casesFin i with rfl | rfl | rfl <;>
      rcases casesFin j with rfl | rfl | rfl <;> first | rfl | tauto
  have hCut := restored_cut_bound S B ports Q (selected_of_split S Q hSplit) hSplit majority
  omega

end Transfer

section PrismTransfer

variable {t : ℕ} (S : Finset (Fin t)) (ports : Fin t → Fin 3 ≃ RootPort)
variable (Q : Set (Vertex (Y := Fin t) S))

private def collapse : Vertex (Y := Fin t) S → Fin t ⊕ Fin t
  | .inl y => .inr y
  | .inr b => .inl b.1

private def representative : Fin t ⊕ Fin t → Vertex (Y := Fin t) S
  | .inl x => .inr ⟨x, endpoint S ports x 0⟩
  | .inr y => .inl y

private theorem agrees_with_representative {x : Fin t} (hx : ¬ SplitFiber S Q x)
    (u : Vertex (Y := Fin t) S) (hu : collapse S u = .inl x) :
    u ∈ Q ↔ representative S ports (.inl x) ∈ Q := by
  classical
  obtain y | ⟨z,w⟩ := u
  · cases hu
  · have he : z = x := Sum.inl.inj hu
    subst z
    constructor
    · intro hw
      by_contra h
      exact hx ⟨w, endpoint S ports x 0, hw, h⟩
    · intro h
      by_contra hw
      exact hx ⟨endpoint S ports x 0, w, h, hw⟩

private theorem lift_base_adj (B : Base (Fin t) (Fin t)) {u v : Fin t ⊕ Fin t}
    (h : (Prism.baseGraph B).Adj u v) :
    ∃ a b : Vertex (Y := Fin t) S,
      collapse S a = u ∧ collapse S b = v ∧ (graph S B ports).Adj a b := by
  cases u <;> cases v
  · exact False.elim h
  · obtain ⟨w, hw, _⟩ := (Prism.base_adj_iff_unique_external B S ports _ _).mp h
    exact ⟨.inr ⟨_,w⟩, .inl _, rfl, rfl, hw⟩
  · obtain ⟨w, hw, _⟩ := (Prism.base_adj_iff_unique_external B S ports _ _).mp h.symm
    exact ⟨.inl _, .inr ⟨_,w⟩, rfl, rfl, hw.symm⟩
  · exact False.elim h

private theorem base_adj_bipartite (B : Base (Fin t) (Fin t)) {u v : Fin t ⊕ Fin t}
    (h : (Prism.baseGraph B).Adj u v) :
    (∃ y : Fin t, u = .inr y) ∨ (∃ y : Fin t, v = .inr y) := by
  cases u <;> cases v
  · exact False.elim h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact False.elim h

private theorem eq_outside_of_collapse {u : Vertex (Y := Fin t) S} {y : Fin t}
    (h : collapse S u = .inr y) : u = .inl y := by
  cases u with
  | inl z => exact congrArg Sum.inl (Sum.inr.inj h)
  | inr w => cases h

/-- Every nontrivial cut in the one-part replacement of an even prism has at least three edges. -/
private theorem three_le_replacement_boundary (ht : 4 ≤ t) (he : Even t)
    {u v : Vertex (Y := Fin t) S} (hu : u ∈ Q) (hv : v ∉ Q) :
    3 ≤ (boundary (graph S (Prism.evenPrismBase ht he) ports) Q).card := by
  classical
  let B := Prism.evenPrismBase ht he
  let G := graph S B ports
  let rep := representative S ports
  have hAgrees {a : Vertex (Y := Fin t) S}
      (h : ∀ x, collapse S a = .inl x → ¬ SplitFiber S Q x) :
      a ∈ Q ↔ rep (collapse S a) ∈ Q := by
    cases hCollapse : collapse S a with
    | inl x => exact agrees_with_representative S ports Q (h x hCollapse) a hCollapse
    | inr y => rw [eq_outside_of_collapse S hCollapse]; rfl
  change 3 ≤ (boundary G Q).card
  by_cases hSplit : ∃ x, SplitFiber S Q x
  · obtain ⟨x, hx⟩ := hSplit
    by_contra hSmall
    have hTwo := two_le_internalBoundary S B ports Q hx
    have hAllInternal : internalBoundary S B ports Q x = boundary G Q :=
      Finset.eq_of_subset_of_card_le (internalBoundary_subset S B ports Q x) (by omega)
    have hOnly (z : Fin t) (hz : z ≠ x) : ¬ SplitFiber S Q z := by
      intro hSplitZ
      have hDisj := internalBoundary_disjoint S B ports Q (Ne.symm hz)
      rw [hAllInternal] at hDisj
      have hEmpty :=
        disjoint_self.mp (hDisj.mono_left (internalBoundary_subset S B ports Q z))
      have hZ := two_le_internalBoundary S B ports Q hSplitZ
      simp [hEmpty] at hZ
    have hExternal {a b : Vertex (Y := Fin t) S} (hab : G.Adj a b)
        (hOutside : (∃ y : Fin t, a = .inl y) ∨ (∃ y : Fin t, b = .inl y)) :
        a ∈ Q ↔ b ∈ Q := by
      by_contra h
      have hCross : Crosses Q s(a,b) := crosses_mk.mpr (by tauto)
      have hMem : s(a,b) ∈ boundary G Q := mem_boundary.mpr ⟨G.mem_edgeSet.mpr hab, hCross⟩
      rw [← hAllInternal] at hMem
      have hBoth := ((mem_internalBoundary S B ports Q).mp hMem).2
      rcases hOutside with ⟨y,rfl⟩ | ⟨y,rfl⟩
      · obtain ⟨w, hw⟩ := hBoth _ (Sym2.mem_mk_left _ _)
        cases hw
      · obtain ⟨w, hw⟩ := hBoth _ (Sym2.mem_mk_right _ _)
        cases hw
    let survivors : Set (Fin t ⊕ Fin t) := {a | a ≠ .inl x}
    let remainder := (Prism.baseGraph B).induce survivors
    have hStep {a b : survivors} (hab : remainder.Adj a b) :
        rep a.1 ∈ Q ↔ rep b.1 ∈ Q := by
      have hBase : (Prism.baseGraph B).Adj a.1 b.1 := hab
      obtain ⟨a', b', ha', hb', hab'⟩ := lift_base_adj S ports B hBase
      have haQ := hAgrees (a := a') (fun z hz => hOnly z (fun h => a.2 (ha'.symm.trans (h ▸ hz))))
      have hbQ := hAgrees (a := b') (fun z hz => hOnly z (fun h => b.2 (hb'.symm.trans (h ▸ hz))))
      rw [ha'] at haQ
      rw [hb'] at hbQ
      have hOutside : (∃ y : Fin t, a' = .inl y) ∨ (∃ y : Fin t, b' = .inl y) := by
        rcases base_adj_bipartite B hBase with ⟨y, hy⟩ | ⟨y, hy⟩
        · exact Or.inl ⟨y, eq_outside_of_collapse S (ha'.trans hy)⟩
        · exact Or.inr ⟨y, eq_outside_of_collapse S (hb'.trans hy)⟩
      exact haQ.symm.trans ((hExternal hab' hOutside).trans hbQ)
    have hWalk {a b : survivors} (walk : remainder.Walk a b) :
        rep a.1 ∈ Q ↔ rep b.1 ∈ Q := by
      induction walk with
      | nil => rfl
      | cons h _ ih => exact (hStep h).trans ih
    let rootIn := Sum.inl (B.mate 0 x) ∈ Q
    have hSameOutside (y : Fin t) : rootIn ↔ Sum.inl y ∈ Q := by
      let a : survivors := ⟨.inr (B.mate 0 x), by simp [survivors]⟩
      let b : survivors := ⟨.inr y, by simp [survivors]⟩
      obtain ⟨walk⟩ := (Prism.connected_delete_vertex ht he (.inl x)).preconnected a b
      exact hWalk walk
    have hPorts (i : Fin 3) : rootIn ↔ Sum.inr ⟨x, endpoint S ports x i⟩ ∈ Q := by
      have hAdj : G.Adj (.inr ⟨x, endpoint S ports x i⟩) (.inl (B.mate i x)) :=
        (adj_external S B ports).mpr ⟨i, rfl, rfl⟩
      exact (hSameOutside _).trans (hExternal hAdj (Or.inr ⟨_,rfl⟩)).symm
    have hNone : disagreeingPorts S ports Q x rootIn = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (mem_disagreeingPorts S ports Q).mp hi (hPorts i)
    have hLocal := restored_cut_bound S B ports Q (selected_of_split S Q hx) hx rootIn
    rw [hNone, Finset.card_empty, Nat.add_zero, hAllInternal] at hLocal
    exact hSmall hLocal
  · let baseSide : Set (Fin t ⊕ Fin t) := rep ⁻¹' Q
    have hEvery (a : Vertex (Y := Fin t) S) : a ∈ Q ↔ collapse S a ∈ baseSide :=
      hAgrees fun x _ hx => hSplit ⟨x,hx⟩
    have hBase := Prism.three_le_cut ht he baseSide ((hEvery u).mp hu)
      (fun h => hv ((hEvery v).mpr h))
    have hSub : Prism.cutEdges (Prism.baseGraph B) baseSide ⊆
        Sym2.map (collapse S) '' (↑(boundary G Q) : Set _) := by
      rintro e ⟨a, ha, b, hb, hab, rfl⟩
      obtain ⟨a',b',ha',hb',hab'⟩ := lift_base_adj S ports B hab
      refine ⟨s(a',b'), mem_boundary.mpr ⟨G.mem_edgeSet.mpr hab', crosses_mk.mpr ?_⟩, ?_⟩
      · refine Or.inl ⟨(hEvery a').mpr (ha' ▸ ha), fun h => hb (hb' ▸ (hEvery b').mp h)⟩
      · simp only [Sym2.map_mk, ha', hb']
    have hCard := hBase.trans ((Set.encard_mono hSub).trans (Set.encard_image_le _ _))
    rw [Set.encard_coe_eq_coe_finsetCard] at hCard
    exact_mod_cast hCard

end PrismTransfer
end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.CyclicCuts

namespace D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.CyclicCuts

open SimpleGraph PetersenReplacement

/-- The registered open interval, with witnesses above every prescribed order bound. -/
theorem registered_45924 (r : ℚ) (hLower : 4/5 < r) (hUpper : r < 23/27) (N : ℕ) :
    ∃ (V : Type) (inst : Fintype V) (G : SimpleGraph V),
      letI := inst
      letI := Classical.decRel G.Adj
      G.IsRegularOfDegree 3 ∧ N < Fintype.card V ∧
        Prism.HasMaximumCoverage G r ∧ HasCyclicEdgeConnectivityThree G := by
  classical
  have h23 : (23 / 27 : ℚ) < 1 := (div_lt_one (by decide : (0 : ℚ) < 27)).mpr (by decide)
  obtain ⟨t, a, he, ht, ha, hat, hOrder, hRatio⟩ :=
    rational_parameters r hLower.le (hUpper.trans h23) N
  let B := Prism.evenPrismBase ht he
  let : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have hFit : a ≤ (Finset.univ : Finset (Fin t)).card := by
    simpa using hat
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq hFit
  have hSelected : S.Nonempty := Finset.card_pos.mp (hS ▸ ha)
  let ports : Fin t → Fin 3 ≃ RootPort := fun _ => Prism.rootPorts
  let G := graph S B ports
  refine ⟨Vertex (Y := Fin t) S, inferInstance, G, PetersenReplacement.cubic, ?_, ?_, ?_⟩
  · rw [card_vertices S B, Fintype.card_fin, hS]
    exact hOrder
  · have hCover : Prism.HasMaximumCoverage G
        (((Fintype.card (Fin t) + 3*S.card : ℕ) : ℚ) /
          ((Fintype.card (Fin t) + 4*S.card : ℕ) : ℚ)) := by
      unfold Prism.HasMaximumCoverage
      dsimp only
      let : DecidableEq (Sym2 (Vertex (Y := Fin t) S)) := Classical.decEq _
      have hUnion (A B C : G.Subgraph) :
          matchingEdges A ∪ matchingEdges B ∪ matchingEdges C = cover A B C := by
        ext e
        simp only [cover, Finset.mem_union]
      simp_rw [hUnion]
      exact exact_ratio (S := S) (base := B) (ports := ports)
    rwa [Fintype.card_fin, hS, hRatio] at hCover
  · refine ⟨?_, exists_cyclic_three_cut S B ports hSelected⟩
    intro Q hCycle hCycleCompl
    have hin : ∃ u, u ∈ Q := by
      by_contra! h
      exact hCycle (fun w _ _ => h w.1 w.2)
    have hout : ∃ v, v ∉ Q := by
      by_contra! h
      exact hCycleCompl (fun w _ _ => w.2 (h w.1))
    obtain ⟨u,hu⟩ := hin
    obtain ⟨v,hv⟩ := hout
    exact three_le_replacement_boundary S ports Q ht he hu hv

end D5.S3.Combinatorics.Graph.CubicGraphs.ThreeMatching.CyclicCuts
