/- GID: D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Diam]
   utility: none
   digest: Universal cubic order-42 Wiener lower bound from separated radius-two balls. -/

import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The cubic order-42 Wiener lower bound from the radius-two cross-ball count. -/

open Finset SimpleGraph
open scoped BigOperators Classical

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.PrizmicOrder42

noncomputable section

abbrev Vertex := Fin 42

/-- The class of labeled connected cubic graphs in the order-42 comparison. -/
def InClass (G : SimpleGraph Vertex) : Prop :=
  G.Connected ∧ G.IsRegularOfDegree 3

/-- Sum over strictly increasing pairs, so each unordered distinct pair occurs once. -/
def wiener (G : SimpleGraph Vertex) : ℕ :=
  ∑ x : Vertex, ∑ y : Vertex, if x < y then G.dist x y else 0

private def ball (G : SimpleGraph Vertex) (z : Vertex) (r : ℕ) : Finset Vertex :=
  univ.filter fun v => G.dist z v ≤ r

private def layer (G : SimpleGraph Vertex) (z : Vertex) (r : ℕ) : Finset Vertex :=
  univ.filter fun v => G.dist z v = r

private theorem mem_ball {G : SimpleGraph Vertex} {z v : Vertex} {r : ℕ} :
    v ∈ ball G z r ↔ G.dist z v ≤ r := by simp [ball]

private theorem mem_layer {G : SimpleGraph Vertex} {z v : Vertex} {r : ℕ} :
    v ∈ layer G z r ↔ G.dist z v = r := by simp [layer]

private theorem ball_zero {G : SimpleGraph Vertex} (hc : G.Connected) (z : Vertex) :
    ball G z 0 = {z} := by
  ext v
  simp [mem_ball, hc.dist_eq_zero_iff, eq_comm]

private theorem layer_one (G : SimpleGraph Vertex) (z : Vertex) :
    layer G z 1 = G.neighborFinset z := by
  ext v
  simp [mem_layer]

private theorem ball_disjoint_layer (G : SimpleGraph Vertex) (z : Vertex) (r : ℕ) :
    Disjoint (ball G z r) (layer G z (r + 1)) := by
  refine Finset.disjoint_left.mpr fun v hv hw => ?_
  have := mem_ball.mp hv
  have := mem_layer.mp hw
  omega

private theorem ball_succ (G : SimpleGraph Vertex) (z : Vertex) (r : ℕ) :
    ball G z (r + 1) = ball G z r ∪ layer G z (r + 1) := by
  ext v
  simp only [Finset.mem_union, mem_ball, mem_layer]
  omega

private theorem card_ball_succ (G : SimpleGraph Vertex) (z : Vertex) (r : ℕ) :
    (ball G z (r + 1)).card = (ball G z r).card + (layer G z (r + 1)).card := by
  rw [ball_succ, Finset.card_union_of_disjoint (ball_disjoint_layer G z r)]

/-- A shortest walk toward the root gives an edge to the preceding layer. -/
private theorem exists_predecessor {G : SimpleGraph Vertex} (hc : G.Connected)
    {z v : Vertex} {r : ℕ} (h : G.dist z v = r + 1) :
    ∃ u, G.Adj v u ∧ G.dist z u = r := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v z
  rw [G.dist_comm (u := v) (v := z), h] at hp
  cases p with
  | nil => simp at hp
  | @cons v u z hvu p =>
    refine ⟨u, hvu, ?_⟩
    have hu := G.dist_le p
    rw [G.dist_comm (u := u) (v := z)] at hu
    have ht := hc.dist_triangle (u := z) (v := u) (w := v)
    rw [h, G.dist_eq_one_iff_adj.mpr hvu.symm] at ht
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

/-- Each vertex after the root already uses an edge toward the root. -/
private theorem layer_growth {G : SimpleGraph Vertex} (hc : InClass G)
    (z : Vertex) (r : ℕ) :
    (layer G z (r + 2)).card ≤ (layer G z (r + 1)).card * 2 := by
  let children (u : Vertex) := (G.neighborFinset u).filter (fun v => G.dist z v = r + 2)
  have hcover : layer G z (r + 2) ⊆ (layer G z (r + 1)).biUnion children := by
    intro v hv
    obtain ⟨u, hvu, hu⟩ := exists_predecessor hc.1 (mem_layer.mp hv)
    exact mem_biUnion.mpr ⟨u, mem_layer.mpr hu,
      mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr hvu.symm, mem_layer.mp hv⟩⟩
  apply (Finset.card_le_card hcover).trans
  apply Finset.card_biUnion_le_card_mul
  intro u hu
  obtain ⟨p, hup, hp⟩ := exists_predecessor hc.1 (mem_layer.mp hu)
  have hpMem : p ∈ G.neighborFinset u := (G.mem_neighborFinset u p).mpr hup
  have hsubset : children u ⊆ (G.neighborFinset u).erase p := by
    intro v hv
    obtain ⟨hadj, hdist⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_erase.mpr ⟨?_, hadj⟩
    intro heq
    subst v
    omega
  refine (Finset.card_le_card hsubset).trans ?_
  rw [Finset.card_erase_of_mem hpMem, G.card_neighborFinset_eq_degree, hc.2 u]

private theorem small_ball_sizes {G : SimpleGraph Vertex} (hc : InClass G) (z : Vertex) :
    (ball G z 0).card = 1 ∧ (ball G z 1).card = 4 ∧
    (ball G z 2).card = 4 + (layer G z 2).card ∧
    (ball G z 3).card ≤ 4 + 3 * (layer G z 2).card ∧ (layer G z 2).card ≤ 6 := by
  have h0 : (ball G z 0).card = 1 := by rw [ball_zero hc.1]; simp
  have hL : (layer G z 1).card = 3 := by
    rw [layer_one, G.card_neighborFinset_eq_degree, hc.2 z]
  have h1 := card_ball_succ G z 0
  have h2 := card_ball_succ G z 1
  have h3 := card_ball_succ G z 2
  have hg1 := layer_growth hc z 0
  have hg2 := layer_growth hc z 1
  change (ball G z 1).card = (ball G z 0).card + (layer G z 1).card at h1
  change (ball G z 2).card = (ball G z 1).card + (layer G z 2).card at h2
  change (ball G z 3).card = (ball G z 2).card + (layer G z 3).card at h3
  change (layer G z 2).card ≤ (layer G z 1).card * 2 at hg1
  change (layer G z 3).card ≤ (layer G z 2).card * 2 at hg2
  omega

private def ballCardSum (G : SimpleGraph Vertex) (z : Vertex) : ℕ :=
  (ball G z 0).card + (ball G z 1).card + (ball G z 2).card + (ball G z 3).card

private def deficit (G : SimpleGraph Vertex) (z : Vertex) : ℕ := 37 - ballCardSum G z

private theorem ball_card_sum_add_deficit {G : SimpleGraph Vertex} (hc : InClass G) (z : Vertex) :
    ballCardSum G z + deficit G z = 37 := by
  obtain ⟨h0, h1, h2, h3, hL⟩ := small_ball_sizes hc z
  simp only [deficit, ballCardSum]
  omega

private theorem deficit_ge {G : SimpleGraph Vertex} (hc : InClass G) (z : Vertex) :
    4 * (6 - (layer G z 2).card) ≤ deficit G z := by
  obtain ⟨h0, h1, h2, h3, hL⟩ := small_ball_sizes hc z
  simp only [deficit, ballCardSum]
  omega

private def excess (G : SimpleGraph Vertex) (x y : Vertex) : ℕ := G.dist x y - 4

private theorem ball_card_eq_sum (G : SimpleGraph Vertex) (z : Vertex) (r : ℕ) :
    (ball G z r).card = ∑ v : Vertex, if G.dist z v ≤ r then 1 else 0 := by
  rw [ball, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  simp

private theorem row_distance_balance {G : SimpleGraph Vertex} (hc : InClass G) (z : Vertex) :
    (∑ y : Vertex, G.dist z y) =
      131 + deficit G z + ∑ y : Vertex, excess G z y := by
  have hd (d : ℕ) :
      d + ((if d ≤ 0 then 1 else 0) + (if d ≤ 1 then 1 else 0) +
        (if d ≤ 2 then 1 else 0) + (if d ≤ 3 then 1 else 0)) = 4 + (d - 4) := by
    split <;> split <;> split <;> split <;> omega
  have hs : (∑ y : Vertex, G.dist z y) + ballCardSum G z =
      168 + ∑ y : Vertex, excess G z y := by
    unfold ballCardSum
    simp_rw [ball_card_eq_sum, ← Finset.sum_add_distrib]
    simp_rw [hd, Finset.sum_add_distrib, excess]
    simp
  have := ball_card_sum_add_deficit hc z
  omega

private theorem sum_dist_eq_two_wiener (G : SimpleGraph Vertex) :
    (∑ x : Vertex, ∑ y : Vertex, G.dist x y) = 2 * wiener G := by
  let upper (x y : Vertex) := if x < y then G.dist x y else 0
  have hsplit (x y : Vertex) : G.dist x y = upper x y + upper y x := by
    rcases lt_trichotomy x y with h | rfl | h
    · simp [upper, h, not_lt_of_gt h]
    · simp [upper]
    · simpa [upper, h, not_lt_of_gt h] using G.dist_comm (u := x) (v := y)
  have hswap :
      (∑ x : Vertex, ∑ y : Vertex, upper y x) =
        ∑ x : Vertex, ∑ y : Vertex, upper x y := Finset.sum_comm
  calc
    _ = (∑ x : Vertex, ∑ y : Vertex, (upper x y + upper y x)) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hsplit x y
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [hswap]
      rw [two_mul]
      rfl

private theorem ordered_balance {G : SimpleGraph Vertex} (hc : InClass G) :
    2 * wiener G = 5502 + (∑ z : Vertex, deficit G z) +
      ∑ x : Vertex, ∑ y : Vertex, excess G x y := by
  rw [← sum_dist_eq_two_wiener]
  simp_rw [row_distance_balance hc, Finset.sum_add_distrib]
  simp

private theorem sum_ball_two {G : SimpleGraph Vertex} (hc : G.Connected) (z : Vertex)
    (f : Vertex → ℕ) :
    (∑ v ∈ ball G z 2, f v) =
      f z + (∑ v ∈ layer G z 1, f v) + ∑ v ∈ layer G z 2, f v := by
  have h2 := ball_succ G z 1
  have h1 := ball_succ G z 0
  change ball G z 2 = ball G z 1 ∪ layer G z 2 at h2
  change ball G z 1 = ball G z 0 ∪ layer G z 1 at h1
  rw [h2, Finset.sum_union (ball_disjoint_layer G z 1 : _), h1,
    Finset.sum_union (ball_disjoint_layer G z 0 : _), ball_zero hc]
  simp

private theorem cross_weight_row {G : SimpleGraph Vertex} (hc : InClass G) (z : Vertex) (i : ℕ) :
    (∑ y ∈ ball G z 2, (3 - (i + G.dist z y))) =
      (3 - i) + 3 * (3 - (i + 1)) + (layer G z 2).card * (3 - (i + 2)) := by
  have hl (k : ℕ) :
      (∑ y ∈ layer G z k, (3 - (i + G.dist z y))) =
        (layer G z k).card * (3 - (i + k)) := by
    calc
      _ = ∑ _y ∈ layer G z k, (3 - (i + k)) := by
            exact Finset.sum_congr rfl fun y hy => by rw [mem_layer.mp hy]
      _ = _ := by simp
  rw [sum_ball_two hc.1, hl, hl, layer_one G z, G.card_neighborFinset_eq_degree, hc.2 z]
  simp

private theorem cross_weight_total {G : SimpleGraph Vertex} (hc : InClass G) (a b : Vertex) :
    (∑ x ∈ ball G a 2, ∑ y ∈ ball G b 2, (3 - (G.dist a x + G.dist b y))) =
      24 + (layer G a 2).card + (layer G b 2).card := by
  let f (i : ℕ) := (3 - i) + 3 * (3 - (i + 1)) + (layer G b 2).card * (3 - (i + 2))
  simp_rw [cross_weight_row hc b]
  change (∑ x ∈ ball G a 2, f (G.dist a x)) = _
  rw [sum_ball_two hc.1]
  have hl (k : ℕ) :
      (∑ x ∈ layer G a k, f (G.dist a x)) = (layer G a k).card * f k := by
    calc
      _ = ∑ _x ∈ layer G a k, f k :=
        Finset.sum_congr rfl fun x hx => by rw [mem_layer.mp hx]
      _ = _ := by simp
  rw [hl, hl, layer_one G a, G.card_neighborFinset_eq_degree, hc.2 a, G.dist_self]
  simp [f]
  omega

private theorem cross_excess {G : SimpleGraph Vertex} (hc : InClass G) {a b : Vertex}
    (hab : 7 ≤ G.dist a b) :
    24 + (layer G a 2).card + (layer G b 2).card ≤
      ∑ x ∈ ball G a 2, ∑ y ∈ ball G b 2, excess G x y := by
  rw [← cross_weight_total hc a b]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h1 := hc.1.dist_triangle (u := a) (v := x) (w := b)
  have h2 := hc.1.dist_triangle (u := x) (v := y) (w := b)
  rw [G.dist_comm (u := y) (v := b)] at h2
  unfold excess
  omega

private theorem balls_disjoint {G : SimpleGraph Vertex} (hc : G.Connected) {a b : Vertex}
    (hab : 7 ≤ G.dist a b) : Disjoint (ball G a 2) (ball G b 2) := by
  refine Finset.disjoint_left.mpr fun x ha hb => ?_
  have ha' := mem_ball.mp ha
  have hb' := mem_ball.mp hb
  have ht := hc.dist_triangle (u := a) (v := x) (w := b)
  rw [G.dist_comm (u := x) (v := b)] at ht
  omega

private theorem ordered_excess_ge {G : SimpleGraph Vertex} (hc : InClass G) {a b : Vertex}
    (hab : 7 ≤ G.dist a b) :
    2 * (24 + (layer G a 2).card + (layer G b 2).card) ≤
      ∑ x : Vertex, ∑ y : Vertex, excess G x y := by
  have hba : 7 ≤ G.dist b a := G.dist_comm (u := a) (v := b) ▸ hab
  have ha := cross_excess hc hab
  have hb := cross_excess hc hba
  have huniv (x : Vertex) (S : Finset Vertex) :
      (∑ y ∈ S, excess G x y) ≤ ∑ y : Vertex, excess G x y :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have ha' := ha.trans (Finset.sum_le_sum fun x _ => huniv x (ball G b 2))
  have hb' := hb.trans (Finset.sum_le_sum fun x _ => huniv x (ball G a 2))
  have hs := Finset.sum_le_sum_of_subset (Finset.subset_univ (ball G a 2 ∪ ball G b 2))
    (f := fun x => ∑ y : Vertex, excess G x y)
  rw [Finset.sum_union (balls_disjoint hc.1 hab)] at hs
  omega

/-- Every simple cubic graph on forty-two vertices of diameter at least seven
has Wiener index at least 2787. The diameter threshold implies connectedness. -/
theorem wiener_ge_2787_of_diam_ge_seven {G : SimpleGraph Vertex}
    (hregular : G.IsRegularOfDegree 3) (hd : 7 ≤ G.diam) : 2787 ≤ wiener G := by
  have hconnected : G.Connected :=
    G.connected_iff_diam_ne_zero.mpr (by omega)
  have hc : InClass G := ⟨hconnected, hregular⟩
  obtain ⟨a, b, heq⟩ := G.exists_dist_eq_diam
  rw [← heq] at hd
  have hab : a ≠ b := by
    intro h
    subst b
    simp at hd
  have hsum := Finset.sum_le_sum_of_subset (Finset.subset_univ ({a, b} : Finset Vertex))
    (f := deficit G)
  rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton] at hsum
  have hda := deficit_ge hc a
  have hdb := deficit_ge hc b
  have hLa := (small_ball_sizes hc a).2.2.2.2
  have hLb := (small_ball_sizes hc b).2.2.2.2
  have he := ordered_excess_ge hc hd
  have hw := ordered_balance hc
  omega

/-- The radius-three Moore bound rules out all diameters at most three at order forty-two. -/
theorem four_le_diam {G : SimpleGraph Vertex} (hc : InClass G) : 4 ≤ G.diam := by
  by_contra! h
  let z : Vertex := 0
  have hb : ball G z 3 = univ := by
    ext x
    simp only [mem_ball, Finset.mem_univ, iff_true]
    have := G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc.1) (u := z) (v := x)
    omega
  obtain ⟨_, _, _, h3, hL⟩ := small_ball_sizes hc z
  rw [hb] at h3
  simp at h3
  omega

end
end D5.S3.Combinatorics.Graph.Distances.PrizmicOrder42
