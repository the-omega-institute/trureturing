/- GID: D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: none
   digest: Derives degree and zero-score classes from native geodesic betweenness. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.GraphBasics
import D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.NativeForest
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Positivity

section
open Finset
namespace MostafaUnicyclic

variable {V : Type*} [Fintype V] (d : V → ℕ)

noncomputable def hubs : Finset V := univ.filter fun v => 3 ≤ d v
noncomputable def leaves : Finset V := univ.filter fun v => d v = 1
@[simp] theorem mem_hubs (v : V) : v ∈ hubs d ↔ 3 ≤ d v := by simp [hubs]
@[simp] theorem mem_leaves (v : V) : v ∈ leaves d ↔ d v = 1 := by simp [leaves]
/-- Score properties supplied by the shortest-path layer. -/
structure ScoreClasses (d : V → ℕ) (f : V → ℚ) : Prop where
  nonnegative : ∀ v, 0 ≤ f v
  leaf_zero : ∀ v, d v = 1 → f v = 0
  hub_positive : ∀ v, 3 ≤ d v → 0 < f v

end MostafaUnicyclic
end

section
open SimpleGraph BigOperators
open D5.S3.Combinatorics.Graph.UnicyclicMinimization

namespace MostafaGeometry

noncomputable section

variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def geodesics (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) :
    Finset (G.Walk s t) :=
  G.finsetWalkLength (G.dist s t) s t

theorem mem_geodesics {s t : V} {p : G.Walk s t} :
    p ∈ geodesics G s t ↔ p.length = G.dist s t :=
  mem_finsetWalkLength_iff

theorem geodesics_card_pos (hG : G.Connected) (s t : V) :
    0 < (geodesics G s t).card := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist s t
  exact Finset.card_pos.mpr ⟨p, mem_geodesics.mpr hp⟩

def throughCount (G : SimpleGraph V) [DecidableRel G.Adj] (v s t : V) : ℕ :=
  ((geodesics G s t).filter (fun p => v ∈ p.support)).card

def pathFraction (G : SimpleGraph V) [DecidableRel G.Adj] (v s t : V) : ℚ :=
  (throughCount G v s t : ℚ) / (geodesics G s t).card

section Ordered
variable [LinearOrder V]

/-- One representative for each unordered distinct endpoint pair away from the vertex. -/
def endpointPairs (v : V) : Finset (V × V) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v

def betweenness (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℚ :=
  ∑ p ∈ endpointPairs v, pathFraction G v p.1 p.2

end Ordered

end
end MostafaGeometry
end

section
open SimpleGraph

namespace MostafaGeometry

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Reverse walks to exchange the endpoints, preserving distance and the through count. -/
theorem pathFraction_swap (v s t : V) : pathFraction G v s t = pathFraction G v t s := by
  have lengths (p : G.Walk s t) :
      p.reverse ∈ geodesics G t s ↔ p ∈ geodesics G s t := by
    simp only [mem_geodesics, Walk.length_reverse, dist_comm (G := G) (u := t) (v := s)]
  have lengths' (p : G.Walk t s) :
      p.reverse ∈ geodesics G s t ↔ p ∈ geodesics G t s := by
    simpa only [Walk.reverse_reverse] using (lengths p.reverse).symm
  have den : (geodesics G s t).card = (geodesics G t s).card :=
    Finset.card_bij' (fun p _ => p.reverse) (fun p _ => p.reverse)
      (fun p hp => (lengths p).mpr hp) (fun p hp => (lengths' p).mpr hp)
      (fun p _ => p.reverse_reverse) (fun p _ => p.reverse_reverse)
  have num : throughCount G v s t = throughCount G v t s := by
    unfold throughCount
    refine Finset.card_bij' (fun p _ => p.reverse) (fun p _ => p.reverse) ?_ ?_
      (fun p _ => p.reverse_reverse) (fun p _ => p.reverse_reverse)
    · intro p hp
      simpa only [Finset.mem_filter, lengths, Walk.support_reverse, List.mem_reverse] using hp
    · intro p hp
      simpa only [Finset.mem_filter, lengths', Walk.support_reverse, List.mem_reverse] using hp
  simp only [pathFraction, num, den]


end MostafaGeometry
end


section
open SimpleGraph BigOperators
open D5.S3.Combinatorics.Graph.UnicyclicMinimization
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic

namespace MostafaGeometry

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {a : V} {c : G.Walk a a}

/-- Give an excluded endpoint pair zero weight so the summation domain is fixed. -/
noncomputable def pairWeight (G : SimpleGraph V) [DecidableRel G.Adj] (v s t : V) : ℚ :=
  if s = v ∨ t = v then 0 else pathFraction G v s t

theorem pairWeight_nonneg (v s t : V) : 0 ≤ pairWeight G v s t := by
  unfold pairWeight pathFraction
  split
  · exact le_rfl
  · positivity

theorem pairWeight_eq_zero_of_avoids {v s t : V}
    (h : ∀ p ∈ geodesics G s t, v ∉ (p : G.Walk s t).support) :
    pairWeight G v s t = 0 := by
  have hcount : throughCount G v s t = 0 := by
    unfold throughCount
    rw [Finset.filter_false_of_mem h, Finset.card_empty]
  simp [pairWeight, pathFraction, hcount]

theorem betweenness_eq_sum_pairWeight (v : V) :
    betweenness G v =
      ∑ p ∈ (Finset.univ.filter fun p : V × V => p.1 < p.2), pairWeight G v p.1 p.2 := by
  unfold betweenness pairWeight endpointPairs
  let pairs := Finset.univ.filter fun p : V × V => p.1 < p.2
  let allowed := fun p : V × V => p.1 ≠ v ∧ p.2 ≠ v
  have hfilter : pairs.filter allowed =
      Finset.univ.filter (fun p : V × V => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v) := by
    ext p
    simp [pairs, allowed]
  rw [← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.1 = v ∨ p.2 = v
  · have hn : ¬ (p.1 ≠ v ∧ p.2 ≠ v) := fun ha => h.elim ha.1 ha.2
    rw [ite_eq_right hn, ite_eq_left h]
  · have ha : p.1 ≠ v ∧ p.2 ≠ v := not_or.mp h
    rw [ite_eq_left ha, ite_eq_right h]


end MostafaGeometry
end


section
open SimpleGraph Finset BigOperators
open D5.S3.Combinatorics.Graph.UnicyclicMinimization
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic

namespace MostafaGeometry

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

theorem betweenness_nonneg (v : V) : 0 ≤ betweenness G v := by
  rw [betweenness_eq_sum_pairWeight]
  exact Finset.sum_nonneg fun p _ => pairWeight_nonneg v p.1 p.2

private theorem betweenness_pos_of_nonadj_neighbors (hG : G.Connected) {v x y : V}
    (hx : G.Adj v x) (hy : G.Adj v y) (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    0 < betweenness G v := by
  have ordered (x y : V) (hx : G.Adj v x) (hy : G.Adj v y) (hlt : x < y)
      (hn : ¬ G.Adj x y) : 0 < betweenness G v := by
    let p : G.Walk x y := .cons hx.symm (.cons hy .nil)
    have hd := hG.one_lt_dist_of_ne_of_not_adj hlt.ne hn
    have hle : G.dist x y ≤ 2 := G.dist_le p
    have hp : p ∈ geodesics G x y := mem_geodesics.mpr (by change 2 = G.dist x y; omega)
    have hcount : 0 < throughCount G v x y :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, by simp [p]⟩⟩
    rw [betweenness_eq_sum_pairWeight]
    apply Finset.sum_pos' (fun q _ => pairWeight_nonneg v q.1 q.2)
    refine ⟨(x, y), by simp [hlt], ?_⟩
    change 0 < pairWeight G v x y
    simp only [pairWeight, hx.ne.symm, hy.ne.symm, or_self, ite_false, pathFraction]
    exact div_pos (by exact_mod_cast hcount) (by exact_mod_cast geodesics_card_pos hG x y)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ordered x y hx hy h hn
  · exact ordered y x hy hx h (fun he => hn he.symm)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem geodesic_avoids_of_neighbors_pairwise {v s t : V}
    (hclique : ∀ x y, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y)
    (p : G.Walk s t) (hp : p.length = G.dist s t) (hs : s ≠ v) (ht : t ≠ v) :
    v ∉ p.support := by
  induction p with
  | nil => simpa [eq_comm] using hs
  | @cons s x t hsx p ih =>
    intro hv
    have hm : v ∈ p.support := (List.mem_cons.mp hv).resolve_left (Ne.symm hs)
    by_cases hx : x = v
    · subst x
      cases p with
      | nil => exact ht rfl
      | @cons _ y _ hvy q =>
        have hd := length_eq_dist_of_subwalk hp
          (show (Walk.cons hsx (Walk.cons hvy Walk.nil)).IsSubwalk
            (Walk.cons hsx (Walk.cons hvy q)) from ⟨Walk.nil, q, rfl⟩)
        change 2 = G.dist s y at hd
        have hsy : s ≠ y := by
          rintro rfl
          simp at hd
        have he := dist_eq_one_iff_adj.mpr (hclique s y hsx.symm hvy hsy)
        omega
    · have hd := length_eq_dist_of_subwalk hp
        (show p.IsSubwalk (p.cons hsx) from ⟨hsx.toWalk, Walk.nil, by simp⟩)
      exact ih hd hx ht hm

/-- Zero native betweenness is equivalent to the neighborhood being a clique. -/
theorem betweenness_eq_zero_iff_neighbors_pairwise (hG : G.Connected) (v : V) :
    betweenness G v = 0 ↔ ∀ x y, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y := by
  constructor
  · intro hz x y hx hy hxy
    by_contra hn
    exact (ne_of_gt (betweenness_pos_of_nonadj_neighbors hG hx hy hxy hn)) hz
  · intro hclique
    rw [betweenness_eq_sum_pairWeight]
    apply Finset.sum_eq_zero
    rintro ⟨s, t⟩ _
    change pairWeight G v s t = 0
    by_cases he : s = v ∨ t = v
    · simp [pairWeight, he]
    obtain ⟨hs, ht⟩ := not_or.mp he
    apply pairWeight_eq_zero_of_avoids
    intro p hp hv
    exact geodesic_avoids_of_neighbors_pairwise hclique p (mem_geodesics.mp hp) hs ht hv

theorem betweenness_eq_zero_of_degree_one (hG : G.Connected) {v : V}
    (hv : G.degree v = 1) : betweenness G v = 0 := by
  obtain ⟨w, _, hw⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  exact (betweenness_eq_zero_iff_neighbors_pairwise hG v).mpr
    (fun x y hx hy hxy => (hxy ((hw x hx).trans (hw y hy).symm)).elim)

variable {a : V} {c : G.Walk a a}

private def triangle {v x y : V} (hx : G.Adj v x) (hy : G.Adj v y)
    (hxy : G.Adj x y) : G.Walk v v :=
  .cons hx (.cons hxy (.cons hy.symm .nil))

omit [Fintype V] [LinearOrder V] [DecidableRel G.Adj] in
private theorem triangle_isCycle {v x y : V} (hx : G.Adj v x) (hy : G.Adj v y)
    (hxy : G.Adj x y) : (triangle hx hy hxy).IsCycle := by
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  exact ⟨(Walk.isPath_def _).mpr (by simp [triangle, hx.ne.symm, hy.ne.symm, hxy.ne]), by simp [triangle]⟩

private theorem betweenness_pos_of_degree_ge_three (hG : G.Connected) (hc : UniqueCycle c)
    {v : V} (hv : 3 ≤ G.degree v) : 0 < betweenness G v := by
  by_contra! hn
  have hz := le_antisymm hn (betweenness_nonneg v)
  have hall := (betweenness_eq_zero_iff_neighbors_pairwise hG v).mp hz
  have hc3 : 3 ≤ (G.neighborFinset v).card := hv
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card by omega)
  have outside (s : Finset V) (hs : s.card ≤ 2) : ∃ y ∈ G.neighborFinset v, y ∉ s := by
    by_contra! h
    have hl := Finset.card_le_card h
    omega
  obtain ⟨y, hy, hys⟩ := outside {x} (by simp)
  obtain ⟨z, hz, hzs⟩ := outside {x, y} (Finset.card_insert_le _ _ |>.trans (by simp))
  have hxy : x ≠ y := by simpa [ne_comm] using hys
  have hxz : x ≠ z := fun e => hzs (by simp [← e])
  have hyz : y ≠ z := fun e => hzs (by simp [← e])
  have hx' := (mem_neighborFinset _ _ _).mp hx
  have hy' := (mem_neighborFinset _ _ _).mp hy
  have hz' := (mem_neighborFinset _ _ _).mp hz
  let p := triangle hx' hy' (hall x y hx' hy' hxy)
  let q := triangle hx' hz' (hall x z hx' hz' hxz)
  have he : p.edgeSet = q.edgeSet :=
    (hc.2 v p (triangle_isCycle ..)).trans (hc.2 v q (triangle_isCycle ..)).symm
  have hm : s(v, z) ∈ q.edgeSet := by
    simp [q, triangle, Walk.edgeSet_cons, Sym2.eq_swap]
  rw [← he] at hm
  have hmem := p.snd_mem_support_of_mem_edges hm
  exact (show z ∉ p.support by
    simp [p, triangle, hz'.ne.symm, hxz.symm, hyz.symm]) hmem

theorem native_scoreClasses (hG : IsUnicyclic G) :
    MostafaUnicyclic.ScoreClasses (fun v => G.degree v) (betweenness G) := by
  obtain ⟨a, c, hc, hu⟩ := exists_uniqueCycle_of_isUnicyclic hG
  exact ⟨betweenness_nonneg, fun _ => betweenness_eq_zero_of_degree_one hG.1,
    fun _ => betweenness_pos_of_degree_ge_three hG.1 ⟨hc, hu⟩⟩

/-- Exactly two neighbors of any cycle vertex lie on the unique cycle. -/
theorem cycle_neighborFinset_card (hc : UniqueCycle c) {v : V} (hv : v ∈ c.support) :
    ((G.neighborFinset v).filter fun x => x ∈ c.support).card = 2 := by
  let m := c.length - 3
  have hmin := hc.1.three_le_length
  have hlen : c.length = m + 3 := by dsimp [m]; omega
  obtain ⟨i, rfl⟩ := (mem_cycleSupport_iff hlen v).mp hv
  let s := (cycleGraph (m + 3)).neighborFinset i
  have heq : s.image (cycleVertex c) =
      (G.neighborFinset (cycleVertex c i)).filter (fun x => x ∈ c.support) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, mem_neighborFinset]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(cycleVertex_adj_iff hc hlen _ _).mpr ((mem_neighborFinset _ _ _).mp hj), c.getVert_mem_support _⟩
    · rintro ⟨ha, hx⟩
      obtain ⟨j, rfl⟩ := (mem_cycleSupport_iff hlen x).mp hx
      exact ⟨j, (mem_neighborFinset _ _ _).mpr ((cycleVertex_adj_iff hc hlen _ _).mp ha), rfl⟩
  rw [← heq, Finset.card_image_of_injective _ (cycleVertex_injective hc.1 hlen)]
  exact cycleGraph_degree_three_le

theorem two_le_degree_of_cycle_mem (hc : UniqueCycle c) {v : V} (hv : v ∈ c.support) :
    2 ≤ G.degree v := by
  rw [← cycle_neighborFinset_card hc hv]
  exact Finset.card_filter_le ..

/-- A cycle vertex has a nontrivial root fiber exactly when its degree is at least three. -/
theorem active_root_iff_degree_ge_three (hG : G.Connected) (hc : UniqueCycle c)
    {v : V} (hv : v ∈ c.support) :
    (∃ x ∉ c.support, root c hG x = v) ↔ 3 ≤ G.degree v := by
  have hn := cycle_neighborFinset_card hc hv
  have hp := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v) (fun x => x ∈ c.support)
  change _ + _ = G.degree v at hp
  rw [hn] at hp
  have hoff : (∃ x, G.Adj v x ∧ x ∉ c.support) ↔ 3 ≤ G.degree v := by
    rw [← show 0 < ((G.neighborFinset v).filter fun x => x ∉ c.support).card ↔
        3 ≤ G.degree v by omega, Finset.card_pos]
    simp only [Finset.Nonempty, Finset.mem_filter, mem_neighborFinset]
  rw [← hoff]
  constructor
  · rintro ⟨x, hx, hr⟩
    obtain ⟨p⟩ := (hr ▸ reachable_root hG x).symm
    cases p with
    | nil => exact (hx hv).elim
    | @cons _ y _ hadj _ =>
      refine ⟨y, (deleteEdges_adj.mp hadj).1, fun hy => ?_⟩
      exact hadj.ne (residual_roots_eq hc hv hy hadj.reachable)
  · rintro ⟨x, hx, hxo⟩
    rcases residual_adj_or_cycle_edge.mp hx with hr | he
    · exact ⟨x, hxo, (root_eq_of_reachable hc hG hr.symm.reachable).trans (root_eq_self hc hG hv)⟩
    · exact (hxo (c.snd_mem_support_of_mem_edges he)).elim

open MostafaUnicyclic

/-- The vertices of the native unique cycle, counted once each. -/
def cycleVertices (c : G.Walk a a) : Finset V := c.support.toFinset

omit [Fintype V] [DecidableRel G.Adj] in
@[simp] theorem mem_cycleVertices {v : V} : v ∈ cycleVertices c ↔ v ∈ c.support :=
  List.mem_toFinset

theorem exists_cycle_hub_of_nonregular (hG : G.Connected) (hc : UniqueCycle c)
    (hnr : ∃ u v, G.degree u ≠ G.degree v) :
    ∃ v ∈ cycleVertices c, v ∈ hubs (fun v => G.degree v) := by
  by_contra! hn
  have hall (x : V) : x ∈ c.support := by
    by_contra hx
    let v := root c hG x
    have hv := root_mem_support (c := c) hG x
    have hd := (active_root_iff_degree_ge_three hG hc hv).mp ⟨x, hx, rfl⟩
    exact hn v (mem_cycleVertices.mpr hv) ((mem_hubs _ v).mpr hd)
  have htwo (x : V) : G.degree x = 2 := by
    have hlo := two_le_degree_of_cycle_mem hc (hall x)
    have hhi := hn x (mem_cycleVertices.mpr (hall x))
    rw [mem_hubs] at hhi
    omega
  obtain ⟨u, v, huv⟩ := hnr
  exact huv ((htwo u).trans (htwo v).symm)
end MostafaGeometry
end
