/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/ChainSuppression
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: ChainSuppression. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.SuppressionBridge

set_option autoImplicit false
noncomputable section

open Set SimpleGraph PinedaGeometry PinedaMetric
open scoped Sym2 BigOperators
namespace Pineda42339.GraphMode

variable {V : Type*} {G : SimpleGraph V} {a b : V}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {w : Sym2 V → ℝ} {k : ℝ}
variable (f : GraphMode (G := G) w k)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

/-- The oriented Cauchy edge on a consecutive pair of walk vertices. -/
abbrev walkEdge (p : G.Walk a b) (i : ℕ) (hi : i < p.length) :=
  f.profile (p.adj_getVert_succ hi)

include hw in
theorem walkEdge_initial_state {p : G.Walk a b} (hp : p.IsPath)
    (hquiet : ∀ i, 0 < i → i < p.length → G.degree (p.getVert i) = 2)
    (h0 : 0 < p.length) (i : ℕ) (hi : i < p.length) :
    (f.walkEdge p i hi).state 0 =
      edgeProfile k ((f.walkEdge p 0 h0).state 0) (arcPrefix w p i) := by
  induction i with
  | zero => rw [prefix_zero,edgeProfile_zero]
  | succ i ih =>
    have hi' : i < p.length := by omega
    have hxy : p.getVert i ≠ p.getVert (i+2) := by
      intro h
      have he := hp.getVert_injOn (show i ≤ p.length by omega)
        (show i+2 ≤ p.length by omega) h
      omega
    have hj := f.join_state hw (p.adj_getVert_succ hi') (p.adj_getVert_succ hi)
      hxy (hquiet (i+1) (by omega) hi)
    have he := (f.walkEdge p i hi').state_eq_profile
      (hw s(p.getVert i,p.getVert (i+1)) (p.adj_getVert_succ hi'))
      (t := w s(p.getVert i,p.getVert (i+1)))
      ⟨(hw s(p.getVert i,p.getVert (i+1)) (p.adj_getVert_succ hi')).le,le_rfl⟩
    change (f.walkEdge p i hi').state (w s(p.getVert i,p.getVert (i+1))) =
      (f.walkEdge p (i+1) hi).state 0 at hj
    rw [← hj, he, ih hi', edgeProfile_add, prefix_succ w p hi']

include hw in
/-- One analytic Cauchy profile realizes each point on every edge of
a positive-length simple chain whose inner vertices have degree two. -/
theorem walk_suppression {p : G.Walk a b} (hp : p.IsPath)
    (hquiet : ∀ i, 0 < i → i < p.length → G.degree (p.getVert i) = 2)
    (h0 : 0 < p.length) :
    ∃ e : CauchyEdge k (walkLength w p),
      e.state 0 = (f.walkEdge p 0 h0).state 0 ∧
      ∀ (i : ℕ) (hi : i < p.length) (t : ℝ) (_ : t ∈ Icc 0 (w s(p.getVert i,p.getVert (i+1)))),
        e.state (arcPrefix w p i + t) = (f.walkEdge p i hi).state t := by
  refine ⟨CauchyEdge.ofState k _ (f.walkEdge p 0 h0 |>.state 0), CauchyEdge.ofState_start .., ?_⟩
  intro i hi t ht
  change edgeProfile k ((f.walkEdge p 0 h0).state 0) (arcPrefix w p i + t) =
    (f.walkEdge p i hi).state t
  rw [(f.walkEdge p i hi).state_eq_profile
      (hw s(p.getVert i,p.getVert (i+1)) (p.adj_getVert_succ hi)) ht,
    f.walkEdge_initial_state hw hp hquiet h0 i hi, edgeProfile_add]

theorem vertex_degree_ge_two_of_internal {p : G.Walk a b} (hp : p.IsPath)
    {i : ℕ} (hi : 0 < i) (hil : i < p.length) : 2 ≤ G.degree (p.getVert i) := by
  let x := p.getVert (i-1)
  let y := p.getVert (i+1)
  have hx : G.Adj (p.getVert i) x := by
    have he := p.adj_getVert_succ (show i-1 < p.length by omega)
    rwa [show i-1+1 = i by omega,adj_comm] at he
  have hy : G.Adj (p.getVert i) y := p.adj_getVert_succ hil
  have hxy : x ≠ y := by
    intro h
    have he := hp.getVert_injOn (show i-1 ≤ p.length by omega)
      (show i+1 ≤ p.length by omega) h
    omega
  have hsub : ({x,y} : Finset V) ⊆ G.neighborFinset (p.getVert i) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (G.mem_neighborFinset _ _).mpr hx
    · obtain rfl := Finset.mem_singleton.mp hz
      exact (G.mem_neighborFinset _ _).mpr hy
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_pair hxy, card_neighborFinset_eq_degree] at hcard

theorem pendant_degree_two {r z : V} {s : G.Walk a b} {p : G.Walk r z}
    (hp : p.IsPath) (hl : LeavesSpine s p)
    (hbranch : ∀ v, 3 ≤ G.degree v → v ∈ s.support)
    (i : ℕ) (hi : 0 < i) (hil : i < p.length) : G.degree (p.getVert i) = 2 := by
  have hne : p.getVert i ≠ r := by
    intro h
    have he := hp.getVert_injOn (show i ≤ p.length by omega) (show 0 ≤ p.length by omega)
      (h.trans (p.getVert_zero).symm)
    omega
  have hnot := hl.2 _ (support_tail_of_ne (p.getVert_mem_support i) hne)
  have hlo := vertex_degree_ge_two_of_internal hp hi hil
  by_contra h
  exact hnot (hbranch _ (by omega))

omit [DecidableEq V] in
theorem leaf_velocity_start {x y : V} (h : G.Adj x y) (hd : G.degree x = 1) :
    (f.profile h).velocity 0 = 0 := by
  let y' : G.neighborSet x := ⟨y,h⟩
  have hset : (Finset.univ : Finset (G.neighborSet x)) = {y'} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, G.card_neighborSet_eq_degree, hd,Finset.card_singleton]
  have he := f.kirchhoff x
  rw [hset, Finset.sum_singleton] at he
  exact he

omit [DecidableEq V] in
include hw in
theorem leaf_velocity_end {x y : V} (h : G.Adj x y) (hd : G.degree y = 1) :
    (f.profile h).velocity (w s(x,y)) = 0 := by
  have hv := congrArg Prod.snd (f.reverse h _ ⟨(hw s(x,y) h).le,le_rfl⟩)
  change (f.profile h.symm).velocity (w s(x,y)-w s(x,y)) = -(f.profile h).velocity (w s(x,y)) at hv
  rw [sub_self,f.leaf_velocity_start h.symm hd] at hv
  linarith

end Pineda42339.GraphMode
