/- GID: D5/S3/Geometry/Lorentz/WardGraphMinimax
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/WardGraphMinimax
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The double-cover distance gives the optimal weighted error for recovering residuals from endpoint means. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Isometry

open scoped BigOperators
open SimpleGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.WardGraphMinimax

variable {V E : Type*}

/-- The exact normalized Ward reading of an edge with two supplied endpoints. -/
noncomputable def edgeMean (left right : E → V) (residual : V → ℝ) (e : E) : ℝ :=
  (residual (left e) + residual (right e)) / 2

/-- Each observation has its own bound for the error of its endpoint mean. -/
def Fits (left right : E → V) (budget : E → ℝ)
    (residual : V → ℝ) (observed : E → ℝ) : Prop :=
  ∀ e, |observed e - edgeMean left right residual e| ≤ budget e

/-- A bound must hold for every compatible residual and noisy transcript. -/
def Guarantees (left right : E → V) (budget : E → ℝ) (root : V)
    (estimate : (E → ℝ) → ℝ) (r : ℝ) : Prop :=
  ∀ residual observed, Fits left right budget residual observed →
    |estimate observed - residual root| ≤ r

/-- An edge can be traversed in either orientation. -/
def Traverses (left right : E → V) (edge : E) (x y : V) : Prop :=
  (left edge = x ∧ right edge = y) ∨ (left edge = y ∧ right edge = x)

/-- The signed sum of the observations along the walk. -/
noncomputable def walkEstimate (n : ℕ) (edges : ℕ → E) (observed : E → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * observed (edges i)

private theorem walkEstimate_exact (left right : E → V) (root : V)
    (n : ℕ) (vertices : ℕ → V) (edges : ℕ → E)
    (hodd : Odd n) (hstart : vertices 0 = root) (hclose : vertices n = root)
    (hwalk : ∀ i < n, Traverses left right (edges i) (vertices i) (vertices (i + 1)))
    (residual : V → ℝ) :
    walkEstimate n edges (edgeMean left right residual) = residual root := by
  let signedVertex := fun i => (-1 : ℝ) ^ i * residual (vertices i)
  have htel :
      2 * walkEstimate n edges (edgeMean left right residual) =
        signedVertex 0 - signedVertex n := by
    rw [walkEstimate, Finset.mul_sum, ← Finset.sum_range_sub' signedVertex]
    apply Finset.sum_congr rfl
    intro i hi
    have hm : edgeMean left right residual (edges i) =
        (residual (vertices i) + residual (vertices (i + 1))) / 2 := by
      rcases hwalk i (Finset.mem_range.mp hi) with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · simp [edgeMean, hl, hr]
      · simp [edgeMean, hl, hr, add_comm]
    rw [hm]
    dsimp [signedVertex]
    rw [pow_succ]
    ring
  dsimp [signedVertex] at htel
  rw [hstart, hclose, hodd.neg_one_pow, pow_zero, one_mul] at htel
  linarith

private theorem walkEstimate_guarantees (left right : E → V) (budget : E → ℝ)
    (root : V) (n : ℕ) (vertices : ℕ → V) (edges : ℕ → E)
    (hodd : Odd n) (hstart : vertices 0 = root) (hclose : vertices n = root)
    (hwalk : ∀ i < n, Traverses left right (edges i) (vertices i) (vertices (i + 1))) :
    Guarantees left right budget root (walkEstimate n edges)
      (∑ i ∈ Finset.range n, budget (edges i)) := by
  intro residual observed hfit
  rw [← walkEstimate_exact left right root n vertices edges hodd hstart hclose hwalk residual]
  unfold walkEstimate
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
  exact hfit (edges i)

/-- The signed distance difference on the two sheets of the cover. -/
private noncomputable def potential [PseudoMetricSpace (V ⊕ V)]
    (root : V) (x : V ⊕ V) : ℝ :=
  dist (.inr root) x - dist (.inl root) x

private theorem potential_swap [PseudoMetricSpace (V ⊕ V)]
    (hswap : Isometry (Sum.swap : V ⊕ V → V ⊕ V)) (root : V) (x : V ⊕ V) :
    potential root (Sum.swap x) = -potential root x := by
  have h₁ := hswap.dist_eq (Sum.inl root) x
  have h₂ := hswap.dist_eq (Sum.inr root) x
  simp only [Sum.swap_inl, Sum.swap_inr] at h₁ h₂
  unfold potential
  rw [h₁, h₂]
  ring

private theorem potential_difference [PseudoMetricSpace (V ⊕ V)]
    (root : V) (x y : V ⊕ V) :
    |potential root x - potential root y| ≤ 2 * dist x y := by
  have ha : |dist (.inr root) x - dist (.inr root) y| ≤ dist x y := by
    simpa only [dist_comm (Sum.inr root)] using abs_dist_sub_le x y (Sum.inr root)
  have hb : |dist (.inl root) x - dist (.inl root) y| ≤ dist x y := by
    simpa only [dist_comm (Sum.inl root)] using abs_dist_sub_le x y (Sum.inl root)
  calc
    _ = |(dist (.inr root) x - dist (.inr root) y) -
        (dist (.inl root) x - dist (.inl root) y)| := by
      unfold potential
      congr 1
      ring
    _ ≤ |dist (.inr root) x - dist (.inr root) y| +
        |dist (.inl root) x - dist (.inl root) y| := abs_sub _ _
    _ ≤ _ := by linarith

private theorem opposite_residuals_fit [PseudoMetricSpace (V ⊕ V)]
    (left right : E → V) (budget : E → ℝ) (root : V)
    (hswap : Isometry (Sum.swap : V ⊕ V → V ⊕ V))
    (hedge : ∀ e, dist (Sum.inl (left e) : V ⊕ V) (Sum.inr (right e)) ≤ budget e) :
    let residual := fun x : V => potential root (.inl x)
    Fits left right budget residual (fun _ => 0) ∧
      Fits left right budget (fun x => -residual x) (fun _ => 0) := by
  let residual := fun x : V => potential root (.inl x)
  have hmean (e : E) : |edgeMean left right residual e| ≤ budget e := by
    have hflip := potential_swap hswap root (Sum.inl (right e) : V ⊕ V)
    simp only [Sum.swap_inl] at hflip
    have hdist := potential_difference root (Sum.inl (left e)) (Sum.inr (right e))
    rw [hflip, sub_neg_eq_add] at hdist
    dsimp [edgeMean, residual]
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith [hedge e])
  refine ⟨fun e => ?_, fun e => ?_⟩
  · simpa only [zero_sub, abs_neg] using hmean e
  · convert hmean e using 1
    congr 1
    unfold edgeMean
    ring

/-- An attaining odd walk gives the best uniform error guarantee at its root. The
distance assumption is a pseudometric on the two sheets, so zero budgets are allowed. -/
private theorem weighted_ward_minimax [PseudoMetricSpace (V ⊕ V)]
    (left right : E → V) (budget : E → ℝ) (root : V)
    (hswap : Isometry (Sum.swap : V ⊕ V → V ⊕ V))
    (hedge : ∀ e, dist (Sum.inl (left e) : V ⊕ V) (Sum.inr (right e)) ≤ budget e)
    (n : ℕ) (vertices : ℕ → V) (edges : ℕ → E)
    (hodd : Odd n) (hstart : vertices 0 = root) (hclose : vertices n = root)
    (hwalk : ∀ i < n, Traverses left right (edges i) (vertices i) (vertices (i + 1)))
    (hattains : ∑ i ∈ Finset.range n, budget (edges i) = dist (Sum.inl root : V ⊕ V) (Sum.inr root)) :
    Guarantees left right budget root (walkEstimate n edges)
        (dist (Sum.inl root : V ⊕ V) (Sum.inr root)) ∧
      IsLeast {r : ℝ | ∃ estimate, Guarantees left right budget root estimate r}
        (dist (Sum.inl root : V ⊕ V) (Sum.inr root)) := by
  let D := dist (Sum.inl root : V ⊕ V) (Sum.inr root)
  have hupper := walkEstimate_guarantees left right budget root n vertices edges
    hodd hstart hclose hwalk
  rw [hattains] at hupper
  refine ⟨hupper, ⟨walkEstimate n edges, hupper⟩, ?_⟩
  intro r hr
  obtain ⟨estimate, hest⟩ := hr
  let residual := fun x : V => potential root (.inl x)
  have hroot : residual root = D := by
    simp [residual, potential, D, dist_comm]
  obtain ⟨hpos, hneg⟩ := opposite_residuals_fit left right budget root hswap hedge
  have hp := hest residual (fun _ => 0) hpos
  have hn := hest (fun x => -residual x) (fun _ => 0) hneg
  rw [hroot] at hp
  change |estimate (fun _ => 0) - (-residual root)| ≤ r at hn
  rw [hroot] at hn
  have hp' := (neg_le_abs (estimate (fun _ => 0) - D)).trans hp
  have hn' := (le_abs_self (estimate (fun _ => 0) - (-D))).trans hn
  change D ≤ r
  linarith only [hp', hn']

end D5.S3.Geometry.Lorentz.WardGraphMinimax

namespace D5.S3.Geometry.Lorentz.WardGraphMinimax

open List

universe u
variable {V : Type u} (G : SimpleGraph V)

noncomputable def walkCost (weight : Sym2 V → ℝ) {x y : V} (p : G.Walk x y) : ℝ :=
  (p.edges.map weight).sum

private theorem sum_sublist_nonnegative {xs ys : List ℝ} (h : xs <+ ys)
    (hn : ∀ a ∈ ys, 0 ≤ a) : xs.sum ≤ ys.sum := by
  induction h with
  | slnil => rfl
  | cons a h ih =>
      simp only [List.sum_cons]
      exact le_trans (ih fun b hb => hn b (List.mem_cons_of_mem _ hb))
        (le_add_of_nonneg_left (hn _ (List.mem_cons_self)))
  | cons_cons a h ih =>
      simp only [List.sum_cons]
      exact add_le_add_right (ih fun b hb => hn b (List.mem_cons_of_mem _ hb)) _

theorem bypass_cost_le [DecidableEq V] (weight : Sym2 V → ℝ)
    (hn : ∀ e, 0 ≤ weight e) {x y : V} (p : G.Walk x y) :
    walkCost G weight (p.toPath : G.Walk x y) ≤ walkCost G weight p := by
  apply sum_sublist_nonnegative (p.edges_bypass_sublist_edges.map weight)
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact hn e

theorem exists_shortest_walk [Finite V] (weight : Sym2 V → ℝ) (hn : ∀ e, 0 ≤ weight e)
    {x y : V} (h : G.Reachable x y) :
    ∃ p : G.Walk x y, ∀ q : G.Walk x y, walkCost G weight p ≤ walkCost G weight q := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let costs : Set ℝ := Set.range (fun p : G.Path x y => walkCost G weight p.val)
  have hfin : costs.Finite := Set.finite_range _
  obtain ⟨p⟩ := h
  obtain ⟨r, ⟨q, rfl⟩, hmin⟩ :=
    Set.exists_min_image costs id hfin ⟨walkCost G weight p.toPath.val, ⟨p.toPath, rfl⟩⟩
  refine ⟨q.val, fun w => ?_⟩
  exact (hmin _ ⟨w.toPath, rfl⟩).trans (bypass_cost_le G weight hn w)

variable [Finite V] (weight : Sym2 V → ℝ) (hn : ∀ e, 0 ≤ weight e) (hconn : G.Connected)

noncomputable def shortestWalk (x y : V) : G.Walk x y :=
  Classical.choose (exists_shortest_walk G weight hn (hconn x y))

noncomputable def shortestDist (x y : V) : ℝ :=
  walkCost G weight (shortestWalk G weight hn hconn x y)

theorem shortestDist_le {x y : V} (p : G.Walk x y) :
    shortestDist G weight hn hconn x y ≤ walkCost G weight p :=
  Classical.choose_spec (exists_shortest_walk G weight hn (hconn x y)) p

omit [Finite V] in
include hn in
private theorem walkCost_nonneg {x y : V} (p : G.Walk x y) : 0 ≤ walkCost G weight p := by
  induction p with
  | nil => simp [walkCost, Walk.edges]
  | cons h p ih =>
      simpa only [walkCost, Walk.edges_cons, List.map_cons, List.sum_cons] using add_nonneg (hn s(_, _)) ih

omit [Finite V] in
private theorem walkCost_reverse {x y : V} (p : G.Walk x y) :
    walkCost G weight p.reverse = walkCost G weight p := by
  simp [walkCost, Walk.edges_reverse, List.map_reverse, List.sum_reverse]

omit [Finite V] in
private theorem walkCost_append {x y z : V} (p : G.Walk x y) (q : G.Walk y z) :
    walkCost G weight (p.append q) = walkCost G weight p + walkCost G weight q := by
  simp [walkCost, Walk.edges_append]

/-- The attained minimum of the weighted walk costs is a pseudometric. -/
@[instance_reducible]
noncomputable def weightedWalkMetric : PseudoMetricSpace V where
  dist := shortestDist G weight hn hconn
  dist_self x := le_antisymm
    (shortestDist_le G weight hn hconn (Walk.nil : G.Walk x x))
    (walkCost_nonneg G weight hn _)
  dist_comm x y := by
    apply le_antisymm
    · simpa only [walkCost_reverse, shortestDist] using
        shortestDist_le G weight hn hconn (shortestWalk G weight hn hconn y x).reverse
    · simpa only [walkCost_reverse, shortestDist] using
        shortestDist_le G weight hn hconn (shortestWalk G weight hn hconn x y).reverse
  dist_triangle x y z := by
    simpa only [walkCost_append, shortestDist] using shortestDist_le G weight hn hconn
      ((shortestWalk G weight hn hconn x y).append (shortestWalk G weight hn hconn y z))

private def forgetSheet : V ⊕ V → V := Sum.elim id id

omit [Finite V] in
private theorem cover_adj_flip {x y : V ⊕ V} :
    G.bipartiteDoubleCover.Adj x y → G.bipartiteDoubleCover.Adj (Sum.swap x) (Sum.swap y) := by
  cases x <;> cases y <;> exact id

private def flipHom : G.bipartiteDoubleCover →g G.bipartiteDoubleCover where
  toFun := Sum.swap
  map_rel' := cover_adj_flip G

omit [Finite V] in
private theorem cover_reaches_some {x y : V} (p : G.Walk x y) (a : V ⊕ V)
    (ha : forgetSheet a = x) :
    ∃ b, forgetSheet b = y ∧ G.bipartiteDoubleCover.Reachable a b := by
  induction p generalizing a with
  | nil => exact ⟨a, ha, .rfl⟩
  | cons h p ih =>
    cases a with
    | inl x' =>
      change x' = _ at ha
      subst x'
      obtain ⟨b, hb, hreach⟩ := ih (.inr _) rfl
      exact ⟨b, hb, (Adj.reachable h : G.bipartiteDoubleCover.Reachable (.inl _) (.inr _)).trans hreach⟩
    | inr x' =>
      change x' = _ at ha
      subst x'
      obtain ⟨b, hb, hreach⟩ := ih (.inl _) rfl
      exact ⟨b, hb, (Adj.reachable h : G.bipartiteDoubleCover.Reachable (.inr _) (.inl _)).trans hreach⟩

omit [Finite V] in
/-- A connected nonbipartite graph has a connected bipartite double cover. -/
theorem doubleCover_connected (hbase : G.Connected) (hnot : ¬G.IsBipartite) (root : V) :
    G.bipartiteDoubleCover.Connected := by
  classical
  let C := G.bipartiteDoubleCover
  have hsome (x : V) : C.Reachable (.inl root) (.inl x) ∨ C.Reachable (.inl root) (.inr x) := by
    obtain ⟨p⟩ := hbase root x
    obtain ⟨b, hb, hr⟩ := cover_reaches_some G p (.inl root) rfl
    cases b with
    | inl y => change y = x at hb; subst y; exact Or.inl hr
    | inr y => change y = x at hb; subst y; exact Or.inr hr
  have htwo : C.Reachable (.inl root) (.inr root) := by
    by_contra hsplit
    have hdisjoint (x : V) (hp : C.Reachable (.inl root) (.inl x))
        (hm : C.Reachable (.inl root) (.inr x)) : False :=
      hsplit (hm.trans (hp.map (flipHom G)).symm)
    apply hnot
    let L : Set V := {x | C.Reachable (.inl root) (.inl x)}
    let R : Set V := {x | C.Reachable (.inl root) (.inr x)}
    apply isBipartite_iff_exists_isBipartiteWith.mpr
    refine ⟨L, R, Set.disjoint_left.mpr (fun x => hdisjoint x), ?_⟩
    intro x y hadj
    have h₁ : C.Reachable (.inl x) (.inr y) := (Adj.reachable hadj)
    have h₂ : C.Reachable (.inr x) (.inl y) := (Adj.reachable hadj)
    rcases hsome x with hx | hx
    · exact Or.inl ⟨hx, hx.trans h₁⟩
    · exact Or.inr ⟨hx, hx.trans h₂⟩
  have hreach (x : V ⊕ V) : C.Reachable (.inl root) x := by
    cases x with
    | inl y =>
      rcases hsome y with h | h
      · exact h
      · exact htwo.trans (h.map (flipHom G))
    | inr y =>
      rcases hsome y with h | h
      · exact htwo.trans (h.map (flipHom G))
      · exact h
  let : Nonempty (V ⊕ V) := ⟨Sum.inl root⟩
  exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

def coverWeight (e : Sym2 (V ⊕ V)) : ℝ :=
  weight (Sym2.map forgetSheet e)

omit [Finite V] in
theorem coverWeight_nonneg (hn : ∀ e, 0 ≤ weight e) (e : Sym2 (V ⊕ V)) :
    0 ≤ coverWeight weight e :=
  hn _

omit [Finite V] in
theorem coverWeight_inl_inr (weight : Sym2 V → ℝ) (x y : V) :
    coverWeight weight s(Sum.inl x, Sum.inr y) = weight s(x, y) := rfl

omit [Finite V] in
private theorem coverWeight_flip (e : Sym2 (V ⊕ V)) :
    coverWeight weight (Sym2.map Sum.swap e) = coverWeight weight e := by
  induction e using Sym2.inductionOn with
  | hf x y => cases x <;> cases y <;> rfl

omit [Finite V] in
private theorem coverCost_flip {a b : V ⊕ V} (p : G.bipartiteDoubleCover.Walk a b) :
    walkCost G.bipartiteDoubleCover (coverWeight weight) (p.map (flipHom G)) =
      walkCost G.bipartiteDoubleCover (coverWeight weight) p := by
  unfold walkCost
  rw [Walk.edges_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  exact coverWeight_flip weight e

theorem coverMetric_flip
    (hcov : G.bipartiteDoubleCover.Connected) :
    letI := weightedWalkMetric G.bipartiteDoubleCover (coverWeight weight)
      (coverWeight_nonneg weight hn) hcov
    Isometry (Sum.swap : V ⊕ V → V ⊕ V) := by
  let C := G.bipartiteDoubleCover
  let w := coverWeight weight
  have hnon := coverWeight_nonneg weight hn
  let : PseudoMetricSpace (V ⊕ V) := weightedWalkMetric C w hnon hcov
  apply isometry_iff_dist_eq.mpr
  intro a b
  change shortestDist C w hnon hcov (Sum.swap a) (Sum.swap b) = shortestDist C w hnon hcov a b
  apply le_antisymm
  · have h := shortestDist_le C w hnon hcov
      ((shortestWalk C w hnon hcov a b).map (flipHom G))
    rw [coverCost_flip G weight] at h
    change shortestDist C w hnon hcov (Sum.swap a) (Sum.swap b) ≤ shortestDist C w hnon hcov a b at h
    exact h
  · have h := shortestDist_le C w hnon hcov
      ((shortestWalk C w hnon hcov (Sum.swap a) (Sum.swap b)).map (flipHom G))
    rw [coverCost_flip G weight] at h
    change shortestDist C w hnon hcov (Sum.swap (Sum.swap a)) (Sum.swap (Sum.swap b)) ≤
      shortestDist C w hnon hcov (Sum.swap a) (Sum.swap b) at h
    simpa only [Sum.swap_swap] using h

private def leftSheet : V ⊕ V → Prop
  | .inl _ => True
  | .inr _ => False

omit [Finite V] in
private theorem cover_adj_sides {a b : V ⊕ V} (h : G.bipartiteDoubleCover.Adj a b) :
    leftSheet a ↔ ¬ leftSheet b := by
  cases a <;> cases b <;> simp_all [leftSheet]

omit [Finite V] in
private theorem cover_walk_even {a b : V ⊕ V} (p : G.bipartiteDoubleCover.Walk a b) :
    Even p.length ↔ (leftSheet a ↔ leftSheet b) := by
  induction p with
  | nil => simp
  | cons h p ih =>
      rw [Walk.length_cons, Nat.even_add]
      have hside := cover_adj_sides G h
      simp only [Nat.not_even_one, iff_false, ih]
      tauto

omit [Finite V] in
theorem cover_crossing_odd (root : V)
    (p : G.bipartiteDoubleCover.Walk (.inl root) (.inr root)) : Odd p.length := by
  rw [← Nat.not_even_iff_odd, cover_walk_even G p]
  simp [leftSheet]

end D5.S3.Geometry.Lorentz.WardGraphMinimax

namespace D5.S3.Geometry.Lorentz.WardGraphMinimax

universe u
variable {V : Type u} (G : SimpleGraph V)

private def baseVertex : V ⊕ V → V := Sum.elim id id

private theorem base_adj {a b : V ⊕ V} (h : G.bipartiteDoubleCover.Adj a b) :
    G.Adj (baseVertex a) (baseVertex b) := by
  cases a <;> cases b <;> first | exact h | cases h

private theorem exists_endpoints (e : G.edgeSet) :
    ∃ p : V × V, s(p.1, p.2) = e.val := by
  refine Sym2.inductionOn e.val (fun a b => ?_)
  exact ⟨(a, b), rfl⟩

noncomputable def edgeEndpoints (e : G.edgeSet) : V × V :=
  Classical.choose (exists_endpoints G e)

private theorem edgeEndpoints_spec (e : G.edgeSet) :
    s((edgeEndpoints G e).1, (edgeEndpoints G e).2) = e.val :=
  Classical.choose_spec (exists_endpoints G e)

private theorem walkCost_range (weight : Sym2 V → ℝ) {a b : V} (p : G.Walk a b) :
    walkCost G weight p = ∑ i ∈ Finset.range p.length, weight s(p.getVert i, p.getVert (i + 1)) := by
  induction p with
  | nil => simp [walkCost, Walk.edges_nil]
  | cons h p ih =>
    simp only [walkCost, Walk.edges_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [Walk.length_cons, Finset.sum_range_succ']
    simp only [Walk.getVert_cons_succ, Walk.getVert_zero]
    rw [ih, add_comm]

private noncomputable def projectedEdge {a b : V ⊕ V} (p : G.bipartiteDoubleCover.Walk a b)
    (hpos : 0 < p.length) (i : ℕ) : G.edgeSet :=
  if h : i < p.length then
    ⟨s(baseVertex (p.getVert i), baseVertex (p.getVert (i + 1))),
      G.mem_edgeSet.mpr (base_adj G (p.adj_getVert_succ h))⟩
  else
    ⟨s(baseVertex (p.getVert 0), baseVertex (p.getVert 1)),
      G.mem_edgeSet.mpr (base_adj G (p.adj_getVert_succ hpos))⟩

private theorem projectedEdge_spec {a b : V ⊕ V} (p : G.bipartiteDoubleCover.Walk a b)
    (hpos : 0 < p.length) {i : ℕ} (hi : i < p.length) :
    (projectedEdge G p hpos i).val =
      s(baseVertex (p.getVert i), baseVertex (p.getVert (i + 1))) := by
  unfold projectedEdge
  rw [dite_eq_left hi]

set_option linter.style.haveILetI false
/-- The optimal worst-case Ward error for a finite connected nonbipartite graph is the
shortest weighted crossing between the two root lifts in its bipartite double cover. -/
theorem weighted_graph_ward_minimax [Finite V] (weight : Sym2 V → ℝ) (hn : ∀ e, 0 ≤ weight e)
    (hconn : G.Connected) (hnot : ¬G.IsBipartite) (root : V) :
    let D := shortestDist G.bipartiteDoubleCover (coverWeight weight) (coverWeight_nonneg weight hn)
      (doubleCover_connected G hconn hnot root) (.inl root) (.inr root)
    (∃ (n : ℕ) (vertices : ℕ → V) (edges : ℕ → G.edgeSet),
      Odd n ∧ vertices 0 = root ∧ vertices n = root ∧
      (∀ i < n, Traverses (fun e => (edgeEndpoints G e).1) (fun e => (edgeEndpoints G e).2)
        (edges i) (vertices i) (vertices (i + 1))) ∧
      (∑ i ∈ Finset.range n, weight (edges i).val) = D ∧
      Guarantees (fun e => (edgeEndpoints G e).1) (fun e => (edgeEndpoints G e).2)
        (fun e => weight e.val) root (walkEstimate n edges) D) ∧
    IsLeast {r : ℝ | ∃ estimate, Guarantees (fun e => (edgeEndpoints G e).1)
      (fun e => (edgeEndpoints G e).2) (fun e => weight e.val) root estimate r} D := by
  let C := G.bipartiteDoubleCover
  let w := coverWeight weight
  have hnon := coverWeight_nonneg weight hn
  have hcov := doubleCover_connected G hconn hnot root
  letI : PseudoMetricSpace (V ⊕ V) := weightedWalkMetric C w hnon hcov
  let p := shortestWalk C w hnon hcov (.inl root) (.inr root)
  have hodd := cover_crossing_odd G root p
  have hpos : 0 < p.length := by
    obtain ⟨j, hj⟩ := hodd
    omega
  let vertices := fun i => baseVertex (p.getVert i)
  let edges := projectedEdge G p hpos
  let left := fun e : G.edgeSet => (edgeEndpoints G e).1
  let right := fun e : G.edgeSet => (edgeEndpoints G e).2
  let budget := fun e : G.edgeSet => weight e.val
  have hstart : vertices 0 = root := by simp [vertices, baseVertex]
  have hclose : vertices p.length = root := by simp [vertices, baseVertex]
  have hwalk : ∀ i < p.length, Traverses left right (edges i) (vertices i) (vertices (i + 1)) := by
    intro i hi
    apply Sym2.eq_iff.mp
    exact (edgeEndpoints_spec G (edges i)).trans (projectedEdge_spec G p hpos hi)
  have hcost : ∑ i ∈ Finset.range p.length, budget (edges i) =
      dist (Sum.inl root : V ⊕ V) (Sum.inr root) := by
    change _ = walkCost C w p
    rw [walkCost_range C w p]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [budget, edges]
    rw [projectedEdge_spec G p hpos (Finset.mem_range.mp hi)]
    rfl
  have hedge (e : G.edgeSet) :
      dist (Sum.inl (left e) : V ⊕ V) (Sum.inr (right e)) ≤ budget e := by
    have hmem : s(left e, right e) ∈ G.edgeSet := by
      rw [edgeEndpoints_spec G e]
      exact e.property
    have hadj : C.Adj (Sum.inl (left e)) (Sum.inr (right e)) := G.mem_edgeSet.mp hmem
    change (weightedWalkMetric C w hnon hcov).dist
      (Sum.inl (left e)) (Sum.inr (right e)) ≤ budget e
    change shortestDist C w hnon hcov (Sum.inl (left e)) (Sum.inr (right e)) ≤ weight e.val
    rw [← edgeEndpoints_spec G e]
    simpa only [walkCost, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, w, coverWeight_inl_inr] using
      shortestDist_le C w hnon hcov (Walk.cons hadj Walk.nil)
  have hs := coverMetric_flip G weight hn hcov
  obtain ⟨hupper, hlower⟩ :=
    weighted_ward_minimax left right budget root hs hedge p.length vertices edges
      hodd hstart hclose hwalk hcost
  exact ⟨⟨p.length, vertices, edges, hodd, hstart, hclose, hwalk, hcost, hupper⟩, hlower⟩

end D5.S3.Geometry.Lorentz.WardGraphMinimax
