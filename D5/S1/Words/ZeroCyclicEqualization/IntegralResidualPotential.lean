/- GID: D5/S1/Words/ZeroCyclicEqualization/IntegralResidualPotential
   generality: G
   mirror-B: D5/B/S1/Words/ZeroCyclicEqualization/IntegralResidualPotential
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integral feasible flows and bounded residual potentials on finite labelled graphs. -/

/- Escape audit for the public supporting laws is unfinished: https://github.com/the-omega-institute/trureturing/issues/40479 -/

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Quiver.ConnectedComponent
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators
open Quiver (Path)
open Quiver.Path

namespace IntegralResidual

section Paths

variable {V : Type*} [Quiver V]

private theorem split_repeat {a b : V} (p : Path a b) (hp : ¬ p.vertices.Nodup) :
    ∃ (v : V) (l : Path a v) (c : Path v v) (r : Path v b),
      p = l.comp (c.comp r) ∧ 0 < c.length := by
  induction p with
  | nil => simp at hp
  | @cons u b p e ih =>
    by_cases h : b ∈ p.vertices
    · obtain ⟨l, q, rfl⟩ := p.exists_eq_comp_of_mem_vertices h
      exact ⟨b, l, q.cons e, .nil, by simp [Path.comp_cons], by simp [Path.length_cons]⟩
    · have hprev : ¬ p.vertices.Nodup := by
        intro hn
        exact hp (by simpa [List.concat_eq_append, List.nodup_append_comm, h] using hn)
      obtain ⟨v, l, c, r, rfl, hc⟩ := ih hprev
      exact ⟨v, l, c, r.cons e, by simp [Path.comp_cons], hc⟩

private theorem addWeight_mono {w₁ w₂ : ∀ {a b : V}, (a ⟶ b) → ℤ}
    (h : ∀ {a b : V} (e : a ⟶ b), w₁ e ≤ w₂ e) {a b : V} (p : Path a b) :
    p.addWeight w₁ ≤ p.addWeight w₂ := by
  induction p with
  | nil => simp
  | cons _ e ih => simpa using add_le_add ih (h e)

private theorem exists_simple_le (w : ∀ {a b : V}, (a ⟶ b) → ℤ)
    (hclosed : ∀ {a : V} (c : Path a a), 0 ≤ c.addWeight w)
    {a b : V} (p : Path a b) :
    ∃ q : Path a b, q.vertices.Nodup ∧ q.addWeight w ≤ p.addWeight w := by
  classical
  let P (n : ℕ) := ∃ q : Path a b, q.length = n ∧ q.addWeight w ≤ p.addWeight w
  have hP : ∃ n, P n := ⟨p.length, p, rfl, le_rfl⟩
  obtain ⟨q, hq, hcost⟩ := Nat.find_spec hP
  refine ⟨q, ?_, hcost⟩
  by_contra hn
  obtain ⟨v, l, c, r, rfl, hc⟩ := split_repeat q hn
  have hshort : (l.comp r).length < Nat.find hP := by
    simp only [Path.length_comp] at hq ⊢
    omega
  have hcost' : (l.comp r).addWeight w ≤ p.addWeight w := by
    have hc₀ := hclosed c
    simp only [Path.addWeight_comp] at hcost ⊢
    omega
  exact (Nat.not_lt_of_ge (Nat.find_min' hP ⟨l.comp r, rfl, hcost'⟩)) hshort

private theorem simple_length_lt_card [Fintype V] {a b : V} (p : Path a b)
    (hp : p.vertices.Nodup) : p.length < Fintype.card V := by
  classical
  have h := Finset.card_le_univ (s := p.vertices.toFinset)
  rw [List.toFinset_card_of_nodup hp, Path.vertices_length] at h
  omega

private theorem exists_simple_path {a b : V} (p : Path a b) :
    ∃ q : Path a b, q.vertices.Nodup := by
  have zeroWeight {x y : V} (r : Path x y) : r.addWeight (fun _ => (0 : ℤ)) = 0 := by
    induction r <;> simp_all
  obtain ⟨q, hq, _⟩ := exists_simple_le (fun _ => 0) (fun r => (zeroWeight r).symm.le) p
  exact ⟨q, hq⟩

private theorem exists_negative_simple_cycle (w : ∀ {a b : V}, (a ⟶ b) → ℤ)
    (h : ∃ (a : V) (p : Path a a), p.addWeight w < 0) :
    ∃ (a b : V) (p : Path a b) (e : b ⟶ a),
      p.vertices.Nodup ∧ (p.cons e).addWeight w < 0 := by
  classical
  let P (n : ℕ) := ∃ (a : V) (p : Path a a), p.length = n ∧ p.addWeight w < 0
  have hP : ∃ n, P n := by
    obtain ⟨a, p, hp⟩ := h
    exact ⟨p.length, a, p, rfl, hp⟩
  obtain ⟨a, p, hlen, hcost⟩ := Nat.find_spec hP
  cases p with
  | nil => simp at hcost
  | @cons b _ p e =>
    refine ⟨a, b, p, e, ?_, hcost⟩
    by_contra hn
    obtain ⟨v, l, c, r, rfl, hc⟩ := split_repeat p hn
    have hcle : c.length < Nat.find hP := by
      simp only [Path.length_cons, Path.length_comp] at hlen
      omega
    have hrle : ((l.comp r).cons e).length < Nat.find hP := by
      simp only [Path.length_cons, Path.length_comp] at hlen ⊢
      omega
    have hc₀ : 0 ≤ c.addWeight w := by
      by_contra! hh
      exact (Nat.not_lt_of_ge (Nat.find_min' hP ⟨v, c, rfl, hh⟩)) hcle
    have hr₀ : ((l.comp r).cons e).addWeight w < 0 := by
      simp only [Path.addWeight_cons, Path.addWeight_comp] at hcost ⊢
      omega
    exact (Nat.not_lt_of_ge (Nat.find_min' hP ⟨a, (l.comp r).cons e, rfl, hr₀⟩)) hrle

private theorem exists_shortest_cost (w : ∀ {a b : V}, (a ⟶ b) → ℤ)
    (hclosed : ∀ {a : V} (p : Path a a), 0 ≤ p.addWeight w)
    {a b : V} (p : Path a b) (back : Path b a) :
    ∃ q : Path a b, q.vertices.Nodup ∧ ∀ r : Path a b, q.addWeight w ≤ r.addWeight w := by
  let P (c : ℤ) := ∃ q : Path a b, q.addWeight w = c
  have lower (c : ℤ) (hc : P c) : -back.addWeight w ≤ c := by
    obtain ⟨q, rfl⟩ := hc
    have h := hclosed (q.comp back)
    simpa [Path.addWeight_comp, neg_le_iff_add_nonneg] using h
  obtain ⟨c, ⟨q, rfl⟩, hq⟩ :=
    Int.exists_least_of_bdd (P := P) ⟨-back.addWeight w, lower⟩ ⟨p.addWeight w, p, rfl⟩
  obtain ⟨q', hsimple, hle⟩ := exists_simple_le w hclosed q
  exact ⟨q', hsimple, fun r => hle.trans (hq _ ⟨r, rfl⟩)⟩

end Paths

/-- The two endpoints of each original edge label. Distinct labels may have identical endpoints. -/
structure Graph (V E : Type*) where
  tail : E → V
  head : E → V

namespace Graph

variable {V E : Type*} (G : Graph V E)

/-- The original quiver, indexed by the labels in each ordered endpoint fiber. -/
abbrev forward : Quiver V where
  Hom a b := {e : E // G.tail e = a ∧ G.head e = b}

/-- Reverse arcs have the original label and carry a positive-flow witness. -/
inductive ResidualArc (f : E → ℤ) : V → V → Type _
  | forward (e : E) : ResidualArc f (G.tail e) (G.head e)
  | reverse (e : E) (positive : 0 < f e) : ResidualArc f (G.head e) (G.tail e)

/-- The residual quiver of an integral flow. -/
abbrev residual (f : E → ℤ) : Quiver V where
  Hom := G.ResidualArc f

/-- Residual arc costs for an original graph with unit costs. -/
def arcCost {f : E → ℤ} {a b : V} (e : @Quiver.Hom V (G.residual f) a b) : ℤ :=
  match e with
  | .forward _ => 1
  | .reverse _ _ => -1

/-- Lift an original path to the residual quiver along its always-enabled forward arcs. -/
def lift (f : E → ℤ) {a b : V} (p : @Path V G.forward a b) :
    @Path V (G.residual f) a b := by
  letI : Quiver V := G.residual f
  induction p with
  | nil => exact .nil
  | cons _ e ih =>
    obtain ⟨label, rfl, rfl⟩ := e
    exact ih.cons (.forward label)


/-- The cost of an integral vector at unit edge costs. -/
def cost [Fintype E] (f : E → ℤ) : ℤ := ∑ e, f e

/-- Incoming flow minus outgoing flow. A loop contributes to both sums. -/
def balance [Fintype E] [DecidableEq V] (f : E → ℤ) (v : V) : ℤ :=
  (∑ e ∈ Finset.univ.filter (fun e => G.head e = v), f e) -
    ∑ e ∈ Finset.univ.filter (fun e => G.tail e = v), f e

/-- Feasible flows are nonnegative integral vectors with the prescribed balance. -/
def Feasible [Fintype E] [DecidableEq V] (d : V → ℤ) (f : E → ℤ) : Prop :=
  (∀ e, 0 ≤ f e) ∧ G.balance f = d

/-- Minimum cost among all nonnegative integral flows of the same balance. -/
def Optimal [Fintype E] [DecidableEq V] (d : V → ℤ) (f : E → ℤ) : Prop :=
  G.Feasible d f ∧ ∀ g, G.Feasible d g → cost f ≤ cost g

/-- The integer vector with one unit at the specified coordinate. -/
def unitAt {ι : Type*} [DecidableEq ι] (i : ι) (j : ι) : ℤ :=
  if i = j then 1 else 0

section Balance

variable [Fintype E] [DecidableEq V]

theorem exists_optimal {d : V → ℤ} (h : ∃ f, G.Feasible d f) :
    ∃ f, G.Optimal d f := by
  let P (c : ℤ) := ∃ f, G.Feasible d f ∧ cost f = c
  have lower (c : ℤ) (hc : P c) : 0 ≤ c := by
    obtain ⟨f, hf, rfl⟩ := hc
    exact Finset.sum_nonneg fun e _ => hf.1 e
  obtain ⟨f, hf⟩ := h
  obtain ⟨_, ⟨g, hg, rfl⟩, hmin⟩ :=
    Int.exists_least_of_bdd (P := P) ⟨0, lower⟩ ⟨cost f, f, hf, rfl⟩
  exact ⟨g, hg, fun k hk => hmin _ ⟨k, hk, rfl⟩⟩

theorem cost_add (f g : E → ℤ) : cost (f + g) = cost f + cost g :=
  Finset.sum_add_distrib

theorem balance_add (f g : E → ℤ) : G.balance (f + g) = G.balance f + G.balance g := by
  ext v
  simp only [balance, Pi.add_apply, Finset.sum_add_distrib]
  ring

private theorem balance_neg (f : E → ℤ) : G.balance (-f) = -G.balance f := by
  ext v
  simp only [balance, Pi.neg_apply, Finset.sum_neg_distrib]
  ring

private theorem balance_single [DecidableEq E] (e : E) :
    G.balance (unitAt e) = unitAt (G.head e) - unitAt (G.tail e) := by
  ext v
  have hs (endpoint : E → V) :
      (∑ t ∈ Finset.univ.filter (fun t => endpoint t = v), unitAt e t) =
        unitAt (endpoint e) v := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_eq_single e]
    · simp [unitAt]
    · intro t _ ht
      simp [unitAt, Ne.symm ht]
    · simp
  simp only [balance, Pi.sub_apply, hs]

/-- Discrete summation by parts, with a separate term for every original label. -/
theorem sum_balance_mul [Fintype V] (f : E → ℤ) (φ : V → ℤ) :
    ∑ v, G.balance f v * φ v =
      ∑ e, f e * (φ (G.head e) - φ (G.tail e)) := by
  have swap (endpoint : E → V) :
      (∑ v, (∑ e ∈ Finset.univ.filter (fun e => endpoint e = v), f e) * φ v) =
        ∑ e, f e * φ (endpoint e) := by
    simp only [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [ite_mul]
  simp only [balance, sub_mul, mul_sub, Finset.sum_sub_distrib, swap]

/-- A feasible potential bounds the cost of any feasible flow from below. -/
theorem potential_lower_bound [Fintype V] {d : V → ℤ} {f : E → ℤ} (hf : G.Feasible d f)
    (φ : V → ℤ) (hφ : ∀ e, φ (G.head e) - φ (G.tail e) ≤ 1) :
    ∑ v, d v * φ v ≤ cost f := by
  rw [← hf.2, sum_balance_mul]
  exact Finset.sum_le_sum fun e _ => by simpa using mul_le_mul_of_nonneg_left (hφ e) (hf.1 e)

end Balance

/-- The integer cost of a residual walk. -/
def residualCost {f : E → ℤ} {a b : V} (p : @Path V (G.residual f) a b) : ℤ :=
  @addWeight V (G.residual f) ℤ _ (fun {_ _} e => G.arcCost e) a b p

section Augmentation

variable [DecidableEq E] {f : E → ℤ}

private def arcDelta {a b : V} (e : G.ResidualArc f a b) : E → ℤ :=
  match e with
  | .forward t => unitAt t
  | .reverse t _ => -unitAt t

/-- Each forward use adds one to its original label and each reverse use subtracts one. -/
def delta {a b : V} (p : @Path V (G.residual f) a b) : E → ℤ :=
  @addWeight V (G.residual f) (E → ℤ) _ (fun {_ _} e => G.arcDelta e) a b p

private theorem delta_apply {a b : V} (p : @Path V (G.residual f) a b) (t : E) :
    G.delta p t = @addWeight V (G.residual f) ℤ _ (fun {_ _} e => G.arcDelta e t) a b p := by
  induction p with
  | nil => simp [delta]
  | cons _ _ ih =>
    simp only [delta, addWeight_cons, Pi.add_apply] at ih ⊢
    rw [ih]

private theorem cost_unit [Fintype E] (t : E) : cost (unitAt t) = 1 := by
  simp [cost, unitAt]

private theorem cost_delta [Fintype E] {a b : V} (p : @Path V (G.residual f) a b) :
    cost (G.delta p) = G.residualCost p := by
  have hc {u v : V} (e : G.ResidualArc f u v) : cost (G.arcDelta e) = G.arcCost e := by
    cases e with
    | forward t => exact cost_unit t
    | reverse t _ =>
      change (∑ x, -unitAt t x) = -1
      rw [Finset.sum_neg_distrib]
      exact congrArg Neg.neg (cost_unit t)
  induction p with
  | nil => simp [delta, residualCost, cost]
  | cons _ e ih =>
    simpa only [delta, residualCost, addWeight_cons] using
      (cost_add _ _).trans (congrArg₂ (· + ·) ih (hc e))

/-- The balance change along a residual walk is one unit at its end less one at its start. -/
theorem balance_delta [Fintype E] [DecidableEq V] {a b : V}
    (p : @Path V (G.residual f) a b) :
    G.balance (G.delta p) = unitAt b - unitAt a := by
  let _ : Quiver V := G.residual f
  have hb {u v : V} (e : G.ResidualArc f u v) :
      G.balance (G.arcDelta e) = unitAt v - unitAt u := by
    cases e with
    | forward t => exact G.balance_single t
    | reverse t _ =>
      rw [arcDelta, balance_neg, balance_single, neg_sub]
  induction p with
  | nil => ext v; simp [delta, balance]
  | cons p e ih =>
    have hcons : G.delta (p.cons e) = G.delta p + G.arcDelta e := by simp [delta]
    rw [hcons, balance_add, ih, hb e]
    ext v
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

private theorem weight_sources [DecidableEq V] [Quiver V] {a b : V}
    (p : Path a b) (v : V) :
    p.addWeight (fun {x _} _ => unitAt v x) = p.vertices.dropLast.count v := by
  induction p with
  | nil => simp
  | @cons u b p e ih =>
    simp only [addWeight_cons, ih, vertices_cons, List.concat_eq_append, List.dropLast_concat]
    change (p.vertices.dropLast.count v : ℤ) + unitAt v u = (p.vertices.count v : ℤ)
    have hlist : p.vertices = p.vertices.dropLast ++ [u] := p.dropLast_append_end_eq.symm
    nth_rw 2 [hlist]
    rw [List.count_append]
    -- The new source is the previous endpoint.
    by_cases h : v = u
    · subst u
      simp [unitAt]
    · simp [unitAt, h, Ne.symm h]

private theorem delta_ge_neg_source_count [DecidableEq V] {a b : V}
    (p : @Path V (G.residual f) a b) (t : E) :
    -((@vertices V (G.residual f) a b p).dropLast.count (G.head t) : ℤ) ≤ G.delta p t := by
  let _ : Quiver V := G.residual f
  have hneg {u v : V} (q : @Path V (G.residual f) u v) :
      q.addWeight (fun {x _} _ => -unitAt (G.head t) x) =
        -q.addWeight (fun {x _} _ => unitAt (G.head t) x) := by
    induction q with
    | nil => simp
    | cons _ _ ih => simp [ih, add_comm]
  rw [delta_apply, ← weight_sources, ← hneg]
  apply addWeight_mono _ p
  intro u v e
  cases e with
  | forward l => simp only [arcDelta, unitAt]; split <;> split <;> omega
  | reverse l _ =>
    by_cases h : l = t
    · subst l
      simp [arcDelta, unitAt]
    · simp [arcDelta, unitAt, h]
      split <;> omega

private theorem delta_nonneg_of_zero {a b : V}
    (p : @Path V (G.residual f) a b) (t : E) (ht : f t = 0) :
    0 ≤ G.delta p t := by
  have hh {u v : V} (e : G.ResidualArc f u v) : 0 ≤ G.arcDelta e t := by
    cases e with
    | forward l =>
      simp only [arcDelta, unitAt]
      split <;> omega
    | reverse l positive =>
      have h : l ≠ t := by
        rintro rfl
        omega
      simp [arcDelta, unitAt, h]
  rw [delta_apply]
  induction p with
  | nil => simp
  | cons _ e ih => simpa only [addWeight_cons] using add_nonneg ih (hh e)

local notation:arg p " ▹ " e => @Path.cons _ (G.residual f) _ _ _ p e

/-- A simple residual cycle admits one integral augmentation, with the same balance
and cost change equal to the residual cycle's cost. The prefix may be empty for a loop. -/
theorem augment_simple_cycle [Fintype E] [DecidableEq V] {d : V → ℤ}
    (hf : G.Feasible d f) {a b : V} (p : @Path V (G.residual f) a b)
    (e : G.ResidualArc f b a) (hp : (@vertices V (G.residual f) a b p).Nodup) :
    G.Feasible d (f + G.delta (p ▹ e)) ∧
      cost (f + G.delta (p ▹ e)) = cost f + G.residualCost (p ▹ e) := by
  let _ : Quiver V := G.residual f
  have hcount (t : E) : ((p ▹ e).vertices.dropLast.count (G.head t) : ℤ) ≤ 1 := by
    exact_mod_cast (show (p ▹ e).vertices.dropLast.count (G.head t) ≤ 1 by
      rw [vertices_cons, List.concat_eq_append, List.dropLast_concat]
      exact List.nodup_iff_count_le_one.mp hp _)
  refine ⟨⟨?_, ?_⟩, by rw [cost_add, cost_delta]⟩
  · intro t
    have hnn := hf.1 t
    change 0 ≤ f t + G.delta (p ▹ e) t
    rcases eq_or_lt_of_le hnn with h | h
    · exact add_nonneg hnn (G.delta_nonneg_of_zero (p ▹ e) t h.symm)
    · have hd := G.delta_ge_neg_source_count (p ▹ e) t
      have hc := hcount t
      omega
  · rw [balance_add, balance_delta, sub_self, add_zero, hf.2]

/-- Every residual closed walk of a minimum-cost integral flow has nonnegative cost. -/
theorem residual_closed_nonneg [Fintype E] [DecidableEq V] {d : V → ℤ}
    (hf : G.Optimal d f) {a : V} (p : @Path V (G.residual f) a a) :
    0 ≤ G.residualCost p := by
  let _ : Quiver V := G.residual f
  by_contra! hneg
  obtain ⟨u, v, q, e, hq, hqe⟩ := exists_negative_simple_cycle
    (fun {_ _} e => G.arcCost e) ⟨a, p, hneg⟩
  obtain ⟨hfeasible, hcost⟩ := G.augment_simple_cycle hf.1 q e hq
  have hmin := hf.2 _ hfeasible
  change G.residualCost (q ▹ e) < 0 at hqe
  omega

end Augmentation

/-- Every ordered pair is connected by an original labelled path. -/
abbrev StronglyConnected : Prop :=
  @Quiver.IsStronglyConnected V G.forward

/-- Distances from a root are attained by simple residual paths and minimize cost
among all residual walks from that root. -/
def ShortestCosts (f : E → ℤ) (root : V) (dist : V → ℤ) : Prop :=
  (∀ v, ∃ p : @Path V (G.residual f) root v,
    (@vertices V (G.residual f) root v p).Nodup ∧ G.residualCost p = dist v) ∧
  ∀ v (p : @Path V (G.residual f) root v), dist v ≤ G.residualCost p

/-- Original strong connectivity gives both the initial residual path and a return
path. Closing with the return path bounds the cost of every candidate below. -/
theorem exists_shortestCosts [Fintype E] [DecidableEq E] [DecidableEq V]
    (hG : G.StronglyConnected) {d : V → ℤ} {f : E → ℤ} (hf : G.Optimal d f)
    (root : V) : ∃ dist, G.ShortestCosts f root dist := by
  let _ : Quiver V := G.residual f
  have h (v : V) : ∃ p : @Path V (G.residual f) root v, p.vertices.Nodup ∧
      ∀ q : @Path V (G.residual f) root v, G.residualCost p ≤ G.residualCost q := by
    obtain ⟨go⟩ := hG root v
    obtain ⟨back⟩ := hG v root
    exact exists_shortest_cost (fun {_ _} e => G.arcCost e)
      (fun p => G.residual_closed_nonneg hf p) (G.lift f go) (G.lift f back)
  choose path hsimple hmin using h
  exact ⟨fun v => G.residualCost (path v), fun v => ⟨path v, hsimple v, rfl⟩, hmin⟩

private theorem shortestCosts_relax {f : E → ℤ} {root : V} {dist : V → ℤ}
    (h : G.ShortestCosts f root dist) {a b : V} (e : G.ResidualArc f a b) :
    dist b ≤ dist a + G.arcCost e := by
  let _ : Quiver V := G.residual f
  obtain ⟨p, _, hp⟩ := h.1 a
  simpa [residualCost, ← hp] using h.2 b (p.cons e)

/-- The edge inequalities used by the minimum-cost dual and by the diameter bound. -/
def UnitPotential (φ : V → ℤ) : Prop :=
  ∀ e, φ (G.head e) - φ (G.tail e) ≤ 1

private theorem forward_potential_le_length {φ : V → ℤ} (hφ : G.UnitPotential φ)
    {a b : V} (p : @Path V G.forward a b) : φ b - φ a ≤ @length V G.forward a b p := by
  induction p with
  | nil => simp
  | cons _ e ih =>
    obtain ⟨label, ht, hh⟩ := e
    have h := hφ label
    rw [ht, hh] at h
    simp only [length_cons, Nat.cast_add, Nat.cast_one]
    omega

/-- Relative to a vertex of potential zero, all potentials are at most the number of vertices minus one. -/
theorem normalized_range [Fintype V] (hG : G.StronglyConnected)
    {φ : V → ℤ} (hφ : G.UnitPotential φ) {s : V} (hs : φ s = 0) :
    ∀ v, φ v ≤ (Fintype.card V : ℤ) - 1 := by
  let _ : Quiver V := G.forward
  intro v
  obtain ⟨p⟩ := hG s v
  obtain ⟨q, hq⟩ := exists_simple_path p
  have hlen := simple_length_lt_card q hq
  have h := G.forward_potential_le_length hφ q
  omega

/-- Strong duality for integral unit-cost flow. The potential is a translate
of shortest residual costs, with a zero minimum and equality on positive support. -/
theorem optimal_potential [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    (hG : G.StronglyConnected) {d : V → ℤ} {f : E → ℤ} (hf : G.Optimal d f) (root : V) :
    ∃ (dist φ : V → ℤ) (s : V),
      G.ShortestCosts f root dist ∧ φ = (fun v => dist v - dist s) ∧
      φ s = 0 ∧ (∀ v, 0 ≤ φ v ∧ φ v ≤ (Fintype.card V : ℤ) - 1) ∧
      G.UnitPotential φ ∧
      (∀ e, 0 < f e → φ (G.head e) - φ (G.tail e) = 1) ∧
      cost f = ∑ v, d v * φ v := by
  obtain ⟨dist, hd⟩ := G.exists_shortestCosts hG hf root
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ dist ⟨root, Finset.mem_univ _⟩
  let φ (v : V) := dist v - dist s
  have hzero : φ s = 0 := sub_self _
  have hφ : G.UnitPotential φ := by
    intro e
    have h := G.shortestCosts_relax hd (ResidualArc.forward e)
    change dist (G.head e) ≤ dist (G.tail e) + 1 at h
    dsimp [φ]
    omega
  have hsupp (e : E) (he : 0 < f e) : φ (G.head e) - φ (G.tail e) = 1 := by
    have h := G.shortestCosts_relax hd (ResidualArc.reverse e he)
    change dist (G.tail e) ≤ dist (G.head e) + -1 at h
    have h' := hφ e
    dsimp [φ] at h' ⊢
    omega
  refine ⟨dist, φ, s, hd, rfl, hzero, ?_, hφ, hsupp, ?_⟩
  · intro v
    exact ⟨sub_nonneg.mpr (hs v (Finset.mem_univ v)), G.normalized_range hG hφ hzero v⟩
  · rw [← hf.1.2, sum_balance_mul]
    apply Finset.sum_congr rfl
    intro e _
    rcases eq_or_lt_of_le (hf.1.1 e) with he | he
    · simp [← he]
    · simp [hsupp e he]


/-- The total positive demand, counted as a number of integral units. -/
def positiveDemand [Fintype V] (d : V → ℤ) : ℕ := ∑ v, (d v).toNat

/-- Every zero-sum integer demand on a strongly connected graph can be realized
by a nonnegative integral flow. Route from a negative vertex to a positive one,
decreasing total positive demand by one. -/
theorem exists_feasible [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (hG : G.StronglyConnected) (d : V → ℤ) (hd : ∑ v, d v = 0) :
    ∃ f, G.Feasible d f := by
  suffices claim : ∀ n, ∀ d : V → ℤ, (∑ v, d v) = 0 → positiveDemand d = n →
      ∃ f, G.Feasible d f from claim _ d hd rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d hd hsize
    by_cases hz : d = 0
    · subst d
      exact ⟨0, fun _ => le_rfl, by ext v; simp [balance]⟩
    have hnz : ∃ v ∈ (Finset.univ : Finset V), d v ≠ 0 := by
      by_contra! h
      apply hz
      ext v
      exact h v (Finset.mem_univ v)
    obtain ⟨s, _, hs⟩ := Finset.exists_neg_of_sum_zero_of_exists_nonzero d hd hnz
    obtain ⟨t, _, ht⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero d hd hnz
    have hst : s ≠ t := by
      rintro rfl
      omega
    let remaining : V → ℤ := fun v => d v - unitAt t v + unitAt s v
    have hunit (v : V) : (∑ x, unitAt v x) = 1 := by simp [unitAt]
    have hsum : ∑ v, remaining v = 0 := by
      simp only [remaining, Finset.sum_add_distrib, Finset.sum_sub_distrib, hd, hunit]
      decide
    have hstep (v : V) : (remaining v).toNat + (unitAt t v).toNat = (d v).toNat := by
      by_cases htv : t = v
      · subst v
        simp only [remaining, unitAt, ite_eq_right hst, add_zero]
        omega
      · by_cases hsv : s = v
        · subst v
          simp only [remaining, unitAt, ite_eq_right htv, sub_zero]
          omega
        · simp [remaining, unitAt, htv, hsv]
    have hsize' : positiveDemand remaining + 1 = n := by
      have hunitNat : (∑ v, (unitAt t v).toNat) = 1 := by
        simp [unitAt, apply_ite Int.toNat]
      rw [← hsize, positiveDemand, positiveDemand, ← hunitNat, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => hstep v
    obtain ⟨previous, hprevious⟩ :=
      ih (positiveDemand remaining) (by omega) remaining hsum rfl
    obtain ⟨p⟩ := hG s t
    let route := G.lift (0 : E → ℤ) p
    refine ⟨previous + G.delta route, ?_, ?_⟩
    · intro e
      exact add_nonneg (hprevious.1 e) (G.delta_nonneg_of_zero route e rfl)
    · rw [balance_add, hprevious.2, balance_delta]
      ext v
      simp only [remaining, Pi.add_apply, Pi.sub_apply]
      ring

/-- The minimum integral cost on a nonempty strongly connected graph is at most
the total positive demand times the number of vertices minus one. -/
theorem exists_optimal_of_sum_zero [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (hG : G.StronglyConnected) (root : V) (d : V → ℤ) (hd : ∑ v, d v = 0) :
    ∃ f, G.Optimal d f ∧ cost f ≤ (positiveDemand d : ℤ) * ((Fintype.card V : ℤ) - 1) := by
  obtain ⟨f, hf⟩ := G.exists_optimal (G.exists_feasible hG d hd)
  obtain ⟨_, φ, _, _, _, _, hRange, _, _, hcost⟩ := G.optimal_potential hG hf root
  refine ⟨f, hf, ?_⟩
  rw [hcost, positiveDemand, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v _
  rcases hRange v with ⟨hnn, hle⟩
  by_cases h : 0 ≤ d v
  · rw [Int.toNat_of_nonneg h]
    exact mul_le_mul_of_nonneg_left hle h
  · have hzero : (d v).toNat = 0 := by omega
    simpa [hzero] using mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hnn

section Hamiltonian


private def vertexAt {a b : V} (p : @Path V G.forward a b)
    (i : Fin (@length V G.forward a b p + 1)) : V :=
  (@vertices V G.forward a b p).get (i.cast (@vertices_length V G.forward a b p).symm)

private theorem vertexAt_split {a b c : V} (p : @Path V G.forward a c)
    (l : @Path V G.forward a b) (r : @Path V G.forward b c)
    (hp : p = @comp V G.forward a b c l r)
    (i : Fin (@length V G.forward a c p + 1)) (hi : i.val = @length V G.forward a b l) :
    G.vertexAt p i = b := by
  let _ : Quiver V := G.forward
  subst p
  unfold vertexAt
  have h := l.vertices_comp_get_length_eq r
  have heq : i.cast (vertices_length (l.comp r)).symm =
      (⟨l.length, by simp⟩ : Fin (l.comp r).vertices.length) :=
    Fin.ext hi
  rw [heq]
  exact h

private theorem vertexAt_edge {a b : V} (p : @Path V G.forward a b)
    (i : Fin (@length V G.forward a b p)) :
    ∃ e : E, G.tail e = G.vertexAt p i.castSucc ∧ G.head e = G.vertexAt p i.succ := by
  let _ : Quiver V := G.forward
  have hi : i.val + 1 ≤ p.length := i.isLt
  obtain ⟨c, l, r, hcomp, hl⟩ := p.exists_eq_comp_of_le_length hi
  have hlpos : l.length ≠ 0 := by omega
  obtain ⟨v, q, e, rfl⟩ := (length_ne_zero_iff_eq_cons l).mp hlpos
  have hs := G.vertexAt_split p (q.cons e) r hcomp i.succ hl.symm
  have hp' : p = q.comp (e.toPath.comp r) := by
    simpa only [← Path.comp_assoc, Quiver.Hom.toPath, Path.comp_cons, Path.comp_nil] using hcomp
  have hpLen : i.castSucc.val = q.length := by
    simp only [Fin.val_castSucc, length_cons] at hl ⊢
    omega
  have ht := G.vertexAt_split p q (e.toPath.comp r) hp' i.castSucc hpLen
  exact ⟨e.1, e.2.1.trans ht.symm, e.2.2.trans hs.symm⟩

/-- If the potential increases by the full diameter bound between two vertices,
an original labelled Hamiltonian path joins them and visits the consecutive levels. -/
theorem extremal_hamiltonian_order [Fintype V] (hG : G.StronglyConnected) {φ : V → ℤ}
    (hφ : G.UnitPotential φ) {k : ℕ} (hcard : Fintype.card V = k + 1)
    {s b : V} (hext : φ b - φ s = (k : ℤ)) :
    ∃ (order : Fin (k + 1) ≃ V) (labels : Fin k → E),
      order 0 = s ∧ order (Fin.last k) = b ∧
      (∀ i, G.tail (labels i) = order i.castSucc ∧ G.head (labels i) = order i.succ) ∧
      ∀ i, φ (order i) = φ s + (i.val : ℤ) := by
  let _ : Quiver V := G.forward
  obtain ⟨path⟩ := hG s b
  obtain ⟨p, hp⟩ := exists_simple_path path
  have hlt := simple_length_lt_card p hp
  have hle := G.forward_potential_le_length hφ p
  have hlen : p.length = k := by omega
  let enumerate (i : Fin (p.length + 1)) := G.vertexAt p i
  have hinj : Function.Injective enumerate := by
    intro i j hij
    have hh := (List.nodup_iff_injective_get.mp hp)
      (show p.vertices.get (i.cast (vertices_length p).symm) =
        p.vertices.get (j.cast (vertices_length p).symm) from hij)
    exact Fin.ext (congrArg (fun x : Fin p.vertices.length => x.val) hh)
  have hbij : Function.Bijective enumerate :=
    (Fintype.bijective_iff_injective_and_card enumerate).2 ⟨hinj, by simp [hlen, hcard]⟩
  subst k
  let order := Equiv.ofBijective enumerate hbij
  have edges (i : Fin p.length) : ∃ e : E,
      G.tail e = order i.castSucc ∧ G.head e = order i.succ :=
    G.vertexAt_edge p i
  choose labels hlabels using edges
  refine ⟨order, labels, ?_, ?_, hlabels, ?_⟩
  · exact G.vertexAt_split p Path.nil p (Path.nil_comp p).symm 0 rfl
  · exact G.vertexAt_split p p Path.nil rfl (Fin.last _) rfl
  · intro i
    obtain ⟨v, l, r, hcomp, hlen⟩ := p.exists_eq_comp_of_le_length (Nat.le_of_lt_succ i.isLt)
    have heq := G.vertexAt_split p l r hcomp i hlen.symm
    change φ (G.vertexAt p i) = _
    rw [heq]
    have hl := G.forward_potential_le_length hφ l
    have hr := G.forward_potential_le_length hφ r
    have hpLen : p.length = l.length + r.length := by rw [hcomp, length_comp]
    omega

/-- When the full range is attained, every potential level occurs at one vertex.
In particular, the minimum and maximum vertices are unique. -/
theorem extremal_potential_injective [Fintype V] (hG : G.StronglyConnected) {φ : V → ℤ}
    (hφ : G.UnitPotential φ) {k : ℕ} (hcard : Fintype.card V = k + 1)
    {s b : V} (hext : φ b - φ s = (k : ℤ)) : Function.Injective φ := by
  obtain ⟨order, _, _, _, _, hlevels⟩ := G.extremal_hamiltonian_order hG hφ hcard hext
  intro u v h
  obtain ⟨i, rfl⟩ := order.surjective u
  obtain ⟨j, rfl⟩ := order.surjective v
  rw [hlevels, hlevels] at h
  have heq : i.val = j.val := by omega
  exact congrArg order (Fin.ext heq)

end Hamiltonian
end Graph
end IntegralResidual
