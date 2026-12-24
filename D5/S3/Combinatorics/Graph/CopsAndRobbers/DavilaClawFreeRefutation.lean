/- GID: D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation.claim; result=D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation.result; claim=D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaClawFreeRefutation.claim
   digest: A claw-free graph with fifteen vertices refutes Davila's four-to-one damage bound. -/

/-
proof_shape: result: content after inlining the finite graph certificates and play inductions.
escape_witness: none claimed for admission.
admission_basis: open-problem-resolution (#44916)
-/

import D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! # Davila's claw-free damage conjecture

Conjecture 22 in §7 of [arXiv:2607.16382v1](https://arxiv.org/html/2607.16382v1#Thmtheorem22)
uses the ordinary and zombie damage games of §2, as formalized in
`DavilaDamageRefutation`. The witness adds a clique to the fifteen-vertex cycle.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096

namespace D5.S3.Combinatorics.Graph.CopsAndRobbers.DavilaClawFreeRefutation

open D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation

/-- A claw is a center with three distinct, pairwise nonadjacent neighbors. -/
def ClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ o a b c, G.Adj o a → G.Adj o b → G.Adj o c →
    a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- Davila's conjectured four-to-one bound on finite connected claw-free graphs. -/
def claim : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (hG : G.Connected),
    ClawFree G → zdmg G hG ≤ 4 * dmg G

private abbrev Vertex := Fin 15

private def clique : Finset Vertex := {0, 4, 5, 9, 10, 14}

private def graph : SimpleGraph Vertex where
  Adj u v := (SimpleGraph.cycleGraph 15).Adj u v ∨ (u ≠ v ∧ u ∈ clique ∧ v ∈ clique)
  symm.symm _ _ h :=
    h.elim (fun hcycle => Or.inl hcycle.symm)
      (fun ⟨hne, hu, hv⟩ => Or.inr ⟨hne.symm, hv, hu⟩)
  loopless.irrefl v h := h.elim (fun hcycle => (SimpleGraph.cycleGraph 15).loopless.irrefl v hcycle)
    (fun hclique => hclique.1 rfl)

private instance : DecidableRel graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 15).Adj u v ∨
    (u ≠ v ∧ u ∈ clique ∧ v ∈ clique)))

private instance (u v : Vertex) : Decidable (Move graph u v) :=
  inferInstanceAs (Decidable (u = v ∨ graph.Adj u v))

private theorem graph_connected : graph.Connected :=
  SimpleGraph.connected_cycleGraph_add_one.mono (fun _ _ h => Or.inl h)

set_option maxHeartbeats 4000000 in
-- Check all ordered centers and triples of possible leaves.
private theorem graph_clawFree : ClawFree graph := by
  unfold ClawFree
  decide

section Ordinary

private def stationaryCop : CopStrategy (ordinary graph) where
  start := 0
  turn _ p :=
    if h : Move graph p.pursuer p.robber then ⟨p.robber, h⟩
    else ⟨p.pursuer, Or.inl rfl⟩

private theorem clique_covered : ∀ r : Vertex, r ∈ clique → Move graph 0 r := by decide

/-- Outside the clique, an edge or a pass stays in one of the three intervals. -/
private theorem move_in_interval : ∀ r s : Vertex, r ∉ clique → s ∉ clique →
    Move graph r s → r.val / 5 = s.val / 5 := by decide

private def interval (r : Vertex) : Finset Vertex :=
  Finset.univ.filter fun s => s ∉ clique ∧ s.val / 5 = r.val / 5

private theorem interval_card : ∀ r : Vertex, (interval r).card = 3 := by decide

private theorem stationary_step {R : RobberStrategy graph} {n : ℕ} {p q : Position Vertex}
    {past prior : List (Position Vertex)}
    (hp : play stationaryCop R n = some (p, past))
    (hq : play stationaryCop R (n + 1) = some (q, prior)) (hzero : p.pursuer = 0) :
    p.robber ∉ clique ∧ q.pursuer = 0 ∧ Move graph p.robber q.robber := by
  have hsafe : ¬ Move graph p.pursuer p.robber := by
    intro hc
    have hd : (stationaryCop.turn past p).val = p.robber := by simp [stationaryCop, hc]
    classical
    simp [play, hp, hd] at hq
  have hd : (stationaryCop.turn past p).val = p.pursuer := by simp [stationaryCop, hsafe]
  have hne : p.pursuer ≠ p.robber := fun he => hsafe (Or.inl he)
  have hs := play_succ_of_survives hp (hd.trans_ne hne)
  rw [hd] at hs
  have he : q = ⟨p.pursuer, (R.turn past p p.pursuer).val⟩ :=
    congrArg Prod.fst (Option.some.inj (hq.symm.trans hs))
  refine ⟨fun hm => hsafe (hzero.symm ▸ clique_covered _ hm), ?_⟩
  rw [he]
  exact ⟨hzero, (R.turn past p p.pursuer).property⟩

/-- Any round start still in play has the cop at 0 and the robber in the starting
interval or at a clique vertex. The latter position is captured on the next turn. -/
private theorem stationary_invariant (R : RobberStrategy graph) (n : ℕ)
    {p : Position Vertex} {past : List (Position Vertex)}
    (hp : play stationaryCop R n = some (p, past)) :
    p.pursuer = 0 ∧ (p.robber ∈ clique ∨ p.robber.val / 5 = (R.start 0).val / 5) := by
  induction n generalizing p past with
  | zero =>
    have h := congrArg Prod.fst (Option.some.inj hp)
    cases h
    exact ⟨rfl, Or.inr rfl⟩
  | succ n ih =>
    cases hprev : play stationaryCop R n with
    | none => simp [play, hprev] at hp
    | some prev =>
      obtain ⟨q, prior⟩ := prev
      obtain ⟨hzero, hregion⟩ := ih hprev
      obtain ⟨hq, hcop, hmove⟩ := stationary_step hprev hp hzero
      refine ⟨hcop, ?_⟩
      by_cases hclique : p.robber ∈ clique
      · exact Or.inl hclique
      · exact Or.inr ((move_in_interval q.robber p.robber hq hclique hmove).symm.trans
          (hregion.resolve_left hq))

private theorem ordinary_at_most_three : dmg graph ≤ 3 := by
  classical
  have hbound : CanBound graph (ordinary graph) 3 := by
    refine ⟨stationaryCop, fun R => ?_⟩
    rw [← interval_card (R.start 0)]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨n, ⟨p, past⟩, ⟨q, prior⟩, hp, hq, rfl⟩ := mem_damaged.mp hv
    obtain ⟨hzero, hregion⟩ := stationary_invariant R n hp
    have houtside := (stationary_step hp hq hzero).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, houtside, hregion.resolve_left houtside⟩
  unfold dmg damageNumber
  exact Nat.find_min' _ hbound

end Ordinary

section Zombie

private theorem cycle_step : ∀ c : Vertex, graph.Adj c (c + 1) := by decide

private theorem midpoint : ∀ c : Vertex,
    c ≠ c + 2 ∧ ¬ graph.Adj c (c + 2) ∧ graph.Adj (c + 1) (c + 2) ∧
      ∀ d, graph.Adj c d → graph.Adj d (c + 2) → d = c + 1 := by decide

private theorem forced_step {c d : Vertex} (h : (zombie graph graph_connected).legal c (c + 2) d) :
    d = c + 1 := by
  obtain ⟨hne, hnonadj, hmid, hunique⟩ := midpoint c
  have hd2 : graph.dist c (c + 2) = 2 := by
    have hlow := graph_connected.one_lt_dist_of_ne_of_not_adj hne hnonadj
    have hu := graph.dist_le (.cons (cycle_step c) (.cons hmid .nil))
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hu
    omega
  rcases h with ⟨he, _⟩ | ⟨_, hcd, hd⟩
  · exact (hne he).elim
  · rw [hd2] at hd
    exact hunique d hcd (SimpleGraph.dist_eq_one_iff_adj.mp hd)

private def runningRobber : RobberStrategy graph where
  start c := c + 2
  turn _ p _ := ⟨p.robber + 1, Or.inr (cycle_step p.robber)⟩

private def advance (c : Vertex) : ℕ → Vertex
  | 0 => c
  | n + 1 => advance c n + 1

private theorem orbit_surjective : ∀ c r : Vertex, ∃ n : Fin 15, advance c n.val + 2 = r := by
  decide

private theorem zombie_play (C : CopStrategy (zombie graph graph_connected)) (n : ℕ) :
    ∃ past, play C runningRobber n =
      some (⟨advance C.start n, advance C.start n + 2⟩, past) := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨past, hp⟩ := ih
    let c := advance C.start n
    let p : Position Vertex := ⟨c, c + 2⟩
    have hd : (C.turn past p).val = c + 1 := forced_step (C.turn past p).property
    have hne : c + 1 ≠ c + 2 := graph.ne_of_adj (midpoint c).2.2.1
    have hs := play_succ_of_survives hp (hd.trans_ne hne)
    refine ⟨p :: past, ?_⟩
    change play C runningRobber (n + 1) = some (⟨c + 1, c + 1 + 2⟩, p :: past)
    change play C runningRobber (n + 1) =
      some (⟨(C.turn past p).val, c + 2 + 1⟩, p :: past) at hs
    rwa [hd, add_right_comm c 2 1] at hs

private theorem zombie_damages_all (C : CopStrategy (zombie graph graph_connected)) :
    damaged C runningRobber = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro v
  obtain ⟨n, hn⟩ := orbit_surjective C.start v
  obtain ⟨past, hp⟩ := zombie_play C n.val
  obtain ⟨prior, hq⟩ := zombie_play C (n.val + 1)
  exact mem_damaged.mpr ⟨n.val, _, _, hp, hq, hn⟩

private theorem zombie_eq_fifteen : zdmg graph graph_connected = 15 := by
  classical
  have hle : zdmg graph graph_connected ≤ Fintype.card Vertex := by
    unfold zdmg damageNumber
    exact Nat.find_min' _ (canBound_card graph (zombie graph graph_connected) 0)
  have ⟨C, hC⟩ := canBound_of_damageNumber_le graph (zombie graph graph_connected) _ le_rfl
  have hlo := hC runningRobber
  rw [zombie_damages_all C, Finset.card_univ] at hlo
  exact le_antisymm hle hlo

end Zombie

/-- The witness has zombie damage fifteen and ordinary damage at most three. -/
theorem result : ¬ claim := by
  intro h
  have hbound := h Vertex graph graph_connected graph_clawFree
  rw [zombie_eq_fifteen] at hbound
  have hcop := ordinary_at_most_three
  omega

end D5.S3.Combinatorics.Graph.CopsAndRobbers.DavilaClawFreeRefutation
