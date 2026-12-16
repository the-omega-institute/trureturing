/- GID: D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   digest: Finite connected claw-free graphs have unbounded zombie-to-ordinary damage ratios. -/

import D5.S3.Combinatorics.Graph.CopsAndRobbers.DavilaClawFreeRefutation
import Mathlib.Algebra.Group.Fin.Basic

/-! # Davila's Problem 23

We use the damage rules of §2 of [arXiv:2607.16382v1](https://arxiv.org/html/2607.16382v1#Thmtheorem23).
The witness is a cycle of order divisible by five with extra edges joining
the vertices of residues zero and four into a clique.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.CopsAndRobbers.DavilaUnboundedDamage

open D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation
open DavilaClawFreeRefutation (ClawFree)

private abbrev Vertex (k : ℕ) := Fin (5 * k + 10)

section Graph

variable {k : ℕ}

private def core (v : Vertex k) : Prop := v.val % 5 = 0 ∨ v.val % 5 = 4

private def graph (k : ℕ) : SimpleGraph (Vertex k) where
  Adj u v := (SimpleGraph.cycleGraph _).Adj u v ∨ (u ≠ v ∧ core u ∧ core v)
  symm.symm _ _ h := h.elim (fun hcycle => Or.inl hcycle.symm)
    (fun ⟨hne, hu, hv⟩ => Or.inr ⟨hne.symm, hv, hu⟩)
  loopless.irrefl _ h := h.elim (fun hcycle => hcycle.ne rfl) (fun hcore => hcore.1 rfl)

private theorem connected (k : ℕ) : (graph k).Connected :=
  SimpleGraph.connected_cycleGraph_add_one.mono (fun _ _ h => Or.inl h)

private theorem cycle_adj_iff {u v : Vertex k} :
    (SimpleGraph.cycleGraph _).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  rw [SimpleGraph.cycleGraph_adj, or_comm]
  simp only [sub_eq_iff_eq_add, add_comm (1 : Vertex k)]

private theorem cycle_edge (v : Vertex k) : (graph k).Adj v (v + 1) :=
  Or.inl (cycle_adj_iff.mpr (Or.inl rfl))

private theorem residue_add (u d : Vertex k) :
    (u + d).val % 5 = (u.val % 5 + d.val) % 5 := by
  rw [Fin.val_add, Nat.mod_mod_of_dvd _ (show 5 ∣ 5 * k + 10 from ⟨k + 2, by omega⟩),
    Nat.mod_add_mod]

private theorem residue_succ (u : Vertex k) :
    (u + 1).val % 5 = (u.val % 5 + 1) % 5 :=
  residue_add u 1

private theorem core_separated (u d : Vertex k) (hd : d.val = 2 ∨ d.val = 3) :
    core u → ¬ core (u + d) := by
  unfold core
  rw [residue_add]
  omega

/-- At a core vertex, the residue decides which of the two cycle neighbors
can lie outside the core. -/
private theorem outside_neighbor_unique {o a b : Vertex k} (ho : core o)
    (ha : ¬ core a) (hb : ¬ core b) (hoa : (graph k).Adj o a) (hob : (graph k).Adj o b) :
    a = b := by
  have orientation (v : Vertex k) (hv : ¬ core v) (hov : (graph k).Adj o v) :
      (o.val % 5 = 0 ∧ v = o + 1) ∨ (o.val % 5 = 4 ∧ o = v + 1) := by
    rcases cycle_adj_iff.mp (hov.resolve_right (fun h => hv h.2.2)) with h | h
    · refine Or.inl ⟨?_, h⟩
      rw [h] at hv
      unfold core at ho hv
      rw [residue_succ] at hv
      omega
    · refine Or.inr ⟨?_, h⟩
      have hr := congrArg (fun w : Vertex k => w.val % 5) h
      change o.val % 5 = (v + 1).val % 5 at hr
      rw [residue_succ] at hr
      unfold core at ho hv
      omega
  rcases orientation a ha hoa with ⟨ha₀, ha'⟩ | ⟨ha₄, ha'⟩
  · rcases orientation b hb hob with ⟨_, hb'⟩ | ⟨hb₄, _⟩
    · exact ha'.trans hb'.symm
    · omega
  · rcases orientation b hb hob with ⟨hb₀, _⟩ | ⟨_, hb'⟩
    · omega
    · exact add_right_cancel (ha'.symm.trans hb')

private theorem claw_free (k : ℕ) : ClawFree (graph k) := by
  intro o a b c hoa hob hoc hab hac hbc
  classical
  by_cases ho : core o
  · -- Two distinct leaves cannot both lie outside the core.
    have at_least_one (u v : Vertex k) (huv : u ≠ v)
        (hu : (graph k).Adj o u) (hv : (graph k).Adj o v) : core u ∨ core v := by
      by_contra h
      push Not at h
      exact huv (outside_neighbor_unique ho h.1 h.2 hu hv)
    by_cases ha : core a
    · rcases at_least_one b c hbc hob hoc with hb | hc
      · exact Or.inl (Or.inr ⟨hab, ha, hb⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨hac, ha, hc⟩))
    · have hb := (at_least_one a b hab hoa hob).resolve_left ha
      have hc := (at_least_one a c hac hoa hoc).resolve_left ha
      exact Or.inr (Or.inr (Or.inr ⟨hbc, hb, hc⟩))
  · have cycle (v : Vertex k) (h : (graph k).Adj o v) : v = o + 1 ∨ o = v + 1 :=
      cycle_adj_iff.mp (h.resolve_right (fun hcore => ho hcore.2.1))
    rcases cycle a hoa with ha | ha
    · have hb := (cycle b hob).resolve_left (fun h => hab (ha.trans h.symm))
      have hc := (cycle c hoc).resolve_left (fun h => hac (ha.trans h.symm))
      exact (hbc (add_right_cancel (hb.symm.trans hc))).elim
    · have hb := (cycle b hob).resolve_right (fun h => hab (add_right_cancel (ha.symm.trans h)))
      have hc := (cycle c hoc).resolve_right (fun h => hac (add_right_cancel (ha.symm.trans h)))
      exact (hbc (hb.trans hc.symm)).elim

private theorem shift_ne {a b : Vertex k} (h : a.val ≠ b.val) (u : Vertex k) :
    u + a ≠ u + b :=
  fun he => h (congrArg Fin.val (add_left_cancel he))

private theorem cycle_no_shortcut (u d : Vertex k) (hd : d.val = 2 ∨ d.val = 3) :
    ¬ (SimpleGraph.cycleGraph _).Adj u (u + d) := by
  intro h
  rcases cycle_adj_iff.mp h with h | h
  · exact shift_ne (by change d.val ≠ 1; omega) u h
  · have he : u + 0 = u + (d + 1) := by simpa only [add_zero, add_assoc] using h
    apply shift_ne (u := u) _ he
    rw [Fin.val_add]
    change 0 ≠ (d.val + 1) % (5 * k + 10)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem two_steps_not_adjacent (u : Vertex k) : ¬ (graph k).Adj u (u + 2) := by
  intro h
  rcases h with hcycle | ⟨_, hu, hv⟩
  · exact cycle_no_shortcut u 2 (Or.inl rfl) hcycle
  · exact core_separated u 2 (Or.inl rfl) hu hv

private theorem unique_midpoint {u v : Vertex k} (huv : (graph k).Adj u v)
    (hvr : (graph k).Adj v (u + 2)) : v = u + 1 := by
  have second_cycle (h : (SimpleGraph.cycleGraph _).Adj v (u + 2)) :
      v = u + 1 ∨ v = u + 3 := by
    rcases cycle_adj_iff.mp h with h | h
    · exact Or.inl (add_right_cancel (h.symm.trans (show u + 2 = (u + 1) + 1 from
        (add_assoc u 1 1).symm)))
    · exact Or.inr (h.trans (add_assoc u 2 1))
  rcases huv with huv | ⟨_, hu, hv⟩
  · rcases cycle_adj_iff.mp huv with h | h
    · exact h
    · have hr : u + 2 = v + 3 := by rw [h, add_assoc]; rfl
      rw [hr] at hvr
      rcases hvr with hcycle | ⟨_, hv, hr'⟩
      · exact (cycle_no_shortcut v 3 (Or.inr rfl) hcycle).elim
      · exact (core_separated v 3 (Or.inr rfl) hv hr').elim
  · rcases hvr with hvr | ⟨_, _, hr⟩
    · rcases second_cycle hvr with he | he
      · exact he
      · exact (core_separated u 3 (Or.inr rfl) hu (he ▸ hv)).elim
    · exact (core_separated u 2 (Or.inl rfl) hu hr).elim

end Graph

end D5.S3.Combinatorics.Graph.CopsAndRobbers.DavilaUnboundedDamage
