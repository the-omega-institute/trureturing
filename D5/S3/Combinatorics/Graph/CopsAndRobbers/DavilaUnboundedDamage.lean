/- GID: D5/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CopsAndRobbers/DavilaUnboundedDamage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The order-5(B+2) claw-free cyclic witnesses have full zombie damage and ordinary damage between one and three. -/

/-
proof_shape: result: content through the uniform midpoint and damage bounds.
escape_witness: unique_midpoint forces the successor orbit used by zombie_eq_order.
  stationary_scores_in_start_region and move_preserves_block give ordinary_at_most_three.
admission_basis: escape-witness (#44917)
-/

import D5.S3.Combinatorics.Graph.CopsAndRobbers.DavilaClawFreeRefutation
import Mathlib.Algebra.Group.Fin.Basic

/-! # Cyclic witnesses for unbounded damage ratios

We use the damage rules of §2 of [arXiv:2607.16382v1](https://arxiv.org/html/2607.16382v1#Thmtheorem23).
The witness is a cycle of order divisible by five with extra edges joining
the vertices of residues zero and four into a clique.
Its damage bounds give an alternative proof of the unboundedness established
by Chen's Theorem 8 and Section 5 ([DOI](https://doi.org/10.5281/zenodo.25218172)).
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

private theorem safe_two_steps (u : Vertex k) : ¬ Move (graph k) u (u + 2) := by
  rintro (he | ha)
  · have hne : (0 : Vertex k).val ≠ (2 : Vertex k).val := by
      change 0 ≠ 2
      decide
    exact shift_ne hne u (by simpa only [add_zero] using he)
  · exact two_steps_not_adjacent u ha

private theorem move_preserves_block {u v : Vertex k} (hu : ¬ core u) (hv : ¬ core v)
    (h : Move (graph k) u v) : u.val / 5 = v.val / 5 := by
  have forward (a : Vertex k) (ha : ¬ core a) : a.val / 5 = (a + 1).val / 5 := by
    have hlt := a.isLt
    unfold core at ha
    have hnowrap : a.val + (1 : Vertex k).val < 5 * k + 10 := by
      change a.val + 1 < 5 * k + 10
      omega
    rw [Fin.val_add_eq_of_add_lt hnowrap]
    change a.val / 5 = (a.val + 1) / 5
    omega
  rcases h with rfl | hadj
  · rfl
  · rcases cycle_adj_iff.mp (hadj.resolve_right (fun hcore => hu hcore.2.1)) with h | h
    · rw [h]
      exact forward u hu
    · rw [h]
      exact (forward v hv).symm

end Graph

section Strategies

variable {V A : Type*} [Fintype V] {G : SimpleGraph V}

/-- A cop that captures when possible and otherwise waits confines all scored
departures to the robber's starting region, provided that legal moves between
safe vertices preserve the region. -/
private theorem stationary_scores_in_start_region (c : V) (region : V → A)
    (preserves : ∀ u v, ¬ Move G c u → ¬ Move G c v → Move G u v → region u = region v) :
    ∃ C : CopStrategy (ordinary G), ∀ R : RobberStrategy G, ∀ v ∈ damaged C R,
      ¬ Move G c v ∧ region v = region (R.start c) := by
  classical
  let C : CopStrategy (ordinary G) :=
    ⟨c, fun _ p =>
      if h : Move G p.pursuer p.robber then ⟨p.robber, h⟩
      else ⟨p.pursuer, Or.inl rfl⟩⟩
  have step (R : RobberStrategy G) {n : ℕ} {p q : Position V} {past prior : List (Position V)}
      (hp : play C R n = some (p, past)) (hq : play C R (n + 1) = some (q, prior))
      (hc : p.pursuer = c) :
      ¬ Move G c p.robber ∧ q.pursuer = c ∧ Move G p.robber q.robber := by
    by_cases h : Move G p.pursuer p.robber
    · simp [play, hp, C, h] at hq
    · have hs : (C.turn past p).val ≠ p.robber := by
        simpa [C, h] using (fun he : p.pursuer = p.robber => h (Or.inl he))
      have he := congrArg Prod.fst (Option.some.inj ((play_succ_of_survives hp hs).symm.trans hq))
      cases he
      refine ⟨hc ▸ h, ?_, (R.turn past p (C.turn past p).val).property⟩
      simpa [C, h] using hc
  have track (R : RobberStrategy G) (n : ℕ) {p : Position V} {past : List (Position V)}
      (hp : play C R n = some (p, past)) :
      p.pursuer = c ∧ (¬ Move G c p.robber → region p.robber = region (R.start c)) := by
    induction n generalizing p past with
    | zero =>
      cases (congrArg Prod.fst (Option.some.inj hp))
      exact ⟨rfl, fun _ => rfl⟩
    | succ n ih =>
      cases hprev : play C R n with
      | none => simp [play, hprev] at hp
      | some prev =>
        obtain ⟨q, prior⟩ := prev
        obtain ⟨hc, hregion⟩ := ih hprev
        obtain ⟨hsource, hpursuer, hmove⟩ := step R hprev hp hc
        exact ⟨hpursuer, fun htarget =>
          (preserves q.robber p.robber hsource htarget hmove).symm.trans (hregion hsource)⟩
  refine ⟨C, fun R v hv => ?_⟩
  obtain ⟨n, ⟨p, past⟩, ⟨q, prior⟩, hp, hq, rfl⟩ := mem_damaged.mp hv
  obtain ⟨hc, hregion⟩ := track R n hp
  have hsafe := (step R hp hq hc).1
  exact ⟨hsafe, hregion hsafe⟩

omit [Fintype V] in
/-- At distance two a zombie must take the unique common neighbor. -/
private theorem zombie_forced_through_midpoint {hG : G.Connected} {c r w d : V}
    (gap : ¬ Move G c r) (hc : G.Adj c w) (hr : G.Adj w r)
    (unique : ∀ v, G.Adj c v → G.Adj v r → v = w)
    (legal : (zombie G hG).legal c r d) : d = w := by
  have he : G.edist c r = 2 :=
    (G.edist_eq_two_iff).mpr ⟨fun h => gap (Or.inl h), fun h => gap (Or.inr h),
      ⟨w, (G.mem_commonNeighbors).mpr ⟨hc, hr.symm⟩⟩⟩
  have hd2 : G.dist c r = 2 := by simp [SimpleGraph.dist, he]
  rcases legal with ⟨h, _⟩ | ⟨_, hcd, hdr⟩
  · exact (gap (Or.inl h)).elim
  · rw [hd2] at hdr
    exact unique d hcd (SimpleGraph.dist_eq_one_iff_adj.mp hdr)

/-- A successor rule forcing the pursuer to remain two steps behind a robber
with a spanning orbit lets the robber score every vertex. -/
private theorem full_damage_of_forced_successor [Nonempty V] (P : PursuitRule V) (step : V → V)
    (edge : ∀ u, G.Adj u (step u))
    (forced : ∀ {c d}, P.legal c (step (step c)) d → d = step c)
    (spans : ∀ c v, ∃ n : ℕ, step (step ((step^[n]) c)) = v) :
    damageNumber G P = Fintype.card V := by
  classical
  let R : RobberStrategy G :=
    ⟨fun c => step (step c), fun _ p _ => ⟨step p.robber, Or.inr (edge _)⟩⟩
  have track (C : CopStrategy P) (n : ℕ) :
      ∃ past, play C R n =
        some (⟨(step^[n]) C.start, step (step ((step^[n]) C.start))⟩, past) := by
    induction n with
    | zero => exact ⟨[], rfl⟩
    | succ n ih =>
      obtain ⟨past, hp⟩ := ih
      let c := (step^[n]) C.start
      let p : Position V := ⟨c, step (step c)⟩
      have hd : (C.turn past p).val = step c := forced (C.turn past p).property
      have hs := play_succ_of_survives hp (hd.trans_ne (edge (step c)).ne)
      refine ⟨p :: past, ?_⟩
      rw [Function.iterate_succ_apply']
      change play C R (n + 1) = some (⟨step c, step (step (step c))⟩, p :: past)
      change play C R (n + 1) =
        some (⟨(C.turn past p).val, step (step (step c))⟩, p :: past) at hs
      rwa [hd] at hs
  obtain ⟨C, hC⟩ := canBound_of_damageNumber_le G P _ le_rfl
  have hall : damaged C R = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    obtain ⟨n, hn⟩ := spans C.start v
    obtain ⟨past, hp⟩ := track C n
    obtain ⟨prior, hq⟩ := track C (n + 1)
    exact mem_damaged.mpr ⟨n, _, _, hp, hq, hn⟩
  apply le_antisymm
  · unfold damageNumber
    exact Nat.find_min' _ (canBound_card G P C.start)
  · simpa only [hall, Finset.card_univ] using hC R

end Strategies

section Damage

variable {k : ℕ}

private theorem ordinary_at_most_three (k : ℕ) : dmg (graph k) ≤ 3 := by
  classical
  have outside_core_of_safe {v : Vertex k} (h : ¬ Move (graph k) 0 v) : ¬ core v := by
    intro hv
    apply h
    by_cases he : (0 : Vertex k) = v
    · exact Or.inl he
    · exact Or.inr (Or.inr ⟨he, Or.inl rfl, hv⟩)
  obtain ⟨C, hC⟩ := stationary_scores_in_start_region (G := graph k) 0
    (fun v => v.val / 5) (fun _ _ hu hv => move_preserves_block (outside_core_of_safe hu) (outside_core_of_safe hv))
  have hbound : CanBound (graph k) (ordinary (graph k)) 3 := by
    refine ⟨C, fun R => ?_⟩
    have hcard : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
    rw [← hcard]
    apply Finset.card_le_card_of_injOn (fun v : Vertex k => v.val % 5)
    · intro v hv
      have hout := outside_core_of_safe (hC R v hv).1
      unfold core at hout
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      omega
    · intro u hu v hv hresidue
      have hblock := (hC R u hu).2.trans (hC R v hv).2.symm
      apply Fin.ext
      change u.val % 5 = v.val % 5 at hresidue
      omega
  unfold dmg damageNumber
  exact Nat.find_min' _ hbound

private theorem ordinary_positive (k : ℕ) : 0 < dmg (graph k) := by
  obtain ⟨C, hC⟩ := canBound_of_damageNumber_le (graph k) (ordinary (graph k)) _ le_rfl
  let R : RobberStrategy (graph k) :=
    ⟨fun c => c + 2, fun _ p _ => ⟨p.robber, Or.inl rfl⟩⟩
  let p : Position (Vertex k) := ⟨C.start, C.start + 2⟩
  have h₀ : play C R 0 = some (p, []) := rfl
  have hs : (C.turn [] p).val ≠ p.robber := by
    intro he
    have hmove : Move (graph k) p.pursuer (C.turn [] p).val := (C.turn [] p).property
    rw [he] at hmove
    exact safe_two_steps C.start hmove
  have h₁ := play_succ_of_survives h₀ hs
  have hm : p.robber ∈ damaged C R := mem_damaged.mpr ⟨0, _, _, h₀, h₁, rfl⟩
  exact (Finset.card_pos.mpr ⟨p.robber, hm⟩).trans_le (hC R)

private theorem forced_step {c d : Vertex k} (h : (zombie (graph k) (connected k)).legal c (c + 2) d) :
    d = c + 1 := by
  have hmid : (graph k).Adj (c + 1) (c + 2) := by
    change (graph k).Adj (c + 1) (c + (1 + 1))
    rw [← add_assoc]
    exact cycle_edge (c + 1)
  exact zombie_forced_through_midpoint (safe_two_steps c) (cycle_edge c) hmid
    (fun _ => unique_midpoint) h

open Fin.NatCast in
private theorem orbit_add (c : Vertex k) (n : ℕ) :
    ((fun v : Vertex k => v + 1)^[n]) c = c + (n : Vertex k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ, ← add_assoc]

open Fin.NatCast in
private theorem zombie_eq_order (k : ℕ) : zdmg (graph k) (connected k) = 5 * k + 10 := by
  refine Eq.trans ?_ (Fintype.card_fin (5 * k + 10))
  apply full_damage_of_forced_successor _ (fun v => v + 1) cycle_edge
  · intro c d h
    change (zombie (graph k) (connected k)).legal c ((c + 1) + 1) d at h
    rw [add_assoc] at h
    exact forced_step h
  · intro c v
    let offset := v - (c + 2)
    have hc : (offset.val : Vertex k) = offset :=
      Fin.ext (Nat.mod_eq_of_lt offset.isLt)
    refine ⟨offset.val, ?_⟩
    rw [orbit_add, hc]
    calc
      ((c + offset) + 1) + 1 = offset + (c + 2) := by
        rw [add_comm c offset, add_assoc, add_assoc]
        rfl
      _ = v := sub_add_cancel v (c + 2)

end Damage

/-- For each multiplier `B`, the cyclic witness has order `5 * (B + 2)`,
full zombie damage, and ordinary damage between one and three. Its zombie
damage strictly exceeds `B` times its ordinary damage. -/
theorem result (B : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (hG : G.Connected),
      ClawFree G ∧ 0 < dmg G ∧ B * dmg G < zdmg G hG ∧
        dmg G ≤ 3 ∧ zdmg G hG = n + 1 ∧ n + 1 = 5 * (B + 2) := by
  have hOrd := ordinary_at_most_three B
  refine ⟨5 * B + 9, graph B, connected B, claw_free B, ordinary_positive B, ?_,
    hOrd, zombie_eq_order B, by omega⟩
  rw [zombie_eq_order B]
  calc
    B * dmg (graph B) ≤ B * 3 := Nat.mul_le_mul_left B hOrd
    _ < 5 * B + 10 := by omega

end D5.S3.Combinatorics.Graph.CopsAndRobbers.DavilaUnboundedDamage
