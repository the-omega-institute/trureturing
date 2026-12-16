/- GID: D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [D5/S3/Combinatorics/Graph/Chordal/Characterization]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.claim; result=D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.result; claim=D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.claim
   digest: A connected chordal graph refutes Davila's conjectured damage bound. -/

/-
proof_shape: result: content after inlining the two-round strategy and witness.
escape_witness: none claimed for admission.
admission_basis: open-problem-resolution (#44846)
-/

import D5.S3.Combinatorics.Graph.Chordal.Characterization
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card

/-! # Davila's chordal damage conjecture

The statement uses the game and payoff in §2 of arXiv:2607.16382v1 and
the universal equality and upper bound of Conjecture 21 in §7.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation

section DamageGame

variable {V : Type*}

private def Move (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

/-- A rule specifies legal pursuer moves and supplies one at every position. -/
private structure PursuitRule (V : Type*) where
  legal : V → V → V → Prop
  total : ∀ c r, ∃ d, legal c r d

private def ordinary (G : SimpleGraph V) : PursuitRule V where
  legal c _ d := Move G c d
  total c _ := ⟨c, Or.inl rfl⟩

/-- At coincidence the capture is immediate. At distinct vertices the zombie must
take an edge that decreases the distance by one. -/
private def zombie (G : SimpleGraph V) (hG : G.Connected) : PursuitRule V where
  legal c r d :=
    (c = r ∧ d = r) ∨ (c ≠ r ∧ G.Adj c d ∧ G.dist d r = G.dist c r - 1)
  total c r := by
    by_cases h : c = r
    · exact ⟨r, Or.inl ⟨h, rfl⟩⟩
    obtain ⟨p, hp⟩ := (hG c r).exists_walk_length_eq_dist
    cases p with
    | nil => exact (h rfl).elim
    | cons e q =>
      refine ⟨_, Or.inr ⟨h, e, ?_⟩⟩
      have hq := G.dist_le q
      have ht := e.reachable.dist_triangle_left r
      have he : G.dist _ _ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr e
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega

private structure Position (V : Type*) where
  pursuer : V
  robber : V

/-- Previous round starts in reverse order, followed separately by the current
position. Consecutive positions record both moves of each completed round. -/
private structure CopStrategy (P : PursuitRule V) where
  start : V
  turn : List (Position V) → (p : Position V) → {d // P.legal p.pursuer p.robber d}

private structure RobberStrategy (G : SimpleGraph V) where
  start : V → V
  turn : List (Position V) → (p : Position V) → V → {s // Move G p.robber s}

private abbrev History (V : Type*) := Position V × List (Position V)

/-- A captured play stays terminal. A successful round appends the previous
position to the history only after the robber completes a legal move. -/
private noncomputable def play {P : PursuitRule V} {G : SimpleGraph V}
    (C : CopStrategy P) (R : RobberStrategy G) : ℕ → Option (History V)
  | 0 => some (⟨C.start, R.start C.start⟩, [])
  | n + 1 => by
    classical
    exact (play C R n).bind fun (p, past) =>
      let d := (C.turn past p).val
      if d = p.robber then none
      else some (⟨d, (R.turn past p d).val⟩, p :: past)

/-- All scored departure vertices on the play, including plays of infinite duration. -/
private noncomputable def damaged [Fintype V] {P : PursuitRule V} {G : SimpleGraph V}
    (C : CopStrategy P) (R : RobberStrategy G) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    ∃ n p q, play C R n = some p ∧ play C R (n + 1) = some q ∧ p.1.robber = v

@[simp] private theorem mem_damaged [Fintype V] {P : PursuitRule V} {G : SimpleGraph V}
    {C : CopStrategy P} {R : RobberStrategy G} {v : V} :
    v ∈ damaged C R ↔
      ∃ n p q, play C R n = some p ∧ play C R (n + 1) = some q ∧ p.1.robber = v := by
  classical
  simp [damaged]

private def CanBound [Fintype V] (G : SimpleGraph V) (P : PursuitRule V) (k : ℕ) : Prop :=
  ∃ C : CopStrategy P, ∀ R : RobberStrategy G, (damaged C R).card ≤ k

private theorem canBound_card [Fintype V] (G : SimpleGraph V) (P : PursuitRule V) (v : V) :
    CanBound G P (Fintype.card V) := by
  classical
  refine ⟨⟨v, fun _ p => ⟨(P.total p.pursuer p.robber).choose,
    (P.total p.pursuer p.robber).choose_spec⟩⟩, fun R => ?_⟩
  exact Finset.card_le_univ _

/-- The least uniform bound that a pursuer strategy can guarantee. -/
private noncomputable def damageNumber [Fintype V] (G : SimpleGraph V) (P : PursuitRule V)
    [Nonempty V] : ℕ := by
  classical
  exact Nat.find ⟨Fintype.card V, canBound_card G P (Classical.choice ‹Nonempty V›)⟩

private theorem canBound_of_damageNumber_le [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (P : PursuitRule V) (k : ℕ) (h : damageNumber G P ≤ k) : CanBound G P k := by
  classical
  let existsBound : ∃ n, CanBound G P n :=
    ⟨_, canBound_card G P (Classical.choice ‹Nonempty V›)⟩
  obtain ⟨C, hC⟩ := Nat.find_spec existsBound
  exact ⟨C, fun R => (hC R).trans h⟩

private noncomputable def dmg [Fintype V] [Nonempty V] (G : SimpleGraph V) : ℕ :=
  damageNumber G (ordinary G)

private noncomputable def zdmg [Fintype V] [Nonempty V] (G : SimpleGraph V) (hG : G.Connected) : ℕ :=
  damageNumber G (zombie G hG)

end DamageGame

section TwoRoundStrategy

variable {V : Type*} {G : SimpleGraph V}

private theorem play_succ_of_survives {P : PursuitRule V} {C : CopStrategy P}
    {R : RobberStrategy G} {n : ℕ} {p : Position V} {past : List (Position V)}
    (hs : play C R n = some (p, past)) (hc : (C.turn past p).val ≠ p.robber) :
    play C R (n + 1) =
      some (⟨(C.turn past p).val, (R.turn past p (C.turn past p).val).val⟩, p :: past) := by
  classical
  rw [play, hs]
  simp [hc]

/-- A safe initial position with a distinct and safe reply to each legal opening. -/
private def TwoRoundEscape (G : SimpleGraph V) (c x : V) : Prop :=
  ¬ Move G c x ∧ ∀ d, Move G c d →
    ∃ y, x ≠ y ∧ Move G x y ∧ ¬ Move G d y

/-- The same history-dependent robber strategy works against every legal pursuer
strategy whose moves are ordinary moves. It moves on round one and passes thereafter. -/
private theorem exists_strategy_for_two [Fintype V] (h : ∀ c, ∃ x, TwoRoundEscape G c x)
    (P : PursuitRule V) (hP : ∀ c r d, P.legal c r d → Move G c d) :
    ∃ R : RobberStrategy G, ∀ C : CopStrategy P, 2 ≤ (damaged C R).card := by
  classical
  let x (c : V) : V := (h c).choose
  have hx (c : V) : TwoRoundEscape G c (x c) := (h c).choose_spec
  let reply (c d : V) (hd : Move G c d) : V := ((hx c).2 d hd).choose
  have hr (c d : V) (hd : Move G c d) :
      x c ≠ reply c d hd ∧ Move G (x c) (reply c d hd) ∧ ¬ Move G d (reply c d hd) :=
    ((hx c).2 d hd).choose_spec
  let R : RobberStrategy G :=
    ⟨x, fun past p d =>
      if h₀ : past = [] ∧ p.robber = x p.pursuer ∧ Move G p.pursuer d then
        ⟨reply p.pursuer d h₀.2.2, Eq.mpr (congrArg (fun t => Move G t (reply p.pursuer d h₀.2.2)) h₀.2.1)
          (hr p.pursuer d h₀.2.2).2.1⟩
      else ⟨p.robber, Or.inl rfl⟩⟩
  refine ⟨R, fun C => ?_⟩
  let p : Position V := ⟨C.start, x C.start⟩
  have h₀ : play C R 0 = some (p, []) := rfl
  let d := (C.turn [] p).val
  have hd : Move G C.start d := hP _ _ _ (C.turn [] p).property
  have hdne : d ≠ p.robber := by
    intro heq
    apply (hx C.start).1
    change Move G C.start p.robber
    rw [← heq]
    exact hd
  let y := reply C.start d hd
  have hfirst : (R.turn [] p d).val = y := by
    change (if h₀ : ([] : List (Position V)) = [] ∧ p.robber = x p.pursuer ∧
        Move G p.pursuer d then _ else _ : {s // Move G p.robber s}).val = _
    rw [dite_eq_left ⟨rfl, rfl, hd⟩]
  let q : Position V := ⟨d, y⟩
  have h₁ : play C R 1 = some (q, [p]) := by
    have hs := play_succ_of_survives h₀ hdne
    change play C R 1 = some (⟨d, (R.turn [] p d).val⟩, [p]) at hs
    rw [hfirst] at hs
    exact hs
  have he : (C.turn [p] q).val ≠ q.robber := by
    intro heq
    apply (hr C.start d hd).2.2
    change Move G q.pursuer q.robber
    rw [← heq]
    exact hP _ _ _ (C.turn [p] q).property
  have h₂ := play_succ_of_survives h₁ he
  have hpMem : x C.start ∈ damaged C R := mem_damaged.mpr ⟨0, _, _, h₀, h₁, rfl⟩
  have hqMem : y ∈ damaged C R := mem_damaged.mpr ⟨1, _, _, h₁, h₂, rfl⟩
  have hsub : ({x C.start, y} : Finset V) ⊆ damaged C R := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hpMem
    · exact hqMem
  have hc := Finset.card_le_card hsub
  have hne : x C.start ≠ y := (hr C.start d hd).1
  rwa [Finset.card_pair hne] at hc

private theorem two_le_damageNumber [Fintype V] [Nonempty V] (h : ∀ c, ∃ x, TwoRoundEscape G c x)
    (P : PursuitRule V) (hP : ∀ c r d, P.legal c r d → Move G c d) :
    2 ≤ damageNumber G P := by
  obtain ⟨R, hR⟩ := exists_strategy_for_two h P hP
  obtain ⟨C, hC⟩ := canBound_of_damageNumber_le G P _ le_rfl
  exact (hR C).trans (hC R)

end TwoRoundStrategy

section GraphWitness

variable {V : Type*}

private def Dominates (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ u ∈ S, Move G u v

private def ConnectedDominates (G : SimpleGraph V) (S : Finset V) : Prop :=
  Dominates G S ∧ (G.induce (S : Set V)).Connected

private theorem exists_connectedDominates [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ k, ∃ S : Finset V, ConnectedDominates G S ∧ S.card = k := by
  classical
  refine ⟨Fintype.card V, Finset.univ, ⟨fun v => ⟨v, Finset.mem_univ _, Or.inl rfl⟩, ?_⟩,
    Finset.card_univ⟩
  rw [Finset.coe_univ]
  exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG

private noncomputable def gammaC [Fintype V] (G : SimpleGraph V) (hG : G.Connected) : ℕ := by
  classical
  exact Nat.find (exists_connectedDominates hG)

private abbrev Vertex := Fin 12

/-- The base triangle is 9, 10, 11. Vertices 0–5 are the y,z pairs in cyclic
edge order. Vertices 6–8 are the corresponding x vertices. -/
private def edges : Finset (Sym2 Vertex) :=
  {s(9, 10), s(10, 11), s(11, 9),
   s(9, 6), s(10, 6), s(9, 0), s(6, 0), s(10, 1), s(6, 1),
   s(10, 7), s(11, 7), s(10, 2), s(7, 2), s(11, 3), s(7, 3),
   s(11, 8), s(9, 8), s(11, 4), s(8, 4), s(9, 5), s(8, 5)}

private def graph : SimpleGraph Vertex := SimpleGraph.fromEdgeSet (edges : Set (Sym2 Vertex))

private instance graphDecidableAdj : DecidableRel graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromEdgeSet (edges : Set (Sym2 Vertex))).Adj)

private def core : Finset Vertex := {9, 10, 11}

private def x (i : Fin 3) : Vertex := ⟨i.val + 6, by omega⟩
private def y (i : Fin 3) : Vertex := ⟨2 * i.val, by omega⟩
private def z (i : Fin 3) : Vertex := ⟨2 * i.val + 1, by omega⟩

private theorem coreCover : ∀ v : Vertex, ∃ u : Vertex, u ∈ core ∧ Move graph u v := by
  let (u v : Vertex) : Decidable (Move graph u v) :=
    inferInstanceAs (Decidable (u = v ∨ graph.Adj u v))
  decide

private theorem coreClique : ∀ u v : Vertex, u ∈ core → v ∈ core → u ≠ v → graph.Adj u v := by
  decide

private theorem reachable_of_move {u v : Vertex} (h : Move graph u v) : graph.Reachable u v :=
  h.elim (fun h => h ▸ SimpleGraph.Reachable.refl u) SimpleGraph.Adj.reachable

private theorem graph_connected : graph.Connected := by
  have fromCore (v : Vertex) : graph.Reachable 9 v := by
    obtain ⟨u, hu, huv⟩ := coreCover v
    by_cases he : (9 : Vertex) = u
    · subst u
      exact reachable_of_move huv
    · exact (coreClique 9 u (by decide) hu he).reachable.trans (reachable_of_move huv)
  exact { preconnected := fun u v => (fromCore u).symm.trans (fromCore v)
          nonempty := ⟨9⟩ }

private theorem core_connectedDominates : ConnectedDominates graph core := by
  refine ⟨coreCover, { preconnected := ?_, nonempty := ⟨⟨9, by decide⟩⟩ }⟩
  intro u v
  by_cases h : u = v
  · exact h ▸ SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable (coreClique _ _ u.property v.property
      (fun e => h (Subtype.ext e)))

private theorem disjoint_y : ∀ u : Vertex, ∀ i j : Fin 3, i ≠ j →
    Move graph u (y i) → ¬ Move graph u (y j) := by
  let (u v : Vertex) : Decidable (Move graph u v) :=
    inferInstanceAs (Decidable (u = v ∨ graph.Adj u v))
  decide

private theorem domination_lower {S : Finset Vertex} (h : Dominates graph S) : 3 ≤ S.card := by
  classical
  let f (i : Fin 3) : S := ⟨(h (y i)).choose, (h (y i)).choose_spec.1⟩
  have hf (i : Fin 3) : Move graph (f i).val (y i) := (h (y i)).choose_spec.2
  have hInj : Function.Injective f := by
    intro i j e
    by_contra hn
    exact disjoint_y (f i).val i j hn (hf i) (e.symm ▸ hf j)
  simpa using Fintype.card_le_of_injective f hInj

private theorem gammaC_eq_three : gammaC graph graph_connected = 3 := by
  classical
  unfold gammaC
  apply Nat.le_antisymm
  · exact Nat.find_min' _ ⟨core, core_connectedDominates, by decide⟩
  · obtain ⟨S, hS, hcard⟩ := Nat.find_spec (exists_connectedDominates graph_connected)
    rw [← hcard]
    exact domination_lower hS.1

private theorem elimination_order : graph.IsPEO Fin.val := by
  refine ⟨Fin.val_injective, fun v u hu w hw hn => ?_⟩
  have h : ∀ v u w : Vertex, v.val < u.val → graph.Adj v u →
      v.val < w.val → graph.Adj v w → u ≠ w → graph.Adj u w := by decide
  exact h v u w hu.1 hu.2 hw.1 hw.2 hn

private theorem graph_chordal : graph.IsChordal :=
  elimination_order.isChordal

private theorem safe_x : ∀ c : Vertex, ∃ i : Fin 3, ¬ Move graph c (x i) := by
  let (u v : Vertex) : Decidable (Move graph u v) :=
    inferInstanceAs (Decidable (u = v ∨ graph.Adj u v))
  decide

private theorem gadget_exits : ∀ i : Fin 3,
    (x i ≠ y i ∧ graph.Adj (x i) (y i)) ∧ (x i ≠ z i ∧ graph.Adj (x i) (z i)) := by
  decide

private theorem only_x_blocks_both : ∀ i : Fin 3, ∀ d : Vertex,
    Move graph d (y i) → Move graph d (z i) → d = x i := by
  let (u v : Vertex) : Decidable (Move graph u v) :=
    inferInstanceAs (Decidable (u = v ∨ graph.Adj u v))
  decide

private theorem graph_escape : ∀ c, ∃ r, ¬ Move graph c r ∧ ∀ d, Move graph c d →
    ∃ y, r ≠ y ∧ Move graph r y ∧ ¬ Move graph d y := by
  intro c
  obtain ⟨i, hi⟩ := safe_x c
  refine ⟨x i, hi, fun d hd => ?_⟩
  classical
  by_cases hy : Move graph d (y i)
  · refine ⟨z i, (gadget_exits i).2.1, Or.inr (gadget_exits i).2.2, fun hz => ?_⟩
    exact hi ((only_x_blocks_both i d hy hz) ▸ hd)
  · exact ⟨y i, (gadget_exits i).1.1, Or.inr (gadget_exits i).1.2, hy⟩

end GraphWitness

/-- The universal equality and upper bound in Davila's Conjecture 21. -/
def claim : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (hG : G.Connected),
    G.IsChordal → dmg G = zdmg G hG ∧ zdmg G hG ≤ gammaC G hG / 2

/-- The twelve-vertex witness forces at least two damaged vertices and has connected
domination number three, so the conjectured conjunction fails. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨he, hb⟩ := h Vertex graph graph_connected graph_chordal
  have hbound : dmg graph ≤ gammaC graph graph_connected / 2 := he ▸ hb
  rw [gammaC_eq_three] at hbound
  have htwo : 2 ≤ dmg graph :=
    two_le_damageNumber graph_escape (ordinary graph) (fun _ _ _ hmove => hmove)
  change dmg graph ≤ 1 at hbound
  omega

end D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation
