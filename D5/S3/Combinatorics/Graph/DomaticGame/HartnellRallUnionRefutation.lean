/- GID: D5/S3/Combinatorics/Graph/DomaticGame/HartnellRallUnionRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/DomaticGame/HartnellRallUnionRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Sum, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/DomaticGame/HartnellRallUnionRefutation.claim; result=D5/S3/Combinatorics/Graph/DomaticGame/HartnellRallUnionRefutation.result; claim=D5/S3/Combinatorics/Graph/DomaticGame/HartnellRallUnionRefutation.claim
   digest: Four ordered domatic game numbers determine neither starter's value on the disjoint union. -/

import D5.S3.Combinatorics.Graph.DomaticGame.EnglishSwanDomatic
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option autoImplicit false
set_option maxRecDepth 4096

namespace HartnellRallUnion

open D5.S3.Combinatorics.Graph.DomaticGame.EnglishSwanDomatic
open D5.S3.Combinatorics.Graph.BalancedDoubleStars.ChuetSplitDomatic (IsDomatic)

section Certificate

variable {V C : Type} [DecidableEq V] [DecidableEq C]
variable (vertices : List V) (colors : List C) (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Boolean backward induction over every legal vertex and palette color. -/
private def minimax : ℕ → Player → Board V C → Bool :=
  Nat.rec
    (fun _ p => vertices.all fun x =>
      colors.all fun c => vertices.any fun y =>
        decide (y = x ∨ G.Adj x y) && decide (p y = some c))
    (fun _ previous turn p =>
      match turn with
      | .alice => vertices.any fun v =>
          (p v).isNone && colors.any fun c => previous .bob (place p v c)
      | .bob => vertices.all fun v =>
          (p v).isSome || colors.all fun c => previous .alice (place p v c))

/-- Exhaustive lists make the computation equivalent to the imported game. -/
private theorem minimax_spec (hv : ∀ v, v ∈ vertices) (hc : ∀ c, c ∈ colors)
    (n : ℕ) (turn : Player) (p : Board V C) :
    minimax vertices colors G n turn p = true ↔ WinsIn G n turn p := by
  induction n generalizing turn p with
  | zero =>
    simp [minimax, WinsIn, Covered, List.all_eq_true, List.any_eq_true, hv, hc]
  | succ n ih =>
    cases turn with
    | alice =>
      change (vertices.any fun v => (p v).isNone && colors.any
        (fun c => minimax vertices colors G n .bob (place p v c))) = true ↔ _
      simp [WinsIn, List.any_eq_true, hv, hc, ih]
    | bob =>
      change (vertices.all fun v => (p v).isSome || colors.all
        (fun c => minimax vertices colors G n .alice (place p v c))) = true ↔ _
      simp only [WinsIn, List.all_eq_true, Bool.or_eq_true, ih]
      constructor
      · intro h v hv' c
        exact ((h v (hv v)).resolve_left (by simp [hv'])) c (hc c)
      · intro h v _
        cases hv' : p v with
        | none => exact Or.inr fun c _ => h v hv' c
        | some c => exact Or.inl (by simp)

end Certificate

section Pairing

variable {V C : Type} [DecidableEq V] [Fintype V]
variable {G : SimpleGraph V} {mate : V → V} {reply : C → C}

private def Paired (mate : V → V) (reply : C → C) (p : Board V C) : Prop :=
  (∀ v, p v = none → mate v ≠ v ∧ p (mate v) = none) ∧
  (∀ v c, mate v ≠ v → p v = some c → p (mate v) = some (reply c))

omit [Fintype V] in
private theorem paired_update (hm : Function.Involutive mate) (hr : Function.Involutive reply)
    {p : Board V C} (hp : Paired mate reply p) {v : V} (hv : p v = none) (c : C) :
    Paired mate reply (place (place p v c) (mate v) (reply c)) := by
  obtain ⟨hne, hempty⟩ := hp.1 v hv
  have hf {w : V} (h₁ : w ≠ v) (h₂ : w ≠ mate v) : mate w ≠ v ∧ mate w ≠ mate v := by
    constructor
    · intro h
      exact h₂ (by rw [← h, hm w])
    · exact fun h => h₁ (hm.injective h)
  constructor
  · intro w hw
    have h₁ : w ≠ v := by
      rintro rfl
      simp [Ne.symm hne] at hw
    have h₂ : w ≠ mate v := by
      rintro rfl
      simp at hw
    obtain ⟨a, b⟩ := hf h₁ h₂
    have hw' : p w = none := by simpa [h₁, h₂] using hw
    simpa [a, b] using hp.1 w hw'
  · intro w d hmw hw
    by_cases h₁ : w = v
    · subst w
      simp [Ne.symm hne] at hw
      subst d
      simp
    by_cases h₂ : w = mate v
    · subst w
      simp at hw
      subst d
      simp [hm v, Ne.symm hne, hr c]
    obtain ⟨a, b⟩ := hf h₁ h₂
    have hw' : p w = some d := by simpa [h₁, h₂] using hw
    simpa [a, b] using hp.2 w d hmw hw'

omit [DecidableEq V] in
private theorem paired_at_end {p : Board V C} (h : (uncolored p).card = 0) :
    ∀ v, p v ≠ none := by
  intro v hv
  have := Finset.card_pos.mpr ⟨v, mem_uncolored.mpr hv⟩
  omega

/-- When the next player moves first in each pair, the responder can enforce
the pairing invariant to the end of the game. -/
private theorem paired_win (hm : Function.Involutive mate) (hr : Function.Involutive reply)
    (finish : ∀ p, Paired mate reply p → (∀ v, p v ≠ none) → Covered G p)
    (n : ℕ) (p : Board V C) (hn : (uncolored p).card = 2 * n)
    (hp : Paired mate reply p) : WinsIn G (2 * n) .bob p := by
  induction n generalizing p with
  | zero => exact finish p hp (paired_at_end hn)
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    intro v hv c
    obtain ⟨hne, hempty⟩ := hp.1 v hv
    have hnext : place p v c (mate v) = none := by simpa [hne] using hempty
    refine ⟨mate v, hnext, reply c, ih _ ?_ (paired_update hm hr hp hv c)⟩
    have h₁ := uncolored_place_card hv c
    have h₂ := uncolored_place_card hnext (reply c)
    omega

private theorem paired_loss (hm : Function.Involutive mate) (hr : Function.Involutive reply)
    (finish : ∀ p, Paired mate reply p → ¬ Covered G p)
    (n : ℕ) (p : Board V C) (hn : (uncolored p).card = 2 * n)
    (hp : Paired mate reply p) : ¬ WinsIn G (2 * n) .alice p := by
  induction n generalizing p with
  | zero => exact finish p hp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    rintro ⟨v, hv, c, h⟩
    obtain ⟨hne, hempty⟩ := hp.1 v hv
    have hnext : place p v c (mate v) = none := by simpa [hne] using hempty
    refine ih _ ?_ (paired_update hm hr hp hv c) (h (mate v) hnext (reply c))
    have h₁ := uncolored_place_card hv c
    have h₂ := uncolored_place_card hnext (reply c)
    omega

omit [DecidableEq V] [Fintype V] in
private theorem paired_empty (hne : ∀ v, mate v ≠ v) :
    Paired mate reply empty :=
  ⟨fun v _ => ⟨hne v, rfl⟩, by simp [empty]⟩

end Pairing

section ExactValues

variable {V : Type} [DecidableEq V] [Fintype V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def closedNeighborhood (x : V) : Finset V :=
  Finset.univ.filter (fun y => y = x ∨ G.Adj x y)

omit [DecidableRel G.Adj] in
private theorem domaticGameNumber_le_card (turn : Player) :
    domaticGameNumber G turn ≤ Fintype.card V := by
  obtain ⟨hk, hw⟩ := domaticGameNumber_wins G turn
  exact palette_le_card G hk hw

/-- The closed-neighborhood bound holds for every winning palette. -/
private theorem domatic_le_neighborhood (turn : Player) (x : V) :
    domaticGameNumber G turn ≤ (closedNeighborhood G x).card := by
  obtain ⟨hp, hw⟩ := domaticGameNumber_wins G turn
  let fallback : Fin (domaticGameNumber G turn) := ⟨0, hp⟩
  obtain ⟨p, _, hcov⟩ := exists_covered_full_of_wins G fallback hw
  have hdom : IsDomatic G (fun v => (p v).getD fallback) := by
    intro v c
    obtain ⟨w, hw, hc⟩ := hcov v c
    exact ⟨w, by simpa only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] using hw,
      by simp [hc]⟩
  have hclosed : closedNeighborhood G x = insert x (G.neighborFinset x) := by
    ext y
    simp [closedNeighborhood]
  rw [hclosed]
  exact card_palette_le_closedNeighborhood G hdom x

omit [DecidableRel G.Adj] in
/-- A winning palette with no larger wins up to a proved cap is the maximum. -/
private theorem value_eq (turn : Player) {k cap : ℕ} (hk : 0 < k)
    (hw : WinsFromStart G turn (Fin k)) (hcap : domaticGameNumber G turn ≤ cap)
    (hl : ∀ j, k < j → j ≤ cap → ¬ WinsFromStart G turn (Fin j)) :
    domaticGameNumber G turn = k := by
  apply le_antisymm _ (le_domaticGameNumber G hk hw)
  by_contra! h
  exact hl _ h hcap (domaticGameNumber_wins G turn).2

end ExactValues

private abbrev K2 : SimpleGraph (Fin 2) := ⊤
private abbrev K3 : SimpleGraph (Fin 3) := ⊤
private abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  completeBipartiteGraph (Fin 3) (Fin 3)
private abbrev edgeTriangle := K2.sum K3
private abbrev edgeBipartite := K2.sum K33

private local instance : DecidableRel K33.Adj := fun v w =>
  inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

private local instance {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G.sum H).Adj
  | .inl v, .inl w => inferInstanceAs (Decidable (G.Adj v w))
  | .inr v, .inr w => inferInstanceAs (Decidable (H.Adj v w))
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)

private class VertexList (V : Type) where
  vertices : List V
  complete : ∀ v, v ∈ vertices

private instance (n : ℕ) : VertexList (Fin n) :=
  ⟨List.finRange n, List.mem_finRange⟩

private instance (V W : Type) [VertexList V] [VertexList W] : VertexList (V ⊕ W) where
  vertices := (VertexList.vertices (V := V)).map Sum.inl ++ (VertexList.vertices (V := W)).map Sum.inr
  complete v := by
    cases v with
    | inl x => exact List.mem_append_left _ (List.mem_map_of_mem (VertexList.complete x))
    | inr x => exact List.mem_append_right _ (List.mem_map_of_mem (VertexList.complete x))

private def evaluatedWin {V : Type} [DecidableEq V] [Fintype V] [VertexList V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (turn : Player) : Bool :=
  minimax (VertexList.vertices (V := V)) (List.finRange k) G (Fintype.card V) turn empty

private theorem result_spec {V : Type} [DecidableEq V] [Fintype V] [VertexList V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (turn : Player) :
    evaluatedWin G k turn = true ↔ WinsFromStart G turn (Fin k) := by
  simpa only [evaluatedWin, WinsFromStart, Wins, uncolored_empty, Finset.card_univ] using
    minimax_spec _ _ G (VertexList.complete (V := V)) List.mem_finRange
      (Fintype.card V) turn empty

private theorem result_win {V : Type} [DecidableEq V] [Fintype V] [VertexList V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (turn : Player)
    (h : evaluatedWin G k turn = true) : WinsFromStart G turn (Fin k) :=
  (result_spec G k turn).mp h

private theorem result_loss {V : Type} [DecidableEq V] [Fintype V] [VertexList V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (turn : Player)
    (h : evaluatedWin G k turn = false) : ¬ WinsFromStart G turn (Fin k) := by
  rw [← result_spec, h]
  decide

private def flip (c : Fin 2) : Fin 2 := if c = 0 then 1 else 0

private theorem flip_involutive : Function.Involutive flip := by
  unfold Function.Involutive
  decide +kernel

private theorem flip_other : ∀ c d : Fin 2, d = c ∨ d = flip c := by
  decide +kernel

private theorem paired_cover {V : Type} {G : SimpleGraph V} {mate : V → V}
    (neighbors : ∀ x, ∃ w, mate w ≠ w ∧
      (w = x ∨ G.Adj x w) ∧ (mate w = x ∨ G.Adj x (mate w)))
    (p : Board V (Fin 2)) (hp : Paired mate flip p) (full : ∀ v, p v ≠ none) :
    Covered G p := by
  intro x c
  obtain ⟨w, hne, hw, hmate⟩ := neighbors x
  cases h : p w with
  | none => exact (full w h).elim
  | some d =>
    rcases flip_other d c with rfl | rfl
    · exact ⟨w, hw, h⟩
    · exact ⟨mate w, hmate, hp.2 w d hne h⟩

private def mateK33 : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3
  | .inl v => .inr v
  | .inr v => .inl v

private def mateEdgeBipartite : Fin 2 ⊕ (Fin 3 ⊕ Fin 3) → Fin 2 ⊕ (Fin 3 ⊕ Fin 3)
  | .inl v => .inl (flip v)
  | .inr v => .inr (mateK33 v)

private def mateEdgeTriangle : Fin 2 ⊕ Fin 3 → Fin 2 ⊕ Fin 3
  | .inl v => .inl (flip v)
  | .inr v => .inr (if v = 0 then 0 else if v = 1 then 2 else 1)

private theorem k33_two_bob : WinsFromStart K33 .bob (Fin 2) := by
  change WinsIn K33 (uncolored (empty : Board (Fin 3 ⊕ Fin 3) (Fin 2))).card .bob empty
  rw [uncolored_empty, Finset.card_univ]
  exact paired_win (mate := mateK33) (by intro v; cases v <;> rfl) flip_involutive
    (paired_cover (by decide +kernel)) 3 empty (by decide +kernel)
    (paired_empty (by decide +kernel))

private theorem edgeBipartite_two_bob : WinsFromStart edgeBipartite .bob (Fin 2) := by
  change WinsIn edgeBipartite
    (uncolored (empty : Board (Fin 2 ⊕ (Fin 3 ⊕ Fin 3)) (Fin 2))).card .bob empty
  rw [uncolored_empty, Finset.card_univ]
  exact paired_win (mate := mateEdgeBipartite) (by unfold Function.Involutive; decide +kernel)
    flip_involutive (paired_cover (by decide +kernel)) 4 empty (by decide +kernel)
    (paired_empty (by decide +kernel))

private theorem edgeTriangle_opening_paired (reply : Fin 2 → Fin 2) :
    Paired mateEdgeTriangle reply (place empty (.inr 0) 0) := by
  constructor
  · have h : ∀ v : Fin 2 ⊕ Fin 3, v ≠ .inr 0 →
        mateEdgeTriangle v ≠ v ∧ mateEdgeTriangle v ≠ .inr 0 := by decide +kernel
    intro v hv
    have hne : v ≠ .inr 0 := by
      rintro rfl
      simp at hv
    exact ⟨(h v hne).1, by simp [(h v hne).2, empty]⟩
  · intro v c hmate hv
    have hne : v ≠ .inr 0 := by
      rintro rfl
      exact hmate rfl
    simp [hne, empty] at hv

private theorem edgeTriangle_two_alice : WinsFromStart edgeTriangle .alice (Fin 2) := by
  change WinsIn edgeTriangle
    (uncolored (empty : Board (Fin 2 ⊕ Fin 3) (Fin 2))).card .alice empty
  rw [uncolored_empty, Finset.card_univ]
  refine ⟨.inr 0, rfl, 0, ?_⟩
  exact paired_win (mate := mateEdgeTriangle) (by unfold Function.Involutive; decide +kernel)
    flip_involutive (paired_cover (by decide +kernel)) 2 _ (by decide +kernel)
    (edgeTriangle_opening_paired flip)

/-- Equal colors on the endpoints of a separate edge prevent coverage. -/
private theorem monochrome_edge_blocks {V : Type} {G : SimpleGraph V} {mate : V → V}
    (x : V) (hne : mate x ≠ x)
    (edgeOnly : ∀ y, y = x ∨ G.Adj x y → y = x ∨ y = mate x)
    (p : Board V (Fin 2)) (hp : Paired mate id p) : ¬ Covered G p := by
  intro h
  have hcolor (c : Fin 2) : p x = some c := by
    obtain ⟨y, hy, hc⟩ := h x c
    rcases edgeOnly y hy with rfl | rfl
    · exact hc
    · cases hx : p x with
      | none => exact False.elim (by rw [(hp.1 x hx).2] at hc; contradiction)
      | some d =>
        have hd := hp.2 x d hne hx
        rw [hc] at hd
        simpa using hd.symm
  have hz := hcolor 0
  rw [hcolor 1] at hz
  exact (by decide : (some (1 : Fin 2)) ≠ some 0) hz

private theorem edgeTriangle_two_bob_loss : ¬ WinsFromStart edgeTriangle .bob (Fin 2) := by
  change ¬ WinsIn edgeTriangle
    (uncolored (empty : Board (Fin 2 ⊕ Fin 3) (Fin 2))).card .bob empty
  rw [uncolored_empty, Finset.card_univ]
  intro h
  have hnext : WinsIn edgeTriangle 4 .alice (place empty (.inr 0) (0 : Fin 2)) :=
    h (.inr 0) rfl 0
  exact paired_loss (mate := mateEdgeTriangle) (by unfold Function.Involutive; decide +kernel)
    (fun _ => rfl) (monochrome_edge_blocks (.inl 0) (by decide +kernel) (by decide +kernel))
    2 _ (by decide +kernel) (edgeTriangle_opening_paired id) hnext

private theorem edgeBipartite_two_alice_loss : ¬ WinsFromStart edgeBipartite .alice (Fin 2) := by
  change ¬ WinsIn edgeBipartite
    (uncolored (empty : Board (Fin 2 ⊕ (Fin 3 ⊕ Fin 3)) (Fin 2))).card .alice empty
  rw [uncolored_empty, Finset.card_univ]
  exact paired_loss (mate := mateEdgeBipartite) (by unfold Function.Involutive; decide +kernel)
    (fun _ => rfl) (monochrome_edge_blocks (.inl 0) (by decide +kernel) (by decide +kernel))
    4 empty (by decide +kernel) (paired_empty (by decide +kernel))

/-- Alice opens at left 0 with color 0 and ensures that one side already has
both colors after her second move. Only the three remaining moves are checked. -/
private def k33_second (v : Fin 3 ⊕ Fin 3) (c : Fin 2) : Fin 3 ⊕ Fin 3 :=
  match v with
  | .inl i => .inl (if i = 1 then 2 else 1)
  | .inr i => if c = 0 then .inr (if i = 0 then 1 else 0) else .inl 1

private def k33_after_bob (v : Fin 3 ⊕ Fin 3) (c : Fin 2) : Board (Fin 3 ⊕ Fin 3) (Fin 2) :=
  place (place empty (.inl 0) 0) v c

set_option maxHeartbeats 400000 in
private theorem k33_tail : ∀ v c, v ≠ Sum.inl 0 →
    k33_after_bob v c (k33_second v c) = none ∧
    minimax (VertexList.vertices (V := Fin 3 ⊕ Fin 3)) (List.finRange 2) K33 3 .bob
        (place (k33_after_bob v c) (k33_second v c) 1) = true := by
  decide +kernel

private theorem k33_two_alice : WinsFromStart K33 .alice (Fin 2) := by
  change WinsIn K33 (uncolored (empty : Board (Fin 3 ⊕ Fin 3) (Fin 2))).card .alice empty
  rw [uncolored_empty, Finset.card_univ]
  refine ⟨.inl 0, rfl, 0, ?_⟩
  intro v hv c
  have hne : v ≠ .inl 0 := by
    rintro rfl
    simp at hv
  obtain ⟨hmove, htail⟩ := k33_tail v c hne
  exact ⟨k33_second v c, hmove, 1,
    (minimax_spec _ _ K33 (VertexList.complete (V := Fin 3 ⊕ Fin 3))
      List.mem_finRange 3 .bob _).mp htail⟩

section UpperPalette

variable {V C : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

/-- Follow just the Bob branches that use a fixed color. At most one new
exceptional vertex is needed per Alice move. -/
private theorem fixed_color_play (fixed : C)
    (n : ℕ) (turn : Player) (p : Board V C) (s : Finset V)
    (hn : (uncolored p).card = n)
    (hs : ∀ v d, p v = some d → d ≠ fixed → v ∈ s)
    (hw : WinsIn G n turn p) :
    ∃ q : Board V C, Covered G q ∧ ∃ t : Finset V,
      (∀ v d, q v = some d → d ≠ fixed → v ∈ t) ∧
      t.card ≤ s.card + (n + (match turn with | .alice => 1 | .bob => 0)) / 2 := by
  induction n generalizing turn p s with
  | zero => exact ⟨p, hw, s, hs, by cases turn <;> simp⟩
  | succ n ih =>
    cases turn with
    | alice =>
      obtain ⟨v, hv, c, hc⟩ := hw
      have hns : (uncolored (place p v c)).card = n := by
        have := uncolored_place_card hv c
        omega
      have hins : ∀ w d, place p v c w = some d → d ≠ fixed → w ∈ insert v s := by
        intro w d hd hdne
        by_cases hwv : w = v
        · simp [hwv]
        · exact Finset.mem_insert_of_mem (hs w d (by simpa [hwv] using hd) hdne)
      obtain ⟨q, hq, t, ht, hcard⟩ := ih .bob _ _ hns hins hc
      refine ⟨q, hq, t, ht, ?_⟩
      have := Finset.card_insert_le v s
      simp only [Nat.add_zero] at hcard
      change t.card ≤ s.card + (n + 1 + 1) / 2
      omega
    | bob =>
      obtain ⟨v, hv⟩ := exists_uncolored_of_card_succ hn
      have hns : (uncolored (place p v fixed)).card = n := by
        have := uncolored_place_card hv fixed
        omega
      have hsame : ∀ w d, place p v fixed w = some d → d ≠ fixed → w ∈ s := by
        intro w d hd hdne
        have hwv : w ≠ v := by
          rintro rfl
          exact hdne (by simpa using hd.symm)
        exact hs w d (by simpa [hwv] using hd) hdne
      simpa only [Nat.add_zero] using ih .alice _ s hns hsame (hw v hv fixed)

end UpperPalette

private theorem k33_colorClass_large {C : Type} [DecidableEq C]
    {p : Board (Fin 3 ⊕ Fin 3) C} (h : Covered K33 p) (c : C) :
    2 ≤ (Finset.univ.filter fun v => p v = some c).card := by
  obtain ⟨y, _, hy⟩ := h (.inl 0) c
  have other : ∀ y : Fin 3 ⊕ Fin 3, ∃ z, ¬ (y = z ∨ K33.Adj z y) := by
    decide +kernel
  obtain ⟨z, hz⟩ := other y
  obtain ⟨w, hw, hwc⟩ := h z c
  have hne : y ≠ w := fun he => hz (he ▸ hw)
  calc
    2 = ({y, w} : Finset (Fin 3 ⊕ Fin 3)).card := by simp [hne]
    _ ≤ (Finset.univ.filter fun v => p v = some c).card := by
      apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [hy, hwc]

private theorem k33_large_loss (turn : Player) {k : ℕ} (hk : 2 < k) :
    ¬ WinsFromStart K33 turn (Fin k) := by
  let fixed : Fin k := ⟨0, by omega⟩
  let c₁ : Fin k := ⟨1, by omega⟩
  let c₂ : Fin k := ⟨2, hk⟩
  intro h
  change WinsIn K33 (uncolored (empty : Board (Fin 3 ⊕ Fin 3) (Fin k))).card turn empty at h
  have hn : (uncolored (empty : Board (Fin 3 ⊕ Fin 3) (Fin k))).card = 6 := by
    rw [uncolored_empty, Finset.card_univ]
    rfl
  rw [hn] at h
  obtain ⟨q, hq, t, ht, hsmall⟩ := fixed_color_play fixed 6 turn empty ∅ hn (by simp [empty]) h
  have hsmall' : t.card ≤ 3 := by cases turn <;> simpa using hsmall
  let t₁ := Finset.univ.filter fun v => q v = some c₁
  let t₂ := Finset.univ.filter fun v => q v = some c₂
  have h₁ : 2 ≤ t₁.card := k33_colorClass_large hq c₁
  have h₂ : 2 ≤ t₂.card := k33_colorClass_large hq c₂
  have equal₁₂ : c₁ ≠ c₂ := fun h => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val h)
  have equal₁₀ : c₁ ≠ fixed := fun h => (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val h)
  have equal₂₀ : c₂ ≠ fixed := fun h => (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val h)
  have hdis : Disjoint t₁ t₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have ha := (Finset.mem_filter.mp hv₁).2
    have hb := (Finset.mem_filter.mp hv₂).2
    exact equal₁₂ (Option.some.inj (ha.symm.trans hb))
  have hsub : t₁ ∪ t₂ ⊆ t := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact ht v c₁ (Finset.mem_filter.mp hv).2 equal₁₀
    · exact ht v c₂ (Finset.mem_filter.mp hv).2 equal₂₀
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hcard
  omega

private theorem neighborhood_edgeTriangle :
    (closedNeighborhood edgeTriangle (Sum.inl 0)).card = 2 := by decide +kernel

private theorem neighborhood_edgeBipartite :
    (closedNeighborhood edgeBipartite (Sum.inl 0)).card = 2 := by decide +kernel

/-- Starter order is Alice then Bob, with Alice's win as the payoff in both. -/
private noncomputable def pair {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : ℕ × ℕ :=
  (domaticGameNumber G .alice, domaticGameNumber G .bob)

private theorem k2_pair : pair K2 = (1, 2) := by
  apply Prod.ext
  · apply value_eq K2 .alice (cap := 2) (by decide) (wins_one_color K2 .alice)
    · exact domaticGameNumber_le_card K2 .alice
    · intro j h₁ h₂
      have : j = 2 := by omega
      subst j
      exact result_loss K2 2 .alice (by decide +kernel)
  · exact le_antisymm (domaticGameNumber_le_card K2 .bob)
      (le_domaticGameNumber K2 (by decide) (result_win K2 2 .bob (by decide +kernel)))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem k3_pair : pair K3 = (2, 2) := by
  apply Prod.ext
  · apply value_eq K3 .alice (cap := 3) (by decide)
      (result_win K3 2 .alice (by decide +kernel)) (domaticGameNumber_le_card K3 .alice)
    intro j h₁ h₂
    have : j = 3 := by omega
    subst j
    exact result_loss K3 3 .alice (by decide +kernel)
  · apply value_eq K3 .bob (cap := 3) (by decide)
      (result_win K3 2 .bob (by decide +kernel)) (domaticGameNumber_le_card K3 .bob)
    intro j h₁ h₂
    have : j = 3 := by omega
    subst j
    exact result_loss K3 3 .bob (by decide +kernel)

private theorem k33_pair : pair K33 = (2, 2) := by
  have hvalue (turn : Player) (win : WinsFromStart K33 turn (Fin 2)) :
      domaticGameNumber K33 turn = 2 := by
    apply le_antisymm _ (le_domaticGameNumber K33 (by decide) win)
    by_contra! h
    exact k33_large_loss turn h (domaticGameNumber_wins K33 turn).2
  exact Prod.ext (hvalue .alice k33_two_alice) (hvalue .bob k33_two_bob)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem edgeTriangle_pair : pair edgeTriangle = (2, 1) := by
  apply Prod.ext
  · change domaticGameNumber edgeTriangle .alice = 2
    have hcap := domatic_le_neighborhood edgeTriangle .alice (Sum.inl 0)
    rw [neighborhood_edgeTriangle] at hcap
    exact Nat.le_antisymm hcap
      (le_domaticGameNumber edgeTriangle (by decide) edgeTriangle_two_alice)
  · apply value_eq edgeTriangle .bob (cap := 2) (by decide)
      (wins_one_color edgeTriangle .bob)
      (by simpa only [neighborhood_edgeTriangle] using
        domatic_le_neighborhood edgeTriangle .bob (Sum.inl 0))
    intro j h₁ h₂
    have : j = 2 := by omega
    subst j
    exact edgeTriangle_two_bob_loss

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem edgeBipartite_pair : pair edgeBipartite = (1, 2) := by
  apply Prod.ext
  · apply value_eq edgeBipartite .alice (cap := 2) (by decide)
      (wins_one_color edgeBipartite .alice)
      (by simpa only [neighborhood_edgeBipartite] using
        domatic_le_neighborhood edgeBipartite .alice (Sum.inl 0))
    intro j h₁ h₂
    have : j = 2 := by omega
    subst j
    exact edgeBipartite_two_alice_loss
  · change domaticGameNumber edgeBipartite .bob = 2
    have hcap := domatic_le_neighborhood edgeBipartite .bob (Sum.inl 0)
    rw [neighborhood_edgeBipartite] at hcap
    exact Nat.le_antisymm hcap
      (le_domaticGameNumber edgeBipartite (by decide) edgeBipartite_two_bob)

private theorem k33_connected : K33.Connected := by
  constructor
  intro a b
  have lr (v w : Fin 3) : K33.Adj (.inl v) (.inr w) := by
    exact Or.inl ⟨rfl, rfl⟩
  cases a with
  | inl a =>
    cases b with
    | inl b => exact (lr a 0).reachable.trans (lr b 0).reachable.symm
    | inr b => exact (lr a b).reachable
  | inr a =>
    cases b with
    | inl b => exact (lr b a).reachable.symm
    | inr b => exact (lr 0 a).reachable.symm.trans (lr 0 b).reachable

/-- The hypothetical expression may use the four ordered standalone numbers.
The quantification already restricts both input graphs to be connected. -/
private def determinedOnConnected (turn : Player) : Prop :=
  ∃ f : ℕ → ℕ → ℕ → ℕ → ℕ,
    ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected → H.Connected →
      f (pair G).1 (pair G).2 (pair H).1 (pair H).2 = domaticGameNumber (G.sum H) turn

private theorem collision (turn : Player) (h : determinedOnConnected turn) : False := by
  obtain ⟨f, hf⟩ := h
  have h₁ := hf (Fin 2) (Fin 3) K2 K3 SimpleGraph.connected_top SimpleGraph.connected_top
  have h₂ := hf (Fin 2) (Fin 3 ⊕ Fin 3) K2 K33 SimpleGraph.connected_top k33_connected
  change _ = domaticGameNumber edgeTriangle turn at h₁
  change _ = domaticGameNumber edgeBipartite turn at h₂
  rw [k2_pair, k3_pair] at h₁
  rw [k2_pair, k33_pair] at h₂
  cases turn with
  | alice =>
    rw [show domaticGameNumber edgeTriangle .alice = 2 from congrArg Prod.fst edgeTriangle_pair] at h₁
    rw [show domaticGameNumber edgeBipartite .alice = 1 from congrArg Prod.fst edgeBipartite_pair] at h₂
    exact (by decide : (2 : ℕ) ≠ 1) (h₁.symm.trans h₂)
  | bob =>
    rw [show domaticGameNumber edgeTriangle .bob = 1 from congrArg Prod.snd edgeTriangle_pair] at h₁
    rw [show domaticGameNumber edgeBipartite .bob = 2 from congrArg Prod.snd edgeBipartite_pair] at h₂
    exact (by decide : (1 : ℕ) ≠ 2) (h₁.symm.trans h₂)

/-- The published four-input question, for arbitrary nonempty finite components. -/
private def determined (turn : Player) : Prop :=
  ∃ f : ℕ → ℕ → ℕ → ℕ → ℕ,
    ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W),
      f (pair G).1 (pair G).2 (pair H).1 (pair H).2 = domaticGameNumber (G.sum H) turn

private theorem alice_underdetermined_connected : ¬ determinedOnConnected .alice := collision .alice
private theorem bob_underdetermined_connected : ¬ determinedOnConnected .bob := collision .bob

private theorem restrict_connected {turn : Player} :
    determined turn → determinedOnConnected turn := by
  rintro ⟨f, hf⟩
  exact ⟨f, fun V W _ _ _ _ _ _ G H _ _ => hf V W G H⟩

private theorem alice_underdetermined : ¬ determined .alice :=
  fun h => alice_underdetermined_connected (restrict_connected h)

private theorem bob_underdetermined : ¬ determined .bob :=
  fun h => bob_underdetermined_connected (restrict_connected h)

/-- At least one starter admits a formula in the four ordered component values. -/
def claim : Prop := determined .alice ∨ determined .bob

/-- Neither starter admits such a formula, as witnessed by two pairs of connected components. -/
theorem result : ¬ claim := by
  rintro (h | h)
  · exact alice_underdetermined h
  · exact bob_underdetermined h

end HartnellRallUnion
