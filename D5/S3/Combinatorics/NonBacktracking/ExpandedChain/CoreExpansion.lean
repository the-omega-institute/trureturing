/- GID: D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recovering graph vertices and simplicity constraints from the core lengths. -/

import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.SuppressedCore

/-! # Vertices of a subdivided core

The internal vertices of the core edges are pairwise distinct. They account
for all vertices other than the branches and force the length constraints on
loops and parallel edges.
-/

namespace D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Suppression

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v) (hb : Nonempty (Branch G))

local notation "rev" => reverse G hc hd hb
local notation "τ" => terminal G hc hd hb
local notation "L" => edgeLength G hc hd hb
private noncomputable def strandVertex (i : Start G) (n : ℕ) : V :=
  (atIndex G i.val n).fst

local notation "vertexAt" => strandVertex G
local notation "o" => orient G hc hd hb

private theorem terminal_zero_orientation (e : Edge G hc hd hb) :
    τ (o (e, 0)) + 1 = L e := rfl

private theorem strand_index_eq {i j : Start G} {n m : ℕ}
    (hn : n ≤ τ i) (hm : m ≤ τ j)
    (h : atIndex G i n = atIndex G j m) : i = j ∧ n = m := by
  have he := (label G hc hd hb).injective
    (show (label G hc hd hb) ⟨i, ⟨n, Nat.lt_succ_of_le hn⟩⟩ =
      (label G hc hd hb) ⟨j, ⟨m, Nat.lt_succ_of_le hm⟩⟩ from h)
  exact ⟨congrArg Sigma.fst he, congrArg (fun a : State (length G hc hd hb) => a.2.val) he⟩

private theorem atIndex_reverse (i : Start G) {n : ℕ} (hn : n ≤ τ i) :
    atIndex G (rev i) n = (atIndex G i (τ i - n)).symm :=
  reverse_segment G hc hd hb i.val le_rfl hn

private theorem vertexAt_reverse (i : Start G) {n : ℕ} (hn₀ : 0 < n) (hn : n ≤ τ i) :
    vertexAt (rev i) (τ i + 1 - n) = vertexAt i n := by
  unfold strandVertex
  rw [atIndex_reverse G hc hd hb i (by omega), show τ i - (τ i + 1 - n) = n - 1 by omega]
  have hs := step_atIndex G hc hd hb (a := i.val) (n := n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hs
  exact hs.2.1

private theorem same_internal_vertex {i j : Start G} {n m : ℕ}
    (hn₀ : 0 < n) (hn : n ≤ τ i) (hm : m ≤ τ j)
    (he : vertexAt i n = vertexAt j m) : (i = j ∧ n = m) ∨ j = rev i := by
  let prev := atIndex G i (n - 1)
  have hs := step_atIndex G hc hd hb (a := i.val) (n := n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hs
  by_cases h : atIndex G j m = prev.symm
  · right
    have hr := atIndex_reverse G hc hd hb i (n := τ i - (n - 1)) (by omega)
    rw [show τ i - (τ i - (n - 1)) = n - 1 by omega] at hr
    exact (strand_index_eq G hc hd hb hm
      (by rw [terminal_reverse]; omega) (h.trans hr.symm)).1
  · left
    exact strand_index_eq G hc hd hb hn hm
      (unique_next_at_degree_two G hs.1 hs.2 ⟨hs.2.1.trans he, h⟩)

theorem branch_iff_not_isCycles (hmin : ∀ v, 2 ≤ G.degree v) :
    Nonempty (Branch G) ↔ ¬ G.IsCycles := by
  constructor
  · rintro ⟨v⟩ h
    have hv := v.property
    have hn := (G.degree_pos_iff_nonempty (v := v.val)).mp (by omega)
    have ht := h hn
    rw [Set.ncard_eq_toFinset_card'] at ht
    change G.degree v.val = 2 at ht
    omega
  · intro h
    by_contra hn
    apply h
    intro v _
    rw [Set.ncard_eq_toFinset_card']
    change G.degree v = 2
    have hlow := hmin v
    have hhigh : ¬ 3 ≤ G.degree v := fun hv => hn ⟨⟨v, hv⟩⟩
    omega

/-- The interior vertices are indexed by their edge and positive position
strictly before its terminal branch. -/
abbrev Interior := Σ e : Edge G hc hd hb, Fin (L e - 1)

private noncomputable def interiorVertex (p : Interior G hc hd hb) : V :=
  vertexAt (o (p.1, 0)) (p.2.val + 1)

private theorem interiorVertex_degree (p : Interior G hc hd hb) :
    G.degree (interiorVertex G hc hd hb p) = 2 := by
  have hlen := terminal_zero_orientation G hc hd hb p.1
  have hp : p.2.val < L p.1 - 1 := p.2.isLt
  exact internal_tail G hc hd hb (a := (o (p.1, 0)).val) (n := p.2.val + 1)
    (by omega) (by omega)

private theorem interiorVertex_injective :
    Function.Injective (interiorVertex G hc hd hb) := by
  rintro ⟨e, s⟩ ⟨f, t⟩ he
  change vertexAt (o (e, 0)) (s.val + 1) = vertexAt (o (f, 0)) (t.val + 1) at he
  have he' := terminal_zero_orientation G hc hd hb e
  have hf' := terminal_zero_orientation G hc hd hb f
  have hs : s.val < L e - 1 := s.isLt
  have ht : t.val < L f - 1 := t.isLt
  rcases same_internal_vertex G hc hd hb (by omega) (by omega) (by omega) he with h | h
  · have hef : e = f := congrArg Prod.fst ((o).injective h.1)
    subst f
    exact congrArg (Sigma.mk e) (Fin.ext (by omega))
  · rw [orient_reverse] at h
    have hbad : (0 : Fin 2) = 1 := congrArg Prod.snd ((o).injective h)
    exact (by decide : (0 : Fin 2) ≠ 1) hbad |>.elim

private theorem interiorVertex_surjective_of_degree_two {v : V} (hv : G.degree v = 2) :
    ∃ p, interiorVertex G hc hd hb p = v := by
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_nonempty (v := v)).mp (by omega)
  let a : G.Dart := ⟨(v, w), hw⟩
  obtain ⟨⟨i, k⟩, ha⟩ := (label G hc hd hb).surjective a
  have hval : vertexAt i k.val = v := congrArg (fun d : G.Dart => d.fst) ha
  have hpos : 0 < k.val := by
    by_contra! hn
    have hn' : k.val = 0 := by omega
    rw [hn'] at hval
    unfold strandVertex at hval
    rw [atIndex_zero] at hval
    have hd' := i.property
    rw [hval, hv] at hd'
    omega
  have hbound : k.val ≤ τ i := Nat.le_of_lt_succ k.isLt
  have hrep : ∃ e : Edge G hc hd hb, ∃ j : Start G, ∃ n : ℕ,
      j = o (e, 0) ∧ 0 < n ∧ n ≤ τ j ∧ vertexAt j n = v := by
    obtain ⟨⟨e, η⟩, hei⟩ := (o).surjective i
    rcases (show η = 0 ∨ η = 1 from by fin_cases η <;> decide) with rfl | rfl
    · exact ⟨e, i, k.val, hei.symm, hpos, hbound, hval⟩
    · have hr : rev i = o (e, 0) := by rw [← hei, orient_reverse]; rfl
      refine ⟨e, rev i, τ i + 1 - k.val, hr, by omega, ?_, ?_⟩
      · rw [terminal_reverse]
        omega
      · rw [vertexAt_reverse G hc hd hb i hpos hbound, hval]
  obtain ⟨e, j, n, rfl, hn₀, hn, he⟩ := hrep
  have hell := terminal_zero_orientation G hc hd hb e
  refine ⟨⟨e, ⟨n - 1, by omega⟩⟩, ?_⟩
  change vertexAt (o (e, 0)) (n - 1 + 1) = v
  rwa [show n - 1 + 1 = n by omega]

/-- Core branches plus indexed edge interiors are precisely the original vertices. -/
noncomputable def vertexEquiv : Branch G ⊕ Interior G hc hd hb ≃ V :=
  Equiv.ofBijective (Sum.elim Subtype.val (interiorVertex G hc hd hb)) (by
    constructor
    · intro x y h
      cases x with
      | inl u =>
        cases y with
        | inl v => exact congrArg Sum.inl (Subtype.ext h)
        | inr p =>
          have he : u.val = interiorVertex G hc hd hb p := h
          have hu := u.property
          rw [he, interiorVertex_degree G hc hd hb] at hu
          omega
      | inr p =>
        cases y with
        | inl v =>
          have he : interiorVertex G hc hd hb p = v.val := h
          have hv := v.property
          rw [← he, interiorVertex_degree G hc hd hb] at hv
          omega
        | inr q => exact congrArg Sum.inr (interiorVertex_injective G hc hd hb h)
    · intro v
      by_cases hv : 3 ≤ G.degree v
      · exact ⟨Sum.inl ⟨v, hv⟩, rfl⟩
      · obtain ⟨p, hp⟩ := interiorVertex_surjective_of_degree_two G hc hd hb
          (v := v) (by have := hd v; omega)
        exact ⟨Sum.inr p, hp⟩)

/-- The edge surplus is invariant under suppressing degree-two vertices. -/
theorem core_card_balance :
    Fintype.card (Edge G hc hd hb) + Fintype.card V =
      G.edgeFinset.card + Fintype.card (Branch G) := by
  have hcard := Fintype.card_congr (vertexEquiv G hc hd hb)
  rw [Fintype.card_sum, Fintype.card_sigma] at hcard
  simp only [Fintype.card_fin] at hcard
  have hlen : (∑ e, (L e - 1)) + Fintype.card (Edge G hc hd hb) = ∑ e, L e := by
    have hone : (∑ _e : Edge G hc hd hb, (1 : ℕ)) = Fintype.card (Edge G hc hd hb) := by simp
    rw [← hone, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ =>
      Nat.sub_add_cancel (edgeLength_pos G hc hd hb e)
  have hsum := sum_edgeLength G hc hd hb
  omega

/-- A loop in the core uses at least three graph edges. -/
theorem loop_length_ge_three (e : Edge G hc hd hb)
    (hloop : tail G (o (e, 0)) = head G hc hd hb (o (e, 0))) : 3 ≤ L e := by
  let i := o (e, 0)
  have hlen : τ i + 1 = L e := rfl
  have hloop' : i.val.fst = (atIndex G i (τ i)).snd := congrArg Subtype.val hloop
  by_contra! hsmall
  rcases (show τ i = 0 ∨ τ i = 1 by omega) with h | h
  · rw [h, atIndex_zero] at hloop'
    exact i.val.fst_ne_snd hloop'
  · have hs := step_atIndex G hc hd hb (a := i.val) (n := 0) (by omega)
    rw [atIndex_zero] at hs
    rw [h] at hloop'
    exact hs.2.2 (SimpleGraph.Dart.ext _ _ (Prod.ext hs.2.1.symm hloop'.symm))

private theorem head_eq_snd_of_unit {i : Start G} (h : length G hc hd hb i = 1) :
    (head G hc hd hb i).val = i.val.snd := by
  have ht : τ i = 0 := by unfold length at h; omega
  change (atIndex G i (τ i)).snd = i.val.snd
  rw [ht, atIndex_zero]

/-- Each parallel class has at most one length-one edge. The endpoints are
unordered to allow the two representatives to use opposite orientations. -/
theorem unit_parallel_eq {e f : Edge G hc hd hb} (he : L e = 1) (hf : L f = 1)
    (hends : (tail G (o (e, 0)) = tail G (o (f, 0)) ∧
        head G hc hd hb (o (e, 0)) = head G hc hd hb (o (f, 0))) ∨
      (tail G (o (e, 0)) = head G hc hd hb (o (f, 0)) ∧
        head G hc hd hb (o (e, 0)) = tail G (o (f, 0)))) :
    e = f := by
  have H {k : Fin 2} (h : tail G (o (e, 0)) = tail G (o (f, k)) ∧
      head G hc hd hb (o (e, 0)) = head G hc hd hb (o (f, k))) : e = f := by
    have hu : length G hc hd hb (o (f, k)) = 1 := by
      rw [length_eq_edgeLength, Equiv.symm_apply_apply]
      exact hf
    have hdart : (o (e, 0)).val = (o (f, k)).val := by
      apply SimpleGraph.Dart.ext
      refine Prod.ext (congrArg Subtype.val h.1) ?_
      have hv := congrArg Subtype.val h.2
      rw [head_eq_snd_of_unit G hc hd hb he, head_eq_snd_of_unit G hc hd hb hu] at hv
      exact hv
    exact congrArg Prod.fst ((o).injective (Subtype.ext hdart))
  rcases hends with h | h
  · exact H (k := 0) h
  · apply H (k := 1)
    have hr : o (f, 1) = rev (o (f, 0)) := rfl
    simpa only [hr, tail_reverse, head_reverse] using h

/-- One slot for each edge of the expanded graph, using the chosen orientation
of each strand. -/
abbrev EdgeSlot := Σ e : Edge G hc hd hb, Fin (L e)

/-- The original dart in the chosen direction of a subdivision slot. -/
noncomputable def slotDart (s : EdgeSlot G hc hd hb) : G.Dart :=
  atIndex G (o (s.1, 0)) s.2

private theorem slotDart_cover (a : G.Dart) :
    ∃ s : EdgeSlot G hc hd hb, slotDart G hc hd hb s = a ∨
      (slotDart G hc hd hb s).symm = a := by
  obtain ⟨⟨i, k⟩, ha⟩ := (label G hc hd hb).surjective a
  change atIndex G i k.val = a at ha
  obtain ⟨⟨e, η⟩, rfl⟩ := (o).surjective i
  have hlen := length_eq_edgeLength G hc hd hb (o (e, η))
  rw [Equiv.symm_apply_apply] at hlen
  have hk : k.val < L e := calc
    k.val < length G hc hd hb (o (e, η)) := k.isLt
    _ = L e := hlen
  rcases (show η = 0 ∨ η = 1 from by fin_cases η <;> decide) with rfl | rfl
  · exact ⟨⟨e, ⟨k.val, hk⟩⟩, Or.inl ha⟩
  · have ht := terminal_zero_orientation G hc hd hb e
    have hr := atIndex_reverse G hc hd hb (o (e, 0)) (n := k.val) (by omega)
    exact ⟨⟨e, ⟨τ (o (e, 0)) - k.val, by omega⟩⟩, Or.inr (hr.symm.trans ha)⟩

/-- The unoriented subdivision slots biject with the simple graph edges. -/
noncomputable def expandedEdgeEquiv : EdgeSlot G hc hd hb ≃ G.edgeSet :=
  Equiv.ofBijective (fun s => ⟨(slotDart G hc hd hb s).edge, (slotDart G hc hd hb s).edge_mem⟩)
    (by
      constructor
      · rintro ⟨e, k⟩ ⟨f, l⟩ h
        have he : τ (o (e, 0)) + 1 = L e := terminal_zero_orientation G hc hd hb e
        have hf : τ (o (f, 0)) + 1 = L f := terminal_zero_orientation G hc hd hb f
        have hk : k.val < L e := k.isLt
        have hl : l.val < L f := l.isLt
        have hdart := (G.dart_edge_eq_iff _ _).mp (congrArg Subtype.val h)
        change atIndex G (o (e, 0)) k.val = atIndex G (o (f, 0)) l.val ∨
          atIndex G (o (e, 0)) k.val = (atIndex G (o (f, 0)) l.val).symm at hdart
        rcases hdart with h | h
        · obtain ⟨hids, hpos⟩ := strand_index_eq G hc hd hb (by omega) (by omega) h
          have hef : e = f := congrArg Prod.fst ((o).injective hids)
          subst f
          exact congrArg (Sigma.mk e) (Fin.ext hpos)
        · have hr := atIndex_reverse G hc hd hb (o (f, 0))
            (n := τ (o (f, 0)) - l.val) (by omega)
          rw [show τ (o (f, 0)) - (τ (o (f, 0)) - l.val) = l.val by omega] at hr
          have hids := (strand_index_eq G hc hd hb (by omega)
            (by rw [terminal_reverse]; omega) (h.trans hr.symm)).1
          rw [orient_reverse] at hids
          have hbad : (0 : Fin 2) = 1 := congrArg Prod.snd ((o).injective hids)
          exact (by decide : (0 : Fin 2) ≠ 1) hbad |>.elim
      · rintro ⟨s, hs⟩
        induction s using Sym2.ind with
        | h u v =>
          let a : G.Dart := ⟨(u, v), hs⟩
          obtain ⟨k, hk | hk⟩ := slotDart_cover G hc hd hb a
          · exact ⟨k, Subtype.ext (congrArg SimpleGraph.Dart.edge hk)⟩
          · have he : (slotDart G hc hd hb k).edge = a.edge := by
              rw [← SimpleGraph.Dart.edge_symm (slotDart G hc hd hb k), hk]
            exact ⟨k, Subtype.ext he⟩)

/-- In vertex coordinates, each subdivision slot joins consecutive positions
on its own strand. Position zero and the final position use the two branches. -/
theorem slot_endpoints (e : Edge G hc hd hb) (k : Fin (L e)) :
    (vertexEquiv G hc hd hb).symm (slotDart G hc hd hb ⟨e, k⟩).fst =
      (if h : k.val = 0 then Sum.inl (tail G (o (e, 0)))
        else Sum.inr ⟨e, ⟨k.val - 1, by have := k.isLt; omega⟩⟩) ∧
    (vertexEquiv G hc hd hb).symm (slotDart G hc hd hb ⟨e, k⟩).snd =
      (if h : k.val + 1 = L e then Sum.inl (head G hc hd hb (o (e, 0)))
        else Sum.inr ⟨e, ⟨k.val, by
          have hk : k.val < L e := k.isLt
          omega⟩⟩) := by
  have ht := terminal_zero_orientation G hc hd hb e
  have hk : k.val < L e := k.isLt
  constructor
  · apply (Equiv.symm_apply_eq _).2
    by_cases hz : k.val = 0
    · rw [dite_eq_left hz]
      change (atIndex G (o (e, 0)) k.val).fst = (o (e, 0)).val.fst
      rw [hz, atIndex_zero]
    · rw [dite_eq_right hz]
      change (atIndex G (o (e, 0)) k.val).fst =
        (atIndex G (o (e, 0)) (k.val - 1 + 1)).fst
      rw [show k.val - 1 + 1 = k.val by omega]
  · apply (Equiv.symm_apply_eq _).2
    by_cases hlast : k.val + 1 = L e
    · rw [dite_eq_left hlast]
      change (atIndex G (o (e, 0)) k.val).snd = (last G hc hd hb (o (e, 0))).snd
      unfold last
      rw [show k.val = τ (o (e, 0)) by omega]
    · rw [dite_eq_right hlast]
      change (atIndex G (o (e, 0)) k.val).snd = (atIndex G (o (e, 0)) (k.val + 1)).fst
      exact (step_atIndex G hc hd hb (by omega)).2.1

end D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Suppression
