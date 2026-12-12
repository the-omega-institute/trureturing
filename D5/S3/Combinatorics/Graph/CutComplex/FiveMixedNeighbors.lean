/- GID: D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exchange of disconnected five-sets with different minimum neighbor subsets. -/

import D5.S3.Combinatorics.Graph.CutComplex.FiveSameMinimum

/-!
# Five-cut exchange with different minimum neighbors

Exchange a new tail vertex for a neighbor, or exchange two neighbor sets
with the same tail. The two-neighbor case uses the exclusions of four- and
five-cycles.
-/

set_option autoImplicit false

namespace HexFive

open HexFour

variable {V : Type*} (G : SimpleGraph V)

/-- A simple five-cycle through the proposed insertion vertex. -/
def HasFiveCycleAt (w : V) : Prop :=
  ∃ a b c d : V, [w, a, b, c, d].Nodup ∧
    G.Adj w a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d w

@[simp] private theorem mem_minimumNeighbors {u x : V} {T : Finset V} :
    x ∈ minimumNeighbors G u T ↔ x ∈ T ∧ G.Adj u x := by
  classical
  simp [minimumNeighbors]

section Connectivity

private theorem reachable_of_edge {W : Finset V} {a b : V}
    (ha : a ∈ W) (hb : b ∈ W) (hab : G.Adj a b) :
    (G.induce (↑W : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  (show (G.induce (↑W : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab).reachable

private theorem has_neighbor_of_connected {W : Finset V} {a b : V}
    (ha : a ∈ W) (hb : b ∈ W) (hab : a ≠ b)
    (hConn : (G.induce (↑W : Set V)).Connected) :
    ∃ y ∈ W, G.Adj a y := by
  let a' : (↑W : Set V) := ⟨a, ha⟩
  let b' : (↑W : Set V) := ⟨b, hb⟩
  have hne : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  obtain ⟨y, hy⟩ := (hConn a' b').nonempty_neighborSet_left hne
  exact ⟨y.val, y.property, hy⟩

private theorem crosses_of_connected {W : Finset V} {P : V → Prop} {a b : V}
    (ha : a ∈ W) (hb : b ∈ W) (hpa : P a) (hpb : ¬ P b)
    (hConn : (G.induce (↑W : Set V)).Connected) :
    ∃ v ∈ W, ∃ w ∈ W, P v ∧ ¬ P w ∧ G.Adj v w := by
  classical
  by_contra! hCross
  let H := G.induce (↑W : Set V)
  have stays {v w : (↑W : Set V)} (h : Relation.ReflTransGen H.Adj v w) :
      P v.val → P w.val := by
    induction h with
    | refl => exact id
    | @tail v w _ hvw ih =>
      intro hstart
      by_contra hw
      exact hCross v.val v.property w.val w.property (ih hstart) hw hvw
  exact hpb (stays ((SimpleGraph.reachable_iff_reflTransGen (G := H) _ _).mp
    (hConn ⟨a, ha⟩ ⟨b, hb⟩)) hpa)

variable [DecidableEq V]

private theorem sole_neighbor_touches_tail {u b : V} {Y : Finset V}
    (hTail : ∀ y ∈ Y, y ≠ u ∧ ¬ G.Adj u y) (hY : Y.Nonempty)
    (hConn : (G.induce (↑(insert u ({b} ∪ Y)) : Set V)).Connected) :
    ∃ p ∈ Y, G.Adj b p := by
  obtain ⟨y, hy⟩ := hY
  obtain ⟨v, hv, p, _, hvOutside, hpInside, hadj⟩ :=
    crosses_of_connected G (P := fun v => v ∉ Y)
      (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_union_right {b} hy))
      (fun hu => (hTail u hu).1 rfl) (not_not_intro hy) hConn
  have hpY : p ∈ Y := by
    by_contra h
    exact hpInside h
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact ((hTail p hpY).2 hadj).elim
  rcases Finset.mem_union.mp hv with hv | hv
  · exact ⟨p, hpY, (Finset.mem_singleton.mp hv) ▸ hadj⟩
  · exact (hvOutside hv).elim

/-- If both one-neighbor replacements are connected, the three tail vertices
form the path between the two neighbors in a six-cycle through the minimum. -/
private theorem six_cycle_path_of_connected_neighbor_deletions {u b c : V} {Y : Finset V}
    (hub : G.Adj u b) (huc : G.Adj u c) (hbc : b ≠ c)
    (hTail : ∀ y ∈ Y, y ≠ u ∧ ¬ G.Adj u y) (hCard : Y.card = 3)
    (hNoFour : NoFourCycle G) (hNoFive : ¬ HasFiveCycleAt G u)
    (hB : (G.induce (↑(insert u ({b} ∪ Y)) : Set V)).Connected)
    (hC : (G.induce (↑(insert u ({c} ∪ Y)) : Set V)).Connected) :
    ∃ p q r, Y = {p, q, r} ∧ p ≠ r ∧
      G.Adj b p ∧ G.Adj p q ∧ G.Adj q r ∧ G.Adj r c := by
  have hY : Y.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, hbp⟩ := sole_neighbor_touches_tail G hTail hY hB
  obtain ⟨r, hr, hcr⟩ := sole_neighbor_touches_tail G hTail hY hC
  have hNotR := (hTail r hr).1
  have hNotP := (hTail p hp).1
  have hbr : ¬ G.Adj b r := fun h => hNoFour hNotR.symm hbc hub h.symm huc hcr.symm
  have hcp : ¬ G.Adj c p := fun h => hNoFour hNotP.symm hbc hub hbp.symm huc h.symm
  have hpr : p ≠ r := fun h => hbr (h ▸ hbp)
  have hbrNe : b ≠ r := fun h => (hTail r hr).2 (h ▸ hub)
  have hcpNe : c ≠ p := fun h => (hTail p hp).2 (h ▸ huc)
  have hNoEdge : ¬ G.Adj p r := by
    intro h
    apply hNoFive
    refine ⟨b, p, r, c, ?_, hub, hbp, h, hcr.symm, huc.symm⟩
    simp [List.nodup_cons, hub.ne, huc.ne, hNotP.symm, hNotR.symm, hbp.ne, hbrNe, hbc, hpr,
      hcpNe.symm, hcr.ne.symm]
  have hrErase : r ∈ Y.erase p := Finset.mem_erase.mpr ⟨hpr.symm, hr⟩
  have hOne : ((Y.erase p).erase r).card = 1 := by
    rw [Finset.card_erase_of_mem hrErase, Finset.card_erase_of_mem hp, hCard]
  obtain ⟨q, hRest⟩ := Finset.card_eq_one.mp hOne
  have hq : q ∈ (Y.erase p).erase r := by simp [hRest]
  have hqParts : q ≠ r ∧ q ≠ p ∧ q ∈ Y := by
    simpa only [Finset.mem_erase, and_assoc] using hq
  obtain ⟨hqr, hqp, hqY⟩ := hqParts
  have hShape : Y = {p, q, r} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hp
      · exact hqY
      · exact hr
    · rw [hCard, Finset.card_eq_three.mpr ⟨p, q, r, hqp.symm, hpr, hqr, rfl⟩]
  obtain ⟨y, hy, hry⟩ := has_neighbor_of_connected G
    (Finset.mem_insert_of_mem (Finset.mem_union_right {b} hr))
    (Finset.mem_insert_self _ _) hNotR hB
  obtain ⟨z, hz, hpz⟩ := has_neighbor_of_connected G
    (Finset.mem_insert_of_mem (Finset.mem_union_right {c} hp))
    (Finset.mem_insert_self _ _) hNotP hC
  have hrq : G.Adj r q := by
    simp only [hShape, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact ((hTail r hr).2 hry.symm).elim
    · exact (hbr hry.symm).elim
    · exact (hNoEdge hry.symm).elim
    · exact hry
    · exact (G.irrefl hry).elim
  have hpq : G.Adj p q := by
    simp only [hShape, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ((hTail p hp).2 hpz.symm).elim
    · exact (hcp hpz.symm).elim
    · exact (G.irrefl hpz).elim
    · exact hpz
    · exact (hNoEdge hpz).elim
  exact ⟨p, q, r, hShape, hpr, hbp, hpq, hrq.symm, hcr.symm⟩

private theorem disconnected_of_tail_separation {u : V} {C Y : Finset V}
    (hY : Y.Nonempty) (hTail : ∀ y ∈ Y, y ≠ u ∧ ¬ G.Adj u y)
    (hMiss : ∀ b ∈ C, ∀ y ∈ Y, ¬ G.Adj b y) :
    ¬ (G.induce (↑(insert u (C ∪ Y)) : Set V)).Connected := by
  obtain ⟨y, hy⟩ := hY
  intro hConn
  obtain ⟨v, _, w, hw, hv, hwNot, hEdge⟩ :=
    crosses_of_connected G (P := (· ∈ Y))
      (Finset.mem_insert_of_mem (Finset.mem_union_right C hy))
      (Finset.mem_insert_self _ _) hy (fun hu => (hTail u hu).1 rfl) hConn
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact (hTail v hv).2 hEdge.symm
  rcases Finset.mem_union.mp hw with hw | hw
  · exact hMiss w hw v hv hEdge.symm
  · exact hwNot hw

private theorem connected_of_single_tail_edge {u y b : V} {C : Finset V}
    (hC : ∀ c ∈ C, G.Adj u c) (hb : b ∈ C) (hby : G.Adj b y) :
    (G.induce (↑(insert u (C ∪ {y})) : Set V)).Connected := by
  let W := insert u (C ∪ {y})
  have hu : u ∈ W := Finset.mem_insert_self _ _
  have reach (c : V) (hc : c ∈ C) :
      (G.induce (↑W : Set V)).Reachable ⟨u, hu⟩
        ⟨c, Finset.mem_insert_of_mem (Finset.mem_union_left _ hc)⟩ :=
    reachable_of_edge G hu _ (hC c hc)
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨u, hu⟩, ?_⟩
  rintro ⟨v, hv⟩
  rcases Finset.mem_insert.mp hv with rfl | hv'
  · exact SimpleGraph.Reachable.refl _
  rcases Finset.mem_union.mp hv' with hv' | hv'
  · exact reach v hv'
  · have hvy := Finset.mem_singleton.mp hv'
    subst v
    exact (reach b hb).trans (reachable_of_edge G _ hv hby)

end Connectivity

section Exchange

variable [LinearOrder V]

@[simp] private theorem mem_minimumTail {u x : V} {T : Finset V} :
    x ∈ minimumTail G u T ↔ x ∈ T ∧ x ≠ u ∧ ¬ G.Adj u x := by
  classical
  simp only [minimumTail, Finset.mem_filter, Finset.mem_erase]
  tauto

private theorem reconstruct_parts {u : V} {T : Finset V} (hu : u ∈ T) :
    T = insert u (minimumNeighbors G u T ∪ minimumTail G u T) := by
  classical
  ext x
  by_cases hxu : x = u
  · simp [hxu, hu]
  · by_cases hux : G.Adj u x <;> simp [hxu, hux]

private theorem neighbor_tail_cards {u : V} {T : DisconnectedSet G 5} (hu : u ∈ T.val) :
    (minimumNeighbors G u T.val).card + (minimumTail G u T.val).card + 1 = 5 := by
  classical
  have h : minimumNeighbors G u T.val = (T.val.erase u).filter (G.Adj u) := by
    ext x
    simp only [mem_minimumNeighbors, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hx, ha⟩ => ⟨⟨ha.ne.symm, hx⟩, ha⟩, fun ⟨⟨_, hx⟩, ha⟩ => ⟨hx, ha⟩⟩
  rw [h, minimumTail, Finset.card_filter_add_card_filter_not, Finset.card_erase_add_one hu,
    T.property.1]

private theorem replacement_parts {u x b : V} {T : Finset V} (hu : u ∈ T)
    (hub : G.Adj u b) :
    insert x (T.erase b) =
      insert u ((minimumNeighbors G u T).erase b ∪ insert x (minimumTail G u T)) := by
  classical
  have hb : b ∉ minimumTail G u T := fun h => ((mem_minimumTail G).mp h).2.2 hub
  calc
    insert x (T.erase b) =
        insert x (insert u ((minimumNeighbors G u T).erase b ∪ minimumTail G u T)) := by
          conv_lhs => rw [reconstruct_parts G hu]
          rw [Finset.erase_insert_of_ne hub.ne, Finset.erase_union_distrib,
            Finset.erase_eq_of_notMem hb]
    _ = _ := by rw [Finset.insert_comm x u, Finset.union_insert]

private theorem new_tail_properties {u x : V} {S T : Finset V}
    (hx : x ∈ minimumTail G u S \ minimumTail G u T) :
    x ∈ S \ T ∧ x ≠ u ∧ ¬ G.Adj u x := by
  obtain ⟨hS, hT⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hxS, hxu, hux⟩ := (mem_minimumTail G).mp hS
  exact ⟨Finset.mem_sdiff.mpr ⟨hxS, fun hxT => hT ((mem_minimumTail G).mpr
    ⟨hxT, hxu, hux⟩)⟩, hxu, hux⟩

private theorem replacement_tail_properties {u x : V} {T : Finset V}
    (hxu : x ≠ u) (hux : ¬ G.Adj u x) :
    ∀ y ∈ insert x (minimumTail G u T), y ≠ u ∧ ¬ G.Adj u y := by
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact ⟨hxu, hux⟩
  · exact ((mem_minimumTail G).mp hy).2

private theorem exchange_insert_tail {u x b : V} {S T : DisconnectedSet G 5}
    (huT : u ∈ T.val) (hx : x ∈ S.val \ T.val) (hux : ¬ G.Adj u x)
    (hb : b ∈ minimumNeighbors G u T.val)
    (hdisc : ¬ (G.induce (↑(insert x (T.val.erase b)) : Set V)).Connected) :
    SameMinimumExchange G u S T := by
  classical
  obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hbT, hub⟩ := (mem_minimumNeighbors G).mp hb
  let U : DisconnectedSet G 5 := ⟨insert x (T.val.erase b), by
    rw [Finset.card_insert_of_notMem (fun h => hxT (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hbT, T.property.1], hdisc⟩
  have hNeighbors : minimumNeighbors G u U.val = (minimumNeighbors G u T.val).erase b := by
    change minimumNeighbors G u (insert x (T.val.erase b)) = _
    simp [minimumNeighbors, Finset.filter_insert, Finset.filter_erase, hux]
  have hEarlier : SameMinimumBefore G u U.val T.val :=
    Or.inl (Or.inl (hNeighbors ▸ Finset.card_erase_lt_of_mem hb))
  refine ⟨U, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hub.ne, huT⟩),
    ?_, hEarlier, x, hx, ?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hxS,
      fun _ hy => Finset.mem_union_right _ (Finset.mem_of_mem_erase hy)⟩
  · change insert x (T.val.erase b) \ T.val = {x}
    rw [Finset.insert_sdiff_of_notMem _ hxT,
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset _ _)]
    simp

/-- Removing the only neighbor isolates the common minimum. -/
private theorem exchange_one_neighbor_of_new_tail {u x : V} {S T : DisconnectedSet G 5}
    (huT : u ∈ T.val) (hOne : (minimumNeighbors G u T.val).card = 1)
    (hx : x ∈ minimumTail G u S.val \ minimumTail G u T.val) :
    SameMinimumExchange G u S T := by
  classical
  obtain ⟨b, hC⟩ := Finset.card_eq_one.mp hOne
  obtain ⟨hxST, hxu, hux⟩ := new_tail_properties G hx
  have hb : b ∈ minimumNeighbors G u T.val := by simp [hC]
  apply exchange_insert_tail G huT hxST hux hb
  rw [replacement_parts G huT ((mem_minimumNeighbors G).mp hb).2]
  refine disconnected_of_tail_separation G ⟨x, Finset.mem_insert_self _ _⟩
    (replacement_tail_properties G hxu hux) ?_
  intro v hv
  obtain ⟨hvb, hvC⟩ := Finset.mem_erase.mp hv
  rw [hC] at hvC
  exact (hvb (Finset.mem_singleton.mp hvC)).elim

/-- With three neighbors, the old tail misses all three and the inserted tail
vertex can touch at most one. Remove that neighbor when it exists. -/
private theorem exchange_three_neighbors_of_new_tail {u x : V} {S T : DisconnectedSet G 5}
    (huT : u ∈ T.val) (hThree : (minimumNeighbors G u T.val).card = 3)
    (hx : x ∈ minimumTail G u S.val \ minimumTail G u T.val)
    (hNoFour : NoFourCycle G) :
    SameMinimumExchange G u S T := by
  classical
  let C := minimumNeighbors G u T.val
  obtain ⟨hxST, hxu, hux⟩ := new_tail_properties G hx
  have hSum := neighbor_tail_cards G huT
  obtain ⟨y, hY⟩ := Finset.card_eq_one.mp (show (minimumTail G u T.val).card = 1 by omega)
  have hAdj : ∀ b ∈ C, G.Adj u b := fun _ hb => ((mem_minimumNeighbors G).mp hb).2
  have hMiss : ∀ b ∈ C, ¬ G.Adj b y := by
    intro b hb hby
    apply T.property.2
    rw [reconstruct_parts G huT, hY]
    exact connected_of_single_tail_edge G hAdj hb hby
  have replace (b : V) (hb : b ∈ C)
      (hMissX : ∀ c ∈ C.erase b, ¬ G.Adj c x) : SameMinimumExchange G u S T := by
    apply exchange_insert_tail G huT hxST hux hb
    rw [replacement_parts G huT (hAdj b hb)]
    refine disconnected_of_tail_separation G ⟨x, Finset.mem_insert_self _ _⟩
      (replacement_tail_properties G hxu hux) ?_
    intro c hc z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hMissX c hc
    · rw [hY] at hz
      exact (Finset.mem_singleton.mp hz).symm ▸ hMiss c (Finset.mem_of_mem_erase hc)
  by_cases hContact : Touches G C x
  · obtain ⟨b, hb, hbx⟩ := hContact
    apply replace b hb
    intro c hc hcx
    obtain ⟨hcb, hcC⟩ := Finset.mem_erase.mp hc
    exact hNoFour hxu.symm hcb (hAdj c hcC) hcx.symm (hAdj b hb) hbx.symm
  · have hPos : 0 < C.card := by change 0 < (minimumNeighbors G u T.val).card; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hPos
    exact replace b hb (fun c hc hcx => hContact ⟨c, Finset.mem_of_mem_erase hc, hcx⟩)

/-- If both deletions were connected, removing the new vertex from the
six-cycle would leave every old vertex reachable from the minimum. -/
private theorem exchange_two_neighbors_of_new_tail {u x : V} {S T : DisconnectedSet G 5}
    (huT : u ∈ T.val) (hTwo : (minimumNeighbors G u T.val).card = 2)
    (hx : x ∈ minimumTail G u S.val \ minimumTail G u T.val)
    (hNoFour : NoFourCycle G) (hNoFive : ¬ HasFiveCycleAt G u) :
    SameMinimumExchange G u S T := by
  classical
  obtain ⟨b, c, hbc, hC⟩ := Finset.card_eq_two.mp hTwo
  obtain ⟨hxST, hxu, hux⟩ := new_tail_properties G hx
  have hxT := (Finset.mem_sdiff.mp hxST).2
  let Y := insert x (minimumTail G u T.val)
  have hTail : ∀ y ∈ Y, y ≠ u ∧ ¬ G.Adj u y := replacement_tail_properties G hxu hux
  have hOld {y : V} (hy : y ∈ Y) (hyx : y ≠ x) : y ∈ T.val :=
    ((mem_minimumTail G).mp ((Finset.mem_insert.mp hy).resolve_left hyx)).1
  have hSum := neighbor_tail_cards G huT
  have hCard : Y.card = 3 := by
    dsimp [Y]
    rw [Finset.card_insert_of_notMem (fun h => hxT ((mem_minimumTail G).mp h).1)]
    omega
  have hb : b ∈ minimumNeighbors G u T.val := by simp [hC]
  have hc : c ∈ minimumNeighbors G u T.val := by simp [hC]
  obtain ⟨hbT, hub⟩ := (mem_minimumNeighbors G).mp hb
  obtain ⟨hcT, huc⟩ := (mem_minimumNeighbors G).mp hc
  by_cases hDropB : (G.induce (↑(insert x (T.val.erase b)) : Set V)).Connected
  swap
  · exact exchange_insert_tail G huT hxST hux hb hDropB
  by_cases hDropC : (G.induce (↑(insert x (T.val.erase c)) : Set V)).Connected
  swap
  · exact exchange_insert_tail G huT hxST hux hc hDropC
  have hEraseB : ({b, c} : Finset V).erase b = {c} :=
    Finset.erase_insert (by simpa only [Finset.mem_singleton] using hbc)
  have hEraseC : ({b, c} : Finset V).erase c = {b} := by
    simp [Finset.erase_insert_of_ne hbc]
  rw [replacement_parts G huT hub, hC, hEraseB] at hDropB
  rw [replacement_parts G huT huc, hC, hEraseC] at hDropC
  obtain ⟨p, q, r, hShape, hpr, hbp, hpq, hqr, hrc⟩ :=
    six_cycle_path_of_connected_neighbor_deletions G hub huc hbc hTail hCard
      hNoFour hNoFive hDropC hDropB
  have hpY : p ∈ Y := by simp [hShape]
  have hrY : r ∈ Y := by simp [hShape]
  exfalso
  apply T.property.2
  have reachB := reachable_of_edge G huT hbT hub
  have reachC := reachable_of_edge G huT hcT huc
  have reachP (hp : p ∈ T.val) := reachB.trans (reachable_of_edge G hbT hp hbp)
  have reachR (hr : r ∈ T.val) := reachC.trans (reachable_of_edge G hcT hr hrc.symm)
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨u, huT⟩, ?_⟩
  rintro ⟨v, hv⟩
  by_cases hvu : v = u
  · subst v
    exact SimpleGraph.Reachable.refl _
  by_cases huv : G.Adj u v
  · exact reachable_of_edge G huT hv huv
  have hvY : v ∈ Y :=
    Finset.mem_insert_of_mem ((mem_minimumTail G).mpr ⟨hv, hvu, huv⟩)
  simp only [hShape, Finset.mem_insert, Finset.mem_singleton] at hvY
  rcases hvY with rfl | rfl | rfl
  · exact reachP hv
  · by_cases hpx : p = x
    · have hr := hOld hrY (fun hrx => hpr (hpx.trans hrx.symm))
      exact (reachR hr).trans (reachable_of_edge G hr hv hqr.symm)
    · have hp := hOld hpY hpx
      exact (reachP hp).trans (reachable_of_edge G hp hv hpq)
  · exact reachR hv

private theorem same_tail_exchange {u : V} {S T : DisconnectedSet G 5}
    [Fintype (G.neighborSet u)] (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hTail : minimumTail G u S.val = minimumTail G u T.val)
    (hLex : FirstDifference id (minimumNeighbors G u S.val) (minimumNeighbors G u T.val))
    (hDegree : G.degree u ≤ 3) : SameMinimumExchange G u S T := by
  classical
  let C := minimumNeighbors G u S.val
  let D := minimumNeighbors G u T.val
  have hSumS := neighbor_tail_cards G huS
  have hSumT := neighbor_tail_cards G huT
  rw [hTail] at hSumS
  have hCount : C.card = D.card := by dsimp [C, D]; omega
  have hEarlier : SameMinimumBefore G u S.val T.val := Or.inl (Or.inr ⟨hCount, hLex⟩)
  have hUnion : C ∪ D ⊆ G.neighborFinset u := by
    intro z hz
    apply (G.mem_neighborFinset u z).mpr
    rcases Finset.mem_union.mp hz with hz | hz
    · exact ((mem_minimumNeighbors G).mp hz).2
    · exact ((mem_minimumNeighbors G).mp hz).2
  have hUnionDegree : (C ∪ D).card ≤ 3 := by
    have h := Finset.card_le_card hUnion
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h
    exact h.trans hDegree
  have hInter := Finset.card_inter_add_card_union C D
  have hDiff := Finset.card_inter_add_card_sdiff C D
  obtain ⟨x, hx, _⟩ := hLex
  have hPos : 0 < (C \ D).card := Finset.card_pos.mpr ⟨x, hx⟩
  have hOne : (C \ D).card = 1 := by
    by_cases hSmall : D.card ≤ 1 <;> omega
  have hSingle : C \ D = {x} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
      (by rw [hOne, Finset.card_singleton])).symm
  have hDifference : S.val \ T.val = C \ D := by
    ext z
    simp only [C, D, Finset.mem_sdiff, mem_minimumNeighbors]
    constructor
    · rintro ⟨hzS, hzT⟩
      have hzu : z ≠ u := fun h => hzT (h ▸ huT)
      have huz : G.Adj u z := by
        by_contra hMiss
        have hzTail := (mem_minimumTail G).mpr ⟨hzS, hzu, hMiss⟩
        rw [hTail] at hzTail
        exact hzT ((mem_minimumTail G).mp hzTail).1
      exact ⟨⟨hzS, huz⟩, fun h => hzT h.1⟩
    · rintro ⟨⟨hzS, huz⟩, hzD⟩
      exact ⟨hzS, fun hzT => hzD ⟨hzT, huz⟩⟩
  exact ⟨S, huS, Finset.subset_union_left, hEarlier, x, by rwa [hDifference],
    hDifference.trans hSingle⟩

/-- All same-minimum exchanges between disconnected five-sets with different
neighbor subsets in the five-set order. -/
theorem exchange_mixed_neighbors {u : V} {S T : DisconnectedSet G 5}
    [Fintype (G.neighborSet u)] (huS : u ∈ S.val) (huT : u ∈ T.val)
    (hDifferent : minimumNeighbors G u S.val ≠ minimumNeighbors G u T.val)
    (hBefore : SameMinimumBefore G u S.val T.val)
    (hDegree : G.degree u ≤ 3) (hNoFour : NoFourCycle G)
    (hNoFive : ¬ HasFiveCycleAt G u) :
    SameMinimumExchange G u S T := by
  classical
  let C := minimumNeighbors G u S.val
  let D := minimumNeighbors G u T.val
  let P := minimumTail G u S.val
  let Q := minimumTail G u T.val
  have hOrdered : C.card < D.card ∨ C.card = D.card ∧ FirstDifference id C D :=
    hBefore.resolve_right (fun h => hDifferent h.1)
  have hCount : C.card ≤ D.card :=
    hOrdered.elim Nat.le_of_lt (fun h => h.1.le)
  have hSumS : C.card + P.card + 1 = 5 := neighbor_tail_cards G huS
  have hSumT : D.card + Q.card + 1 = 5 := neighbor_tail_cards G huT
  by_cases hSub : P ⊆ Q
  · have hTail : P = Q := Finset.eq_of_subset_of_card_le hSub (by omega)
    have hFirst : FirstDifference id C D :=
      (hOrdered.resolve_left (fun h => by
        have hTailCard : P.card = Q.card := congrArg Finset.card hTail
        omega)).2
    exact same_tail_exchange G huS huT hTail hFirst hDegree
  · obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr hSub
    have hDSub : D ⊆ G.neighborFinset u :=
      fun _ hz => (G.mem_neighborFinset u _).mpr ((mem_minimumNeighbors G).mp hz).2
    have hMax : D.card ≤ 3 := by
      have h := Finset.card_le_card hDSub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h
      exact h.trans hDegree
    have hPos : 0 < D.card := by
      by_contra! hZero
      have hEmptyC : C = ∅ := Finset.card_eq_zero.mp (by omega)
      have hEmptyD : D = ∅ := Finset.card_eq_zero.mp (by omega)
      exact hDifferent (hEmptyC.trans hEmptyD.symm)
    by_cases hOne : D.card = 1
    · exact exchange_one_neighbor_of_new_tail G huT hOne hx
    by_cases hTwo : D.card = 2
    · exact exchange_two_neighbors_of_new_tail G huT hTwo hx hNoFour hNoFive
    · exact exchange_three_neighbors_of_new_tail G huT (by omega : D.card = 3) hx hNoFour

end Exchange

end HexFive
