/- GID: D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Shelling
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/LadderCut4Shelling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four-cut shellability of circular and Möbius ladders at every size at least five. -/

import D5.S3.Combinatorics.Graph.LadderCut.LadderCut4Order

/-!
# Four-cut shellability of circular and Möbius ladders

For both physical ladder seams and every size at least five, an earlier and
a later disconnected four-set admit an earlier one-vertex exchange. The
complements of the four-sets then give a shelling of the four-cut complex.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LadderRowFacts

section

open BipartiteLadder LadderBlockedFour HexFour

variable {n : ℕ} [NeZero n] (hn : 5 ≤ n) (twisted : Bool)

local instance : LinearOrder (Vertex n) := snakeOrder n
local instance : PartialOrder (Vertex n) := (snakeOrder n).toPartialOrder
local instance : Preorder (Vertex n) := (snakeOrder n).toPreorder
local instance : LT (Vertex n) := (snakeOrder n).toLT
local instance : LE (Vertex n) := (snakeOrder n).toLE

local notation "G" => rows hn twisted
local notation "Fours" => DisconnectedSet G 4
local notation "E" => seamBlockedTarget hn twisted
local notation "C" => minimumNeighbors G
local notation "P" => minimumTail G
private abbrev swap {n : ℕ} (T : Finset (Vertex n)) (x v : Vertex n) : Finset (Vertex n) :=
  insert x (T.erase v)

private theorem e_minimum_neighbors : minimumNeighbors G (a1 hn) E = ∅ := by
  classical
  have hps : ¬ (G).Adj (a1 hn) (q hn twisted) := fun h => by
    exact initialNeighbors_independent hn twisted
      (by simp [initialNeighbors]) (by simp [initialNeighbors]) h
  have hpr : ¬ (G).Adj (a1 hn) (b0 hn) :=
    initialNeighbors_independent hn twisted (by simp [initialNeighbors]) (by simp [initialNeighbors])
  simp [minimumNeighbors, seamBlockedTarget, initialNeighbors, Finset.filter_insert,
    Finset.filter_singleton, a1_not_adj_seamMate hn twisted, hps, hpr]

private theorem minimum_eq_p_of_seam {U : Fours} (hU : U.val = E) :
    fourMinimum U = a1 hn := by
  have hp : a1 hn ∈ E := by simp [seamBlockedTarget, initialNeighbors]
  have h := (exceptional_targets hn twisted E (Or.inr rfl)).2.2.1
  apply fourMinimum_eq (hU ▸ hp)
  intro y hy
  by_cases hpy : y = a1 hn
  · subst y
    exact le_rfl
  · have hy' : y ∈ E := hU ▸ hy
    exact (a1_lt_of_ne_initial hn (fun he => h (he ▸ hy')) hpy).le

private theorem tail_diff_data {u x : Vertex n} {S T : Fours}
    (hx : x ∈ P u S.val \ P u T.val) :
    x ∈ S.val \ T.val ∧ x ≠ u ∧ ¬ (G).Adj u x := by
  obtain ⟨hxS, hxu, hux⟩ := (mem_minimumTail G).mp (Finset.mem_sdiff.mp hx).1
  exact ⟨Finset.mem_sdiff.mpr ⟨hxS, fun h => (Finset.mem_sdiff.mp hx).2
    ((mem_minimumTail G).mpr ⟨h, hxu, hux⟩)⟩, hxu, hux⟩

open scoped Classical in
private theorem swap_neighbors {u x v : Vertex n} {T : Finset (Vertex n)} :
    C u (swap T x v) = if (G).Adj u x then insert x ((C u T).erase v) else (C u T).erase v := by
  classical
  simp [swap, minimumNeighbors, Finset.filter_insert, Finset.filter_erase]

private theorem use_swap {S T : Fours} {u x v : Vertex n}
    (huS : fourMinimum S = u) (huT : fourMinimum T = u) (hT : T.val ≠ E)
    (hx : x ∈ S.val \ T.val) (hv : v ∈ T.val) (huv : u ≠ v)
    (hDisc : ¬ ((G).induce (↑(swap T.val x v) : Set (Vertex n))).Connected)
    (hBefore : SameMinimumBefore G u (swap T.val x v) T.val)
    (hSeam : swap T.val x v ≠ E ∨ (C u (swap T.val x v)).Nonempty) :
    KeyExchange hn twisted S T := by
  classical
  obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hCard, hDiff⟩ := replacement_card_and_sdiff hxT hv
  let U : Fours := ⟨_, hCard.trans T.property.1, hDisc⟩
  have hu : u ∈ U.val := Finset.mem_insert_of_mem
    (Finset.mem_erase.mpr ⟨huv, huT ▸ fourMinimum_mem T⟩)
  have hsub : U.val ⊆ S.val ∪ T.val := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_left _ hxS, fun _ h => Finset.mem_union_right _ (Finset.mem_of_mem_erase h)⟩
  refine use_same_min hn twisted huS huT hT hu hsub ?_ hBefore hx hDiff
  rcases hSeam with hne | hPos
  · exact hne
  · intro he
    have hMin : fourMinimum U = u := fourMinimum_eq hu (fun y hy => by
      rcases Finset.mem_union.mp (hsub hy) with hyS | hyT
      · rw [← huS]
        exact Finset.min'_le _ _ hyS
      · rw [← huT]
        exact Finset.min'_le _ _ hyT)
    have hp := (minimum_eq_p_of_seam hn twisted he).symm.trans hMin
    change (C u U.val).Nonempty at hPos
    rw [← hp, he, e_minimum_neighbors hn twisted] at hPos
    simp at hPos

private theorem use_positive_exchange {S T : Fours} {u : Vertex n}
    (huS : fourMinimum S = u) (huT : fourMinimum T = u) (hT : T.val ≠ E)
    (h : ∃ U : Fours, u ∈ U.val ∧ U.val ⊆ S.val ∪ T.val ∧
      (C u U.val).Nonempty ∧ SameMinimumBefore G u U.val T.val ∧
      ∃ x ∈ S.val \ T.val, U.val \ T.val = {x}) :
    KeyExchange hn twisted S T := by
  obtain ⟨U, huU, hsub, hPos, hBefore, x, hx, hDiff⟩ := h
  refine use_same_min hn twisted huS huT hT huU hsub ?_ hBefore hx hDiff
  intro he
  have hMin : fourMinimum U = u := fourMinimum_eq huU (fun y hy => by
    rcases Finset.mem_union.mp (hsub hy) with hyS | hyT
    · rw [← huS]
      exact Finset.min'_le _ _ hyS
    · rw [← huT]
      exact Finset.min'_le _ _ hyT)
  have hp := (minimum_eq_p_of_seam hn twisted he).symm.trans hMin
  rw [← hp, he, e_minimum_neighbors hn twisted] at hPos
  simp at hPos

private theorem zero_neighbor_exchange {S T : Fours} {u : Vertex n}
    (huS : fourMinimum S = u) (huT : fourMinimum T = u) (hS : S.val ≠ E) (hT : T.val ≠ E)
    (hC : C u S.val = C u T.val) (hz : C u T.val = ∅)
    (hTail : TailBefore G (C u T.val) (P u S.val) (P u T.val)) :
    KeyExchange hn twisted S T := by
  classical
  have huSM : u ∈ S.val := huS ▸ fourMinimum_mem S
  have huTM : u ∈ T.val := huT ▸ fourMinimum_mem T
  have hBefore : SameMinimumBefore G u S.val T.val := Or.inr (Or.inr ⟨hC, hTail⟩)
  have hFirst : FirstDifference id (P u S.val) (P u T.val) := by
    rcases hTail with h | ⟨b, hb, _⟩
    · exact h.2
    · rw [hz] at hb
      have hc := congrArg Finset.card hb
      simp at hc
  obtain ⟨x, hx, hxlt⟩ := hFirst
  have hxST : x ∈ S.val \ T.val := by
    exact (tail_diff_data hn twisted hx).1
  have hPos : 0 < (S.val \ T.val).card := Finset.card_pos.mpr ⟨x, hxST⟩
  by_cases hOne : (S.val \ T.val).card = 1
  · have hDiff : S.val \ T.val = {x} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxST)
        (by simp [hOne])).symm
    exact use_same_min hn twisted huS huT hT huSM Finset.subset_union_left hS hBefore hxST hDiff
  have hMany : 1 < (T.val \ S.val).card :=
    (show 1 < (S.val \ T.val).card by omega).trans_le
      (Finset.card_sdiff_le_card_sdiff_iff.mpr (by rw [S.property.1, T.property.1]))
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp hMany
  have valid (v : Vertex n) (hv : v ∈ T.val \ S.val) (hU : swap T.val x v ≠ E) :
      KeyExchange hn twisted S T := by
    have hvT := (Finset.mem_sdiff.mp hv).1
    have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ huSM)
    have hux := (tail_diff_data hn twisted hx).2
    have hZero : C u (swap T.val x v) = C u T.val := by
      rw [swap_neighbors, ite_eq_right hux.2, hz, Finset.erase_empty]
    have huU : u ∈ swap T.val x v :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, huTM⟩)
    have hDisc := disconnected_of_isolated G huU (Finset.mem_insert_self x (T.val.erase v))
      hux.1 (fun y hy hAdj => by
        have hm := (mem_minimumNeighbors G).mpr ⟨hy, hAdj⟩
        rw [hZero, hz] at hm
        exact Finset.notMem_empty y hm)
    refine use_swap hn twisted huS huT hT hxST hvT huv hDisc (Or.inr (Or.inr ⟨hZero, ?_⟩))
      (Or.inl hU)
    refine Or.inl ⟨by simp [hz], x, ?_, ?_⟩
    · rw [← sdiff_eq_of_neighbors_eq G huU huTM hZero]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, (Finset.mem_sdiff.mp hxST).2⟩
    · intro y hy
      rw [← sdiff_eq_of_neighbors_eq G huTM huU hZero.symm] at hy
      have hyv : y = v := by
        by_contra h
        exact (Finset.mem_sdiff.mp hy).2
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, (Finset.mem_sdiff.mp hy).1⟩))
      rw [hyv]
      apply hxlt
      rwa [← sdiff_eq_of_neighbors_eq G huTM huSM hC.symm]
  by_cases hV : swap T.val x v = E
  · apply valid w hw
    intro hW
    have hvT := (Finset.mem_sdiff.mp hv).1
    have hvE : v ∈ E := hW ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvw, hvT⟩)
    rw [← hV, swap, Finset.mem_insert] at hvE
    exact hvE.elim (fun h => (Finset.mem_sdiff.mp hxST).2 (h ▸ hvT))
      (fun h => (Finset.mem_erase.mp h).1 rfl)
  · exact valid v hv hV

private theorem one_neighbor_mixed {S T : Fours} {u : Vertex n}
    (huS : fourMinimum S = u) (huT : fourMinimum T = u) (hS : S.val ≠ E) (hT : T.val ≠ E)
    (hOrdered : (C u S.val).card < (C u T.val).card ∨
      (C u S.val).card = (C u T.val).card ∧ FirstDifference id (C u S.val) (C u T.val))
    (hOne : (C u T.val).card = 1) (hNew : (P u S.val \ P u T.val).Nonempty) :
    KeyExchange hn twisted S T := by
  classical
  have huSM : u ∈ S.val := huS ▸ fourMinimum_mem S
  have huTM : u ∈ T.val := huT ▸ fourMinimum_mem T
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hOne
  have hvC : v ∈ C u T.val := by simp [hv]
  obtain ⟨hvT, huv⟩ := (mem_minimumNeighbors G).mp hvC
  have no_neighbor {x : Vertex n} (hux : ¬ (G).Adj u x) :
      C u (swap T.val x v) = ∅ := by
    rw [swap_neighbors, ite_eq_right hux, hv]
    simp
  by_cases hOrdinary : ∃ x ∈ P u S.val \ P u T.val, swap T.val x v ≠ E
  · obtain ⟨x, hx, hE⟩ := hOrdinary
    obtain ⟨hxST, hxu, hux⟩ := tail_diff_data hn twisted hx
    have hEmpty := no_neighbor hux
    have huU : u ∈ swap T.val x v :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv.ne, huTM⟩)
    have hDisc := disconnected_of_isolated G huU (Finset.mem_insert_self x (T.val.erase v))
      hxu (fun y hy hAdj => by
        have hm := (mem_minimumNeighbors G).mpr ⟨hy, hAdj⟩
        rw [hEmpty] at hm
        exact Finset.notMem_empty y hm)
    exact use_swap hn twisted huS huT hT hxST hvT huv.ne hDisc
      (Or.inl (by simp [hEmpty, hOne])) (Or.inl hE)
  push Not at hOrdinary
  obtain ⟨x, hx⟩ := hNew
  have hE := hOrdinary x hx
  obtain ⟨hxST, hxu, hux⟩ := tail_diff_data hn twisted hx
  have hxT : x ∉ T.val := (Finset.mem_sdiff.mp hxST).2
  have hUniq (z : Vertex n) (hz : z ∈ P u S.val \ P u T.val) : z = x := by
    have hzW : z ∈ swap T.val x v :=
      hE.symm ▸ (hOrdinary z hz ▸ Finset.mem_insert_self z (T.val.erase v))
    exact (Finset.mem_insert.mp hzW).resolve_right
      (fun h => (Finset.mem_sdiff.mp (tail_diff_data hn twisted hz).1).2
        (Finset.mem_of_mem_erase h))
  have hCpos : 0 < (C u S.val).card := by
    by_contra! hZero
    have hEmpty : C u S.val = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hS
    rw [← hE]
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      by_cases hzu : z = u
      · subst z
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv.ne, huTM⟩)
      have hMiss : ¬ (G).Adj u z := by
        intro hadj
        have h := (mem_minimumNeighbors G).mpr ⟨hz, hadj⟩
        rw [hEmpty] at h
        exact Finset.notMem_empty z h
      have hzP := (mem_minimumTail G).mpr ⟨hz, hzu, hMiss⟩
      by_cases hzQ : z ∈ P u T.val
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h => hMiss (h ▸ huv), ((mem_minimumTail G).mp hzQ).1⟩)
      · rw [hUniq z (Finset.mem_sdiff.mpr ⟨hzP, hzQ⟩)]
        exact Finset.mem_insert_self _ _
    · rw [swap, (replacement_card_and_sdiff hxT hvT).1, S.property.1, T.property.1]
  obtain ⟨hCount, hFirst⟩ := hOrdered.resolve_left (by omega)
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hCount.trans hOne)
  have haC : a ∈ C u S.val := by simp [ha]
  obtain ⟨haS, hua⟩ := (mem_minimumNeighbors G).mp haC
  rw [ha, hv] at hFirst
  obtain ⟨z, hz, hFirst⟩ := hFirst
  have hza : z = a := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hz).1
  have hav : a ≠ v := fun h => (Finset.mem_sdiff.mp hz).2 (by simp [hza, h])
  have haLt : a < v := by
    simpa only [hza, id] using hFirst v (by simp [hav.symm])
  have haT : a ∉ T.val := fun h => hav
    (Finset.mem_singleton.mp (hv ▸ (mem_minimumNeighbors G).mpr ⟨h, hua⟩))
  have hUW : u ∈ swap T.val x v :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv.ne, huTM⟩)
  have hCard := (replacement_card_and_sdiff hxT hvT).1.trans T.property.1
  have hDiscE : ¬ ((G).induce (↑(swap T.val x v) : Set (Vertex n))).Connected :=
    disconnected_of_isolated G hUW (Finset.mem_insert_self x (T.val.erase v)) hxu
      (fun y hy hadj => by
        have hm := (mem_minimumNeighbors G).mpr ⟨hy, hadj⟩
        rw [no_neighbor hux] at hm
        exact Finset.notMem_empty y hm)
  let U : Fours := ⟨_, hCard, hDiscE⟩
  have hMin : fourMinimum U = u := fourMinimum_eq hUW (fun y hy => by
    rcases Finset.mem_insert.mp hy with rfl | hyT
    · rw [← huS]
      exact Finset.min'_le _ _ (Finset.mem_sdiff.mp hxST).1
    · rw [← huT]
      exact Finset.min'_le _ _ (Finset.mem_of_mem_erase hyT))
  have hp := hMin.symm.trans (minimum_eq_p_of_seam hn twisted (U := U) hE)
  have hLater {y : Vertex n} {W : Fours} (hW : fourMinimum W = u) (hy : y ∈ W.val)
      (hAdj : (G).Adj u y) : y = a2 hn ∨ y = b1 hn := by
    have hle : u ≤ y := hW ▸ (Finset.min'_le _ _ hy)
    have hlt := lt_of_le_of_ne hle hAdj.ne
    rw [hp] at hlt hAdj
    exact (later_adj_a1_iff hn twisted).mp ⟨hlt, hAdj⟩
  have ha2b1 : a2 hn < b1 hn := by
    change snakeRank (a2 hn) < snakeRank (b1 hn)
    rw [snakeRank_a2]
    change 2 < 2 * n - 1 - 1
    omega
  have ha2 : a = a2 hn := by
    rcases hLater huS haS hua with h | h
    · exact h
    · rcases hLater huT hvT huv with hv' | hv'
      · exact ((not_lt_of_ge ha2b1.le) (h ▸ hv' ▸ haLt)).elim
      · exact (hav (h.trans hv'.symm)).elim
  have hEraseE : T.val.erase v ⊆ E := fun y hy =>
    hE ▸ Finset.mem_insert_of_mem hy
  have hDisc : ¬ ((G).induce (↑(swap T.val a v) : Set (Vertex n))).Connected := by
    intro hConn
    have hy : (T.val.erase v).card = 3 := by rw [Finset.card_erase_of_mem hvT, T.property.1]
    have hExtra : ∃ y ∈ T.val.erase v, y ≠ u := by
      by_contra! h
      have hs : T.val.erase v ⊆ {u} := fun y hy => Finset.mem_singleton.mpr (h y hy)
      have hle := Finset.card_le_card hs
      simp [hy] at hle
    obtain ⟨y, hy, hyu⟩ := hExtra
    have hyTail (z : Vertex n) (hz : z ∈ T.val.erase v) (hzu : z ≠ u) :
        z = q hn twisted ∨ z = seamMate hn twisted ∨ z = b0 hn := by
      have hm := hEraseE hz
      simp only [seamBlockedTarget, initialNeighbors, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim (fun he => Or.inr (Or.inl he)) (fun hm =>
        hm.elim (fun he => (hzu (he.trans hp.symm)).elim) (fun hh =>
          hh.elim Or.inl (fun h => Or.inr (Or.inr h))))
    let p' : (↑(swap T.val a v) : Set (Vertex n)) :=
      ⟨u, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv.ne, huTM⟩)⟩
    let y' : (↑(swap T.val a v) : Set (Vertex n)) := ⟨y, Finset.mem_insert_of_mem hy⟩
    have hSep := disconnected_of_separation G (p := fun z => z = u ∨ z = a)
      p'.property y'.property (Or.inl rfl)
      (fun h => h.elim hyu (fun h => haT (h ▸ Finset.mem_of_mem_erase hy))) (by
        intro z hz w hw hzP hwP
        have hwE := (Finset.mem_insert.mp hw).resolve_left (fun h => hwP (Or.inr h))
        rcases hzP with rfl | rfl
        · intro h
          have hm := (mem_minimumNeighbors G).mpr ⟨Finset.mem_of_mem_erase hwE, h⟩
          rw [hv] at hm
          exact (Finset.mem_erase.mp hwE).1 (Finset.mem_singleton.mp hm)
        · exact ha2 ▸ a2_not_adj_exceptional_tail hn twisted
            (hyTail w hwE (fun h => hwP (Or.inl h))))
    exact hSep hConn
  have hSingle : C u (swap T.val a v) = {a} := by
    rw [swap_neighbors, ite_eq_left hua, hv]
    simp
  apply use_swap hn twisted huS huT hT (Finset.mem_sdiff.mpr ⟨haS, haT⟩) hvT huv.ne hDisc
  · refine Or.inr (Or.inl ⟨by simp [hSingle, hv], ?_⟩)
    rw [hSingle, hv]
    refine ⟨a, by simp [hav], ?_⟩
    intro z hz
    exact (Finset.mem_singleton.mp (Finset.mem_sdiff.mp hz).1) ▸ haLt
  · exact Or.inr (hSingle.symm ▸ ⟨a, Finset.mem_singleton_self a⟩)

private theorem two_neighbor_mixed {S T : Fours} {u : Vertex n}
    (huS : fourMinimum S = u) (huT : fourMinimum T = u) (hT : T.val ≠ E)
    (hCount : (C u S.val).card ≤ 2) (hTwo : (C u T.val).card = 2)
    (hNew : (P u S.val \ P u T.val).Nonempty) :
    KeyExchange hn twisted S T := by
  classical
  have huSM : u ∈ S.val := huS ▸ fourMinimum_mem S
  have huTM : u ∈ T.val := huT ▸ fourMinimum_mem T
  have hSCard := minimum_part_cards G huSM
  have hTCard := minimum_part_cards G huTM
  obtain ⟨b, c, hbc, hPair⟩ := Finset.card_eq_two.mp hTwo
  obtain ⟨y, hTail⟩ := Finset.card_eq_one.mp (show (P u T.val).card = 1 by omega)
  have hbC : b ∈ C u T.val := by simp [hPair]
  have hcC : c ∈ C u T.val := by simp [hPair]
  obtain ⟨hbT, hub⟩ := (mem_minimumNeighbors G).mp hbC
  obtain ⟨hcT, huc⟩ := (mem_minimumNeighbors G).mp hcC
  have hyP : y ∈ P u T.val := by simp [hTail]
  obtain ⟨hyT, hyu, huy⟩ := (mem_minimumTail G).mp hyP
  have hShape : T.val = {u, b, c, y} := by
    rw [reconstruct G huTM, hPair, hTail]
    apply Finset.ext
    intro z
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, or_assoc]
  obtain ⟨hby, hcy⟩ := tail_misses_two_neighbors G hub huc (hShape ▸ T.property.2)
  by_cases hGood : ∃ x ∈ P u S.val \ P u T.val, ∀ b' c' y',
      b' ∈ C u T.val → c' ∈ C u T.val → b' ≠ c' → y' ∈ P u T.val →
      ¬ ((G).Adj b' x ∧ (G).Adj c' x ∧ (G).Adj x y')
  · obtain ⟨x, hx, hLocal⟩ := hGood
    obtain ⟨v, hv, hDisc⟩ := exchange_two_neighbors_local G huTM hTwo hx hLocal
    obtain ⟨hxST, _, hux⟩ := tail_diff_data hn twisted hx
    obtain ⟨hvT, huv⟩ := (mem_minimumNeighbors G).mp hv
    have hNeigh : C u (swap T.val x v) = (C u T.val).erase v := by
      rw [swap_neighbors, ite_eq_right hux]
    refine use_swap hn twisted huS huT hT hxST hvT huv.ne hDisc
      (Or.inl (hNeigh ▸ Finset.card_erase_lt_of_mem hv)) (Or.inr ?_)
    apply Finset.card_pos.mp
    rw [hNeigh, Finset.card_erase_of_mem hv, hTwo]
    decide
  have hMeet (z : Vertex n) (hz : z ∈ P u S.val \ P u T.val) :
      (G).Adj b z ∧ (G).Adj c z ∧ (G).Adj z y := by
    by_contra hMiss
    apply hGood
    refine ⟨z, hz, ?_⟩
    intro b' c' y' hb' hc' hne hy'
    rw [hTail] at hy'
    have hyEq := Finset.mem_singleton.mp hy'
    subst y'
    rw [hPair] at hb' hc'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb' hc'
    rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl
    · exact (hne rfl).elim
    · exact hMiss
    · exact fun h => hMiss ⟨h.2.1, h.1, h.2.2⟩
    · exact (hne rfl).elim
  obtain ⟨x, hx⟩ := hNew
  obtain ⟨hxST, hxu, hux⟩ := tail_diff_data hn twisted hx
  obtain ⟨hbx, hcx, hxy⟩ := hMeet x hx
  have hUniq (z : Vertex n) (hz : z ∈ P u S.val \ P u T.val) : z = x := by
    by_contra hzx
    have hzu := (tail_diff_data hn twisted hz).2.1
    obtain ⟨hbz, hcz, _⟩ := hMeet z hz
    have hSub : (({u, x, z} : Finset (Vertex n)) : Set (Vertex n)) ⊆ (G).commonNeighbors b c := by
      intro v hv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨hub.symm, huc.symm⟩
      · exact ⟨hbx, hcx⟩
      · exact ⟨hbz, hcz⟩
    have hLe := (Set.ncard_le_ncard hSub).trans (commonNeighbors_card_le_two hn twisted hbc)
    rw [Set.ncard_coe_finset, Finset.card_eq_three.mpr
      ⟨u, x, z, hxu.symm, hzu.symm, fun h => hzx h.symm, rfl⟩] at hLe
    omega
  have hPSub : P u S.val ⊆ {x, y} := by
    intro z hz
    by_cases hyz : z ∈ P u T.val
    · rw [hTail] at hyz
      exact Finset.mem_insert_of_mem hyz
    · rw [hUniq z (Finset.mem_sdiff.mpr ⟨hz, hyz⟩)]
      exact Finset.mem_insert_self _ _
  have hPLe := Finset.card_le_card hPSub
  rw [Finset.card_pair hxy.ne] at hPLe
  let : Fintype ((G).neighborSet u) := Fintype.ofFinite _
  have hNbrCard : ((G).neighborFinset u).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, degree_eq_three hn twisted]
  have hCOne : (C u S.val).card = 1 := by
    by_contra hne
    have hCTwo : (C u S.val).card = 2 := by omega
    have hPone : (P u S.val).card = 1 := by omega
    have hPx : P u S.val = {x} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hx).1)
        (by simp [hPone])).symm
    have hUnion : C u S.val ∪ C u T.val ⊆ (G).neighborFinset u := by
      intro z hz
      apply ((G).mem_neighborFinset u z).mpr
      rcases Finset.mem_union.mp hz with hz | hz
      · exact ((mem_minimumNeighbors G).mp hz).2
      · exact ((mem_minimumNeighbors G).mp hz).2
    have hUnionLe := Finset.card_le_card hUnion
    rw [hNbrCard] at hUnionLe
    have hInter := Finset.card_inter_add_card_union (C u S.val) (C u T.val)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp
      (show 0 < (C u S.val ∩ C u T.val).card by omega)
    obtain ⟨hvS, hvT⟩ := Finset.mem_inter.mp hv
    have hvx : (G).Adj v x := by
      rw [hPair] at hvT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      exact hvT.elim (fun he => he ▸ hbx) (fun he => he ▸ hcx)
    obtain ⟨d, e, hde, hCS⟩ := Finset.card_eq_two.mp hCTwo
    have hud := ((mem_minimumNeighbors G).mp (show d ∈ C u S.val by simp [hCS])).2
    have hue := ((mem_minimumNeighbors G).mp (show e ∈ C u S.val by simp [hCS])).2
    have hSS : S.val = {u, d, e, x} := by
      rw [reconstruct G huSM, hCS, hPx]
      apply Finset.ext
      intro z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, or_assoc]
    have hMiss := tail_misses_two_neighbors G hud hue (hSS ▸ S.property.2)
    rw [hCS] at hvS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
    exact hvS.elim (fun h => hMiss.1 (h ▸ hvx)) (fun h => hMiss.2 (h ▸ hvx))
  have hPtwo : (P u S.val).card = 2 := by omega
  have hPS : P u S.val = {x, y} :=
    Finset.eq_of_subset_of_card_le hPSub (by rw [Finset.card_pair hxy.ne, hPtwo])
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hCOne
  have haC : a ∈ C u S.val := by simp [ha]
  obtain ⟨haS, hua⟩ := (mem_minimumNeighbors G).mp haC
  have hSS : S.val = {u, a, x, y} := by
    rw [reconstruct G huSM, ha, hPS, Finset.singleton_union]
  have hMissA : ¬ (G).Adj a x ∧ ¬ (G).Adj a y := by
    constructor <;> intro h <;> apply S.property.2 <;> rw [hSS]
    · exact (connected_oneNeighbor_iff_forbidden G hua hxu hyu hux huy).mpr
        (Or.inr ⟨hxy, Or.inl h⟩)
    · exact (connected_oneNeighbor_iff_forbidden G hua hxu hyu hux huy).mpr
        (Or.inr ⟨hxy, Or.inr h⟩)
  have hab : a ≠ b := fun h => hMissA.1 (h ▸ hbx)
  have hac : a ≠ c := fun h => hMissA.1 (h ▸ hcx)
  have hNbr : ({a, b, c} : Finset (Vertex n)) = (G).neighborFinset u := by
    apply Finset.eq_of_subset_of_card_le
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, SimpleGraph.mem_neighborFinset]
      exact ⟨hua, hub, huc⟩
    · rw [hNbrCard, Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩]
  have hu0 : u = a0 hn := by
    by_contra hne
    obtain ⟨z, hz, hAdj⟩ := exists_predecessor_neighbor hn twisted hne
    have hzN : z ∈ ({a, b, c} : Finset (Vertex n)) := hNbr.symm ▸
      ((G).mem_neighborFinset u z).mpr hAdj.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
    have hzLe : u ≤ z := by
      rcases hzN with rfl | rfl | rfl
      · exact huS ▸ Finset.min'_le _ _ haS
      · exact huT ▸ Finset.min'_le _ _ hbT
      · exact huT ▸ Finset.min'_le _ _ hcT
    apply (not_lt_of_ge hzLe)
    change snakeRank z < snakeRank u
    omega
  have hrC : b0 hn ∈ C u T.val := by
    by_contra hNoR
    have hbI := (mem_initialNeighbors hn twisted).mpr (hu0 ▸ hub)
    have hcI := (mem_initialNeighbors hn twisted).mpr (hu0 ▸ huc)
    simp only [initialNeighbors, Finset.mem_insert, Finset.mem_singleton] at hbI hcI
    have hbN : b ≠ b0 hn := fun h => hNoR (h ▸ hbC)
    have hcN : c ≠ b0 hn := fun h => hNoR (h ▸ hcC)
    have hb' : b = a1 hn ∨ b = q hn twisted :=
      hbI.imp_right (fun h => h.resolve_right hbN)
    have hc' : c = a1 hn ∨ c = q hn twisted :=
      hcI.imp_right (fun h => h.resolve_right hcN)
    have hCommon (hbc' : (G).Adj (a1 hn) x) (hcq' : (G).Adj (q hn twisted) x) : False := by
      have hm : x ∈ (G).commonNeighbors (a1 hn) (q hn twisted) := ⟨hbc', hcq'⟩
      rw [commonNeighbors_a1_q hn twisted] at hm
      exact hxu ((Set.mem_singleton_iff.mp hm).trans hu0.symm)
    rcases hb' with hb' | hb' <;> rcases hc' with hc' | hc'
    · exact hbc (hb'.trans hc'.symm)
    · exact hCommon (hb' ▸ hbx) (hc' ▸ hcx)
    · exact hCommon (hc' ▸ hcx) (hb' ▸ hbx)
    · exact hbc (hb'.trans hc'.symm)
  have har : a ≠ b0 hn := by
    intro he
    rw [← he, hPair] at hrC
    simp [hab, hac] at hrC
  have haLt : a < b0 hn := by
    have hm := (mem_initialNeighbors hn twisted).mpr (hu0 ▸ hua)
    simp only [initialNeighbors, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | he
    · change snakeRank (a1 hn) < snakeRank (b0 hn)
      exact a1_lt_b0 hn
    · change snakeRank (q hn twisted) < 2 * n - 1
      rw [q_eq]
      cases twisted <;> simp [snakeRank] <;> omega
    · exact (har he).elim
  have haT : a ∉ T.val := by
    intro hm
    have h := (mem_minimumNeighbors G).mpr ⟨hm, hua⟩
    rw [hPair] at h
    simp [hab, hac] at h
  let r := b0 hn
  have hrT := ((mem_minimumNeighbors G).mp hrC).1
  have hur := ((mem_minimumNeighbors G).mp hrC).2
  have hyr : y ≠ r := fun h => huy (h ▸ hur)
  have hDisc : ¬ ((G).induce (↑(swap T.val a r) : Set (Vertex n))).Connected := by
    refine disconnected_of_isolated G
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyr, hyT⟩))
      (Finset.mem_insert_self a (T.val.erase r)) (fun h => haT (h.symm ▸ hyT)) ?_
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact fun h => hMissA.2 h.symm
    · have hzT := Finset.mem_of_mem_erase hz
      rw [hShape] at hzT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
      rcases hzT with rfl | rfl | rfl | rfl
      · exact fun h => huy h.symm
      · exact fun h => hby h.symm
      · exact fun h => hcy h.symm
      · exact (G).loopless.irrefl _
  have hNeigh : C u (swap T.val a r) = insert a ((C u T.val).erase r) := by
    rw [swap_neighbors, ite_eq_left hua]
  have haNot : a ∉ C u T.val := fun hm => haT ((mem_minimumNeighbors G).mp hm).1
  refine use_swap hn twisted huS huT hT (Finset.mem_sdiff.mpr ⟨haS, haT⟩) hrT hur.ne hDisc
    (Or.inr (Or.inl ⟨?_, ?_⟩)) (Or.inr ⟨a, hNeigh.symm ▸ Finset.mem_insert_self _ _⟩)
  · rw [hNeigh, Finset.card_insert_of_notMem (fun h => haNot (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hrC, hTwo]
  · rw [hNeigh]
    exact firstDifference_insert_erase haNot haLt

/-- Every earlier four-set in the same minimum block supplies a one-vertex exchange. -/
private theorem exchange_equal_minima {S T : Fours}
    (hEq : fourMinimum S = fourMinimum T) (hLt : key hn twisted S < key hn twisted T) :
    KeyExchange hn twisted S T := by
  classical
  have hST : S.val ≠ T.val := fun h => (ne_of_lt hLt) (congrArg (key hn twisted) (Subtype.ext h))
  by_cases hT : T.val = E
  · exact exchange_at_seam hn twisted hT hST
  have hS : S.val ≠ E := by
    intro hS
    have h : ¬ key hn twisted S < key hn twisted T := by
      simp [key, flag, Prod.Lex.toLex_lt_toLex, hEq, hS, hT]
    exact h hLt
  have hBefore :
      SameMinimumBefore G (fourMinimum T) S.val T.val := by
    have h := (key_split hn twisted hLt).resolve_left (by rw [hEq]; exact lt_irrefl _)
    rcases h.2 with h | h
    · simp [flag, hS, hT] at h
    · exact h.2
  let u := fourMinimum T
  have huS : fourMinimum S = u := hEq
  have huT : fourMinimum T = u := rfl
  have huSM : u ∈ S.val := huS ▸ fourMinimum_mem S
  have huTM : u ∈ T.val := fourMinimum_mem T
  have hSumS := minimum_part_cards G huSM
  have hSumT := minimum_part_cards G huTM
  have hMax := mixed_neighbor_count_le_two G huTM
  let : Fintype ((G).neighborSet u) := Fintype.ofFinite _
  by_cases hSame : C u S.val = C u T.val
  · have hTail : TailBefore G (C u T.val) (P u S.val) (P u T.val) := by
      rcases hBefore with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact ((ne_of_lt h) (congrArg Finset.card hSame)).elim
      · exact ((FirstDifference.ne h) hSame).elim
      · exact h
    by_cases hZero : C u T.val = ∅
    · exact zero_neighbor_exchange hn twisted huS huT hS hT hSame hZero hTail
    obtain ⟨U, huU, hSub, hC, hU, x, hx, hDiff⟩ :=
      exchange_same_neighbors_preserving G huSM huTM hSame hTail
    refine use_positive_exchange hn twisted huS huT hT ⟨U, huU, hSub, ?_, hU, x, hx, hDiff⟩
    rw [hC]
    exact Finset.nonempty_iff_ne_empty.mpr hZero
  have hOrdered : (C u S.val).card < (C u T.val).card ∨
      (C u S.val).card = (C u T.val).card ∧ FirstDifference id (C u S.val) (C u T.val) :=
    hBefore.elim Or.inl (fun h => Or.inr (h.resolve_right (fun h => hSame h.1)))
  have hCount : (C u S.val).card ≤ (C u T.val).card :=
    hOrdered.elim Nat.le_of_lt (fun h => h.1.le)
  by_cases hSub : P u S.val ⊆ P u T.val
  · have hTail : P u S.val = P u T.val := Finset.eq_of_subset_of_card_le hSub (by omega)
    have hFirst := (hOrdered.resolve_left (fun h => by rw [hTail] at hSumS; omega)).2
    obtain ⟨x, hxN, _⟩ := hFirst
    have hx : x ∈ S.val \ T.val := by
      obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hxN
      obtain ⟨hxS, hxAdj⟩ := (mem_minimumNeighbors G).mp hs
      exact Finset.mem_sdiff.mpr ⟨hxS, fun hm => ht ((mem_minimumNeighbors G).mpr ⟨hm, hxAdj⟩)⟩
    have hSX : S.val \ T.val = {x} := by
      -- The same-tail swap inserts the sole neighbor in the first difference.
      let N := C u S.val
      let M := C u T.val
      have hUnion : N ∪ M ⊆ (G).neighborFinset u := by
        intro z hz
        apply ((G).mem_neighborFinset u z).mpr
        rcases Finset.mem_union.mp hz with h | h
        · exact ((mem_minimumNeighbors G).mp h).2
        · exact ((mem_minimumNeighbors G).mp h).2
      have hUnionLe := Finset.card_le_card hUnion
      rw [SimpleGraph.card_neighborFinset_eq_degree, degree_eq_three hn twisted] at hUnionLe
      have hInter := Finset.card_inter_add_card_union N M
      have hDiffCard := Finset.card_sdiff_add_card_inter N M
      have hEqDiff : S.val \ T.val = N \ M := by
        ext z
        dsimp only [N, M]
        simp only [Finset.mem_sdiff, mem_minimumNeighbors]
        constructor
        · rintro ⟨hzS, hzT⟩
          have hzu : z ≠ u := fun he => hzT (he ▸ huTM)
          have hAdj : (G).Adj u z := by
            by_contra hm
            have hzP := (mem_minimumTail G).mpr ⟨hzS, hzu, hm⟩
            rw [hTail] at hzP
            exact hzT ((mem_minimumTail G).mp hzP).1
          exact ⟨⟨hzS, hAdj⟩, fun h => hzT h.1⟩
        · rintro ⟨⟨hzS, hzAdj⟩, hzM⟩
          exact ⟨hzS, fun hzT => hzM ⟨hzT, hzAdj⟩⟩
      have hCards : N.card = M.card := by dsimp [N, M]; rw [hTail] at hSumS; omega
      have hMMax : M.card ≤ 2 := hMax
      have hByCard : (N \ M).card ≤ 1 := by
        by_cases hSmall : N.card ≤ 1
        · exact (Finset.card_le_card Finset.sdiff_subset).trans hSmall
        · omega
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx) (by
        rw [hEqDiff, Finset.card_singleton]
        exact hByCard)).symm
    exact use_same_min hn twisted huS huT hT huSM Finset.subset_union_left hS hBefore hx hSX
  have hNew := Finset.sdiff_nonempty.mpr hSub
  have hPos : 0 < (C u T.val).card := by
    by_contra! hZero
    have hSZero : C u S.val = ∅ := Finset.card_eq_zero.mp (by omega)
    have hTZero : C u T.val = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hSame (hSZero.trans hTZero.symm)
  by_cases hOne : (C u T.val).card = 1
  · exact one_neighbor_mixed hn twisted huS huT hS hT hOrdered hOne hNew
  · exact two_neighbor_mixed hn twisted huS huT hT (hCount.trans hMax) (by omega) hNew

end

end LadderRowFacts

namespace LadderRowFacts

section

open BipartiteLadder LadderBlockedFour HexFour

variable {n : ℕ} [NeZero n] (hn : 5 ≤ n) (twisted : Bool)

local instance : LinearOrder (Vertex n) := snakeOrder n
local instance : PartialOrder (Vertex n) := (snakeOrder n).toPartialOrder
local instance : Preorder (Vertex n) := (snakeOrder n).toPreorder
local instance : LT (Vertex n) := (snakeOrder n).toLT
local instance : LE (Vertex n) := (snakeOrder n).toLE

local notation "G" => rows hn twisted
local notation "p" => a1 hn
local notation "d" => b1 hn
local notation "r" => b0 hn
local notation "s" => q hn twisted
local notation "D" => firstBlockedTarget hn twisted
local notation "E" => seamBlockedTarget hn twisted
local notation "Fours" => DisconnectedSet G 4

/-- At the first blocked target the sole neighbor is `d`, and `r` is
the only tail vertex adjacent to it. -/
private theorem first_target_contacts :
    minimumNeighbors G p D = {d} ∧ blockContacts G p D = {r} := by
  classical
  have hpd : (G).Adj p d := by
    have h : d ∈ (G).commonNeighbors p r := by
      rw [commonNeighbors_a1_b0]
      exact Set.mem_insert_of_mem _ rfl
    exact h.1
  have hdr : (G).Adj d r := by
    have h : d ∈ (G).commonNeighbors p r := by
      rw [commonNeighbors_a1_b0]
      exact Set.mem_insert_of_mem _ rfl
    exact h.2.symm
  have hps : ¬ (G).Adj p s := initialNeighbors_independent hn twisted
    (by simp [initialNeighbors]) (by simp [initialNeighbors])
  have hpr : ¬ (G).Adj p r := initialNeighbors_independent hn twisted
    (by simp [initialNeighbors]) (by simp [initialNeighbors])
  have hds : ¬ (G).Adj d s := fun h => q_not_adj_b1 hn twisted h.symm
  have hrp : r ≠ p := by
    intro h
    have := congrArg Prod.snd h
    contradiction
  have hC : minimumNeighbors G p D = {d} := by
    simp [minimumNeighbors, firstBlockedTarget, initialNeighbors, Finset.filter_insert,
      Finset.filter_singleton, hpd, hps, hpr]
  refine ⟨hC, ?_⟩
  rw [blockContacts_of_singleton G hC]
  simp [firstBlockedTarget, initialNeighbors, Finset.filter_insert, Finset.filter_singleton,
    hrp, hdr.ne.symm, hdr, hds]

/-- A decrease in the saved contact prefix for the first blocked target
gives the required decrease in the full within-minimum comparison. -/
private theorem first_target_before_of_contact_lt {w v : Vertex n}
    (hw : w ∉ D) (hpU : p ∈ insert w ((D).erase v))
    (hlt : neighborContactKey G snakeRank p (insert w ((D).erase v)) <
      neighborContactKey G snakeRank p D) :
    SameMinimumBefore G p (insert w ((D).erase v)) D := by
  classical
  let U := insert w ((D).erase v)
  change SameMinimumBefore G p U D
  have hpD : p ∈ D := by simp [firstBlockedTarget, initialNeighbors]
  have hdD : d ∈ D := by simp [firstBlockedTarget]
  have hrD : r ∈ D := by simp [firstBlockedTarget, initialNeighbors]
  obtain ⟨hC, hContacts⟩ := first_target_contacts hn twisted
  change neighborContactKey G snakeRank p U < neighborContactKey G snakeRank p D at hlt
  simp only [neighborContactKey, hC, hContacts, Finset.card_singleton,
    Finset.image_singleton, Finset.sort_singleton, Prod.Lex.toLex_lt_toLex] at hlt
  rcases hlt with hCount | ⟨hCount, hRank | ⟨hRank, hContactsLt⟩⟩
  · exact Or.inl (show (minimumNeighbors G p U).card < (minimumNeighbors G p D).card by
      simpa only [hC, Finset.card_singleton] using hCount)
  · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hCount
    rw [hb, Finset.image_singleton, Finset.sort_singleton] at hRank
    have hbd : b < d := by
      change snakeRank b < snakeRank d
      exact (List.lex_singleton_iff _ _).mp hRank
    have hUD : minimumNeighbors G p U = {b} := hb
    have hTD : minimumNeighbors G p D = {d} := hC
    refine Or.inr (Or.inl ⟨by simp [hUD, hTD], ?_⟩)
    rw [hUD, hTD]
    refine ⟨b, by simp [hbd.ne], ?_⟩
    intro y hy
    have hyd := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hy).1
    exact hyd ▸ hbd
  · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hCount
    rw [hb, Finset.image_singleton, Finset.sort_singleton] at hRank
    have hbd := snakeRank_injective (List.cons.inj hRank).1
    have hUC : minimumNeighbors G p U = {d} := hbd ▸ hb
    have hEmpty : blockContacts G p U = ∅ :=
      Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hContactsLt)
    have hNoContact {x : Vertex n} (hx : x ∈ U) (hxp : x ≠ p) (hxd : x ≠ d) :
        ¬ (G).Adj d x := by
      intro h
      have hm : x ∈ blockContacts G p U := by
        rw [blockContacts_of_singleton G hUC, Finset.mem_filter]
        exact ⟨hx, hxp, hxd, h⟩
      exact Finset.notMem_empty _ (hEmpty ▸ hm)
    have hrData : r ≠ p ∧ r ≠ d ∧ (G).Adj d r := by
      have hm : r ∈ blockContacts G p D := by simp [hContacts]
      rwa [blockContacts_of_singleton G hC, Finset.mem_filter, and_iff_right hrD] at hm
    have hrU : r ∉ U := fun h => hNoContact h hrData.1 hrData.2.1 hrData.2.2
    have hrv : r = v := by
      by_contra h
      exact hrU (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hrD⟩))
    have hwU : w ∈ U := Finset.mem_insert_self _ _
    have hwMiss := hNoContact hwU (fun h => hw (h ▸ hpD)) (fun h => hw (h ▸ hdD))
    have hNeighbors : minimumNeighbors G p U = minimumNeighbors G p D := hUC.trans hC.symm
    refine Or.inr (Or.inr ⟨hNeighbors, Or.inr ⟨d, hC, w, ?_, ?_⟩⟩)
    · rw [← sdiff_eq_of_neighbors_eq G hpU hpD hNeighbors]
      exact Finset.mem_sdiff.mpr ⟨hwU, hw⟩
    · rw [← sdiff_eq_of_neighbors_eq G hpD hpU hNeighbors.symm]
      intro y hy
      obtain ⟨hyD, hyU⟩ := Finset.mem_sdiff.mp hy
      have hyv : y = v := by
        by_contra h
        exact hyU (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hyD⟩))
      rw [hyv, ← hrv]
      simp [oneNeighborRank, hwMiss, hrData.2.2, Prod.Lex.toLex_lt_toLex]

/-- The first blocked target has an exchange in the full ladder order
from every distinct disconnected four-set. -/
private theorem exchange_at_first_target {S T : Fours} (hT : T.val = D) (hne : S.val ≠ T.val) :
    KeyExchange hn twisted S T := by
  classical
  obtain ⟨w, hw, v, hv, hc, hcut, hdiff, hpU, hleU, hUn, hDn, hprefix⟩ :=
    exchange_into_first_target hn twisted S.property.1 (hT ▸ hne) S.property.2
  let U : Fours := ⟨insert w ((D).erase v), hc, hcut⟩
  have hu : fourMinimum U = p := fourMinimum_eq hpU hleU
  have hpT : p ∈ T.val := by simp [hT, firstBlockedTarget, initialNeighbors]
  have hoT := (exceptional_targets hn twisted T.val (Or.inl hT)).2.2.1
  have hleT (y : Vertex n) (hy : y ∈ T.val) : snakeRank p ≤ snakeRank y := by
    by_cases h : y = p
    · exact h ▸ le_rfl
    · exact (a1_lt_of_ne_initial hn (fun he => hoT (he ▸ hy)) h).le
  have ht : fourMinimum T = p := fourMinimum_eq hpT hleT
  have htRank : snakeMinimum D hDn = p :=
    snakeMinimum_eq (hT ▸ hpT) (fun y hy => hleT y (hT.symm ▸ hy))
  have huRank : snakeMinimum (insert w ((D).erase v)) hUn = p :=
    snakeMinimum_eq hpU hleU
  simp only [fourCutOrderPrefix, Prod.Lex.toLex_lt_toLex, huRank, htRank] at hprefix
  refine ⟨U, ?_, w, ?_, ?_⟩
  · have frontLt := exceptionalBlockKey_lt_iff hn twisted (S := U) (T := T)
    have frontLtRev := exceptionalBlockKey_lt_iff hn twisted (S := T) (T := U)
    rcases hprefix with hfront | ⟨hfront, hlocal⟩
    · apply Prod.Lex.toLex_lt_toLex.mpr
      exact Or.inl (frontLt.mp (by simpa only [hT] using hfront))
    · have hfront' : exceptionalBlockKey E U.val (fourNonempty U) =
          exceptionalBlockKey E T.val (fourNonempty T) := by simpa only [hT] using hfront
      have hEq := le_antisymm
        (le_of_not_gt (fun h => (lt_irrefl _) (hfront' ▸ frontLtRev.mpr h)))
        (le_of_not_gt (fun h => (lt_irrefl _) (hfront' ▸ frontLt.mpr h)))
      have hBefore := first_target_before_of_contact_lt hn twisted
        (Finset.mem_sdiff.mp hw).2 hpU hlocal
      apply Prod.Lex.toLex_lt_toLex.mpr
      refine Or.inr ⟨hEq, ?_⟩
      rw [hu, ht, hT]
      exact (blockKey_lt_iff G _ _ _).mpr hBefore
  · simpa only [hT] using hw
  · simpa only [U, hT] using hdiff

private theorem different_minimum {S T : Fours} (hLt : fourMinimum S < fourMinimum T)
    (hT : T.val ≠ D) (hT' : T.val ≠ E) :
    KeyExchange hn twisted S T := by
  classical
  let w := fourMinimum S
  have hlt (y : Vertex n) (hy : y ∈ T.val) : w < y :=
    hLt.trans_le (Finset.min'_le _ _ hy)
  have hwt : w ∉ T.val := fun hm => (lt_irrefl w) (hlt _ hm)
  have hUnblocked : ¬ Blocked G T.val w := by
    intro h
    exact ((blocked_earlier_iff hn twisted T.property.1 T.property.2 (hlt : _)).mp h).2.elim hT hT'
  simp only [Blocked, not_forall, not_not] at hUnblocked
  obtain ⟨v, hv, hcut⟩ := hUnblocked
  obtain ⟨hc, hdiff⟩ := replacement_card_and_sdiff hwt hv
  have hU : (insert w (T.val.erase v)).Nonempty := ⟨w, Finset.mem_insert_self _ _⟩
  let U : Fours := ⟨_, hc.trans T.property.1, (hasCut_iff_induce_disconnected G hU).mp hcut⟩
  have hmin : fourMinimum U = w :=
    fourMinimum_eq (Finset.mem_insert_self _ _) (fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact le_rfl
      · exact (hlt y (Finset.mem_of_mem_erase hy)).le)
  exact ⟨U, key_lt_of_min_lt hn twisted (hmin.trans_lt hLt),
    w, Finset.mem_sdiff.mpr ⟨fourMinimum_mem S, hwt⟩, hdiff⟩

/-- Different minima always admit an exchange in the full ladder order,
including both blocked targets. -/
private theorem exchange_different_minima {S T : Fours} (hlt : fourMinimum S < fourMinimum T) :
    KeyExchange hn twisted S T := by
  have hne : S.val ≠ T.val := fun h => (ne_of_lt hlt) (congrArg fourMinimum (Subtype.ext h))
  by_cases hE : T.val = E
  · exact exchange_at_seam hn twisted hE hne
  by_cases hD : T.val = D
  · exact exchange_at_first_target hn twisted hD hne
  exact different_minimum hn twisted hlt hD hE


/-- Every earlier deleted set supplies a vertex for a one-vertex exchange. -/
private theorem fourCutOrder_exchange {S T : DisconnectedSet (rows hn twisted) 4}
    (hST : (fourCutOrder hn twisted).lt S T) :
    ∃ U : DisconnectedSet (rows hn twisted) 4, (fourCutOrder hn twisted).lt U T ∧
      ∃ w ∈ S.val \ T.val, U.val \ T.val = {w} := by
  unfold fourCutOrder at hST ⊢
  change key hn twisted S < key hn twisted T at hST
  change KeyExchange hn twisted S T
  rcases key_split hn twisted hST with hMin | ⟨hMin, _⟩
  · exact exchange_different_minima hn twisted hMin
  · exact exchange_equal_minima hn twisted hMin hST

/-- The four-cut complex is shellable for either seam at every size at least five. -/
private theorem shellable_of_fourCutOrder : HasCutShelling (rowGraph n twisted (by omega)) 4 := by
  change HasCutShelling (rows hn twisted) 4
  exact (hasCutShelling_iff_exists_exchange_order (rows hn twisted) 4).mpr
    ⟨fourCutOrder hn twisted, fun {_ _} h => fourCutOrder_exchange hn twisted h⟩

end

end LadderRowFacts

namespace BipartiteLadder

/-- The four-cut complex is shellable for both ladder seams at every size at least five. -/
theorem rowGraph_hasCutShelling_four (n : ℕ) (hn : 5 ≤ n) (twisted : Bool) :
    letI : NeZero n := ⟨by omega⟩
    HexFour.HasCutShelling (rowGraph n twisted (by omega)) 4 := by
  let : NeZero n := ⟨by omega⟩
  exact LadderRowFacts.shellable_of_fourCutOrder hn twisted

end BipartiteLadder
