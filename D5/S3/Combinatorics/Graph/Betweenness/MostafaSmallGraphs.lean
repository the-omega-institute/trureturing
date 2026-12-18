/- GID: D5/S3/Combinatorics/Graph/Betweenness/MostafaSmallGraphs
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Graph/Betweenness/MostafaSmallGraphs.claim; result=D5/S3/Combinatorics/Graph/Betweenness/MostafaSmallGraphs.result; claim=D5/S3/Combinatorics/Graph/Betweenness/MostafaSmallGraphs.claim
   digest: Exclude strict degree–betweenness reversal at diversity two through order seven. -/

import D5.S3.Combinatorics.Graph.Betweenness.BoundedGeodesics
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.PrefixCover
import Batteries.Tactic.OpenPrivate

/-! The lower-bound obligation in Mostafa's Problem 4 is to exclude connected
graphs of order one through seven, with two degree values and strict reversal
across degree classes. The Yoshida catalogues cover these orders up to
relabeling and complement. We check both orientations of every entry. -/

open SimpleGraph Finset MostafaBoundedGeodesics MostafaGeometry YoshidaCycleProbe
open scoped Sym2

namespace MostafaSmallGraphs

private def coloredGraph {n : ℕ} (c : Coloring n) (swap : Bool) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ (c s(a, b) ^^ swap) = true
  symm := ⟨by
    intro a b h
    rw [Sym2.eq_swap]
    exact ⟨h.1.symm, h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance {n : ℕ} (c : Coloring n) (swap : Bool) :
    DecidableRel (coloredGraph c swap).Adj := fun a b => by
  change Decidable (a ≠ b ∧ (c s(a, b) ^^ swap) = true)
  infer_instance

private def catalogSize : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 6
  | 5 => 18
  | 6 => 78
  | 7 => 522
  | _ => 0

private def catalog : ℕ → ℕ → ℕ
  | 1 => catalog1
  | 2 => catalog2
  | 3 => catalog3
  | 4 => catalog4
  | 5 => catalog5
  | 6 => catalog6
  | 7 => catalog7
  | _ => fun _ => 0

private def excludes {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] : Bool :=
  decide ((univ.image fun v => G.degree v).card ≠ 2) ||
  decide (∃ t, (firstWalkLength G 0 t).isNone = true) ||
  decide (∃ x y, G.degree x < G.degree y ∧ score G x ≤ score G y)

private def checkEntry (n i : ℕ) : Bool :=
  let c := packedColoring (n + 1) (catalog (n + 1) i)
  excludes (coloredGraph c false) && excludes (coloredGraph c true)

private theorem check_through_six (n i : ℕ) (hn : n < 6) (hi : i < catalogSize (n + 1)) :
    checkEntry n i = true := by
  interval_cases n
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 0) 0 1 = true)
      i (Nat.zero_le _) hi
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 1) 0 1 = true)
      i (Nat.zero_le _) hi
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 2) 0 2 = true)
      i (Nat.zero_le _) hi
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 3) 0 6 = true)
      i (Nat.zero_le _) hi
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 4) 0 18 = true)
      i (Nat.zero_le _) hi
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 5) 0 78 = true)
      i (Nat.zero_le _) hi

set_option maxHeartbeats 3500000 in
private theorem check_seven (i : ℕ) (hi : i < 522) : checkEntry 6 i = true := by
  by_cases hi18 : i < 18
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 0 18 = true)
      i (by omega) (by omega)
  by_cases hi36 : i < 36
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 18 18 = true)
      i (by omega) (by omega)
  by_cases hi54 : i < 54
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 36 18 = true)
      i (by omega) (by omega)
  by_cases hi72 : i < 72
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 54 18 = true)
      i (by omega) (by omega)
  by_cases hi90 : i < 90
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 72 18 = true)
      i (by omega) (by omega)
  by_cases hi108 : i < 108
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 90 18 = true)
      i (by omega) (by omega)
  by_cases hi126 : i < 126
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 108 18 = true)
      i (by omega) (by omega)
  by_cases hi144 : i < 144
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 126 18 = true)
      i (by omega) (by omega)
  by_cases hi162 : i < 162
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 144 18 = true)
      i (by omega) (by omega)
  by_cases hi180 : i < 180
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 162 18 = true)
      i (by omega) (by omega)
  by_cases hi198 : i < 198
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 180 18 = true)
      i (by omega) (by omega)
  by_cases hi216 : i < 216
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 198 18 = true)
      i (by omega) (by omega)
  by_cases hi234 : i < 234
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 216 18 = true)
      i (by omega) (by omega)
  by_cases hi252 : i < 252
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 234 18 = true)
      i (by omega) (by omega)
  by_cases hi270 : i < 270
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 252 18 = true)
      i (by omega) (by omega)
  by_cases hi288 : i < 288
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 270 18 = true)
      i (by omega) (by omega)
  by_cases hi306 : i < 306
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 288 18 = true)
      i (by omega) (by omega)
  by_cases hi324 : i < 324
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 306 18 = true)
      i (by omega) (by omega)
  by_cases hi342 : i < 342
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 324 18 = true)
      i (by omega) (by omega)
  by_cases hi360 : i < 360
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 342 18 = true)
      i (by omega) (by omega)
  by_cases hi378 : i < 378
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 360 18 = true)
      i (by omega) (by omega)
  by_cases hi396 : i < 396
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 378 18 = true)
      i (by omega) (by omega)
  by_cases hi414 : i < 414
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 396 18 = true)
      i (by omega) (by omega)
  by_cases hi432 : i < 432
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 414 18 = true)
      i (by omega) (by omega)
  by_cases hi450 : i < 450
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 432 18 = true)
      i (by omega) (by omega)
  by_cases hi468 : i < 468
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 450 18 = true)
      i (by omega) (by omega)
  by_cases hi486 : i < 486
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 468 18 = true)
      i (by omega) (by omega)
  by_cases hi504 : i < 504
  · exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 486 18 = true)
      i (by omega) (by omega)
  exact checkBlock_sound (by decide +kernel : checkBlock (checkEntry 6) 504 18 = true)
    i (by omega) hi

section Iso

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

private theorem iso_fraction [DecidableEq V] [DecidableEq W] (e : G ≃g H)
    (hG : G.Connected) (v s t : V) :
    pathFraction G v s t = pathFraction H (e v) (e s) (e t) := by
  let forward (p : G.Walk s t) := p.map e.toHom
  let inverse (q : H.Walk (e s) (e t)) :=
    (q.map e.symm.toHom).copy (e.symm_apply_apply s) (e.symm_apply_apply t)
  have hleft (p : G.Walk s t) : inverse (forward p) = p := by
    apply Walk.ext_support
    simp only [forward, inverse, Walk.support_copy, Walk.support_map, List.map_map]
    change p.support.map (fun x => e.symm (e x)) = p.support
    simp
  have hright (q : H.Walk (e s) (e t)) : forward (inverse q) = q := by
    apply Walk.ext_support
    simp only [forward, inverse, Walk.map_copy, Walk.support_copy, Walk.support_map, List.map_map]
    change q.support.map (fun x => e (e.symm x)) = q.support
    simp
  have hH := hG.map e.toHom e.surjective
  have hdist : G.dist s t = H.dist (e s) (e t) := by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist s t
    obtain ⟨q, hq⟩ := hH.exists_walk_length_eq_dist (e s) (e t)
    exact le_antisymm
      (by simpa [inverse, hq] using G.dist_le (inverse q))
      (by simpa [forward, hp] using H.dist_le (forward p))
  have hmem (p : G.Walk s t) :
      forward p ∈ geodesics H (e s) (e t) ↔ p ∈ geodesics G s t := by
    simp [forward, mem_geodesics, hdist]
  have hsupport (p : G.Walk s t) : e v ∈ (forward p).support ↔ v ∈ p.support := by
    simp [forward, List.mem_map, e.injective.eq_iff]
  have hden : (geodesics G s t).card = (geodesics H (e s) (e t)).card := by
    exact Finset.card_bij' (fun p _ => forward p) (fun q _ => inverse q)
      (fun p hp => (hmem p).mpr hp)
      (fun q hq => (hmem (inverse q)).mp (by simpa only [hright q] using hq))
      (fun p _ => hleft p) (fun q _ => hright q)
  have hnum : throughCount G v s t = throughCount H (e v) (e s) (e t) := by
    unfold throughCount
    refine Finset.card_bij' (fun p _ => forward p) (fun q _ => inverse q)
      ?_ ?_ (fun p _ => hleft p) (fun q _ => hright q)
    · intro p hp
      simpa only [mem_filter, hmem, hsupport] using hp
    · intro q hq
      have hr : forward (inverse q) ∈
          ((geodesics H (e s) (e t)).filter fun p => e v ∈ p.support) := by
        simpa only [hright q] using hq
      simpa only [mem_filter, hmem, hsupport] using hr
  simp only [pathFraction, hden, hnum]

private theorem iso_score [LinearOrder W] (e : G ≃g H) (hG : G.Connected) (v : V) :
    MostafaSpearmanGraph.betweenness G v = MostafaSpearmanGraph.betweenness H (e v) := by
  let : LinearOrder V := LinearOrder.lift' e e.injective
  have ordered (a b : V) : a < b ↔ e a < e b := Iff.rfl
  rw [MostafaSpearmanGraph.betweenness_eq_ordered, MostafaSpearmanGraph.betweenness_eq_ordered]
  unfold MostafaGeometry.betweenness
  refine Finset.sum_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨s, t⟩ hp
    simpa only [endpointPairs, mem_filter, mem_univ, true_and, e.injective.ne_iff, ordered] using hp
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ he
    exact Prod.ext (e.injective (congrArg Prod.fst he)) (e.injective (congrArg Prod.snd he))
  · rintro ⟨s, t⟩ hp
    refine ⟨(e.symm s, e.symm t), ?_, ?_⟩
    · rw [endpointPairs, mem_filter] at hp ⊢
      refine ⟨mem_univ _, (ordered _ _).mpr ?_, ?_, ?_⟩
      · simpa only [RelIso.apply_symm_apply] using hp.2.1
      · intro h
        exact hp.2.2.1 (by simpa using congrArg e h)
      · intro h
        exact hp.2.2.2 (by simpa using congrArg e h)
    · simp
  · rintro ⟨s, t⟩ _
    exact iso_fraction e hG v s t

end Iso

private theorem degree_image_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    (univ.image fun v => G.degree v) = (univ.image fun w => H.degree w) := by
  ext k
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨e v, e.degree_eq v⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    exact ⟨v, (e.degree_eq v).symm⟩

section

open private cover1 cover2 cover3 cover4 cover5 cover6 from
  D5.S3.Combinatorics.Graph.YoshidaCycleProbe.PrefixCover
private theorem prefix_coverage (n : ℕ) (hn : n < 7) :
    Covers (n + 1) (catalogSize (n + 1)) (catalog (n + 1)) := by
  interval_cases n
  · exact cover1
  · exact cover2
  · exact cover3
  · exact cover4
  · exact cover5
  · exact cover6
  · exact cover7

end

private theorem excludes_sound {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (hcheck : excludes G = true) (hG : G.Connected)
    (hdegree : (univ.image fun v => G.degree v).card = 2) :
    ∃ x y, G.degree x < G.degree y ∧
      MostafaSpearmanGraph.betweenness G x ≤ MostafaSpearmanGraph.betweenness G y := by
  have hreach (t : Fin (n + 1)) : (firstWalkLength G 0 t).isNone = false := by
    rw [firstWalkLength_eq, ite_eq_left (hG 0 t)]
    rfl
  have hh : ¬ ∃ t, (firstWalkLength G 0 t).isNone = true := by simp [hreach]
  simpa only [excludes, hdegree, ne_eq, not_true_eq_false, hh, decide_false, Bool.false_or,
    decide_eq_true_eq, score_eq_betweenness] using hcheck

private theorem small_graph_pair {n : ℕ} (hn : n < 7) (G : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] (hG : G.Connected)
    (hdegree : (univ.image fun v => G.degree v).card = 2)
    (hchecked : ∀ i < catalogSize (n + 1), checkEntry n i = true) :
    ∃ x y, G.degree x < G.degree y ∧
      MostafaSpearmanGraph.betweenness G x ≤ MostafaSpearmanGraph.betweenness G y := by
  classical
  let c : Coloring (n + 1) := fun edge => decide (edge ∈ G.edgeSet)
  obtain ⟨i, hi, p, swap, hp⟩ := prefix_coverage n hn c
  let c' := packedColoring (n + 1) (catalog (n + 1) i)
  let e : G ≃g coloredGraph c' swap := {
    toEquiv := p
    map_rel_iff' := by
      intro a b
      change (p a ≠ p b ∧ (c' s(p a, p b) ^^ swap) = true) ↔ G.Adj a b
      by_cases hab : a = b
      · subst b
        simp
      · rw [← hp a b hab]
        simp [p.injective.ne hab, c, SimpleGraph.mem_edgeSet] }
  have hcheck : excludes (coloredGraph c' swap) = true := by
    have h := Bool.and_eq_true_iff.mp (hchecked i hi)
    cases swap
    · exact h.1
    · exact h.2
  have hconn := hG.map e.toHom e.surjective
  have hdiv : (univ.image fun w => (coloredGraph c' swap).degree w).card = 2 := by
    rwa [← degree_image_eq e]
  obtain ⟨x, y, hd, hb⟩ := excludes_sound _ hcheck hconn hdiv
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  exact ⟨x, y, by simpa only [e.degree_eq] using hd,
    (iso_score e hG x).trans_le (hb.trans_eq (iso_score e hG y).symm)⟩

/-- The strict cross-class reversal required for an order below eight in
Mostafa's two-degree problem. -/
def claim : Prop :=
  ∃ (n : Fin 7) (G : SimpleGraph (Fin (n.val + 1))),
    letI := Classical.decRel G.Adj
    G.Connected ∧ (univ.image fun v => G.degree v).card = 2 ∧
      ∀ x y, G.degree x < G.degree y →
        MostafaSpearmanGraph.betweenness G y < MostafaSpearmanGraph.betweenness G x

/-- The finite catalogues rule out strict reversal at every order below eight. -/
theorem result : ¬ claim := by
  rintro ⟨n, G, hG, hdegree, hstrict⟩
  letI := Classical.decRel G.Adj
  have hchecked (i : ℕ) (hi : i < catalogSize (n.val + 1)) : checkEntry n.val i = true := by
    by_cases h : n.val < 6
    · exact check_through_six n.val i h hi
    · have hn6 : n.val = 6 := by have := n.isLt; omega
      rw [hn6] at hi ⊢
      exact check_seven i hi
  obtain ⟨x, y, hd, hb⟩ := small_graph_pair n.isLt G hG hdegree hchecked
  exact (not_lt_of_ge hb) (hstrict x y hd)

/-- Every connected graph of order below eight with two degree values has a
cross-class pair whose betweenness fails strict reversal. -/
theorem exists_nondiscordant {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hn : Fintype.card V < 8)
    (hdegree : (univ.image fun v => G.degree v).card = 2) :
    ∃ x y, G.degree x < G.degree y ∧
      MostafaSpearmanGraph.betweenness G x ≤ MostafaSpearmanGraph.betweenness G y := by
  let n := Fintype.card V - 1
  have := hG.nonempty
  have hcard : Fintype.card V = n + 1 := by
    have := Fintype.card_pos (α := V)
    omega
  let e := (Fintype.equivFin V).trans (finCongr hcard)
  let H := G.comap e.symm
  let : DecidableRel H.Adj := Classical.decRel H.Adj
  let iso : G ≃g H := (SimpleGraph.Iso.comap e.symm G).symm
  have hconn := hG.map iso.toHom iso.surjective
  have hdiv : (univ.image fun w => H.degree w).card = 2 := by
    rwa [← degree_image_eq iso]
  have hn' : n < 7 := by omega
  by_contra h
  apply result
  refine ⟨⟨n, hn'⟩, H, hconn, hdiv, ?_⟩
  intro x y hd
  obtain ⟨x, rfl⟩ := iso.surjective x
  obtain ⟨y, rfl⟩ := iso.surjective y
  rw [← iso_score iso hG y, ← iso_score iso hG x]
  exact lt_of_not_ge fun hb => h ⟨x, y, by simpa only [iso.degree_eq] using hd, hb⟩

end MostafaSmallGraphs
