/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog
   mirror-E: none
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Checked vertex augmentations certify a connected subcubic graph catalog. -/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sublists
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Augmentation certificates for connected subcubic graphs -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCatalog

open Finset SimpleGraph

private def index (x y : ℕ) : ℕ :=
  let high := max x y
  high * (high - 1) / 2 + min x y

/-- A bit code in lower-triangular edge order. -/
def decode (n code : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ code.testBit (index x y) = true
  symm := by
    refine ⟨fun {x y} h => ?_⟩
    exact ⟨h.1.symm, by simpa only [index, max_comm (y : ℕ) x, min_comm (y : ℕ) x] using h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n code : ℕ) : DecidableRel (decode n code).Adj := fun x y => by
  exact inferInstanceAs (Decidable (x ≠ y ∧ code.testBit (index x y) = true))

private def extend {n : ℕ} (G : SimpleGraph (Fin n)) (N : Finset (Fin n)) :
    SimpleGraph (Option (Fin n)) where
  Adj
    | none, none => False
    | none, some y => y ∈ N
    | some x, none => x ∈ N
    | some x, some y => G.Adj x y
  symm := by
    constructor
    rintro (_ | x) (_ | y) <;> intro h <;> first | exact h | exact G.adj_symm h
  loopless := by constructor; rintro (_ | v) <;> exact (by first | exact id | exact G.irrefl)

private instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (N : Finset (Fin n)) :
    DecidableRel (extend G N).Adj
  | none, none => isFalse id
  | none, some y => inferInstanceAs (Decidable (y ∈ N))
  | some x, none => inferInstanceAs (Decidable (x ∈ N))
  | some x, some y => inferInstanceAs (Decidable (G.Adj x y))

private def allowed {n : ℕ} (code : ℕ) (N : Finset (Fin n)) : Prop :=
  N.Nonempty ∧ N.card ≤ 3 ∧ ∀ v ∈ N, ((decode n code).neighborFinset v).card < 3

private instance {n : ℕ} (code : ℕ) (N : Finset (Fin n)) : Decidable (allowed code N) := by
  unfold allowed
  infer_instance

/-- One row of augmentation certificates, with a child code and a packed permutation. -/
def Certificates (n : ℕ) := Finset (Fin n) → ℕ × ℕ

private def permutation {n : ℕ} (code : ℕ) (v : Option (Fin n)) : Fin (n + 1) :=
  let i := v.elim n Fin.val
  Fin.ofNat (n + 1) (code / (n + 1) ^ i % (n + 1))

private def checksIso {n : ℕ} (p c perm : ℕ) (N : Finset (Fin n)) : Prop :=
  let f : Option (Fin n) → Fin (n + 1) := permutation perm
  (∀ x y, f x = f y → x = y) ∧
    ∀ x y, (decode (n + 1) c).Adj (f x) (f y) ↔ (extend (decode n p) N).Adj x y

private instance {n : ℕ} (p c perm : ℕ) (N : Finset (Fin n)) :
    Decidable (checksIso p c perm N) := by
  unfold checksIso
  infer_instance

private theorem checkedIso {n : ℕ} {p c perm : ℕ} {N : Finset (Fin n)}
    (h : checksIso p c perm N) :
    Nonempty (extend (decode n p) N ≃g decode (n + 1) c) := by
  have hb := (Fintype.bijective_iff_injective_and_card (permutation (n := n) perm)).2
    ⟨h.1, by simp⟩
  exact ⟨⟨Equiv.ofBijective (permutation perm) hb, fun {_ _} => h.2 _ _⟩⟩

private def candidates (n : ℕ) : Finset (Finset (Fin n)) :=
  univ.powersetCard 1 ∪ univ.powersetCard 2 ∪ univ.powersetCard 3

/-- Check every nonempty neighborhood of size at most three that keeps the degrees subcubic. -/
def checkRow {n : ℕ} (children : List ℕ) (p : ℕ) (row : Certificates n) : Bool :=
  decide (∀ N ∈ candidates n, allowed p N →
    (row N).1 ∈ children ∧ checksIso p (row N).1 (row N).2 N)

/-- Each connected subcubic graph at the given order has an isomorphic representative. -/
def Covers (n : ℕ) (codes : List ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
    (∀ v, (G.neighborFinset v).card ≤ 3) → ∃ p ∈ codes, Nonempty (G ≃g decode n p)

private theorem remove {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) :
    (G.comap v.succAbove).Connected ↔ (G.induce {v}ᶜ).Connected := by
  let e : Fin n ≃ ↥({v}ᶜ : Set (Fin (n + 1))) := finSuccAboveEquiv v
  let ei : G.comap v.succAbove ≃g G.induce {v}ᶜ :=
    ⟨e, fun {_ _} => Iff.rfl⟩
  exact ei.connected_iff

private theorem candidate_of_allowed {n p : ℕ} {N : Finset (Fin n)}
    (h : allowed p N) : N ∈ candidates n := by
  simp only [candidates, mem_union, mem_powersetCard, subset_univ, true_and]
  have := card_pos.mpr h.1
  have := h.2.1
  omega

private theorem covers_succ_of_iso {n : ℕ} (hn : 0 < n) {parents children : List ℕ}
    (hprev : Covers n parents)
    (hrows : ∀ p ∈ parents, ∀ N : Finset (Fin n), allowed p N →
      ∃ c ∈ children, Nonempty (extend (decode n p) N ≃g decode (n + 1) c)) :
    Covers (n + 1) children := by
  intro G _ hG hdegree
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨v, hv⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
  let S := G.comap v.succAbove
  let _ : DecidableRel S.Adj := fun x y => by dsimp [S]; infer_instance
  have hmap (x : Fin n) :
      (S.neighborFinset x).map v.succAboveEmb =
        (G.neighborFinset (v.succAbove x)).erase v := by
    ext y
    simp only [mem_map, mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨v.succAbove_ne z, hz⟩
    · rintro ⟨hy, ha⟩
      let z := (finSuccAboveEquiv v).symm ⟨y, hy⟩
      have hz : v.succAbove z = y := congrArg Subtype.val
        ((finSuccAboveEquiv v).apply_symm_apply ⟨y, hy⟩)
      exact ⟨z, by change G.Adj (v.succAbove x) (v.succAbove z); rwa [hz], hz⟩
  have hcard (x : Fin n) : (S.neighborFinset x).card =
      ((G.neighborFinset (v.succAbove x)).erase v).card := by rw [← hmap, card_map]
  obtain ⟨p, hp, ⟨e⟩⟩ := hprev S ((remove G v).2 hv) fun x => by
    rw [hcard]
    exact (card_le_card (erase_subset _ _)).trans (hdegree _)
  let N : Finset (Fin n) := univ.filter fun x => G.Adj v (v.succAbove (e.symm x))
  have hnmap : N.map ((e.symm.toEquiv.toEmbedding).trans v.succAboveEmb) = G.neighborFinset v := by
    ext y
    simp only [N, mem_map, mem_filter, mem_univ, true_and, mem_neighborFinset]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      let z := (finSuccAboveEquiv v).symm ⟨y, hy.symm.ne⟩
      have hz : v.succAbove z = y := congrArg Subtype.val
        ((finSuccAboveEquiv v).apply_symm_apply ⟨y, hy.symm.ne⟩)
      refine ⟨e z, ?_, ?_⟩
      · simpa [Function.Embedding.trans, hz] using hy
      · simp [Function.Embedding.trans, hz]
  have hNcard : N.card = (G.neighborFinset v).card := by rw [← hnmap, card_map]
  have hNnonempty : N.Nonempty := by
    rw [← card_pos, hNcard, card_pos]
    obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    exact ⟨w, (mem_neighborFinset _ _ _).mpr hw⟩
  have hallowed : allowed p N := by
    refine ⟨hNnonempty, hNcard ▸ hdegree v, fun x hx => ?_⟩
    have he : (S.neighborFinset (e.symm x)).map e.toEquiv.toEmbedding =
        (decode n p).neighborFinset x := by
      ext y
      simp only [mem_map, mem_neighborFinset]
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa using (e.map_rel_iff).2 hz
      · intro ha
        exact ⟨e.symm y, (e.symm.map_rel_iff).2 ha, e.apply_symm_apply y⟩
    have hxv : v ∈ G.neighborFinset (v.succAbove (e.symm x)) :=
      (mem_neighborFinset _ _ _).mpr (mem_filter.mp hx).2.symm
    rw [← he, card_map, hcard, card_erase_of_mem hxv]
    have := hdegree (v.succAbove (e.symm x))
    omega
  obtain ⟨c, hc, ⟨ei⟩⟩ := hrows p hp N hallowed
  let ef : G ≃g extend (decode n p) N :=
    { toEquiv := (finSuccEquiv' v).trans (e.toEquiv.optionCongr)
      map_rel_iff' := by
        intro a b
        refine Fin.succAboveCases v ?_ (fun x => ?_) a
        · refine Fin.succAboveCases v ?_ (fun y => ?_) b
          · simp [extend]
          · simp [extend, N]
        · refine Fin.succAboveCases v ?_ (fun y => ?_) b
          · simp [extend, N, adj_comm]
          · simp [extend, e.map_rel_iff, S] }
  exact ⟨c, hc, ⟨ef.trans ei⟩⟩

/-- Checked augmentation rows extend coverage by one vertex. -/
theorem covers_succ {n : ℕ} (hn : 0 < n) {parents children : List ℕ}
    (hprev : Covers n parents)
    (hrows : ∀ p ∈ parents, ∃ row : Certificates n, checkRow children p row = true) :
    Covers (n + 1) children := by
  apply covers_succ_of_iso hn hprev
  intro p hp N hN
  obtain ⟨row, hrow⟩ := hrows p hp
  unfold checkRow at hrow
  have hc := (of_decide_eq_true hrow) N (candidate_of_allowed hN) hN
  exact ⟨(row N).1, hc.1, checkedIso hc.2⟩

/-- The singleton is the starting row for connected graphs. -/
theorem covers_one : Covers 1 [0] := by
  intro G _ _ _
  exact ⟨0, by simp, ⟨⟨Equiv.refl _, by intro x y; fin_cases x; fin_cases y; simp [decode]⟩⟩⟩

private def neighborhoodCode {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  s.fold (· ||| ·) 0 fun x => 2 ^ x.val

private def rowOf {n : ℕ} (data : List (ℕ × ℕ × ℕ)) : Certificates n := fun s =>
  match data.find? (fun e => e.1 == neighborhoodCode s) with
  | some (_, c, p) => (c, p)
  | none => (0, 0)

private def checkLevel {n : ℕ} (children : List ℕ)
    (rows : List (ℕ × List (ℕ × ℕ × ℕ))) : Bool :=
  rows.all fun (p, r) => checkRow (n := n) children p (rowOf r)

private theorem extendLevel {n : ℕ} {parents children : List ℕ}
    {rows : List (ℕ × List (ℕ × ℕ × ℕ))} (hn : 0 < n)
    (hP : Covers n parents) (hparents : rows.map Prod.fst = parents)
    (hr : checkLevel (n := n) children rows = true) : Covers (n + 1) children := by
  apply covers_succ hn hP
  intro p hp
  obtain ⟨⟨q, r⟩, hmem, heq⟩ := List.mem_map.mp (hparents ▸ hp : p ∈ rows.map Prod.fst)
  change q = p at heq
  subst q
  exact ⟨rowOf r, List.all_eq_true.mp hr (p, r) hmem⟩

private def order2 : List ℕ := [1]
private def rows1 : List (ℕ × List (ℕ × ℕ × ℕ)) := [
  (0, [
    (1, 1, 2)]),
  ]

private def order3 : List ℕ := [6, 7]
private def rows2 : List (ℕ × List (ℕ × ℕ × ℕ)) := [
  (1, [
    (1, 6, 11), (2, 6, 15), (3, 7, 21)]),
  ]

private def order4 : List ℕ := [56, 26, 58, 30, 62, 63]
private def rows3 : List (ℕ × List (ℕ × ℕ × ℕ)) := [
  (6, [
    (1, 26, 180), (2, 26, 177), (4, 56, 180), (3, 30, 228),
    (5, 58, 180), (6, 58, 177), (7, 62, 228)]),
  (7, [
    (1, 58, 99), (2, 58, 108), (4, 58, 120), (3, 62, 78),
    (5, 62, 114), (6, 62, 120), (7, 63, 228)]),
  ]

private def order5 : List ℕ := [456, 472, 856, 504, 210, 466, 410, 474, 490, 478]
private def rows4 : List (ℕ × List (ℕ × ℕ × ℕ)) := [
  (56, [
    (1, 456, 2430), (2, 456, 2426), (4, 456, 2386), (3, 472, 2430),
    (5, 472, 2410), (6, 472, 2402), (7, 504, 2930)]),
  (26, [
    (1, 456, 1294), (2, 210, 2430), (4, 210, 1394), (8, 456, 1830),
    (3, 472, 694), (5, 466, 1394), (9, 856, 538), (6, 410, 2930),
    (10, 466, 1826), (12, 472, 1210), (7, 474, 2930), (11, 490, 1294),
    (13, 490, 1830), (14, 474, 2538)]),
  (58, [
    (1, 856, 1138), (2, 466, 2430), (4, 856, 1210), (3, 474, 2430),
    (5, 490, 2430), (6, 474, 2382), (7, 478, 742)]),
  (30, [
    (1, 472, 1394), (2, 472, 1398), (4, 472, 1730), (8, 472, 1830),
    (3, 504, 1398), (5, 474, 1730), (9, 474, 1830), (6, 474, 1726),
    (10, 474, 1826), (12, 504, 1830), (7, 478, 2930), (11, 478, 2830),
    (13, 478, 2642), (14, 478, 2638)]),
  (62, [
    (1, 490, 894), (2, 490, 898), (3, 478, 2430)]),
  (63, [
    ]),
  ]

private def order6 : List ℕ := [13504,
    28864, 11712, 7304, 7368, 14536, 21704, 3464, 7560, 11656, 19848, 25992, 14792, 7384, 6488,
    7512, 13656, 14680, 25944, 26968, 7640, 11736, 7672, 7506, 11602, 11730, 7578, 11674, 14810]
private def rows5 : List (ℕ × List (ℕ × ℕ × ℕ)) := [
  (456, [
    (1, 28864, 14380), (2, 7304, 38310), (4, 7304, 38280), (8, 13504, 15240),
    (3, 7368, 38310), (5, 7368, 38280), (9, 25992, 28595), (6, 7560, 38310),
    (10, 14536, 7435), (12, 14536, 7465), (7, 7384, 8375), (11, 26968, 28805),
    (13, 26968, 28745), (14, 14792, 44790)]),
  (472, [
    (1, 7368, 30750), (2, 7368, 30745), (4, 7560, 30685), (8, 11712, 23010),
    (3, 7384, 38310), (5, 7512, 38310), (9, 26968, 13685), (6, 7512, 38305),
    (10, 26968, 13710), (12, 14792, 7465), (7, 7640, 44790), (11, 11736, 44790),
    (13, 7578, 17015), (14, 7578, 17025)]),
  (856, [
    (1, 21704, 30750), (2, 19848, 29665), (4, 19848, 30685), (3, 13656, 36120),
    (5, 13656, 38310), (6, 14680, 38305), (7, 7578, 10535)]),
  (504, [
    (1, 7384, 17015), (2, 7384, 17025), (4, 7384, 17055), (3, 7640, 30750),
    (5, 7640, 30720), (6, 7640, 30710), (7, 7672, 44790)]),
  (210, [
    (1, 13504, 23645), (2, 13504, 23830), (4, 3464, 22825), (8, 3464, 23010),
    (16, 7304, 23010), (3, 11712, 8530), (5, 11656, 25085), (9, 14536, 12605),
    (17, 19848, 14980), (6, 14536, 12270), (10, 11656, 24730), (18, 19848, 14820),
    (12, 6488, 20670), (20, 7560, 22825), (24, 7560, 23010), (7, 26968, 39375),
    (11, 26968, 39190), (19, 25944, 39375), (13, 14680, 39375), (21, 7506, 22830),
    (25, 13656, 39375), (14, 14680, 39190), (22, 13656, 39190), (26, 7506, 23005),
    (28, 7512, 39375)]),
  (466, [
    (1, 19848, 22720), (2, 25992, 22380), (4, 19848, 22825), (8, 11656, 23010),
    (3, 26968, 6975), (5, 7506, 38310), (9, 14680, 7395), (6, 26968, 7045),
    (10, 11602, 38125), (12, 14680, 7465), (7, 11736, 8415), (11, 11730, 44790),
    (13, 11674, 8835), (14, 11730, 44720)]),
  (410, [
    (1, 14536, 21425), (2, 14536, 17670), (4, 14536, 20485), (8, 14536, 16795),
    (16, 14536, 23010), (3, 14792, 19690), (5, 14680, 10575), (9, 14680, 14055),
    (17, 14792, 22090), (6, 14792, 17055), (10, 14680, 9020), (18, 14680, 14350),
    (12, 14792, 16795), (20, 14680, 15240), (24, 14792, 23010), (7, 7578, 44790),
    (11, 11674, 44790), (19, 7578, 42265), (13, 11674, 41715), (21, 11674, 40740),
    (25, 7578, 40740), (14, 7578, 43240), (22, 11674, 43240), (26, 11674, 40340),
    (28, 7578, 41715)]),
  (474, [
    (2, 26968, 22095), (4, 13656, 15240), (8, 26968, 20345), (6, 7578, 38310),
    (10, 11730, 29670), (12, 7578, 26165), (14, 14810, 44790)]),
  (490, [
    (2, 7506, 30750), (8, 25944, 13800), (10, 11674, 17055)]),
  (478, [
    (8, 11736, 23010)]),
  ]

private theorem covers2 : Covers 2 order2 :=
  extendLevel (rows := rows1) (by decide) covers_one rfl (by decide +kernel)

private theorem covers3 : Covers 3 order3 :=
  extendLevel (rows := rows2) (by decide) covers2 rfl (by decide +kernel)

private theorem covers4 : Covers 4 order4 :=
  extendLevel (rows := rows3) (by decide) covers3 rfl (by decide +kernel)

private theorem covers5 : Covers 5 order5 :=
  extendLevel (rows := rows4) (by decide) covers4 rfl (by decide +kernel)

private theorem covers6 : Covers 6 order6 :=
  extendLevel (rows := rows5) (by decide) covers5 rfl (by decide +kernel)
/-- A checked catalog exists at every positive order at most six. -/
theorem covers_through_six (n : ℕ) (h₁ : 1 ≤ n) (h₆ : n ≤ 6) :
    ∃ codes, Covers n codes := by
  have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, covers_one⟩
  · exact ⟨_, covers2⟩
  · exact ⟨_, covers3⟩
  · exact ⟨_, covers4⟩
  · exact ⟨_, covers5⟩
  · exact ⟨_, covers6⟩

#print axioms covers_through_six

#print axioms covers_one
#print axioms covers_succ

private def edgeBit (p u v : ℕ) : Bool :=
  (u != v) && p.testBit (index u v)

private theorem edgeBit_iff {n p : ℕ} (u v : Fin n) :
    edgeBit p u v = true ↔ (decode n p).Adj u v := by
  simp [edgeBit, decode, Fin.ext_iff]

private def eligible (n p : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun u =>
    ((List.finRange n).filter fun (v : Fin n) => edgeBit p u v).length < 3

private theorem mem_eligible {n p : ℕ} (u : Fin n) :
    u ∈ eligible n p ↔ ((decode n p).neighborFinset u).card < 3 := by
  have h : ((List.finRange n).filter fun (v : Fin n) => edgeBit p u v).toFinset =
      (decode n p).neighborFinset u := by
    ext v
    simp [edgeBit_iff]
  rw [← h, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  simp [eligible]

private def candidateLists (n p : ℕ) : List (List (Fin n)) :=
  let l := eligible n p
  l.sublistsLen 1 ++ l.sublistsLen 2 ++ l.sublistsLen 3

private theorem exists_candidate_list {n p : ℕ} {N : Finset (Fin n)}
    (h : allowed p N) :
    ∃ s ∈ candidateLists n p, s.toFinset = N := by
  let s := (eligible n p).filter fun u => u ∈ N
  have hs : s.toFinset = N := by
    ext u
    simp only [s, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hu => ⟨(mem_eligible u).2 (h.2.2 _ hu), hu⟩⟩
  have hlength : s.length = N.card := by
    have hsnd : s.Nodup := ((List.nodup_finRange _).filter _).filter _
    rw [← hs, List.toFinset_card_of_nodup hsnd]
  refine ⟨s, ?_, hs⟩
  rw [candidateLists]
  have hsub : List.Sublist s (eligible n p) := List.filter_sublist
  simp only [List.mem_append, List.mem_sublistsLen, hsub, true_and, hlength]
  have := card_pos.mpr h.1
  have := h.2.1
  omega

private def maskOf {n : ℕ} : List (Fin n) → ℕ
  | [] => 0
  | u :: us => 2 ^ u.val ||| maskOf us

private theorem testBit_maskOf {n : ℕ} (s : List (Fin n)) (u : Fin n) :
    (maskOf s).testBit u = true ↔ u ∈ s := by
  induction s with
  | nil => simp [maskOf]
  | cons v vs ih =>
    simp only [maskOf, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      ih, List.mem_cons, Fin.val_inj]
    exact or_congr eq_comm Iff.rfl

private def augmentedBit (n p mask u v : ℕ) : Bool :=
  if u = n then (v != n) && mask.testBit v
  else if v = n then mask.testBit u else edgeBit p u v

private def vertexIndex {n : ℕ} (v : Option (Fin n)) : Fin (n + 1) :=
  v.elim (Fin.last n) Fin.castSucc

private theorem vertexIndex_injective {n : ℕ} :
    Function.Injective (vertexIndex (n := n)) := by
  intro u v h
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v => exact (Nat.ne_of_lt v.isLt (congrArg Fin.val h).symm).elim
  | some u =>
    cases v with
    | none => exact (Nat.ne_of_lt u.isLt (congrArg Fin.val h)).elim
    | some v => exact congrArg some (Fin.ext (congrArg (fun i : Fin (n + 1) => i.val) h))

private theorem augmentedBit_iff {n p : ℕ} (s : List (Fin n)) (u v : Option (Fin n)) :
    augmentedBit n p (maskOf s) (vertexIndex u) (vertexIndex v) = true ↔
      (extend (decode n p) s.toFinset).Adj u v := by
  have hlt (a : Fin n) : a.val ≠ n := Nat.ne_of_lt a.isLt
  cases u <;> cases v <;> simp [vertexIndex, augmentedBit, extend, testBit_maskOf, edgeBit_iff, hlt]

private def permDigit (m code i : ℕ) : ℕ :=
  code / m ^ i % m

private def checkPermutation {n : ℕ} (p c perm : ℕ) (s : List (Fin n)) : Bool :=
  let m := n + 1
  let image := permDigit m perm
  let mask := maskOf s
  let indices := List.range m
  indices.all fun u => indices.all fun v =>
    if u < v then
      (image u != image v) &&
        (edgeBit c (image u) (image v) == augmentedBit n p mask u v)
    else true

private theorem checkedPermutation {n p c perm : ℕ} {s : List (Fin n)}
    (h : checkPermutation p c perm s = true) : checksIso p c perm s.toFinset := by
  have check (u v : Option (Fin n)) (huv : (vertexIndex u).val < (vertexIndex v).val) :
      permutation perm u ≠ permutation perm v ∧
        ((decode (n + 1) c).Adj (permutation perm u) (permutation perm v) ↔
          (extend (decode n p) s.toFinset).Adj u v) := by
    have hu : (vertexIndex u).val ∈ List.range (n + 1) := List.mem_range.mpr (vertexIndex u).isLt
    have hv : (vertexIndex v).val ∈ List.range (n + 1) := List.mem_range.mpr (vertexIndex v).isLt
    have hb := List.all_eq_true.mp (List.all_eq_true.mp h _ hu) _ hv
    simp only [ite_eq_left (α := Bool) huv, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hb
    have hval (w : Option (Fin n)) : (permutation perm w).val =
        permDigit (n + 1) perm (vertexIndex w) := by
      cases w <;> simp [vertexIndex, permutation, permDigit, Fin.ofNat]
    refine ⟨fun eq => hb.1 (by simpa only [hval] using congrArg Fin.val eq), ?_⟩
    rw [← edgeBit_iff, ← augmentedBit_iff, hval, hval, hb.2]
  constructor
  · intro u v eq
    rcases lt_trichotomy (vertexIndex u).val (vertexIndex v).val with hlt | heq | hgt
    · exact ((check u v hlt).1 eq).elim
    · exact vertexIndex_injective (Fin.ext heq)
    · exact ((check v u hgt).1 eq.symm).elim
  · intro u v
    rcases lt_trichotomy (vertexIndex u).val (vertexIndex v).val with hlt | heq | hgt
    · exact (check u v hlt).2
    · have := vertexIndex_injective (Fin.ext heq)
      subst v
      simp
    · rw [SimpleGraph.adj_comm _ (permutation perm u), SimpleGraph.adj_comm _ u]
      exact (check v u hgt).2

/-- Extract the digit at a given index from a packed list of fixed-width words. -/
private def word (width data i : ℕ) : ℕ :=
  data / 2 ^ (width * i) % 2 ^ width

private structure PackedCatalog where
  size : ℕ
  width : ℕ
  data : ℕ

private def PackedCatalog.at (c : PackedCatalog) (i : ℕ) : ℕ :=
  word c.width c.data i

private def PackedCatalog.codes (c : PackedCatalog) : List ℕ :=
  (List.range c.size).map c.at

private def checkPackedRow {n : ℕ} (children : PackedCatalog) (indexWidth : ℕ)
    (p data : ℕ) : Bool :=
  let width := indexWidth + Nat.log2 ((n + 1) ^ (n + 1)) + 1
  (candidateLists n p).zipIdx.all fun (s, j) =>
    let entry := word width data j
    let i := entry % 2 ^ indexWidth
    (i < children.size) && checkPermutation p (children.at i) (entry / 2 ^ indexWidth) s

private theorem checkedPackedRow {n : ℕ} {children : PackedCatalog} {indexWidth p data : ℕ}
    (h : checkPackedRow (n := n) children indexWidth p data = true)
    {N : Finset (Fin n)} (hN : allowed p N) :
    ∃ c ∈ children.codes, Nonempty (extend (decode n p) N ≃g decode (n + 1) c) := by
  obtain ⟨s, hs, rfl⟩ := exists_candidate_list hN
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hs
  have hmem : (s, j) ∈ (candidateLists n p).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hj, hget⟩)
  have hcheck := List.all_eq_true.mp h _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  exact ⟨_, List.mem_map.mpr ⟨_, List.mem_range.mpr hcheck.1, rfl⟩,
    checkedIso (checkedPermutation hcheck.2)⟩

private def checkBatch (n : ℕ) (children : PackedCatalog) (indexWidth : ℕ)
    (rows : List (ℕ × ℕ)) : Bool :=
  rows.all fun (p, data) => checkPackedRow (n := n) children indexWidth p data

private theorem extendPackedLevel {n : ℕ} {parents : List ℕ}
    {children : PackedCatalog} {indexWidth : ℕ} {rows : List (ℕ × ℕ)}
    (hn : 0 < n) (hP : Covers n parents) (hparents : rows.map Prod.fst = parents)
    (hr : checkBatch n children indexWidth rows = true) : Covers (n + 1) children.codes := by
  apply covers_succ_of_iso hn hP
  intro p hp N hN
  obtain ⟨⟨q, data⟩, hmem, heq⟩ := List.mem_map.mp (hparents ▸ hp : p ∈ rows.map Prod.fst)
  change q = p at heq
  subst q
  exact checkedPackedRow (List.all_eq_true.mp hr _ hmem) hN

private theorem checkBatch_append {n : ℕ} {children : PackedCatalog} {indexWidth : ℕ}
    {xs ys : List (ℕ × ℕ)}
    (hx : checkBatch n children indexWidth xs = true)
    (hy : checkBatch n children indexWidth ys = true) :
    checkBatch n children indexWidth (xs ++ ys) = true := by
  simpa only [checkBatch, List.all_append, Bool.and_eq_true] using ⟨hx, hy⟩

-- Bound each closed kernel reduction by checking a fixed batch of parent rows.
set_option maxRecDepth 4096
section
set_option linter.style.longLine false
set_option exponentiation.threshold 100000

private def packed7 : PackedCatalog := ⟨64, 21,
  0x396a90ea549372b03b95834cac166560732b03b9c8a4d24466920b3490cad88556c426b62075b10c9d8858ec4267620e3b1039d882ccc40e6621571903b8c81d4644a632233190b18c854c64266320e3190698c82cc640e6320c3190b34881d64438722232910b14884ca441c5220b29103948818a440e4221c6980b34c039a6016730316180e30c0558600ec30382980e14c038a6026e10077080d1c40a4c20166100e1880c9c00⟩

private def rows7Batch0 : List (ℕ × ℕ) := [
  (13504, 0x78d15e1e46b79ab7df73e05ba87fd4e520079970de6cfc379b430d9d50c379b459f644c3a59f50e9fad41723b36ab6ac7aac851e2ccd468e881286f69c41becd11ab7dc38eb7b063ac9c28e7b5095579c0),
  (28864, 0xa3a25468e3fd1aadb146ab6ad1a3a2532ab6c48aac8b22ab6ac8aac8522ab6c4c8b1c10e2c6bc38eb270e39ed43),
  (11712, 0x3a57bb0f7b9ec3e05be4f81b798eb8138e967de3e03178e96ade3e03d7a3a204f6d35f25b4e0c98b2e11639ed45),
  (7304, 0x7ad54eaadb16ea9685b0595b7c7f80e79069998797de70616b7e43abe6c379b6867af49aadb151d0c6571bacb22a9685419aaf21cec5571b6bd586fb3561becd1d521fc35307f0eab6c5254dd7095579c2),
  (7368, 0xaadb1a22cceee73b15b861a1e8aadb17aab6c67721416c6fb3615a81f9e41a65e5231d263ad5d47431950cf7149),
  (14536, 0x30de6e81e717b99acdf4095a3ef0de6e96a0a7d0f86f6d0a713ec7e21eec0f7ba19f1c513590768ea506634cbf42ab6c618d60f9cf30866a859184e24dda6a0714548c5c4358dd223ad5d638a5d215579c4),
  (21704, 0x2ab6c69aadb18e4d05e3a85918e2cced98eb57661e16d9),
  (3464, 0x2ffd55ebff557effd565bff558affd560bff559affd563b0a6f99c851f5b0a6f96ffd5615a7fbd6ffd564b0a6f8ec29be4b0a6f8ac29be0b0a6f86c29bdfb0a6f78f770453dde51dece95820739106eb2cb253d7291b46560ad372dc85055bff55762cc458720ed5937544738a5d295579c55a7f50569fec28b3114d7c15536e90105c851c2)]

private theorem rows7Batch0_checked :
    checkBatch 6 packed7 6 rows7Batch0 = true := by decide +kernel

private def rows7Batch1 : List (ℕ × ℕ) := [
  (7560, 0x30de6ecaadb1c70de6eeaad87c70ddc6ec379bc30de6edc379bbd7a12fb5e89fee3ae05e8eb57796e0ceb1bacb46ab6c6a8e77f8569fedf8e755856a13df1becd3ce1414c7214151c83b547190729c851c5),
  (11656, 0x30de6f13e18dbf0de6f21e771eb0de6f3c379bd30ce6713e06dfb0ce672c3399ce3ae05f8eb57823ae0751bacb42ab6c6b8e77f7c8018768e75581c83b5c1becd40e1414b721415dc83b5838a5d2dc851c6),
  (19848, 0xaadb1baab6c72aad87cd18ee7b8eb81963ad5e68eb81da8f496435cdf8cd742607150535c850595277355c641cb),
  (25992, 0xaadb1c2ab6c74aad87d2aa6bf0358dd98d641e68eb81dd4be0eb35cdf98d74266385053549c7d7527735ce2974d),
  (14792, 0xc379be095a0fc256d7f2fed4f88b33ba22cc4686a0a7c23ae06d8e77fa239d56834cbf44f81b673e0c19ce29751),
  (7384, 0x243abf81b6c3b46fb36d7431fb1c83b6a54ddd395579ce),
  (6488, 0x30de6f9c379beb0bd9fbbbecfef0de6fbc2f67eaeda6fbb5329ead4ca7bb4af5eeffd3fbbeee7eeefb3fab1addeec6b77aada5deec29d7bad229eec29d7ab5329e569fecf5b8633db630e06e901814ad2da5f0af3da81c60411f969c850603e1e769aa1460718e381aa1ecf719133dc851cf577e31d7a1ec75f0af1db624c76e8fb1dc851c7),
  (7512, 0xaadb1f2a95f7c90ecdf241a67caadb1e5c64df172141a1c638e8720edc57c1e797214179c638de5b8337969fd5e)]

private theorem rows7Batch1_checked :
    checkBatch 6 packed7 6 rows7Batch1 = true := by decide +kernel

private def rows7Batch2 : List (ℕ × ℕ) := [
  (13656, 0x2a95f7daadb1ee445b7b720edc9c85064718e3956af965),
  (14680, 0xc379bf30de6fd5f0a9fdc8447d82a5becea66f06a07dce3adefb72141a5c83b736d8c399c85063718e399c851d0),
  (25944, 0x14ae07a5231d894adee2),
  (26968, 0x574efc52317b9db6d713694beddb6d5b5231d954adedf),
  (7640, 0x1c638f8720edb17c156c),
  (11736, 0x1c83b6f),
  (7672, 0x0),
  (7506, 0x14766ffaadb1f8e1ef74773e5e952277754dddd56a1562)]

private theorem rows7Batch2_checked :
    checkBatch 6 packed7 6 rows7Batch2 = true := by decide +kernel

private def rows7Batch3 : List (ℕ × ℕ) := [
  (11602, 0xc379bfeb9ca7fc253bfeb9227f3755dce3a957e387bdccddff737897bf8e297735489dd8e9bbf654dddd8f2ebf6),
  (11730, 0x126f6fd51c75c95579f2),
  (7578, 0x1e0f3fc5b809b96a156e),
  (11674, 0x201e07f46665d1207ef4),
  (14810, 0x0)]

private theorem rows7Batch3_checked :
    checkBatch 6 packed7 6 rows7Batch3 = true := by decide +kernel

private def rows7 : List (ℕ × ℕ) :=
  rows7Batch0 ++
  rows7Batch1 ++
  rows7Batch2 ++
  rows7Batch3

private theorem covers7 : Covers 7 packed7.codes := by
  apply extendPackedLevel (rows := rows7) (indexWidth := 6) (by decide) covers6 rfl
  unfold rows7
  apply checkBatch_append rows7Batch0_checked
  apply checkBatch_append rows7Batch1_checked
  apply checkBatch_append rows7Batch2_checked
  exact rows7Batch3_checked

private def packed8 : PackedCatalog := ⟨194, 28,
  0x1731a484631a481631a480e31a481c3e5881a5d9881a74d886859988625998832599881a599883871cc838718c82a718c81a718c854698c838698c834698c82c698c82a618c826618c816618c80e618c816b34880eb3488349b4881ce1c8816e1c880ee1c8834c9c8826b24881ab248816b24880eb24880e9248886324882a3248826324881a3248816324880e3248864b148854b14884cb148846b148826b14881cb148816b14880eb148864994884c994886271488467148838714882a7148826714881c714881a714880e714885459488643948816614880e6148868590880e5908870390881c390880e390881c6adc00e3f0c00e754c01a734c00e734c058e30c046e30c054ab0c04aab0c0703b0c0683b0c0623b0c04a3b0c0463b0c0383b0c0263b0c01a3b0c0163b0c00e3b0c054e14c00ee14c070714c062714c02c714c02a714c016714c00e714c0e0514c0c8514c0c2514c070514c068514c064514c062514c058514c054514c052514c04c514c046514c038514c02a514c026514c01a514c00e514c018514c038314c016314c0a260cc08a60cc08660cc01a60cc00e60cc00e3b8402674440923444062c984052c984046c984058998406271840527184032718400e71840705984068598406259840585984052598404a59840465984038598400e5984070398405239840c251840625184052518404a5184046518402a5184026518401a518400e518400a518406870c404a70c403870c400e70c40c260c40a460c40a260c408c60c408a60c408660c404a60c402c60c401c60c401a60c400e60c409230c403830c401a30c401630c4064688404c688402c688401c688407038840163884086608400e608401c2884016288401cc9c001ae0c000ee0c006868c006468c002c68c007038c00e060c006860c002a60c003428c0026704007038400⟩

private def rows8Batch0 : List (ℕ × ℕ) := [
  (826368, 0x3835674c4d5943b126a5a1d8935642ec49a96176211ac6ba63eb1a2031f5711018f723180c7b9170060e0d4bc80706ace40234ad72011ac6b902ef1908297e85840ebf18c2075fa10d03afc60681d7e2234149ab447055dda8080aeed084057e81a202bf08d101),
  (461888, 0xfac688267d62641305711f9152868fc8cba3447355d13239ebeb1a20a174458e7afac4c8284deb4424084ecf9292b287cbe94b43e5d4ac85f2fa52c2f975302d7a9cfac688275de22c20beb1a20a5f58990523c28ee061e13b3090f0ab9849742d0e2c3ac68708109cbf0d884ecf86c74ad70489816bd236f63440e87d5c446537ac22281f58d1194de8688a0ef634028b831dc0095323e045fa328072fd0b4038bdd190049bd68801),
  (366656, 0xfac68836221d9f1f814e5fa05f58d10702139af4f5d1307b0beb1a20e566419ebcfac6883a7d63441e014e5f9486b8b70b464297e9a20759dc181ae2f95c358d72c0fac688377d63441dbeb1a20f5f58d107cbf4688175fa3280c2fd0b406d2e099e641f18d509308cde8e2fd1320ace8ca72624318fd216f6328160f19d8865778ca02a1f58d11e0fac688a07d63441c7e11aa089f56810d4fab08872fd0b403c7eb1a0067f588801),
  (1349696, 0xdec688346f63441d28ca33ce5bd8ca074a3285f396f634422b7b1a2105bd0d186ade868c3e6f432a1f2fd1a20697e8ca034bf42d0205fa34423b0e635471bd8d10623c672a186f6328188f19d88603eb1a2483f08d5052e2b98869715e84357e85a0207ee84204),
  (859200, 0x34273e70205d9f4399ba2e21974681ed0977650724d416bb90a1aceeac88d2f70e22e8fa7059b845b41d054f8e8372e2a529ab08f3e4bba641e1d216f168cd9970b462e8b93a5fa22c1ba5dd02cf83eb1a2523b8715093c0a9e8d2ee1950517e85a0283f58d009),
  (243776, 0xfac68849221d9f318a11dfa448877ccc62847ee91599a23ba0a0e7d5acd113eb1240eb3bab2075f1d5afd1a20997e8ca04c97308f354b8347a12fd1a20fc88767ca472e4395f221df3291cb97057d7e05a84e973447063214bf0b990a7b85d3ea1a2263f58d00b),
  (636992, 0x44477e9122257f489a9c8d5e12e642ee8b376886759ba643390335eef888cef922446afc914bb909ba18b11f9152e4c1e7a9720cf3d5fa3442410366ee6481ba773262e47c455fa22c2025dd828f52ee1947a9716870831aa3e23a7d5844553ea1a22a97768108),
  (464064, 0xfac688637d6344322045dfa51f4aca0cafa5650647d634432a029fba517408bf1cb844cf8e7d634433886a7d5b1f58d10ccfa565066029cbf5610d2be62c2e8d72e4426bd98b02d4f7560599f45c9f58d10d05c172e352e43b31a9722c7a00b4ac1e7a5ac6473d4fab2127afd13054cb4acf0c27744783e5f320ca99d99720f8b58f90c21ee899370fac689b96f630430b90ecc249f5681184f73088c27d4344b0fdd0a00e7f588807)]

private theorem rows8Batch0_checked :
    checkBatch 7 packed8 8 rows8Batch0 = true := by decide +kernel

private def rows8Batch1 : List (ℕ × ℕ) := [
  (922816, 0xfac688690d1337c586899bd95e5c434d29485de905c0a73c6829af662d48d3a71afac6886a0535ecb2b59d0656881f33a68d2f21a502d43339cb7b1a2141bd8d10ac1774633e6f2b282d10ba764e43eb1a27c9af4581a4bba2198a7b9844693ea1a2627f588809),
  (1840320, 0x322ecec618a72f870c8bb3c3b7b1a21a146f1a26ca3e899360e8bb33f9721eb13dbd8d10bede56505f43f568089705cd45cb90f4a2e9f50d133),
  (241856, 0xfac6886b7d6344363eb1a21b9f58d10e0fac6886d3444d7c43eb1a21c4ca1acf58373887977d6344393eb1a05b4d1137b10fac681713286be560dce2e25df58d02e4fac6886f3214fadfbeb1a21cdf58d10e8bf46884a4fab282927d4b414ca6ac8ebc3f06a5294fab212927d4b094ca6acf0bc3f06ac295f310d259d1a74504862fd89a3c6b1a274de868a007d6344313ead10369f56811b4f710d0e27b8168753dc434169f56880a),
  (700608, 0x4c89af881685d3d614c19bd95bca434e2fac688751b844fcaa9787525d48cfa92afac688763235ea50acdd941553eaca0ae9f52d0591f83529427d5909613ea584b61776623d5f310d26a7d5845112ee0b4869f56881f4bbb211827b8868853dc0b44477742108),
  (929984, 0xdec6886f6f626437beb1a21ddbca434e0886bd9654437acb2b79484dc110d796ca886f4b657d63443c0fc1ab12d3eaca0b49f52d05a0bba2e1aa7d5909693ea584b4177463355f310d2627d5845153ea1a28a3f06a51c1f83560e27b8868813dc0b44057722306),
  (1618112, 0x1bd8d10e4dec4c8726f290d39b79484dd17e8d109c9f5650604fa9683027d5909853ea584c23c6b1a4d4fab44128fc1ab08c78d2b4423c6b1a21),
  (367808, 0x310a3f6957e8d10d8a5a83e8956509f44a6f5844fd3ea1a27e688b3e7e),
  (472256, 0xfac688797d62643c9a22cfaddf58d10f4650ba7b33286b3d9bdd1a05e8d1177966688d7cb32237b1d28dc1af1dd37aca0c89bd2d0643d290bba27d5909913ea584c873523a744fa90d361d98745a0ecdc22d07ac447353ba23c1a990a7d53cc85e6a9e9ee4580c)]

private theorem rows8Batch1_checked :
    checkBatch 7 packed8 8 rows8Batch1 = true := by decide +kernel

private def rows8Batch2 : List (ℕ × ℕ) := [
  (734400, 0x1ee8d02f640bb3eb35132ecdc9322ef2cd66ec84ca4477a5853d4853cbafd1a05952e05771c66e1e2974bbb281ca7d5a04a13eac22729f50d13b),
  (931008, 0xa323dd6a519e2eb579a90d3e0a1bd8e9566e434deb3e21a6959f02d34a21af2e2d10de97169f521a704bba2c1a25dd10d053eac22749f50d13a),
  (233608, 0xfac6887e6f634440b7ae20605f3b022fede5650817d5c40bfb776046054b0b4eb0a43537584443d7a83eb1a21fdbc748502ddca0a8152d0de2c222c6f541484e7cb08991f5505298fa2c2941f9961f58d11003e3435331ee2c299a1686bcb47cc83a623f44c5311ed4d4198f8b0acc50b0b7a5a3f28e8311ea6a1988f5a560c5086bea5a3e6a1a2c1fa561160fd6340b0fd888c207ea870103eacc4081fb31083cfdd0a01e7f58880f),
  (201864, 0x390d4d589c86a6ac2e0a72e61721a9ab03829cb981c86a6abce435355f721a9aae390d4d575c86a6ab67bca889b721a9aac390d4d565c86a6ab4e43535577053972fb829cb979c14e5cbae0a72e5c7053972db829cb969c14e5cb2e0a72e583fac40cdb829cb95dc86a6aace43535553f6605421dfa04611c14e5caae4353554721a9aa9b829cb94dc86a6aa4e0a72e522223bf0398467b82d0a62ee5c56660f192be323111715c3850d087ea1652bc39194443bf1710eecc450bd70e0442a3bf01e18abe30f11ee5c0c0b98e8c605a7a58513be6210e9fb3204b0efd110587ee8501d3fac4409a029ddc09086afc048833f5033f6640951dfa220a8f795021c7f58880e),
  (234632, 0xdec688876f63444887ca3a619b8899b2e53ba70697d634442b7a5a822c379595108887ee660dec68b20f0d4d5883e51d2b4bf3881991f94741d37b1a220c78ca3abe7f5811811f744c29a90d4dd49484e6e9e7ea870203e62c2999fb3204acfdd0a03684277717),
  (365704, 0x443f74666f6344492eee2063db8899b2cfac688866e2266c79477e22b86e7e052c1bd8d19229af60b30f0d4d5843e51d2babf38819c1f94741e37b1a221078ca3ab6a428f79c56509bc201ae2dd746e898ec27ea870233e62c29817d2b04bce8ca1e606318af23),
  (464008, 0xfac68887141fba333eb1a2229f58d111afac688887d634445a52d71a61133f515c973e81987d6344473eb1a2225bd8d11262a3bf0666e2266c9be113361df0899b14fac6888c7c2266c422077aeb9f0899b163c272e3e2e63a320910fcd56078ae2c6e5bc2c53b0e53972f87ca3a57d7e71033a3f28e83e5ee207418f19475588d73e0b01f58d1562fa560a08fd6340dcf8aa1c287ea870242e63a31897d2b04c4fdd0a03c7f588814),
  (627848, 0xdec6888a6f63444a3eb1a223db8899b30dc44cd857d63444837a5a822981aa3f40fa96a08f6e0a72c28729cb9843e51d2b0bf38819a1f94741cb09517e7439ae2cc2a464e79f0fac68ac303547e647eb1a0727ea870213e62c29917d2b04b4fdd0a04243566747)]

private theorem rows8Batch2_checked :
    checkBatch 7 packed8 8 rows8Batch2 = true := by decide +kernel

private def rows8Batch3 : List (ℕ × ℕ) := [
  (726152, 0xfac688917d6344493eb1a2251f58d112a2159dea07d4b5048a03577a8df52d41247bca88a27d4b504abeb1a224c42ef4adcfac6889611bd7156beb1a225df58d1130fa96a0935062ef603ea5a8259f52d412e3c272e3d2e63a3211f3445a0878ae2c7a5ac647430e53972f07ca3a56d7e7103363f28e83b212eecce8735c597901abbd381f58d15b2fa560a00fd6340ecf8aa1c2c7ea870222e63a3191fb3204b8fdd0a0447f588815),
  (1152136, 0x1bd8d111adec688956e2266cab7a5a8238786a6ac03eb8b0605f9c40cf1772e221078ca3ab23ee898593f5438129f31614bcfd99025e7ee8501f),
  (924808, 0xfac688a57d6344533eae20698d4bb9162fab881a77b8851d33eb1a229cd4d78362f7029ca67b8851d286e8bb1a1772d4116835ed18a0fa96a352eeca122c3e35c4d4837aca8a5fa045c5afc22662c3eb1a2d05b82e53e2dc8761f1c447d540be95827c5f58c83e),
  (240776, 0x35f1a22981172eecc1f58d1930dec68b32fd1a2204b7958270a4273e81),
  (734344, 0xfac688a97d6344553dce206a9747c8574f70899a97d4b50553eb022ea566eca174f73284aa7d4851d48dcc2f1d881b3bd40bbc688a21bb84e3b1112fce80751d46ecbf3881a2206eee50111af8e806ef130ec7ac447433b943c21911af8e7cf59c848677785043),
  (399560, 0x3eb1a22adf58d1158fac688ad74e5c0d63a72e06ade5c0a758fac688ae772e055738d6346b1da23595ae53970ae729cb856ba2358eb1ca72e158e53970ab7b1a2355bd8d11ab1ec688d5aee5c0aac7b814e563d8d11ab9e5c0a75ce88d63ad74e5c0d7391ac6ab1e3446b56f1a235ac78d11ad6be05396b1e3446b5ce46b1aad7688d655bb446b2b1c14e5d58e88d63ab3b111f139c447b8dc991f4ab653705d5b3bc1531b9f054b89ce223ea4e688f7437223e95ad96e0bb16cf82a6a6e688fac27323dd11b90fa5656cb82eccb6647d622731ee889b97d2b216cc7d6224e7ee888373fac44139eb111c64ca9770326a5dc1193977050c991f58864c7d622327f588819),
  (235720, 0x78d6356a1bd8d1b352139f3d8dde341e5bd8d11567ee811874fab28488fba341b4be9590c888177e633e42d2b11fb320548fdd1106c7f588826),
  (366792, 0x135e0a7621f58d1af0d7c68d494deb21edbd8d11587af8119352147f502b284de207eb1a0caa428fe913e42d2af17d2b215d022efd0242b87e45)]

private theorem rows8Batch3_checked :
    checkBatch 7 packed8 8 rows8Batch3 = true := by decide +kernel

private def rows8Batch4 : List (ℕ × ℕ) := [
  (432328, 0xdec688b37d634457990a7baa9f58d1160fac688b23d7c40d53eb1a22c4e6bc2360e0a72eaf605397d98f09cd5d0b976611c7af881923d485e3b27b814eb0fdd023149f5650924688d7d61dd023e386e8d0ee87c15353d3e42d2b097d2b2164ecc81ec27744473d),
  (465096, 0xfac688b37d63445a1df103a98e5dd1170e53970b4729cb859beb1a22d43eb1a362d1a23db1729cb85a9705d99a13845dd2e95943e971b1a1f342f8d11aacfdd023169f5650931f7468379a135e62d111af7567c152e292e0bb32f97d2b21688bb370b452b23e5f),
  (628936, 0x33214f6a9bd8d115ab014fea3580a7f4a1f2169570be9590a852867e46),
  (694472, 0x1bd8d11688c85f5a80bbc4cd907d6346c850ef4ae6d2f650ae4bbb444ab7b1a22b93eaca12a37089f8e307a9ab01f21695811a075f087f588828),
  (727240, 0x1bd8d115e3b851da462a3bc57b705396c081ef4ae4977688c029bb22b92f8d11ab13eaca12ca0b53eac397a23271705d9974fd9902aa52963e5d),
  (1153224, 0xf1ac6accbb970358a6263e661f7468389f2169574fd9902ae7ee88838),
  (1218760, 0x15f881d4cc7851da41c3d7157941af66d0784e6ae45cbb308a4bf344479f9702ab8fdd0231a075717973e0a9a9e1705d9980fd9902b07ee88839),
  (239816, 0xecf8154e1bd8d1b43bbc08d386be345ec7bba05163c6b1a8c1fab8845a9684de1d015deb0aa4273e874fab2841902ecdce91322fcfe42b33e3a)]

private theorem rows8Batch4_checked :
    checkBatch 7 packed8 8 rows8Batch4 = true := by decide +kernel

private def rows8Batch5 : List (ℕ × ℕ) := [
  (243912, 0x3dd1a22d837b1a36a9ee053a757111f5aa7d59421cfcb884d288177e87),
  (702664, 0x1337782f57e8d1168a372d4b45f814e5a25dda22353eaca11a97029f8d),
  (235912, 0x1ba2ec172dca760b94443fabe3068fb1e93ead117c5e6645702fa322b8179a90db0be9486d88887f56b3f6223261fb310928fdd1107e7f58883f),
  (366984, 0xfac688b74d7b2857a6f5942bdf58d1170fa5688b87d63445ca6bc14ebd37a0a75efac688ba7d6045dc9721e95d13ead117e45d83e97235c1f4b9722e8dd10237774080abbba022ee1e4b91af0f25d8232f77c7ec4464d3e8cd4211fb3109350237773280abbb99),
  (236936, 0xfba341e8fe9484d67f588849),
  (466312, 0x2fd1a22f4cf5ac1726509eea53446f6529ef1115c0fe9484e08d11f589),
  (630152, 0xee2c6ac4b712b30c8d037e88),
  (728456, 0x1f2859ae87ea1a8f07f4a426e)]

private theorem rows8Batch5_checked :
    checkBatch 7 packed8 8 rows8Batch5 = true := by decide +kernel

private def rows8Batch6 : List (ℕ × ℕ) := [
  (826760, 0x3dd1a22f4b72ec1727ca174b43e50d65a1fd620614feb0230a7f4a4273),
  (241032, 0x69eb46ed37a0a7669ee650a944c8bbd99fd604644f79484e268897e91),
  (634248, 0x28f8a72c0feb0232c3f58d075),
  (699784, 0x35f1942ed66eca15ea3e2d4af4fa829d91fd62063cfeb0232a66e11795),
  (830856, 0x2fd1a22e0feb103207f581198),
  (367176, 0x135ed1170dec688c13d7c40d40dddc42a9bd8d117e5c68e9984fab44509943eb2b53eaca144374ed0674fab444d27d59426ca6bd90b87f588848),
  (1153608, 0xa17af15e50e778af71614f5429cc29ea9bd8d11805c4ce9952e3474ca971356648b8d2b324a730a7a14fab444f1735e8270fd9910887ee88844),
  (1350216, 0xf59d82dcb98f517e5c68e9942e34acca1735cc268b9af41347ee88846)]

private theorem rows8Batch6_checked :
    checkBatch 7 packed8 8 rows8Batch6 = true := by decide +kernel

private def rows8Batch7 : List (ℕ × ℕ) := [
  (244168, 0x7e6a427c),
  (235864, 0x1cfaa21f4fcd484f27f4a50793fac443c9fb30458cfdd102c67f588863),
  (366936, 0x1dfa046f11a235f548ca1bdaa56889f5b9f446b19ce206ef2870237e94),
  (432472, 0x1cfaa06ecbcace14c7f5881af5650d3d99847eb1c8fdd102cc7f588865),
  (244056, 0x7ee8817b),
  (637272, 0x588f63a4),
  (239954, 0x16be322f0bcb991545f4ac8c12fac6455179732284bdce03465f58c8a1),
  (470354, 0x5f58c8a8)]

private theorem rows8Batch7_checked :
    checkBatch 7 packed8 8 rows8Batch7 = true := by decide +kernel

private def rows8 : List (ℕ × ℕ) :=
  rows8Batch0 ++
  rows8Batch1 ++
  rows8Batch2 ++
  rows8Batch3 ++
  rows8Batch4 ++
  rows8Batch5 ++
  rows8Batch6 ++
  rows8Batch7

private theorem covers8 : Covers 8 packed8.codes := by
  apply extendPackedLevel (rows := rows8) (indexWidth := 8) (by decide) covers7 rfl
  unfold rows8
  apply checkBatch_append rows8Batch0_checked
  apply checkBatch_append rows8Batch1_checked
  apply checkBatch_append rows8Batch2_checked
  apply checkBatch_append rows8Batch3_checked
  apply checkBatch_append rows8Batch4_checked
  apply checkBatch_append rows8Batch5_checked
  apply checkBatch_append rows8Batch6_checked
  exact rows8Batch7_checked

private def packed9 : PackedCatalog := ⟨531, 36,
  0xd2cb2488262c6a488321a92488161a92488192c324880d2c324884a2a324882c2a324882a2a324881c2a324881a2a32488162a324880e2a32488621a324881328324880b28324880728324881c39194882534b14880d34b1488381cb14881338714882634694882a2c694882638594881638594883838394882a3839488621661488261661488196859088136859088076859088154c590880d4c590882c4a59088164a590880e4a590881c2a590881a2a590880e2a590880e70390880770390882a3839088292c49088252c49088232c49088132c490880d2c490880b2c49088072c490880e26490880724490882a16ab0c00e16ab0c00e1a9b0c01c163b0c05258514c01c58514c01a58514c01658514c01558514c01358514c00d58514c00b58514c04652514c01a52514c02a38514c02638514c00738514c0461a514c02a1a514c0261a514c01a1a514c0161a514c00e1a514c01c18514c01618514c01518514c01318514c00718514c0321a60cc01c1a60cc00e1a60cc0151860cc0071860cc00d26738400d343b840131c74440159434440511c34440491c34440431c34440191c34440131c34440071c34440c114344405114344404914344404514344404314344401514344401314344400d14344400714344400b0c34440071d89840072b518400e1b518401a35498401935498400e1d49840133919840260ec9840160ec98403132718402932718402632718402332718401332718400e32718400b32718400732718401526718400d26718403138598402938598402538598402338598400e38598400d3859840073859840293459840162a59840161a598400e1a598405162518404962518404562518400b62518405158518400b58518405452518404a5251840495251840455251840435251840584a51840494a51840434a51840682a51840622a51840612a51840512a51840492a51840462a51840452a51840432a51840312a518402a2a51840292a51840252a51840232a51840132a518400e2a518400d2a518400b2a51840072a51840612651840292651840291c51840701a51840621a51840611a51840381a51840321a51840311a518402c1a518402a1a51840291a51840231a518401c1a51840161a51840131a518400e1a518400d1a51840071a51840450e51840290e518402918518400718518402332318401332318400e32318400b32318400732318408312318402a12318402312318401a12318401312318400e12318400b1231840071231840253870c40153870c40133870c400e3870c400d3870c40073870c40342c70c40312c70c40152c70c40911890c40851890c40831890c40071890c4013a460c4007a460c40259860c40388c60c40298c60c40268c60c40258c60c40138c60c400b8c60c40612c60c40522c60c40492c60c40462c60c40452c60c40432c60c40292c60c40252c60c40162c60c40132c60c400e2c60c400d2c60c400b2c60c40072c60c40701c60c40641c60c40621c60c40611c60c40521c60c40511c60c404c1c60c40431c60c40341c60c402c1c60c40261c60c40251c60c401c1c60c400e1c60c400d1c60c40071c60c40701a60c40641a60c40621a60c40521a60c404c1a60c402c1a60c40700e60c40680e60c40640e60c40460e60c402c0e60c40493830c40453830c40433830c40263830c40253830c40233830c40163830c40153830c40133830c400e3830c400b3830c40073830c404a1a30c40161a30c400d2830c400b2830c40891830c40851830c40831830c40611830c40511830c404a1830c40491830c40461830c40451830c40431830c402c1830c402a1830c40291830c40261830c40251830c40231830c401c1830c401a1830c40191830c40161830c40151830c40131830c400e1830c400d1830c400b1830c40071830c40181830c401354a8840236468840166468840136468840234c68840074c68840162c68840152c68840132c68840072c68840071c688400b70388400b4c88840311c88840231c88840151c88840131c88840071c888408318888400b0c88840622a608404a2a60840432a608402a2a60840072a60840642660840612660840512660840432660840072660840621a60840521a60840431a60840321a608400e1a60840700e60840580e60840520e60840450e60840430e60840380e608400b0e60840070e608400718608404354288402354288401354288400d54288400b54288400754288404a4c28840494c288404338288402a38288402338288401638288400b38288400738288400b2c288404a2628840701c28840621c28840611c28840581c28840521c288404a1c28840491c28840461c28840431c28840381c28840311c28840291c28840251c28840231c28840161c28840131c288400b1c28840071c288404a0e288408318288404618288404318288402a18288402618288402318288401a18288401618288401318288400e18288400b18288400718288400a18288404914288404314288401c14288401614288401314288400d14288400714288405416208404c16208403416208401c16208400716208400e1220840071220840071cc9c00321ae0c000d1ae0c00380ee0c00230ee0c000b0ee0c00070ee0c00382c68c00586860c00516860c00496860c00436860c00466260c00702a60c00622a60c00612a60c00382a60c00322a60c002c2a60c002a2a60c001a2a60c00072a60c00702660c00642660c00612660c00432660c00342660c002c2660c001c2660c00072660c00700e60c00580e60c00380e60c00683428c00643428c00613428c00433428c002c3428c00253428c001c3428c000b3428c00073428c00701c28c00e03028c00a83028c00a43028c00a23028c00a13028c008a3028c00893028c00863028c00833028c00683028c00383028c002c3028c002a3028c001a3028c000e3028c00d01428c00701428c00581428c00521428c001c1428c00131428c00073818c00911818c00292c70400192c704003426704002c26704005846304006134304004934304004534304002934304002534304001934304000d34304006832304006232304006132304004932304004332304002a32304002632304000e3230400511c30400701630400581630400541630400511630400341630400580e30400c130304004930304000b30304005114304001514304002638184000e3818400073818400511c18400341c184009218184009118184001618184001c0c18400073810400321a10400161a104000b70380002a3238000253818000701a18000321a18000⟩

private def rows9Batch0 : List (ℕ × ℕ) := [
  (117670912, 0x1247d830327836d1e0a2f0695e4145d94cbb82d3c1b66b0517834aaa0a2eca6504169e0ee3182e3c109a905a781f1260b51a535c40b6349e2d816bb2993905c8f5400a05aeca468c145d9431f828c7a9fcf02d76522da0a2eca18241445a2f308191247d7100e248fb0601cf06d76c091e0cf898123b2925d0228d29d8e03d1ea996405e3d4d7a80bbb292570248f54c6a02f1ea6b4405dd9490781247a98eb01e168b15e01c2d179840389a1d6d800c6947d10068d28f3600d1ea969401a3d4a47803145dac9001),
  (40305664, 0x15b7aed08f2b6f86211e2c5a32c1640fb8ec8603b1b1cb0548872e2e090ec41bbc19221cb3a8243b10467064886491a0a052cf7ec51c64c52786f1255e6b0f519315e21bc4957c343d459f18d89dd1cd50902fb5d998205b6bb33040bad7660f8171f9d3a1021763599a036ec6ab9c06e3d4a478073b0c71702b2b6f5da0f456df0c41e8597e9e81f9b33a6b0458d4dca603b1ea6b440963cc34b80647a98eb0258f30aa601828693e4041d8d345800a9f643900a7ad555e00af5aa3240163d4a47803945dac9002),
  (54692864, 0x16bb3304126d766608255aec70f04a600d9221836bb330413a3125f185046246310a0b5d9982098c47132c33e2dfed385ec5b17070a88b4608613d16c45542a22d154884f5aeccc104f1521d0a1be2a450dc37d8955c189e87cdf770c22b703c62922cf78cc3b8abed8784a0b3e3e50ee2afcce61281f37ddc16ad76660825daeccc104d78ce17e0bf6bb1c3c135e32cfb82fdaeccc1050785861e0b0f19770c14ad76660828daec70f0513b570ea02c72d9d0c079dce71883bbb9c2cd07739333be0524c5503c08ce43cd782014b3dfb07b29692be0f64c5507c11134bce481251b086b034a360572068f0b60a4041e33965813d1cd5cf03a785ac6203e2867d1c05de15fb480f8a1a4f90172641062008c4f2f14019886f0e805bd4dd5d0087ad5192022f5a4804045e16c1e80128e4653000),
  (44436480, 0x16bb3304174a59efc87015b813f0e161920e23636b3f77c182d67eef82ea1350d70ba297d4c216c553ae9c2d8b0727e8aa14c24990f60f7f41a18cec2ffac3d0ab7f91851daeccc106329db31a1c056dec4c5503895a6863156f2a50f6b5d99820bd6bb330417ed67eef82fdaeccc1061b59fbbe0c56bb3304190b075c6870daeccc10605ffea4e362530c3bc28dd211ec87a5acfddf063b5d99820c56b3f77c186d67eef8325aeccc10655f1e0ce07af5aab0c0ccf8841b841a1189110844ab427208c9a16d5c0a8f79cd2841bd6a97b0348f535e6072f0b5e0c0a0a23cd18062f38c9503d426ae7e10896efd640a92bb849823476fd5703926fbd7a018f19c39c0a04feb0b80f8a1a4f901f14349f2006c3241c4049eb5569804afff5270127a9b6a2012f5a480404d9856458013327b6d002),
  (109448192, 0x3dcfb5f0bca39aa5a0a5473573c162d76660833bf5520b09c0508616146fb4e3cc2628e6a968315aeccc1068b5d99820d2fd54824270142186851bed38f1098a39aa560c56bb32fc1a2d7665f83481805790495499d7e1980807a4413ad766608354e6b22303d7ad558606af5aa5fc0da3d4d7a81e07d867f01b7ad557e06af5aa5ec0da3d4d7981e07d868101b8ee158e062f5325cc0fc590ac1810476fd5704076522da05828693e4091d949c78093b293870127a9b7e6014f536d4402deb490080a26a20bf001),
  (235277312, 0x51cd5cf054a39aa5a0a9473573c1728d837682a51cd5cf065a39aa5a0cb46c1bac1528e6ae6832d1cd52b065a360dda0b8511e68c0c5eb556181c3d6a97f0388f535ea08af5aaafc0e1eb54bd81c47a9af304526fbd7a0631dbf7e41163b7eab82294479a100a288f3460144df786c0289bef5e8053d69201015),
  (117672960, 0x1123e9706c601bcf21acc03358c35841247587e0824e9d0fc8b2934623620923bc3f041275087e45949a911b8f54df60deeca65dc164e43cd4824bb54cc909476a82ca128721e6bc125daa66684a3b541690948f54df60a51ea852414a3d500282bbb2925d02176524ae042f5aaabc059eb546480e3d6920101c),
  (46566400, 0x15b7b130d276363fe218f0779b44318444188c51f107a91142b6f6222b0925180460a320c528b39255f01105781ef9a26052cf5fc56108c16a88a1f83a091828873b1a2ceec32d5c4c059f1a1882827554d1c2226b43a2562c858e44aed7666083591ff6390673de7346120c77b3dc281e0ef3685c931540f0643feee72120ec6c7fc2e586d206850121168b0643e210be1c084624ec381850dd0832c7aa00505e0feb76605c27f5b840b98ef72680db0db0c901b63bddb6070f19c394095eb49008129ea1097003)]

private theorem rows9Batch0_checked :
    checkBatch 8 packed9 10 rows9Batch0 = true := by decide +kernel

private def rows9Batch1 : List (ℕ × ℕ) := [
  (105286656, 0x11238e5109224730e2122c5a32c4e4e5214f8a7bc0fe2117a781f9ba2f4fa2c06447c10f628882821ecf31058f54df60e2eca5194138e439fb8559c8753b0ab781ef9a184d12cf7c279a2594d84f47a9af304c7ad528a0a71ea852417e3d500282fbb294670207ad55a601af5aaabc065eb546480cbd69201029),
  (109480960, 0x1b63541157248f0c21f8230de844ad25fa8d88695c27f51578c6640a2caf9451dc594100fa3895d1cd52d06b194e3be1f911212e4180ae4da484731d065709c639ea8216eac3d9fc2de2241a683147a9af304d561e8c61391ea85241823d50028313b2938f018765287a054f5aaabc061eb546480d3d6920102a),
  (15600640, 0x5aeccc106cb5d99820db6bb1c3c1b6d766608370c97e6d113193083e226abd55244e621d4c18913e7c2751057cf798620a325f9bc44c64c210889aaf554f1398875326244f9f09ec415f3de648828c984211bd226c10e23644d98e446ed76660837c7aa6fb0327ad5586092ec6c7bc281d8d3458501b34cb50507ad557e092ec6c7fc281d8d34d8501b34cc50503fee5e22907fe101c5217cf23982e3d695a70567653c7605aeca1dcc0b5eb556a8073d6aad300e53eae4e062f5aa324075eb490080e9ea1097004),
  (28183552, 0x15b755f1132b6ee8a226ec69a2c489864b118dc5aeccc1070426a1ae2b4570890c42509a95e8ad15c23871097617fd623e845e31c564adbd898e10690c8317a2b6fb363841a443c45ead76660838a031b03115329dcc61ac530c3bc3f0a6196a87e2569a690577ad5586094f5aa5fc129865eaf85e9b34b3b05b3fee30e1be7fdcdb437deb4c32825bb29fa10307ad528a0aa80c804c3852ad36a828a0321570e14ab57ca0a21fd9c740b5864b1180e3d6aad300f5f3b94606ebe786cc0dde32d0f8133d4cf25004),
  (30186496, 0x5aeccc1072422efda31656debb471d08bc118c595b7b111c740635b637f62b00dc1c8b47f7b8f421352c31c7426a5ce38ec77b9344318ef71d88630a13671126381a72244f5375b41b57cf41488630da3f91675f3d02e218c3691dc59d85067f89131dee4d05461b6cce090c36dbdc1217cf41482a3c65a0902f),
  (23234624, 0x51cd5cf090a39ab9e14405d2b54244505edb850d109f3f09ba39ab9e1591a8eccc23a884f9f8555109f3f08e9dbe932143473573c2928df79784acedf4990aa9104a5212b20026242b048b63a848c8009890a49dbe932136245b45c28a4004c4848136e9e10388f4e62a0f4282f9640d63d39db864944f429018a39ab9e106fd16c841f49be84081b3ec0c3f0c9142e36a10c28693e41f40f999881ac8009890837d87f020f423479040e145ac53805281cfeb0128f54cb20e6ce747541cd2de4e28091fb296900a),
  (29526080, 0x16bb330423ed766608485aeccc1091b5d99821276bb3304260556dfd8250aae1ad0acb5d9982128cde78942be3125f185c5aeccc1095b5d99821356bb3304259910824866daeccc109e15283da0ab6bb33042480ba57d85fdaeccc10991667c321f005d2b5438ad7666084dc803ccf0f7b5d99821396bb330427c68d0be8720a9b53b13a1a744221d4f7e87643c59be8b48a63dda1450efb5d998212f6bb330427448b68b8525aeccc10a026d6d3a03677681bc0709bceef83bc62463107926f3a7a02e756272c0644a43e481bc7a731507b1417cb206cce5ad4c220a27a1480d51cd5cf0842c73c420fa6acbf940f151ea1883e0a171b508714349f20fc28693e41d8a206b281a1d9a57101d3b3b16a04aa0009cc01945ac538059dda06f0128f54cb20e8a3049ec045463c77804a8e4653005),
  (15075392, 0x16bb33042cad76660859d1cd5cf0bfa39451617f6bb33042d413a7cc82ed1cd5cf0c456ee6e614b6bb33042d813a7b987194c1e330f9241bb0e1541f3997c3cc90747584fdae997d0b704f05ba0baae034ec2968e51458625ae997d0b6296a2661f209e0adc38c90552a85507cb32b0f3b5d998216e48470f427cd566d28769ab342b0ed547a862358db11bd4555ad20e0874b59db3b0e9b5d99821696bb33042e2d74cbe85c5aeccc10b9141497207d1ea9bec20a3d532c841b5a419908914316b2078516378c0aa3d39db84147a7315083141162a078d676c5c224a27a1481551cd5cf0b18f51ab610d1e6345c218fda7ce8209dbb4590873b835c210f1a9b9dc1e050d27c81c945a78302528bb59204a7a6f52c050f4782780a3327b47073664f2c20e87a7754c04cf5084b809b327b6d007)]

private theorem rows9Batch1_checked :
    checkBatch 8 packed9 10 rows9Batch1 = true := by decide +kernel

private def rows9Batch2 : List (ℕ × ℕ) := [
  (140904512, 0x51cd5cf0b5a39aa5a16b473573c3028e514586051cd5cf0bca39ab9e18d46eefac2de8e6a9686351bbb490b7a37de5e1854728a2c2f28e5e1785bd1ca28b0c6a39771a16f47287a431a8e447586151cbc2f0bda3777d617b46f563c2e68dea7685c8a0a4b90478f54df611b1ea99642363d537d8650a18b590458f4e76e11b1e9cc5423450458a822c7a73b70ca507cb8e16276ecc5420cee0cce8419dbb4590833b835c210628693e4100f4dea580a9e8f04f0155002baa0e6a005eec1cd98236580a330ad55014),
  (23300160, 0x2482106868c9075530d19f8cad21a3473573c3463d537d8598913931092122d8ea124285c6d424850d27c8493ec3f830b38d4de320eb1ea99641d5f61fc083abec0c41075),
  (117672000, 0x1126c2706db5d99821a2c03358435180336f86a08248eb0fd1049d3a1fe44d48444e011006a87f8b24a7f13856215861a8209f0c43f48928e789c082b5250ff162fb022700899d743fd589f0086a02200e90fd044cede1fb6764ff4344592ee68368906c3504812071e2140ed53324255a26728849b0a4fbf069120d86a140ed6003c255848e20834b4534d30938f54df6168d1338a4255a29a5784a8a171b50a014349f214028693e4120ec323f80d9d897c301b8d2ddb20ef1ea99641dcf4eea980d9ea109701b),
  (29788224, 0x5aeccc10d2b5d983e1a4f0779b4441d8866a8881f1090107002e2f6e2d6a9cf1144040b8cce8b5aa73d8910111a3c8223a8484a341c15c06f888082782dd16b5701e6a20209e130c5ac3e599588eab80f4712854e7b3a250b2f84ac71965f0e68e31b4d8830673de73460947bcee24129e0ef3685f277f0cd0523ffb0160947ff67c41292b8d488293b10cd50be8f54df6174ae037c4391539e228722b80f350e454e7b121c828693e412d8ef72680b30d4ff7016547a862066a8f585c0ccf4eea98131d9d8b5026),
  (46565440, 0x5aeccc10d32967bf21f56bb3304350342d018c424cdbbb119b5d99821aa925185457e21e5208909255f010fd7cfc66620c6508034406d7666086b031b12d17616622761a2fa10a7c4ba8e6ae786d0c991a5123476150238cabdbecc4bdf3f13e8839e54ce50694ba329e13624480cc275d8e9b184fa77f0cd0628f4e76e1291e9cc54254505f2c828b43a0990a6499b8e21db1ea356c28d2ddc1b878c7a8cb90a48f318ea12e28693e4134ecc2b480d1e8f04f0245601e5e06af5aa5fc1d8f4eea98151ea109701f),
  (80119872, 0x5aeccc10d7762fd7a2161e1915c626d7666086c14bab1b1b315377423c16b7988435e320c528be3b29f0510b0f3093e31252dc3045acaacf888bb212f65d10e0f8f46e25d1125d7c5985a2e7c88114bc4b92022983b722d655930245d83ecd3f89707c6097068297c81e1971a9b9dc2b5e0ef3686407d80df06840021fe158c353a7c2e12b37da82fc7a73b70cd29756363547e86a7c6c10042278560a171b50a761cddce1709600d3417d8ef72681630d17030193e026ee192f5aa5fc1e0f4eea981430e70f3019),
  (105285696, 0x11238e3131224730a2636bb3304366d7666086d9cb293f1517d1936236c44d64ac4c5f464878db11359cd131b5bcc421b2fa1f35c476d7666086d0226607102b5d983e1b40899aa4408592e838373e8c8e71b77d2c6ee23b6b7988436ad6f2bf86d1e54ce506a392b52e15a7256f6c2b5a266c58671e5f9dd06a8f4e76e12d1e9cc54258505f2c82847a73b70cf8f54df61771ea356c29a3cc68b84b47a8cb90a68f318ea12c28693e4140ecc2b48161e8f04f0237ad55860f2f5aa5fc1e4f4eea98159ea1097023),
  (23268416, 0x51cd5cf0fd785af122bf1ea9bec4c492f21c880be9c46110b24392d61ae23749cc48c50d27c87d08dd2730d3900131a1a5473573c37e8e6ae787c31ea8c10927d8188219628693e439212662e852945d51709426410860bafb0fe0c241f60620847a80afa30377ad52fe1047a775540cd539db683a9555fe1021)]

private theorem rows9Batch2_checked :
    checkBatch 8 packed9 10 rows9Batch2 = true := by decide +kernel

private def rows9Batch3 : List (ℕ × ℕ) := [
  (27462720, 0x9487cb10cb5d99821f45415f144459bcf1386c46192d9184785af5a2bd6bb33043ec92f2138825243f590fb76540da1b00639424491e16bc48ab0d3d545104676d8162accdf459c578d8bf4488888dd261124889927a309490fd643e83e732f886136b69f05426d6e821722a450d42558f5472848a788ceb068a39ab9e1c1473573c3e59856fa8512a3a0ed09114349f21ccaddd2d43e4a2ea8b84ac8009890e0241d1d617248470b41513f711680da80afa30387ad52fe106ce7475420ce9de3c81c269870301b),
  (58920000, 0x16bb33043f2d7666087edaeccc10ffb5d99822056bb3304414556dfd8925aeccc1100b5d99822076bb33044181581e48e23c2d6e712ab5d998220ec28f2245e6d0d7c88835a1af91105b5d99821fd6bb3304406d766608822fecd091792c1ed9e2b8f0af83458ddac0078955a1af91104b435f22207686be4440909af2588b16484bb15c05c4972389686be44406d0d7c88805a1af910ffb435f221fc2cfdf6c492d0d7c887eda1af910fc4edf23605abca6d241889b5b9f84b9ef52510f7263d0520bec3a44640b89b5b4f829136b7410b43e23f7212ac7a3d142589766c682fd1cd5cf0e779f37ca1f07e207d4254fe27ee87bd0fb89f0e72880f8a168517545c25ca206bb8292fbd0790624f4a76605a9fb88ac0313f711680b9dab2d50367ad52fe10e7a775540d9463c8080ba8e465300c),
  (153291840, 0x8248ef1382520a7a1f4fa52a744462cbb9c8c0c6507231807c7deba223473573c41dea6e5e8c0925e4390fa11ba4e627008c04f42704a43e585b9dd79410a26615c32143473573c3c49da20c87c9dc18e90a2a1f713e1e227f5e9c2dc10f39a84e27ee22d0185015f4606af5aa5fc23546093d81aa8c7901018),
  (15076416, 0x51cd5cf113a39ab9e246addcd8c356d76660884d1cd52d12404f056e20147354b44c446e8d6893d1cd5cf13811ba35a1a946e892c46ad766608842a3a0ed1b449332c22d0d6906fc45ed76660885125e58f0fea37435226d6bb330442ed7666088647aa6fb0de8f54cb21bf1ea9bec4e998570c85f9446d9b0518ee17222904dfa8843b4ee0cce84dbd6aac30ab26fd5861cea9cf34c3e1eb54bf856c90416b0e1241d1d614048470b4120f44e8281f3d6aac307a7ad52fe0f6d690664210d9a65a81bb327b6d00e),
  (27659328, 0x51cd5cf114a39ab9e24a067e4f461dae484a88251cd52d125033f50230ed72476441249eebb8a85aeccc110fb5d998222146e892c466d76660886daeccc110ea374496210db789ac582d76660888d1ba1a91086dbc75e2c16bb307c446d7666088947aa6fb0e08f54cb21c1253105c52da5b9508d49b29e430528ee172228f1e5cddc3b4ee0cce84e3d6aac30ac8f2e5aa1da7706b84271eb54bf856493dd771480f7ff7e17a6cd2cec150f44e8281eb30ad4107a66157fa0f4aeea47c2c4f82d33818a6866bb01c),
  (29756480, 0x16bb330444ed7660f889817183515054e781e2a56bb330446ed7666088a018e5bd16cb5d998222ea8e83b43fc0c73808b65aecc1f11754745a61fec7aa0846d6d7666088edaeccc111fb5d998222b473573c49ad7666088c2a3a0ef127a39aa5a24d6bb307c46151d16a893abb75e31beb5d998223d6bb3304482d7666088b5aeccc1119b5d99822396bb33044695b06538e25aeccc1121b5d983e234ad83a34712d7660f890daeccc1122284e54a0ae76acb54280ed5a0c8503c1de6d0bb4efe19a0a6509ca940b63d537d870c7aa6590e14080d0e296a9cf03c5297d64ea82c4770b911498f2e6ee1ce770667427551d07687147972d50e73b835c213aa8e8b4c388a2065882b145dac904b4f4e4a605ecbc338c078a236cd81eb30ad4107b66157fa0f67a775540e99856aa80eb327b6d00f),
  (46533696, 0x16bb330448ed766608925aeccc11275f0953a2e96bb33044aed7666089297f989d161b5d99822536bb33044b06780518e2daeccc112ab5d998225cbe8129c5d0ab85f98835aeccc1130b5d998224d6bb33044a0c0393c8b0daeccc112d426bc4e2ba33f50647143510dc8b95ad993d127b5d998225e560644c41ad6cc9e8935ad993d1254013d464076b664f448ed6cc9e896dad993d12cb5b327a2481abee045cad6cc9e8975ad993d12b284e54a0b07bce68c290ed5a0c84bb0dd73f0f3263ceea0c2509ca940ba3d537d87247aa6590e67ac488e274c32288c3cca236cd826c770b9114b8f2e6ee1c87c19b04290ac0cad89e47972d50e63b835c212ef19c67429ca2065882c145dac904d288196205ccbc338c07ca236cd81e3d6aac307d7ad52fe0fc5176b240f19856aa80fb327b6d010),
  (77990976, 0x51cd5cf117a39ab9e253473573c4ce8e6a9689551cd52d13592329f21f746e892c45e8e6ae789bd1ba24b133a37435226b1ea9bec3a63d532c875c9194f90f2243926a13d1dc2e4453a3cb9bb874bd6aac30b08f2e5aa1d6eca7c142a490012584f3b2a06d08b7ad55860fef5aa5fc201d85ff5845a6a3a7100d)]

private theorem rows9Batch3_checked :
    checkBatch 8 packed9 10 rows9Batch3 = true := by decide +kernel

private def rows9Batch4 : List (ℕ × ℕ) := [
  (140905536, 0x51cd5cf11ba39ab9e257194197460a8e6a96895c6505bb18211ba35a27346e892c48a8dd12588951ba24b10ca3743522191ea9bec3d63d532c87ac7aa6fb13b6615c321807786e245209bf5108701dc199d09026fd5861c07706b84241fce14c8249e89d050475042e3e0f4a08618c1e8f4eeaa81fb30ad55021),
  (145099840, 0xedbc170ffa39ab9e258f5375c45f68e6a968973d4dc2d17e11ba35a26546e892c4868dd125888d1ba24b10aa3743522171ea9bec3da3d532c87bc7aa6fb13c7f38f761a11dc2e445309bf5108749dc199d09826fd5861c67706b84245fce1048559e89d050466615a820fe7706b841f0a2ed64820b30ad55020),
  (147196992, 0x51cd5cf109b5d99822636bb33044c958ab3886e1a6abbf10403df11e2eb6bb33044cde99ddd8bfdaeccc113561ce1e63723b6f06449e8e6ae7896daeccc1134687e65e2e4d0e32ac5c1a1c37c8a9992f2251c449729f22c06958e3c45ed7666089b14272a505b3b565aa13c76ad064259979a0f8619b3ba4506626d6d3a1e84dadcfc3cd99241489e2b156710ae8ee172229a4dfa8843acee0cce84d137eac30e50fecfc617048e76cc14d9786718119446d9b0466615a82100d17325c214f4eeaa82126c093d019),
  (170265664, 0x51cd5cf11d0663c1e20d1941974624198f5888346505bb18916451f61b346e892c4828dd125888489f83f0d4913ef3a1a84dada743dc9b5b9f87bc7aa6fb13d7f3aa0a19c7786e245289bf5108779dc199d09326fd5861de7706b8424ca2065882d1e89d050445042e3e0f8a08618c1f0a2ed64821b30ad55022),
  (172362816, 0x5aeccc1138b5d983e2716bb33044e5a0c65286dd1cd5cf10f0663c222064972d343ec198f59881925cbef0fb68600721b7473573c47a8e6ae7897833f7ed103a39aa5a25e0cfe23c40ed6cc9e89cd1ba24b11ea37449621f6b664f44e2d6cc4d89c14272a505c3b565aa12a76ad064255979a0f861278575506a26d6d3a1e24dadcfc3c5eb122389db30ae190c23bc37122964dfa8843c4ee0cce84a937eac30f13b835c212a51032c41719786718121446d9b0455042e3e0faa08618c1f4a2ed64822b30ad55024),
  (203820096, 0x28e6ae788fd1cd5cf130a39aa5a26146e892c47c9b5b4e87b136b73f0f628acd6627a7786e245389bf51087b137eac30f63d13a0a086a085c7c1fd410c3183f9e9dd55043),
  (15141952, 0x28e6ae78a0b61f4551407857d3a2801f66a445063d537d8898a1a4571016615bea1a628693e43f813c15b880bec0b9f1137ad558611e56dd774128f4eeaa825359db1708f),
  (59182144, 0x5aeccc1141b5d983e2836bb33045118444188cfdaeccc1142b5d998228b6bb330451ad7660f8a2daecc1f1465f407e633f6bb330450d09aba18c8d9d615b145426b25232367582e4516ceb0ad8a259d615b143b3ac2b6285675856c506ceb05c8a0b1b6cdb06f3de73461fa7bcee243f586eb9f88e931e7750718d4de321fd1a9b9dc3f986eb9e887b1cc20511d8f54df622d1e5cddc3f9004f5187ec7972d50fe40141121fa51035dc1bd87488c816b1b6cdb0524013d461f080282243e17de83c829330ae1b02d)]

private theorem rows9Batch4_checked :
    checkBatch 8 packed9 10 rows9Batch4 = true := by decide +kernel

private def rows9Batch5 : List (ℕ × ℕ) := [
  (78056512, 0xc9c2c88d02cbac7f1ec9cd8c4228d473573c518654bc5885444974d1177d293f62071ea9bec45e3cb9bb881c42c2e312a76540da130f5aab0c261eb54bf84d3b0bfeb0a8),
  (109513792, 0x4e6ac811407d2c73628222a8cc469124fa438e5842a85b1a468999f63248e6d90c7028e6ae78a01effa431cb8f2e6ee282fa58e6c3f158980c89c3e962e70fd7185d8e1b432aab0c422223ed688d32f34231388f54df62351e5cddc3f23cb96a87e9b3a7250517650d9a138f5aab0c271eb54bf84e9e9dd55051),
  (10819648, 0xb191f321bd6323e64382c647cc871d8c8f990efb191f321ed6323e643a6c647cc86fd8c8f990e2b191f321dd6323e643d6c647cc87458c8f990e5b191f321e36323e643dec647cc875d8c8f990f3a8cf9021eecc9edb46b6a33e4087ad8c8f990f4a8cf9021ed6323e64386c647cc87258c8f990f0a8cf9021e96323e643aac647cc873bc2d7ad14d547419235b6323e643b6a33e408765467c810eba8cf9021db519f2043a2a33e408755467c810e9b191f321cd6323e643caa33e40879d8c8f990eca8cf9021e5519f2043c5a404a58a6d467c810eea8cf9021e1519f2043bea33e408735467c810e5a8cf9021cf519f20438aa33e408725467c810e3a8cf9021bf519f204386a33e408705467c810de3fee2c204a845dae403d09a2a681a36c46df08a3f5684603e5abe3e403145fee18212a3d41f02652e704a074974e31c21d5bb9a78429fb1c2304250193820ec5fe01ec0e4ca22e383f0b4441f03b41c83aa03ecc9ed1c216c647cc86eb1ea6db07e768d8ae114cc2b03c21cd9e6ca81c9b59ae70346608d960749a8ef6403d9856bc81328e465302556b4c1a010a8e83240455ad310804bb46c570815701a52102c39c3cc025881f228043327b6d011),
  (15013952, 0x51cd5cf158a39ab9e2d609e0b74356d766608abd1b07db16cb5d99822ad241d31461e483a628c2d1b07db187a68ee7a2af472f0bc571e16b738b0d1b07db1856d88dea2c34d1dcf455846e8e886ac985a8715c920e98a2d924105bc5ae4820b78ac3d6aac30de7a9b85a1c0f5aab546a95bb9a78518a18b59060a39ab9e2a8f5a448c3919856fa8623327b470a37a9851a1ced87d0bc391a3eaf18d53fe10d31546b4835e1c0d676c5c37998169581fb327b47082661581e108ae034a42115bb9a784129f513d03f),
  (27596864, 0x16bb3304562d67f668ac5aeccc115bb5d99822bd6b3fb3457ad766608acd1cd5cf16d56ee84e2016b3fb3457e8d83ed8b6daeccc115f56b50322016bb330458ad67f668b15aeccc1165b5d99822b56bb3304571539dc98b7dacfecd160b59fd9a2b96bb330458151d16a8b7daeccc1163b59fd9a2c76bb330459ad766608aedaeccc1161b59fd9a2c2aeea524716d67f668b21b34bdb121b5d99822c8ae03d1c714d8c17b890daeccc11673b90172172f5aab0c37dea6e1686fbd6aad51ab13f7aca0c42862d641893f979185ea82cb0b0bd3b927e21689d7bedc2e13cc5cf85c3d6aa0f1547ad22461ccaddd09c38d993da38523d4c28d0e6661581e148ad6a06438c4feb8282f0a1a4f905e3d4212e05ecc0b4ac1014064e083bb327b47083661581e106cc11b2c0e59856bc812b327b6d025),
  (40179776, 0x51cd5cf15ba39ab9e2df2e29d4c77ed67f668b4d1b07db16fb5d99822d32db657c77c6e24898c18e54a69183b5d99822d5472f0bc56e43fec58f2480c9871e497101c63bf6b394b45a640f55c8f05aeb32116996d65de3bf2007314782d759908b53d6aac30e37a9b85a1c6f5aab546b0a5f50d863154eb710c6155c756356f5a448c38df7e0388ef0b12ecf1b07a9851a1c62af280c6c1f612448ef14bfd530c62a9fd5218c2cf8c6c6c9981695820b327b47089661581e112cc11b2c104f833288651fb34570ca),
  (44374080, 0x16bb33045aed766608b65aeccc116fb5d99822e16bb33045d6d766608b6a118f8d11cb5d99822e36bb33045d8557b0b8e1daeccc1172b5d99822f16bb33045d2d766608bcdaeccc117ab5d99822dd6bacc845ad4aa4cb8f1daeccc1177b5d66422d96bb33045cd36cbfc8f35aeb321170b5d66422eb6bb33045eed759908b6a95449920416761f63c96bacc845c6d759908bb0b3e3871b6b5d66422e56bacc845e2d766608be5aeb32117a3b90172170f5aab0c389ea6e16872bd6aad51ad13f7aca0c22862d6417d3f979185f282cb0b0bb3b927e21709bf5fa431ceac4ed8619ef41771ab7ad22461c456065546bd993da38533d4c28d0e5661581e14ecc9e5843144feb828308a1a4f905f3d4212e060cc0b4ac1094064e083cb327b47088661581e114cc11b2c1099856bc8143327b6d027),
  (73734208, 0x51cd5cf15ea39ab9e2e146c1f6c6028d83ed8bad1b07db17d922430e2fb472f0bc58e4877188b8490ee3115e922430e2eaf5aab0c3bdea6e1687b3d6aad51ae3d393e60c739b16443b0ed663a87635afb050ef3b936161d6d22f0ec6b9ad940387b3302d2b043664f68e118a0b2efc22d2e2937845aa03795043)]

private theorem rows9Batch5_checked :
    checkBatch 8 packed9 10 rows9Batch5 = true := by decide +kernel

private def rows9Batch6 : List (ℕ × ℕ) := [
  (77928512, 0x14b70c10d525428a630e9c32e2c77ed766608be9938643100a39ab9e2e346c1f6c60a8d83ed8bc5aeccc117ea360fb631339b1884461243c8c8b0ce6c6211342544f162d89b2df84784981d2e8ba997db6d1c50434da22e06c8007440ed766608bf95c8e5709f7ad55861dcf5370b43ddeb556a8d79e9c9f30648892e9a1d4f95206c529f4a4fd871b451a910ae8892d321d876b31d43c9993da38541dc9b0b0e5664f2c218e7a774ac17d9816958223451a9107c664f68e116a0b2efc21598236581db327b6d029),
  (86317120, 0x51cd5cf156a360fb62af473573c5a6d766608c051cd5cf15fa39ab9e2e56bb33046068d83ed8bb5aeccc1182a360fb6311473573c5a09652098ae12ed969160274ca3a2ad6bb330460c971c898af51cbc2f1646b66efe2536bb3304611ad956b8819dab2c50b77ad55861e2f5370b43d5eb556a8d80a18b590659cd89ba1daa0b2c2c2f1b1bfd987cbb29fcb0aaa39ab9e2aa76b31d4398f45b138521dc9b0b0f1664f2c218c7a774ac18998169582295c8ef90354fe5e6a10ccc2b03c23598236581e3327b6d02a),
  (103094336, 0x124ab19185b5d998230e800dbdc60c9813928bed1cd5cf162a39ab9e2e96bb33046228d83ed8bcdaeccc1189b5d99823144aa522c5b8925f288c2930a75d177b5d664230e9b3acdc788981d2e8bed1cbc2f162a360fb630d6bacc84622d759908c495c9aff0aa7ad55861e677205ac3ddeb556a8d88a18b590647d2c6e235522e468c6a4ae53e785534533670d091721de356f5a448c3ccf45b138531dc9b0b0f7664f2c219028693e419198169582334533670c94fe5e6a112a0b2efc2219823658233327b6d02b),
  (203757632, 0x136b69f157274a3ca2af473573c5aa8e6ae78b2d1cd5cf17aa360fb62f44aa522c56892457d8ac1282641158a39785e2ce77202e42d4ed596a87a9dc816b0f57ad55aa364da67cb4175b5b54c82e9dc93f10b3505fe4e2a876b31d437cee4d8586fb302d2b04750193820ea9fcbcd42094165df84133046cb03e),
  (86218816, 0x18088fa8d2af262571a576ef63239eeddecf473e224b04886c7aa6fb1567ca1f6a2ad1ea9ba4559f287d18ab0a1a4f911e664f6d611ccc9ed1c239eb54bf85e342d4270bc),
  (117676096, 0x1b8029307210491de31ec0a6ad46344124928c7b029aeb18d04401aa28922e4c44509282cf98d2bb77b191cb76ef67a39644e2ea443089c5dd8863d6a97f10f1642d0e220fa590f4451898eab8ae3130c550fa6263b1a2b8c4c31e43e850d27c89127dc17906768a69a6120d14d2bc241eb54bf85ea8e12fb054),
  (15046720, 0x28e6ae78c782782dd13e11ba3a227d24105bc63e3d53748ac3d691231017a9bae21ae28693e4499b0fa17880bfe10d3158664f68e11e7c41dcc17547097d82eab7734f08f),
  (59086912, 0x5aeccc118f3e211b628456e388c72ad766608c95aeccc119029686363956bb330464cbfca7a8e9daeccc1194b5d998232b6bb3304646cf3d968c7b5653c120ab3cf65a320662a234762cf3d968c9a118be914231122623b1679ecb464acf3d968ca3c672f30fd38a0b26308f19c62c4917de8a28b1091536506b3fae04a21ef1962c45714471c78c226dbcff12e7ad541e2b8f5a448c3f4fe27ee8973d68fdf1244b7753620e28693e41ac9ac16683132229e9095664f68e12a8462fa43e4a2ed6483128e465302e)]

private theorem rows9Batch6_checked :
    checkBatch 8 packed9 10 rows9Batch6 = true := by decide +kernel

private def rows9Batch7 : List (ℕ × ℕ) := [
  (73766976, 0x1473573c64878ab9c88014486ab10014349f225acc9ed1c265eb54bf85b35aee5d0b6),
  (77961280, 0xa5b8578c68a90e851ea1521e4e40d473573c64d3f8ac1888a6e71fb1874ed49662d31ea9ba4578a24355881be50dbd1723b0fc42142cc9ed1c2615873aa855342d3850c6),
  (86349888, 0x1542e598a012ed9691cba39ab9e31d473573c652224b048843d6aa331574ed49662ad1ea9ba457df696318920a1a4f912f7653f9611ccc9ed1c26deb54bf85ab5b296b0a3),
  (92641344, 0x14b70c113e297cbc635020923bc7c8c9c37c89f268a75720c05063763e567a533469928490f8ec2cbae6520943510463b0ed1b6fc4c5eb556187dbc6718b13163bb7c230d1125a6458235378c8c2a76a4b31728f54dd22c0958d2044a8fc423f8b9145bac106a4f1b13a154cc9ed1c269065ece85528e12fb061),
  (103127104, 0x92558c8e936f2dbb1f68c6d92a3ed473573c655f2a7378c3c6a6f19187511c71e3011ea9ba4588a243558830ca717d1064f1b13a142cc9ed1c27d5879fe84f945dac9063),
  (109418560, 0x48b926f13e39483ba3309bb5c9c7b4db1afa8e659e7b2d1a2685ff5233922e49bc5151ff7668d214b51332068f51a9232444e312c42ced596a87d891536513665c9996313111f6b44113738fd8b61d4702d1888f54dd22c6f5a448c415eb47ef897145bac106868a6862122cc9ed1c279eb54bf85c28e12fb064),
  (117807168, 0x12477c318fb3cf67e34a9bb5c9c7a8c164808f4b44ce2b193b3cf67e34820923bc734976cb48e7c7a8d5b18e8f51a92328facc63c3e83cbedd8c23c6719d13865c9996310fa590f4494ee405c8ab288e38f1818f54dd22c8f5a448c41deb47ef895945bac106968a69a6144d14d2bc291eb54bf85b945dac9065),
  (15145024, 0x28e6ae78cc3f458331a58f54df63501f66a44509eb54bf88a3d6aad51b304f05ba1acf5a3f7c459b0fa2a89436c46f515951bf2b60b2cc9e5842e947097d82aab773750b2)]

private theorem rows9Batch7_checked :
    checkBatch 8 packed9 10 rows9Batch7 = true := by decide +kernel

private def rows9Batch8 : List (ℕ × ℕ) := [
  (52893760, 0x5aeccc1198b5d99823336bb330466ed766608ce5aeccaf199b5d995e3376bb32bc671c6e3788e0daeccc119eb5d998233f6bb330466ad759908cc5aeccc119db5d6642332a5511d481ed759908ce5aeb30f19952a893240f6bacc3c672d759908cf27770b51364eee28a26c7bcee6c541eb556a8da89fbe070718d4de322a2f19c9445b8910b2089b277f1a317c78ce45a2dc488594c4d93bf9108be1ef4ed31503f509d236e27f5e9c1c586db35829b2243890ad64486ca15a7bd08646a586eb39829b30ae1b030),
  (86448192, 0x11a85791a52c7fe162809bbdd0c818b1ffcd8a026ef767206a39ab9e33d67a537c68df4a54e8a11248afb1cd249166239a721cfa44e0e43a0f89c3d6a97f11b7ad55aa36f11258244663d537d8b426cbcf11248f54dd22d09b2f49c491eb47ef88f28df95b05c7653f96136eca7e9c26d993cb085e28e12fb058),
  (103225408, 0x59e94df1a8104f88a3a4e2feeac4fc413e348e938bfb9913fa39ab9e33e72bd63c66acf3d9f8d40828f7d1d21051f423a49b28d444c53651c3898bd6a97f11d7ad55aa370fa58dc46cd3779198b726cbcf11314dde4d22dc9b2f49c4c5eb47ef88ea8df95b05b68a6812196d14cfdc32d993cb085f28e12fb05b),
  (92903488, 0x59e94cd1a7248ef863e46e0866468504fdcf8ebb56ed8b2058c4d98e3b256ed8a481ecf3d968d39248afb1f2414374e3aeed1b6fc4c8fe017c89a89d83c717f78ce5c2372eca816c5ddda93888f23b4541f1328f54dd22e62c974ac4d44ed1e78bfa7dc1670664d9770a1a0cc9ed1c2a5eb54bf863a7ddb07066),
  (74225728, 0x23d537d8ce24028531d03e001023a0f94064c6723d537d8a9bd6aa331752850c0a266f5aa83c5e1a169b08babe50193153664f6d61607a2d89c2b8ae2e2b8572b0d5670b0),
  (86808640, 0x23d537d8cf4912f011449f8cc163493f197e4690f474b58a83d6aa3317605079ee208f5aa83c5d8141e848823c657fd1393d16c061587a2d89c2b1eb54bf86015c688104e),
  (103585856, 0x11ea9bec67cf474b58a93d6aa331797ad541e2f27a2d80c2bcf45b13857bd6a97f0c1),
  (153306176, 0x51cd5cf1b77cfc79e220fa52a74441ea218d8c43d4dce118891598e61b0f510bdc621ea6e5e8c448acc610d891598e61b677699046a68e6ae78d83fa9d210917f3a03212347356f46c1fd4e87848bf9d007091286dbfe1845101f14309fd4e908661dddfc50c93bbbfd2192f5aa5fc328ab804581015800d5020)]

private theorem rows9Batch8_checked :
    checkBatch 8 packed9 10 rows9Batch8 = true := by decide +kernel

private def rows9Batch9 : List (ℕ × ℕ) := [
  (40322112, 0x28e6ae78dd4e5f92b13f9cbf11227ef0b5e2467e3d537d8da47aa6591b46615c321b71ea98d46d5f3f1848813e7e2671027ad55aa198f5aab0c335eb54bf8669b3673504f),
  (14923840, 0x27f5e9c50c6f8f23838145dac9070),
  (15076544, 0x31c403f1c06394d86380a8f50c46e9b623678d1b1e0efb1a063d5182341241d2c450c3e80658cc07d9a9119811ba4e60e5473573c6f49bdb6f88c937ea21119664f68e29e4dede044589bf56188b33279611517d87dc222a79f73041b4f421a2836b327b47147664f2c2292cc11e5c15598570d82ab327b6d032),
  (27659456, 0x5aeccc11bf63881e2392c729dd472551ea188a231c3fad1c96394c62392a8f585c512d766608e0b0dd73d14461ce2062896bb3304702d74cbf8e0524733d1c1a48e67a380b284c8472564d64e8e4d24729b1c059428ca392b26b78472692399e8df936e9e112226dd506244a9f574c541539e068a81e6c94d06f7a1b59637a4dedb7c4689bf51088d3327b4715026f6f022344dfab0c469993cb08a835fdeed1bd241d1d624448470b4489979a1182bb327b47148664f2c2290a9f574c521539e068a42fafd13057),
  (140905664, 0x4ac4568df895bbef1bf9143f020e52287b7c1c941f2e38de937b6df11426fd4422284dede044509bf56188a365f18b06c5002baa28ea005eec51d9823cb82cb30ae1b059),
  (145099968, 0xedef5914463881e23a0c729dd47418e1fd68ebb1ca6311d7a5ca9523428e3d7fc7251cae418e4d2e54a91a07cfe00a3304dba78447c9b754188eb1e0f1f13263d51ca264f436b2c6f89bdb6f88b937ea21117687e6562d8d0e329c5b1f3f8028a7b2f342305b664f68e29ca005eec52958de78855ab1566d0ab),
  (170265792, 0x218e2918a238dc8fd1a271b90b63450c2ad0c51218e29187fc31c4810ff68600661b2a0f971c6fa1855a187fc30aaa10ff65e68460b4a005754531400bdd8a6330ae1b05a),
  (23270592, 0x26558111e98c60cf23991a8ef147318537da89f30fd7ad13e6207c6232e22daccc640469c438c80a1a4f918ca4c195a316262246459d32acbd8689f2868710b3faacde21627dc3f45744febd28ae0a1a4f915c676d7ca2b0cdf450c5612ad9f5889282e37b048664f2c22a8aa68a142cd539db58482a3a0c9090)]

private theorem rows9Batch9_checked :
    checkBatch 8 packed9 10 rows9Batch9 = true := by decide +kernel

private def rows9Batch10 : List (ℕ × ℕ) := [
  (58922176, 0x41b3ce71e980c27e23d4ffb7ab47a9c6165d8e749716c51e78014b5a3d526ac5b479dc7e3ae8e740440491ea828e94e3d22abd3445946dceef8b22fa03f316916206d630237ce21459054e7138c0afbd13f16913faf4a2c828693e459058d8348b29ff8b0d0b74064b6a16ecc9e5845550443a485ba0c21f10b7),
  (25498816, 0xb5d99823856b3fb2c70ad766608e1d9e618b1c4b31f09a3895e0873c71ac614268e15aeccc11c4b3cc316387663e13471abc10e78e25acfecb1c5b18509a38b663e134716bc10e78e2d5cb8411c3ab97082389531342c716ae5c208e2d4c4d0b1c4ab9708238d61afc3c70ad766608e2d9e618b1c5b0d7e1e38b5d94f64716d67f658e259e618b1c6b31f09a3875d94f64712ad75258e255aea4b1c3a8dc79a38b56ba92c716ad75258e3546e3cd1c4b5d998238d630a134712c35f878e257821cf1c3a74279a3894e84f3471a9d09e68e2d260d4f1c5a74279a387498353c7129a55478e3534aa8f1c4a69551e38b490fd64716921fac8e2534aa8f1c3ab97082385531342c70aa371e68e15260d4f1c252a6db6096ad8356412d650a3282f30dd6790e563d508a1ca7f559bc25d3f711584bacbe07705e576ed2e096c28ecb4394f943e584bb2243890e5501604212eb2f873412d08c87b84bafa36690e541f1f5a12ecc9201439509af7684ba04c1090975fba0da1cacbaade43958536dd825b0fd6f904b6608f0a0bcc40f95c1799856bb825b327b6d04b547a836068aa4f5640d16509eb81a2cbe1cd0345f7a0f6068c729be40d191081b81a3327b6d034),
  (15013056, 0x51cd5cf1cd04f05b628b46c1f64749ff08688d3142861314013fae0631b24105ac6443e805c8cc87d9a8f19692082d6317473573c7099823b8891b30adf316b664900a1f8cb9e0dc4999755bc87f332796116e6d827162b4d69066c44cd8bfb988633248050de65d56f21c2cc11e141759856bb8253327b6d049),
  (27595968, 0x5aeccc11c7b5d99823916bb330472ad766608e65aeccc11c9b5d9982396a8e8b5466d851da08a2b0dd73d19ba487eb2398cc1181c7368e6ae78e9ab60eb114590013123a7490fd6472e921fac8e52bb75cb1cda487eb2393490fd64722921fac8e3a7ee24116750562d6244a9f54c45b1539e0687e9e695691367ac86ee384cc11dc44919856f98b6b3248050fd65cf06e24aa9cf304491993cb08b62bb75cb1c24ae350a24471547a459d40581085033248050df65d56f21c0ae03764381539e0686fa6953af0a0),
  (40178880, 0x28e6ae78ea51b07d91d496d65d63e12e2038c7c28e6ae78e1c2656991e31f3a2462f23ca74745e6115d598f18fa7de518a664900a1e0cbaade43c11c80d6860a4202630c1),
  (44373184, 0x51b07d91c96085eea3d746c1f647424d51828e4a6dd0ed20e935460a3a1473573c7568d83ec8ebb0e70df1a2935460a3ae3265d0448669f9f28df11379111215f7a4122a7473573c7119856f98b8b324805105914643a388cc9e5845cd58b802882afbd20914c664900a1dcbef3fb453558b8028773327b6d04c),
  (59053248, 0x5aeccc11cdb59fd9639b34fc99c7626912388ec57821cf1cd6b8e1264176b3fb2c73ebc10e78e75acfecb1ce38a70a23275d94f64736d766608e757653d91ceb5d998239ed8031cc82ce0ce388c9d1cd5cf1d8a360fb23b055f9b3464caa27568c9cd3f2671c63ff161a23c5fe6a9c5917d01a88b930dd679107302ceb22c880c9be4479851d96883afbd13f172a39ab9e38ccc2b7cc5c9992402883b2eab79107664f2c22e47a8425c1ad86eb3c878b0a3b2d0f1664900a1e2cbaade43c59856bb826b327b6d04d),
  (73733312, 0x18f06c88ec3d643771d72850c2627c1abee5c69e3d39d38e23fef729161664900a208cb9e0dc4b5993cb08bbb5aee5b109664900a1d4a0ac87c3d15c5cea85b3327b6d04e)]

private theorem rows9Batch10_checked :
    checkBatch 8 packed9 10 rows9Batch10 = true := by decide +kernel

private def rows9Batch11 : List (ℕ × ℕ) := [
  (80024768, 0x51cd5cf1ca8503ab23d749ccfd47a8548792904482fe271f1802e3963db473573c7391af3d390452733f51ec7feba923e49fc55fc4845614c78b13f13a8b1df16405723111e9ce9c7159823b8894b324805103158063e2e4fb4dfdc790590af88bd27ee22b09f664900a1d2a0ac87c3ccf8333c8631fa80db0c2),
  (86316224, 0x51b07d91cc63c1df23ad6bb3304746d766608e827ee2cf2054d14dfe40acc1181c739eb21bb8eb49121811cca49d8363a09fb890458d4158b588faa881f31753cd2ad226af590ddc715a72c5a8e286b60c516365cf06e258cc9e5845d52b1a1688fa80b02109e664900a1d8cbaade43d95c7a1887b2686d5709e),
  (88413376, 0x51cd5cf1cb25db2b2393254f4146314172548fb09eb05d1ea92a7a0a31b473573c73deb21bb8ec4015f2118f61fab6a3480b1ac4c4694058698b2aaa4fe91876ba874e1f51e9ce9c718a14309892c0178c115c65cf06e256cc9e5845d9ae950387e27ee22b09c664900a1dacbaade43d59823c28302b70d43094),
  (92607680, 0x14b70bf145b5d99823a56bb3304752c35f878ebdaeccc11d3b5d99823ab61afc3c7614acf089042c9adcf20826074a233865e208c516d766608eb586bf0f1d6b5d99823af61afc3c752d766608ecdaeccc11d87ac86ee3aa55f9b34518580c6f8ce1f0868111d7185aba38854166ac5898537438bc30e706312e3b5658a2c6a0ac5ac474edefdf8bf9c1d61917f7ac86ee388cc11dc44a97e1b7e89532e783712e664f2c22f0960022c1c58f542287ba80b021096664900a1d6cbaade43dd9823c282fafc365b05f),
  (103093440, 0x21714ee8cdc13bd3d205596a61242146c1f64765c5fdd58b7c2e29dd15271b91fa1b8a0b961c70cf467e4881332796117b5f4082a15e9fc564c3c141590f8743327b6d04f),
  (105190592, 0x21714928a2930a74d18d388cd023db244d2fc671f6a5e588c42e29251003cdc4a21a8a045e44710f467e487fb4909311b66b6a9b61329fc564c3a941590f8771fa80db05a),
  (109384896, 0x1b635091a67ca5cf2332d0c016c69c4124758e9c2e5ce31a43883ff63e425956fc7244e34488e826ca3f320d0437416338d0c016c5adc61763893b42fef316d040647e1b476acb14581f2973c8a81e69569132278a65e3887a33f24415993cb08be343005d0bf562118a158cc920143d141590f8713327b6d050),
  (117773504, 0x12477bf191a6af01a2814d5e0344f8cbc3f38e69c451f918f13d60ba3d825956fc72c9813928e6535780d13f060c19228d0b8a1c4405f6bfe08931dc80b715f565b0061a29fb89045714158b588d9e6956913126dd3e238c7a33f243f5993cb08bd35b564309250160421289fc564c39141590f87ab327b6d051)]

private theorem rows9Batch11_checked :
    checkBatch 8 packed9 10 rows9Batch11 = true := by decide +kernel

private def rows9Batch12 : List (ℕ × ℕ) := [
  (203756736, 0x4b2adf8e61cafb1d1f5256829a3a1034506464d3f71208af282b16b1173b7bf7e2faa0b961c715b48bf9883137b76f12c50160421309fc564c3bd41590f874b304785063),
  (210048192, 0x52f8e9318d7d661da32c9bb5c8c7c04a43e48e54325ec31a27d0521641825956fc7204a43e58fa92b414d1d7067f1d2326926e3a4441c717ad87fbe9639b15b4ed494a31276acb14579f598758b61dbdfbf17e12cab7e38acc11dc44c09bdbb78972b33d5509350160421229fc564c3d941590f871b304785064),
  (235214016, 0x923bdf8c5928130918b1290f9238e25956fc71d40581086927f157f11350161a62b09fb89045614158b5889a82e5871c24fdc45611ea02c08423d3f8ac986f282b21f0de),
  (15144128, 0x1ad88646ec50b8d28c88a1a4f91916d88dbe316cc9e5845695c06948692b773750d2),
  (23532736, 0xed66938fc33279dd1dc59758b23b86230d547e2351de28e3aa7d54718f6207c6232ccc115946419856068c7b6de2231c73faacde218cc9e5845615c068a8ac257812d10c),
  (44504256, 0x997ac5c7f9eb55188e4acbdfc11ea80d55e23b03265d04445993cb08b02d1df39182),
  (46601408, 0x13704247e621e5188e536e47871ed19fa8563b08e06dac351993cb08b09807279182),
  (103224512, 0x9799a2c76dc617768cbb8bfb0919b7185c4e336be812dc3617d1bea86c3327961166)]

private theorem rows9Batch12_checked :
    checkBatch 8 packed9 10 rows9Batch12 = true := by decide +kernel

private def rows9Batch13 : List (ℕ × ℕ) := [
  (117904576, 0x1a29a698dda1aba471f84350f063f04dba81c769a267288c7b4534c318f141484e3d2d1c0844630ed59b38e59db1a211cb3d19f6a1a29fb88b43e93f8ac987d3327961165),
  (15602880, 0x136e43d47de3d537d8e6b0a3bcf18e7cf798639ac783c2c55d9120bf8b42c18821157),
  (89003200, 0x1dbd1888fbbb105cf1f778347da3eede637847de321ca08e7c4496bb1cf6df218a3ceede8c4479e3d537d8e7c6a3bc51cf614dcea302cb9e5e460587386e8c0b327961181),
  (14921920, 0x1e598046f19822b28a1b30ac0f19a5148a0a0e4cc917e445599234d8383327b6d06c),
  (23310528, 0x2d766608ed47a72291db70b0a2e402dd5324c805eb21608dfb0fd6431426207c62330cc115945099856078cc214bdc51e86441d72228cc917e445165f01e8acb327b6d06d),
  (27504832, 0x23d532b8ee46a39a31dc824fc123b8fc69be4771993d098e3b0fd7071996207caa282cc115945059856078ccacbe0731c76448712226cc917e444d5c06ec889aa73b91113),
  (40087744, 0x8e6d6348493f8b7f8e0b327b471a1661581e33acc91a6c4399922fc88e3327b6d06e),
  (58962112, 0x28e6ae78ed4aaea031da63840b23fcc7081a47fa18e1c98e03327a171cb5a44472396cc9e84c72d69111a8e5b30ac0f19e664f6da210cc9edac4219922fc88daaf711b11b)]

private theorem rows9Batch13_checked :
    checkBatch 8 packed9 10 rows9Batch13 = true := by decide +kernel

private def rows9Batch14 : List (ℕ × ℕ) := [
  (73642176, 0x7445d24769eb21608e00198fc11a52891002284cc91a6c4359922fc88cb63095b0d6),
  (77836480, 0x11ea995c77478ab5d8a2afdd2891a7289100228acc9edac4259922fc88c2b8b8c9109),
  (103002304, 0x97264e4771a367038c6a7ee3851ca32f0d46392d13361435199234d888b3245f9121),
  (109293760, 0xbce3894805c6e46b8d027ee3811c84fdc70a390cc9edb4429993db588533245f9120),
  (117682368, 0x1f297d68de2515eaf20122fa87e3b845f5114771a1807f8cc34300d91964fdc702398d0c035c6593f71c28e638c2cbb144664f6da216cc9edac42d99234d88833245f911f),
  (78295232, 0x111992c47559121c489a33245f9134),
  (88780992, 0x1dd9eda8fdd1cd5cf1dd9f8612a3bae959f0c7ee3135f78ebc46640d1d7664f42e3a2c44b53c7c63b38808ebc325d8f1d764485d226acb9e8bc5f987386e8bf33245f9135),
  (74330304, 0x18aba788ed31576d71da5aabe023b4b557c1c76a35d21f8dfb13344f18c6266c6a318c4cd124631899b178c63fb824f1bf28b73f6224516e7f44489a27be889134501f112)]

private theorem rows9Batch14_checked :
    checkBatch 8 packed9 10 rows9Batch14 = true := by decide +kernel

private def rows9Batch15 : List (ℕ × ℕ) := [
  (93204672, 0x11ae90fc704a2dcfd887145b9fd10e),
  (15152320, 0xbf742046ed993cb08c5acbdfc118b),
  (27735232, 0xc3f5f446f15ad4038393324765072),
  (15160512, 0x33279611a6),
  (14938304, 0x33279611a3),
  (29797824, 0x0),
  (14913672, 0x1473573c7a0a2b72c8ac945d51315928bb5922b2a381e5c2c947097f85928e46530b2),
  (29593736, 0x23d49e48f6479c6e51ec9f8c7d23d3473573c7a55a06a88b5135345515f26b361e2be515b96457ca2ea898af945dac915d4fb99ba16aa381e5c2d5c16545852b8264190a5)]

private theorem rows9Batch15_checked :
    checkBatch 8 packed9 10 rows9Batch15 = true := by decide +kernel

private def rows9Batch16 : List (ℕ × ℕ) := [
  (117674120, 0x5aeccc11e86adecc6394d5c34bc72ad730328f4b568fa91cab5d8e1a3d2d5dce84729dbbd888e53b6e1271cab3ba5923d36bb33047a5ab4d858e535768371ca76f0cfa39567734547a5db6dbc8e559d666d1e976ea6be394edd091472acee9648f41343acb167269a96a2ceacb1bfc56ca2b61b8c2145d2f1184269c0362ce51555cc611596c088ad945c797184289de92308513eacc611599f2f8ad9456e5916728baa262ce5176b2459d3e667685ca7cd8550b94fa1752172a381e5c2e547097f85ca8e46530b9),
  (15044744, 0x28e69d68f551cd3ad1eda39ab9e3e44be297c7289a5bb38c11452e071768f4753e3c04d4d9dc585b0fa16880145dac916d51abff61809f73ed42d947097f86228e46530bf),
  (109416584, 0x5aeccc11f239654a633b6bb33047ced70fff8f90824bc31d4b3c1f3a3e40899534752d766608fa082f8851d4b3ac5b63e56bb2a7c7cacf07ce8f9d9e0f9d1f4b5d953e3e76b877747caceb16d8f9d9e0d7b1f2044cede3a85ab49b4676ceb05c8f91351b6f17c28a4c5e2ff1a8a24c798a2b61b8c3145d2f117f2695f3e30c4d476445f1a267288f29355c611862693b9e2fe514b81c5f23d1d4f8f31456e5918628baa262fe5176b245f13ebff8861a7d887d0c851abff61869f60b2430d47097f86428e46530c3),
  (15078536, 0x9b920120627f691231d458482c7d93829399048a1a4e720628b8f2e31c6ffcc846409ab7c98e4132028d1a638c0c5e32078edc644adeb52909011dc0d6112f3d393fe25678f292c491b0fa1f8919ea0ae31856e8c0162ba7a774c4491aced9d891a8bf26d13b51066b2146a3049ac4e9402856852a8e46530a3),
  (23467144, 0x97107720cb5d99823eb4439c447d44feab99040a1a4e7208b5d99823ec497963c75a49ef738eb3b46dbf1ef927bdce3907759e6c4c1eb52909022b773ef10656b501220c775eb344a9539dbe8b82a3a2fb17092082d638b24f7b9c7152adc6a89028bf26d13d50763c6150aa692d43c95bb9f7877ab5a8090ef),
  (105092232, 0x15bc06c7f4758aa19048eb1af51ec8d76c463909f39a645a989a8538c2a8e12ff10a),
  (88446088, 0x512177c74dad9bc186ab630d230d5),
  (15144072, 0xa5af98c7e144000b8e682782c714028bb5923209f73f2455d47097f891a8e46530d3)]

private theorem rows9Batch16_checked :
    checkBatch 8 packed9 10 rows9Batch16 = true := by decide +kernel

private def rows9Batch17 : List (ℕ × ℕ) := [
  (27726984, 0x2a8bddc7edeb5290903943f76d1a4576ec0e3a6a37e59c4e547097f893a8e46530d5),
  (29824136, 0x11ea4f24805b865818a12b8cf571a86dfc772284a33ac4c35947097f89428e46530d6),
  (40309896, 0x28e6ae78fe89167631fb7650f0e3f52411c847f5f5417f9030c983fb193768d0163e228693e473a0f45ea903145dac91934f9cd323107674c045a547097f8961f8398f188),
  (44504200, 0x9d2ce58ff59e81ad1f85ffdcca3fb67a06b47ddf505228e5bd6a52120657788b23d228693e473daad2868e6945dac919451bf2ce270acfa0d455947097f895ad1df4d15f),
  (59184264, 0x2d766608fed4d4cb91fdabac93a3fb6b6af347f4a76d0e8ca17f94f51947059f2a412f5a9484824e3db888ca1e8406d1944703b0e25e9f706144bd47097f897a39038d12f),
  (73864328, 0x7860c347f4ec93208fb2874eab1ce510002e39c7a3a534600f505718c028e12ff129),
  (103224456, 0x2cf40d6900b0316051f9604d4963f2a0e478c7f5abb30a8e6356f21f1cc7ad4a42418d5dc32472161bce88c9ac2cc311935666c161f6accf0f45795946fd8af28e12ff130),
  (80319624, 0x139b01fc7ea36210790444491ab1f5830477641083bbad45f5dd9dfa8efa59d0c717d)]

private theorem rows9Batch17_checked :
    checkBatch 8 packed9 10 rows9Batch17 = true := by decide +kernel

private def rows9Batch18 : List (ℕ × ℕ) := [
  (105485448, 0x2d8980482d65b19e8c1aaa7ee1183),
  (15406216, 0x748dc34771b12a8a8a29ea0ae31996c3c65a27ca381eac5ad3eed8e884a8e46530d7),
  (23794824, 0x27e33058fc8a19f451fc7857ed23f924105ac7e4edb70f90614b430b19c768db7e3dc28693e4758f505718ce2d55b9f20c3d1d29a312a381eac5d4f7a2c28ba955cc17189),
  (30086280, 0x2352df38fca8e40a121180d284a3f36bb33047f9ea14a88f91c7259119268fac0e3e428693e4760f505718cf03bd63d1d8519d6261b4a381eac5d93eed8e896a12970d176),
  (40572040, 0x1f653747fcedb70f9053b4680b1f03d415c63369f39a646294703d58b7a8e46530d8),
  (74126472, 0x6fb949c7e4edb70f9043eb16871d0513a63a3acacc8d5c5f54703d58b828e12ff133),
  (80417928, 0x139b01fc7f1ea14a88f99e795551a2222b3823aaa33ac4c3654703d58b8a8e12ff134),
  (88806536, 0x23d537d8fdcabe3631dc24915e23f34730a747f9f4a8858e928d23531f258639aa398c8d8b74819f58c548e48ca6be71465623c0e2627a3a53461d4703d58bd2c10fff117)]

private theorem rows9Batch18_checked :
    checkBatch 8 packed9 10 rows9Batch18 = true := by decide +kernel

private def rows9Batch19 : List (ℕ × ℕ) := [
  (105583752, 0x139b01fc844d618c389fbd429511f47d65eb6416a33ac4c36cc17cb68c1a8e07ab174),
  (14886024, 0x51cd3ad2065520a7e27e27d802c7b68ddb749031356f0320713fa3e63db252ff7c66ca1b14d8cb538f5af1972881aee32c775a37c5ea8e6ae79011de13bb17a664f6b63c079e61a45b1a62a2a8da1b2a1d910b3d0868a2d900307d45b8d9a65a885a81cff71b251802ca156a3049f46a94639a6855a8e46530cb),
  (23274632, 0x28ddb74905145a6e520d38bfe723e0758f84465e8e6ae79019de13bb179664f6b63c47a10d145bcf4eeaa8da1e83d910d85039fee3627a775546b14639a6857a8e46530cc),
  (27468936, 0x51cd5cf20d1e4f23627ea0009fc841a6b9f88ea28e465120fb5d998240b46edba482e89532290727a6df31ef264108633677681f46e1941f948f32a73d8d1022871a92372cc11e1480cef09dd8ba3327b5b1e169ae7e23867a775546d4e2aacf8b3282097b0cf3bb40fa362a3049f46b5539ec687428e46530cd),
  (40051848, 0x51cd3ad20820ec5423a827d802c7ba8ddb749040567aa51f37fc3af23dd493ab5c7be92756b8f6c0095051f0a487ff63da775a37c5e28e6ae79021de13bb178664f6b63ca79e61a45c1f82b678f08af23dd1893d0868a2e07a775546d857e75c8c4a81cff71af51802ca15c7a775546b94639a685728e46530ce),
  (44246152, 0x5aeccc1206b5d998240f6b96b648191b62e18fa5aeccc1208b5d99824156bb3304832d72d6c9042431beb1f4b5cb5b24196bb3304826d76660905da49d37208b5cb5b241369274dc81ed215a79045a49d3720bb493a6e40d69274dc82ad215a79031dda07d1b72967bf225cca0fca4790a5f46a8971c503171863bad1be2e51d214bc808ef09dd8b93327b5b1e43cf30d22e4d59427480cabb7148971e843451723d3baaa36e56064144b8f8f54f8531dda07d1b03f2c8122787a775546c0fd406689e1fc1a290a6),
  (140715144, 0x28e69d690651c6059205a376dd2419448c33c814eeb46f8ba9e3c7fb2043bc27762ea79e61a45d545367989b9e843451755039fee35ca3005942c146093e8d728c734d0b0),
  (15279240, 0x1412e231f185a367a3e850e3e147c4a0ec7f8f8c2975371f428bb44e3e34fb29fc7c29d923a8f8538c8c31f0a74f3323e079e2efc790f203f28f21e8369b1e43d413423c82aba1fc5fa0348368f10b0ea3b17e15726b62fd012f5ac78858ca8b8bf3d6aad51de3cf97521a07983dbc340f41ec88681ea10970d0)]

private theorem rows9Batch19_checked :
    checkBatch 8 packed9 10 rows9Batch19 = true := by decide +kernel

private def rows9Batch20 : List (ℕ × ℕ) := [
  (15410312, 0xedba8a8fdc7a31852113b83fe23f728bc5fc7fd98185c8f946a5be720766145423e40e552a475dae2c7a906839ff851d77ad55aa3c07fdc80c4c90a19de8bba0055d3132),
  (23798920, 0x726d0e47fe3d49e49073e7c03d1d434ed32640af5aab5478560150689b9ea10970dc),
  (27993224, 0x28e6ae790959e94df2117d00d5e40167a06b48463d537d906c6a6f1920f0f9471e3b31ea4f24834a2ed138fa07cb6c11d9517d832372f5aab5478946093e8dca57862717b),
  (40576136, 0x1f65374800f7aa418ea1f071471d488751c2420f5aab5478d4600b286e28c734d0dc),
  (55352456, 0x3d4ca511eb),
  (15604872, 0xd5e6364768f411fc8d29e8406d1a5),
  (23993480, 0x1fd9f8c7f9d94f258f537a41711ea),
  (30284936, 0xbcecc6c7dce2fed18c71c7d0a918e)]

private theorem rows9Batch20_checked :
    checkBatch 8 packed9 10 rows9Batch20 = true := by decide +kernel

private def rows9Batch21 : List (ℕ × ℕ) := [
  (55161992, 0x3327b5b1ef),
  (15414408, 0x748dc347754703d58d3a8a786d1a7),
  (23803016, 0xf1968347fd993dad8f82f9d7ef205),
  (15079624, 0x13214798dd89f71111dc13795ea3b89a6884c6ed44000b8a0a88335918f3d415ca3a4dd17fec6454709888c7a8e4653141510002e1f8a290904405402b30880a8e46530fc),
  (23468232, 0x11dd4dd8eea8c10351f9664f6b63ff499d27477141dbc98c91dc1ff11d7547ac7a338a2909045155c079a8e528e465314450763c220aa290904401402b3088228e46530ff),
  (40245448, 0x2bac0e68ffb25a70b200664f6b64015ac993c7fcca0f978cf9e1b64f1d43ca73063b2bc1c7ec828f505728ea19eb3a119f50763c22048e06fdc5e5208db48bca8e4653102),
  (44439752, 0x14419b58fd55d8a4f1faabb149e3f3583eecc7e479f8d98cab824e9f2085176d1a326a20cd6464dbf428390428e46531465135f2220ca20005c419462b6e881a8e4653103),
  (46569672, 0xe125f747e4f505728e82cbdfbf1ed)]

private theorem rows9Batch21_checked :
    checkBatch 8 packed9 10 rows9Batch21 = true := by decide +kernel

private def rows9Batch22 : List (ℕ × ℕ) := [
  (54958280, 0xa8b339c7f103ce288d11f88fbf1a2),
  (59152584, 0xbe80a5c7ecc3d5498d21807b971a4),
  (88512712, 0xbe8d71c7e95166738faaf2a0d71f5),
  (27728072, 0xcdf455c7713eed978c6a8e465313e),
  (44505288, 0xe125f647f56c20278fb3745a5b1ec),
  (59185352, 0x39a879c7e13e4ccc8a028e4653140),
  (59186376, 0x0),
  (27629960, 0xd202adc76d4709888cba8e4653197)]

private theorem rows9Batch22_checked :
    checkBatch 8 packed9 10 rows9Batch22 = true := by decide +kernel

private def rows9Batch23 : List (ℕ × ℕ) := [
  (52795784, 0xbe8129c845283bd889fa414c8b13f),
  (103127432, 0x39c507c805459fbd8d4274f3ef1a0),
  (109418888, 0xe3ff3048493f8ab78d0a7f16db1a1),
  (27741576, 0x0),
  (27646344, 0x0),
  (29615496, 0x0),
  (14883400, 0x9803d78ed9356fa51db2872bba37850e9bcc6f1a6f73b8dd28a341519851802ce330a2914ac66146093e8cc3702ba119a51802ce29ea3049f453d463c808d9a8e46531b3),
  (23272008, 0x1331d4e8ffa6ba2931ff664f6b64254a107bc76d41881e8cfb30ae0920d664f6b641aa2914ac66d46093e8cda8e46531ba5060706370a3049f4549463c808da28e46531b4)]

private theorem rows9Batch23_checked :
    checkBatch 8 packed9 10 rows9Batch23 = true := by decide +kernel

private def rows9Batch24 : List (ℕ × ℕ) := [
  (73603656, 0x20e051e8ffa8c01411fc51824ae3f9050a1147fd417f938ce283103d19c4876b3e3e6e2f66048394600b38ce28c127d19c506070636ca30059c54d46093e8a9a8e46531b6),
  (24320584, 0x9ae8a4c800f050b59081ac2b1b210)]

private theorem rows9Batch24_checked :
    checkBatch 8 packed9 10 rows9Batch24 = true := by decide +kernel

private def rows9 : List (ℕ × ℕ) :=
  rows9Batch0 ++
  rows9Batch1 ++
  rows9Batch2 ++
  rows9Batch3 ++
  rows9Batch4 ++
  rows9Batch5 ++
  rows9Batch6 ++
  rows9Batch7 ++
  rows9Batch8 ++
  rows9Batch9 ++
  rows9Batch10 ++
  rows9Batch11 ++
  rows9Batch12 ++
  rows9Batch13 ++
  rows9Batch14 ++
  rows9Batch15 ++
  rows9Batch16 ++
  rows9Batch17 ++
  rows9Batch18 ++
  rows9Batch19 ++
  rows9Batch20 ++
  rows9Batch21 ++
  rows9Batch22 ++
  rows9Batch23 ++
  rows9Batch24

private theorem covers9 : Covers 9 packed9.codes := by
  apply extendPackedLevel (rows := rows9) (indexWidth := 10) (by decide) covers8 rfl
  unfold rows9
  apply checkBatch_append rows9Batch0_checked
  apply checkBatch_append rows9Batch1_checked
  apply checkBatch_append rows9Batch2_checked
  apply checkBatch_append rows9Batch3_checked
  apply checkBatch_append rows9Batch4_checked
  apply checkBatch_append rows9Batch5_checked
  apply checkBatch_append rows9Batch6_checked
  apply checkBatch_append rows9Batch7_checked
  apply checkBatch_append rows9Batch8_checked
  apply checkBatch_append rows9Batch9_checked
  apply checkBatch_append rows9Batch10_checked
  apply checkBatch_append rows9Batch11_checked
  apply checkBatch_append rows9Batch12_checked
  apply checkBatch_append rows9Batch13_checked
  apply checkBatch_append rows9Batch14_checked
  apply checkBatch_append rows9Batch15_checked
  apply checkBatch_append rows9Batch16_checked
  apply checkBatch_append rows9Batch17_checked
  apply checkBatch_append rows9Batch18_checked
  apply checkBatch_append rows9Batch19_checked
  apply checkBatch_append rows9Batch20_checked
  apply checkBatch_append rows9Batch21_checked
  apply checkBatch_append rows9Batch22_checked
  apply checkBatch_append rows9Batch23_checked
  exact rows9Batch24_checked

private def packed10 : PackedCatalog := ⟨1733, 45,
  0x32541a32488291a0d19244098e0a964220586454b211038340e5908818951c1c8440e0c470e42201a64589211019262c490881a1313248440b0989924220384c4c9211054341649088231a0b248440d0d059242204c4a48921101625244908807129224844148349124220641a4892110160d2449088039212248440543a50d1100d01c64688802a0e32344401307191a2200993098d11008c584c68880190e1c3444048a60a1a2200553050d1100269828688800b4c14344400ca50a1a2203205450d1101842a28688804a15143444024870a1a2200543850d11001a1c2868880d00d143444061068a1a2201c03450d1100b01a2868880540d143444029068a1a2201303450d1100941a2868880340d143444019068a1a2200703450d11002c1a2868880490c143444021860a1a22004c3050d11000e18286888062190c34440130c861a2200386430d1100381c2f130801c0d27518400e0713a4c20070585d2610032382e63080260e32c98401a070b64c200e06439c6100341ac4a30800e51585184005a8ac28c2010c556146100162ab0a30804c1358518402289ac28c200644d61461001a26b0a308049155451840068aaa28c2001d5149461008a38a4a30800b584a51840290e2528c20124712946100863894a30801a1c4a518400c8e2528c2004c712946100163894a3080451a4a51840068d2528c200386529461008a388ca30800d1c4651840310c9528c200b064a946100543254a308026192a51840070c9528c2014834a946100701a54a3080380d26518400e069328c20184547146100a22a38a308029151c51840308e0d28c200c4706946100e0381ca3080611c0e518401c0e0728c200a4703946100543264630800e193231840508d0918c202146848c6100d0342463080641a1231840308d0918c200e06848c610062342463080291a12318400e0d0918c200646848c61001a34246308032191231840150c8918c200386448c61001c387231880381c1c38c4042860c486200543062431001a183121880070c1890c401a0752306200a45a6183100342d30c18800e139860c40069c46306200c8723183100523918c1880231c8c60c400d0e4630620064723183100263918c1880341a8c60c40128d46306200686929831001c3494c1880380e2c60c40310e13306200987099831001c384cc1880700e2660c401a0713306200b0389983100c23838c1880521c1c60c4007290d306201285869831001c701cc18804a1c0e60c40320d07306200e068398310068341cc18802c1a0e60c402a0ca6186201506928c3101229430618802c4a1830c4006a50c18620250a860c310118543061880852a1830c4026150c18620340a460c3101885230618804c291830c4025148c186202247060c3100e0383061880681c1830c40250e0c186201247060c310070383061880321c1830c40150e0c186200a47060c3100463830618801a1c1830c40098e0c1862002c7060c310128343061880851a1830c40320d0c186201606860c3100a83430618804c1a1830c40248d0c186201146860c310070343061880341a1830c40160d0c186200a46860c31002a3430618800d1a1830c40450c8c186202186460c3100c432306188054191830c40290c8c186201306460c31009432306188046191830c401c0c8c186200c86460c3100583230618801a191830c400b0c8c186200386460c31009230306188025181830c40118c0c186200546060c3100263030618800b181830c40038c0c18620098a8aaa21004c584d51080162a1aa884007150d54420098d05aa210068582d51080382a16a88401a16074c4200707119a2100464c70d10800b263868840131a1334420038b099a2100706838d10801a341c68840059a0e34420038c869a210058701cd1080252c34388401a129a1c4200c4b0b0e2100621c9911080150e4c888400a960e4442004cb072221000e583911080150e1c888408186224442001c3112221002b44311108013a2188884003d10c444200c6186222100330c31110801586188884009c30c4442002e186222101224c31110808926188884042930c4442020c986222100464c3111080192618888400a930c4442004c9862221001a4c31110800b26188884003930c444202488c62221002c463111080a10e188884048870c44420214386222101061c3111080310e188884011870c44420054386222100261c31110800d0e188884003870c4442001c3062221002b141911080832c0c888401296064442008cb0322210032581911080152c0c888400996064442002cb032221000e581911080c2190c888400c87064442005438322210016481911081030c0c888404286064442020c30322210052181911080250c0c88840118606444200643032221002a181911080130c0c888400686064442002c3032221000e1819110802326a260840039351304200c88e89821001a1d44c10800b07986084013194530420068ca29821002c6514c108015328a608400999453042001cca2982100465514c10800e2a8a60840039545304200706a2982100343514c1080151a8a60840098d453042004c5a2982100161d14c1080383486608401a1a4330420058d219821002a690cc108032318660840068e4330420144a8a9821008c5454c1080452a2a6084021951530420064a8a9821001a5454c1080072a2a608402193153042004c98a982100164c54c10804a232a60840231195304200c88ca9821001c4654c108046132a608402c0595304200b02ca982100381654c10800e0b2a60840290395304201a0949982100944a4cc10804625266084019129330420038949982100c41a4cc10804c0d26608400e069330420188c86982100a86434c108052321a6084028990d30420130c869821008c6434c108045321a6084021990d30420098c86982100466434c10801c321a608400b190d30420054c86982100266434c10800e321a6084006990d3042001cc86982100944c34c10802a261a6084029118d304201308c69821001c4634c108058161a60840290b0d304200e0586982100342c34c1080430e1a60840291c0730420124e039821008a701cc108043380e608400b1c0730420054e039821001a701cc10800b380e60840039c0730420148d0398210086681cc10801a340e60840308d07304201146839821001a341cc108043151860840150a8c3042002c5461821008c2630c10804513186084016098c304200944c61821002a2630c10800e13186084006898c3042001c4c6182101900e30c1080c107186084021838c304200e01c6182100340e30c10800b071860840070749144200586a28a21009254a85108045265428840308b2a144201145950a2100682ca8510801516542884030872a144200543950a2100c4388c51080541c4628840290e23144201287118a21002c388c51080492a382884021951c14420098a8e0a2100465470510801c2a38288400b151c14420038a8e0a210016547051080072a382884029131c1442014498e0a2100864c70510803226382884009931c1442002c98e0a2100862c7051080580e382884028871c1442012438e0a2100861c7051080262a2a28840230d151442014838a8a2100a4584c51080462c262884019161314420058b098a21008c384c5108049381c28840219c0e144200c4e070a21005270385108025381c28840119c0e14420070e070a21003470385108016381c288400a9c0e1442001ce070a2100e068385108062341c28840309a0e14420148d070a2100a268385108043341c28840149a0e1442004cd070a2100c864385108061321c288402c190e14420150c870a21002a643851080432c1c2884009960e144201246870a21004a3438510801c1a1c288400c8d0e14420188a868a2100945434510800e2a1a28840070d0d144201485868a2100d0582c51080642c162884031160b14420130b058a210068582c510802c2c162884015160b14420038b058a2100b0382c51080541c1628840290e0b144201287058a21008c382c510800e1c1628840381c0714420190e038a2100c4701c5108034380e288401195141442004ca8a0a21001a5450510800b2a28288400395141442040c28a0a210052145051080230a28288400c85141442004c28a0a21001a1450510800b0a28288400385141442020d1860a21010c863051080d02a182884062150c14420308a860a210182543051080a22a18288404a150c14420248a860a2101225430510808a2a182884043150c14420214a860a210106543051080622a18288402c150c14420150a860a2100a45430510804c2a182884025150c14420124a860a21008c543051080452a182884021950c14420098a860a2100465430510801c2a18288400d150c14420058a860a21002a543051080132a182884007150c14420034a860a210016543051080072a182884061130c144203049860a2101244c30510808326182884031130c144201289860a2100864c30510800b26182884061118c144202888c60a2101284630510809223182884045118c144202188c60a210094463051080462318288400b118c144200388c60a2100a4383051080231c1828840058e0c144202846860a21010a343051080831a1828840320d0c144201846860a210098343051080491a1828840230d0c144201146860a210086343051080341a1828840160d0c144200a46860a21004c343051080251a1828840118d0c144200706860a210034343051080191a18288400b0d0c144200386860a21001a3430510800b1a1828840038d0c144202186460a21004c3230510800e191828840490b0c1442020c5860a2100b02c305108052161828840218b0c144200a45860a2100262c30510800b16182884070098c144203084c60a210150263051080a41318288404a098c144202284c60a21010c2630510805413182884016098c144200384c60a2101841c3051080c10e182884050870c144202483860a2101121c3051080830e182884024870c1442010c3860a2100521c3051080e00b182884064058c144203082c60a210160163051080a40b18288404a058c144202482c60a21010c163051080680b182884026058c144201182c60a21001c1630510800b181828840038c0c144202192450a210182382851080a41c1428840508e0a144202507050a2101223828510808c1c1428840448e0a144202187050a21010a382851080831c1428840308e0a144201247050a210086382851080341c1428840160e0a144200a47050a21004a382851080231c14288400e0e0a144200587050a21002a3828510800e1c1428840068e0a1442002c7050a21000e382851080c1161428840508b0a144202505850a2101222c285108089161428840428b0a144201245850a2100522c285108015161428840068b0a144202485450a21010c2a28510800e15142884070068a144203203450a2101841a2851080b00d142884052068a144202483450a21010c1a2851080680d142884031068a144201483450a2100941a2851080460d142884007068a1442001ca8c8821008a4c6441080432632208400a93191042004c98c8821001a4c64410800b263220840039319104200581cc8821008aa82c410803454162084012aa0b1042007150588210034a82c41080165416208400aaa0b1042004d5058821000ea82c41080454c16208400b260b1042005530588210026982c410800d4c162084005a60b1042001d3058821008c8a2c41080264516208400b1c0b1042001ce05882100e0682c4108052341620840219a0b104200d0d0588210034682c4108016341620840039a0b104200d07058821004a382c41080131c1620840070e0b1042003470588210016382c41080071c1620840228b0b104200945858821004c2a2c410801615162084007068b1042001ca888821001a4c44410800b26222084018871110420094388882100461c4441080190e22208400987111042002c3888821000e1c44410800d0a222084003851110420310a8488210128542441080862a122084042950910420150a848821008a542441080152a122084007150910420034a848821000e542441080c12612208404293091042020c984882100b04c2441080492612208402193091042008c984882100264c24410800e2612208400693091042002c9848821000e4c244108086231220840428d09104201146848821004a3424410800e1a1220840068d091042001c6848821010c262441080e00e122084058070910420290384882101441c2441080a10e122084049070910420218384882101061c2441080700e1220840308709104200c4384882100581c2441080290e1220840128709104200583848821001c1c24410800b0e1220840038709104202182c4882101480e2441080860712208404c0388104200e01c4082100160e20410801c1616c9c000e0e132ce0003838cca30001c382e518000e1c1b18c001c039c706000641ce383000160e71c180029161ae0c000c8b0d7060002c586b830001c3454d180016342668c00160e13346000387099a30001c6434d18000e380e68c00160e0b1c60007161a1830009832d0c18001c196860c000c8cb43060005465a1830001a32d0c180051156860c002189b43060004c4da1830009816d0c18000d0b6860c00218b313060004c598983000981cc4c1800430e6260c000e0731306000383989830001a1cc4c1800070e6260c002303b1306001304d61830008626b0c180007135860c00260d25306001146929830001c3494c18000d1a4a60c00380d153060018468a983000683454c18002c1a2a60c000b0d153060005468a983000263454c1800071a2a60c00218b153060004c58a983000162c54c180064132a60c00250995306001184ca9830001c2654c1800640b2a60c00290595306001302ca9830008c1654c18002c0b2a60c00070595306001c0709983000c2384cc1800341c2660c00160e133060008c7099830002a384cc1800131c2660c00038e1330600188349983000a41a4cc18004c0d2660c00230693306000b03499830004c1a4cc18000e0d2660c000a8d2c1460001c6960a3000d0386851800611c3428c001c0e1a146000b070d0a300054386851800261c3428c00128e1a1460006870d0a300016386851800071c3428c0032071a1460012438d0a30008a1c68518002c0e3428c0014871a1460009438d0a30002a1c6851800708a3028c003245181460018628c0a300095146051800498a3028c0021c518146000d228c0a300055146051800258a3028c0011c5181460004e28c0a30000f14605180068863028c0030c3181460009a18c0a30004b0c605180007863028c00621c1814600308e0c0a30013070605180086383028c00429c1814600160e0c0a30001a706051800d02c3028c0061161814600224b0c0a30010a586051800582c3028c0029161814600114b0c0a300032586051800c42a3028c002c151814600150a8c0a3000945460518000b2a3028c006413181460021498c0a3000b04c60518000d263028c00700d181460031068c0a300184346051800c11a3028c00540d181460029068c0a300144346051800a11a3028c004c0d181460022468c0a30010c346051800851a3028c00418d18146001a068c0a3000c8346051800611a3028c002c0d181460012868c0a300092346051800431a3028c001c0d18146000a868c0a300052346051800251a3028c000e0d181460006868c0a3000323460518000e1a3028c00068d181460002c68c0a30000e346051800e00e3028c00580718146002a038c0a3001481c6051800a10e3028c004887181460022838c0a3001121c6051800860e3028c00418718146001c038c0a3000d01c6051800610e3028c001c0718146000b038c0a3000521c6051800260e3028c001287181460006438c0a30002c1c6051800130e3028c000707181460002c38c0a30000e1c6051800a4073028c00160398146002916050a300144b028518002a581428c0011ac0a146000396050a300016b02851800b04c1428c0068160a146003807050a3001a0382851800c41c1428c00608e0a146001c07050a3000d0382851800641c1428c00310e0a146001847050a3000a43828518004c1c1428c00250e0a146001247050a30008c382851800431c1428c00160e0a146000987050a30004a382851800231c1428c000a8e0a1460004c7050a30001a382851800071c1428c00d00a0a146006205050a30030428285180181141428c00700a0a146003405050a300190282851800c4141428c00610a0a146003045050a300160282851800a8141428c00520a0a146002885050a30014228285180098141428c004a0a0a146002485050a3001222828518008c141428c00448a0a146002185050a30010a28285180083141428c00340a0a146001885050a3000c228285180038141428c001a0a0a146000c85050a3000622828518002c141428c00130a0a146000945050a3000462828518001a141428c000c8a0a146000385050a30001a2828518000b141428c00038a0a146000605050a300068182851800160c1428c0009860a146004906030a30024230185180109180c28c00818c06146000b06030a300016301851800251c3818c00038e1c0c60002e50606300142383031800911c1818c00428e0c0c60020c7060630004a383031800131c1818c00068e0c0c60001c706063001241a303180181141818c00508a0c0c6002445060630011228303180085141818c00418a0c0c6000a45060630004a28303180019141818c00068a0c0c60002c5060630000e283031800150c1818c0011949638200038a4b1c10001c3258e08000d0b2c70400119a13382000b0b099c10004a584ce08000e2c267040006898e3820009898c8e1000522c3a1080023161d0840011cc068420028468342100112341a10800851a0d08400418d06842000a46834210004a341a10800231a0d08400038d068420024438342100302301a1080089180d08400058c068420024428342100026141a1080007159430400149c491820001c5a48c100046710c60800612934304002a149a18200124a4d0c10008a5268608004329343040011949a1820018494d0c1000b04a68608004625343040022929a1820010c94d0c1000464a68608000e25343040003929a1820018470d0c10000e38686080064193430400308c9a1820016064d0c10008a326860800431934304000d0c9a182001c034d0c1000c21a6860800510d343040024869a1820011834d0c10008a1a6860800430d343040013069a1820005834d0c10001c1a68608000b0d343040003869a182001242cd0c100086706460800702a323040034151918200190a8c8c1000c4546460800612a32304002a151918200144a8c8c10008a546460800432a323040014951918200098a8c8c1000d04c6460800612632304002c13191820012498c8c10008c4c6460800432632304001313191820008c98c8c10000e4c6460800700e32304002887191820012438c8c10008c1c6460800430e32304001307191820005838c8c10001c1c64608000b0e3230400038719182001181cc8c1000c262386080051311c3040021988e1820008cc470c10000e62386080016291c3040012898e182000544c70c1000b0682c6080049341630400229a0b1820001cd058c10004c2a2c608000e15163040050b0981820022584c0c100106c26060800a158303040041ac181820028528c0c100122946060800854a30304005124981820022524c0c100106926060800a8433030400522198182002250cc0c10010a866060800c8233030400621198182003048cc0c1001424660608008c2330304004291981820020c8cc0c1000b04660608004c233030400249198182000708cc0c1001821c6060800a10e30304004887181820018438c0c1000a21c6060800490e3030400038718182003802cc0c100188166060800c10b3030400380598182001902cc0c1000a8166060800510b3030400250598182001242cc0c100086166060800340b3030400150598182000382cc0c100016166060800e0073030400640398182003041cc0c1001500e606080086073030400418398182001a01cc0c1000b00e6060800490730304001c0398182002856050c10010ab028608000b58143040058288a182002a14450c100148a22860800a151143040048a88a182002254450c10010aa228608008351143040005a88a182002453050c1001a0622860800c131143040030988a18200160c450c1000a26228608004931143040022988a1820010cc450c1000466228608001331143040003988a182003409450c1000a24a286080013251430400608e0a182001847050c1000a2382860800491c1430400218e0a182000c47050c1000463828608000d1c1430400038e0a182003805450c1001a02a2860800c8151430400610a8a182003045450c1001602a2860800a8151430400520a8a182002885450c1001422a286080091151430400448a8a182002185450c10010a2a286080083151430400380a8a182001a05450c1000c22a286080058151430400288a8a182001285450c1000922a286080045151430400218a8a182000e05450c1000542a286080026151430400118a8a182000585450c1000262a28608000e151430400068a8a1820002c5450c10000e2a2860800d00d143040038068a182001443450c1000261a286080181141430400608a0a182002845050c10012228286080089141430400428a0a1820020c5050c100086282860800291414304000c8a0a182000345050c10000e28286080009141430400a0888a182004144450c100206222860800d011143040060888a182001c04450c1000c2222860800581114304002a088a182001444450c1000922228608004511143040021888a182000d04450c100064222860800231114304000e088a182000584450c10002a2228608001311143040006888a1820001c4450c10002652186080043190c30400130c861820008c6430c10001c3218608000b190c30400038c861820040c6030c1000261218608004526381840013131c0c20008c98e0610000e4c7030800451c381840038071c0c20014438e0610008c1c7030800450e381840007071c0c20003438e0610000e1c703080049341c18400229a0e0c200094d07061000466838308000b341c18400039a0e0c200184c870610000e388830801110c441840024ca0c0c200116506061000172830308007092181840032490c0c2001464860610008b2430308002392181840009c90c0c20001e48606100182643030800a232181840048990c0c200214c86061001066430308004532181840006990c0c20001cc86061001304c303080091261818400608e0c0c20028870606100142383030800921c1818400488e0c0c20021470606100106383030800451c1818400190e0c0c20004c7060610001c3830308000d1c1818400038e0c0c200380586061001a02c3030800c8161818400620b0c0c200308586061001822c3030800b0161818400540b0c0c200288586061001422c303080098161818400488b0c0c2002245860610010a2c303080083161818400380b0c0c2001a0586061000c82c303080051161818400260b0c0c2001245860610008c2c3030800451618184001c0b0c0c2000385860610001a2c30308000b161818400038b0c0c2002884c60610010c263030800d00e181840058070c0c200244386061000a21c3030800d00d181840049068c0c2003401c606100122581830800132c0c18400700e060c20032070306100188381830800c21c0c18400608e060c2002a070306100144381830800a11c0c18400448e060c20021470306100106381830800641c0c18400310e060c2001187030610008a381830800431c0c184001c0e060c200098703061000463818308000e1c0c18400058e060c20001c7030610030230183080142180c18400a08c060c2004906030610024430183080121180c18400860c060c2004286030610021230183080106180c18400828c060c20040c6030610011230183080049180c18400160c060c2000a8603061000383018308001a180c184000c8c060c2000386030610001a3018308000b180c184008886060c200244303061000a8181830800380c0c184000c86060c2000583030610002a181830800130c0c1840025129c0820018834e041000a41a7020800320d381040034039c0820008c1ce0410000e0e702080043521a10400251a0d0820008cc86841000644c342080068161a104001c0b0d0820001c586841000e01c342080013680e1040009872108200248c46041001066230208009225181040068118c0820020c70604100026383020800c2151810400510a8c08200248546041001142a302080083151810400310a8c08200148546041000942a302080032151810400150a8c082000685460410000e2a3020800e013181040058098c082002904c6041001442630208008313181040032098c082000b04c60410000e263020800920d181040058038c082002601c6041001062830208000b141810400038a0c0820004d28284100184381420800a21c0a10400450e050820020c702841000c43814208004a1c0a10400218e05082000a8702841000463814208001a1c0a10400058e050820001c70284100182341420800831a0a10400320d050820013068284100092341420800451a0a10400218d05082000b0682841000463414208000d1a0a10400058d050820001c682841001241c1420800910e0a1040038070508200144382841000261c1420800920b0a10400830c050820040c6028410001c3014208000b180a104000d06050820004c30284100038141420800130a0a10400130c840820003864204100068161020800340b70380000585b81c0000d0a8c8e0000e0587030000512c381800018961c0c00004cb0e060000d04a7030000622538180002c129c0c00012894e060000544a70300001a25381800026119c0c0001c034e060000460e703000054321a1800026190d0c000245c060600010ae030300008370181800050aa0c0c000340c4606000188623030000c231181800060988c0c000248c460600010c623030000833118180002a188c0c000130c460600008c623030000343118180000e188c0c000058c460600001c623030000e0151818000380a8c0c0001a0546060000c42a30300002a15181800070098c0c0001904c6060001600e303000070071818000e0180c0c000340c06060000a860303000015301818000641c050c000130e02860000347014300000e380a18000700d050c0000b06828600004634143000160180a18000910c050c000484602860000d03014300002a180a180001a05050c000114c870200002a6438100000d321c08000148b0e040001c04c7020000c826381000070071c08000449c060400002ce0302000142341810000291a0c08000128d06040003806430200014232181000062190c0800058058604000098701820000e01c0c1000049380e00000⟩

private def rows10Batch0 : List (ℕ × ℕ) := [
  (13449134080, 0xcb2be47247c6595f5bd23e2006447111f10037a1c88faaeb2708c7aca7d02b29286cce750c298e6672f8994c70d7768eda35599ce9a7d31ccce5edae98e1aeed2bc46ab3396e3ca6f199822fcb23accbf088d91d651c5e9f8de328df5be4639946ceed231cca11c4b191d651be9ba8c7328d9cf9463994237ed723a41240f131431034ba9a06a881a893f0355d6ab660d088eb53a3ae844932c05ba81fbb80ea9141124cb016ea08126575bad0407701d27f8224996026cc1024caeb3d608123a7bccc83f1a87671e01e14e8d9f0e1a0a746d68f0d0cce73d6c8886672970a4440dfb38dd20e1946fd49e110ca37e5090881f17a64dc340f8c2b0ae1a06a7929f2070eb55d7f082d770235d08143b80c30440a02f957b6e01cee04681d0287701844681405f2afde4039dc05a7a205a1d29d85480e0e95440e4072bc8679da01958e29ff600ccd8f40c200766c79bfc003b40f9b58201da075fcf100ecd06bdb9000),
  (30092132352, 0x35b77e2f8ca1adbbff8c65067e2a4aa46433f2b1e523253c1f00d93f6660959dcc5332ff2eae62999824f6f314ccbfc82798a665fc9b5cdd40aa1362c13605509efd09302a79fb6849815425fd424c0a9e70ca125dc05a79907eee047d350427701e6b68213b80ea91411ddc0749fe08eca56713103429bea11e43114df517021895df6810510aaef88162885652b383581b329599e840d9ca4e700f03ce526883f81e681f5a8a012bb811ae840a9dc061822054ee04681d02a770184468153b80b4f440c994ab308e00aca559a5580b681f5c7b401b40facec200da07cdac1012d03afe78809),
  (9990930432, 0x7fdb71c06dd9470171920cca37d6d0906651b446a46fab10f05c2938b8ed20007285c76c4bc3942058597d8dc16dad5672789942504ef3a2e4e2d7cd9976508f302c80b938b18e665d94236293202ca10634d8db5790cf07953abc85eb9ca9c40864f684ee143697379da932c05ba822499602dd41164cb016ea08d2657f9e1045932bfcf0823499602dd412065d398764c6a937f2232a31974dd5387c2a4df3beca8c65d398761f0202550f891985c2c0ee825c99602dd411e4cb016ea0932657f9e104936de4d97c19340fae4a00655898406d126ac4bd9e68935624ee1143c140556eee0e47c11d72817ed03eb59b01a681f406f80d3b80923ba07194ad5276024894e989995244a766aaca9103f7062830116d6a4d6074eb55c2dd02f681ddd1801705f2be622035a076c49805c17cb0b1c80d66816cd68072b10f05c2025a07d72a1004a97d76f801866c7af544043363c1b12021a075fcf10145909fe53000),
  (11326947328, 0x8aad2e573122fd7b1a7de79683025db0d4bed6c6a686a59c73c88c355790bc9955f33397c416b811448bf046245fb02696435662e25c7d70171da46790d5947156f35c0ac70c4ba2be2e8010e7a1aa086f7b38c49889df8b55c0c96a9207ae06205442f570499602dd413957ce5d7857c8dde5f1f1ab5790cf24c832310aaf646ad5db9707120caf1ea6e99ca563924b2c831e5f61b226ad58e581db394a97caeb810655f4cf79ce532a6f19c21159fee034c08aabe8b556906549c005d083340ed89301155e433ced058ac72499702c66835408808aafa323780b19b1f9038022d03afe78811),
  (3070459904, 0x4ca27595207932c05ba827a8c59ab54f79462a168a7bc40af2201b18728598cb55f3942a073aaf8bf5d8e0c7fe5fb026963ff710bf03a57f902bc884ec61ca16637e57ce50a81f72be2fd763879ff97ec09a7cffdc42fc13a5feabe7f17baff55f348f5d7fc99602dd414065d812e84dccd05e79f04156397c84c6f9f12453f247d52fedf4f31ca97cb08798e56397c96c6f9f124542847d52fedf9731ca97cb0ab98e549d869b4de3295f297e11194a8b6ef08832eb59ac10d197604ba086b2a65afa812952ff5029036a97fa83d01b652c0b2a0082a4e8dc8409d9538edfd01eca99081680f),
  (5932909568, 0x499602dd42799463bb5a1c4cce73d6c8e20a0d1a0d4d605b3f230c6b0b417ca302103eb02bfd16d0f4085989d6942a1de9c605d4d0f4a92d8ea67ca8c98c1aeed2bc47033396e3ca724343d9d632281a1f7e798fd1e04297ecb697df7b0e44207ba8b51d30223ec347dbad728217828b605d892b3645194455e4e392205416e40e0727e47ec8c605da7a7e63f40cc6f7234fe3eb2645c4af0acf527d948820bb071aa44783e8fbc95e1a1f7fd8aa4932c05ba84fc8e89db3227e4cb016ea14123a276cc8a02825ff13c1d9671ce42418dd6abac660c8af21660987f6672970a44a1cd0bfc4a0a8b90757030c6ac653a0987f76febd3b4321b75f11580a9943600521283c0852fd9461f5815fe8a316d58d6aa544d704f37e2a2ee04681d08a0d5ccfd803306b01f6121c83ad0ad080e41d6f34588660eb79a2c40d2bc8679da00d58ca58560067a496f6185475a77c2f4293b811612c148b20640fd010565b477f008),
  (13449102336, 0xcb2925524786594962d23c2006446c8ea932c05ba8510507b294a7a4a7cecb99282cce750c298d6987830e8870d773cfba32d99ce9a7d31ad30f045b10e1aee7ad8465b943b7d7c374343d9d63236d30f061d0d66991cebac73016068990382170b2dea142d31bfe498fa02c0d2f407042e1654cc285a637f58b1f4201031a404102c4a28a066814f6f490299dc08fa6a150d30f03f810f85afb8b704eb943b7cb6379dbaed08b140d30f05eb8d772876dd4c6f3b75d9306281a61e04cf1ae206c82601290cfc549541f14e8adfee190a74576ff0c8af2166098875aa4a120c338dfb0ceb20d9dbfb3ec10bcedfd9d9e85e76febd3b434075243b4606d6a8035180e6eb520767882770235d0845ad525077a1a5dbaef3b30beee04681d08b5aa49e4c434bb75de05e17c3ad0ad080f01d6f345886b280d9562c0f1593f09de00cb1b86f6200cd03eb928051681f5ad2028bb811612c14cb20640fd0125909fe53004),
  (1937835008, 0x499602dd429440a023351382050465689c932c05ba85349944b68229847bb4bd21d623ddb77d0eb029233f80eb2685d1790471ca16632d1d0e50a81ce9046985857e470b94297a9a411a615f2d11c21770d9398d811f241dec7588f9255463ad34657a5a238053901691d6728229f787434c7e91e8385c9f98cae208d31f92e60e1727e519788205da7ee3636047c92aa34ba9d2dabb929b4e891a3814da74b62244a6d3a2422905369d632b0427a85c0d8a7c5442d61fa062a24cb016ea14f2657f9e10a70ea29f2200fbb811f4d41b9dc08f6e60deee04584b06f651b446a43c875ad8f2c079dbfb3ec10dcedfd9d9e86f76febd3b43787508c3f40799436237a0f27a4961b01483d24cb360a4269bf6e9031534c43fff18aee04681d09577005572c393b75de05e1c9dc010f7b0e4edd754ef8720eb79a2c40e163fa328602cb1b86f620169775ae74016593909004292c9c72ec2148b20640fd0145909fe5300a)]

private theorem rows10Batch0_checked :
    checkBatch 9 packed10 11 rows10Batch0 = true := by decide +kernel

private def rows10Batch1 : List (ℕ × ℕ) := [
  (7528875008, 0x932c05ba865499602dd432e4caff3c219726580b750cd932c05ba868499602dd43543d8a0b121d81ec5171d0ec0ac078c80ebc99602dd43464cb016ea1acea687c168e77533e62747fb341aefdc3ca4cb016ea1aeea67a9268ff6683439d8794995fe78435d5e743bf049326580b750d8932c05ba86dc99602dd43324caff3c219926580b750ce932c05ba8692a7a428a4765987ee82936ccc3d532897e66835f098c9b2ae6fdba461987a60012fccd069aeb193655cc55948c499602dd434e4cb016ea1b326580b750dc0f628b8e92f2ac80e8e4a74b64f4368730a9f21a7029955900b8894e96c9f59c0e6153e3ee9053326580b750d456756c37d3cc99602dd43764cb016ea19ecd06951e1cd75aae16e8883340bada63da4cb016ea1b526580b750de66815b56c7b4995fe78436a4caff3c21bd26580b750df2b3bca2fc062318a0ed00d8716381520be38b1e3d105f6672970a43a9560dbc420d51d4caf0d01c38b1d07f824661b9b5a441b30dc07e220caacfc5560d6af3a1e208711bc0512c4189df6222ee524efb17aef292552339ee8c646e8be71443ab38fea7e312170b2dea1721d6f22c48b0579d0c29c45b364041901a83ade68b1160af39d20388b66c7edd40351cd4f85380b4aca8f686038739f69740103a221b05800abab6f1b20115a51497f02ed03eb5a4057681f407402b9da13f57204d5e743bf000eafc37265002),
  (5930845184, 0x932c05ba875c99602dd43b07d607df2198141a341f1a1547ef2a78d1c99602dd43e24cb016ea1da3eb02bfd18f0f4085989dcc99602dd43c24cb016ea1f2cce74d3e96b7533e5464c4499602dd43ca4cb016ea1f4cce5b8f29c6932c05ba87a499602dd43ed5e74381249526580b750fd932c05ba880c99602dd43b87d6058033965d2000fa3a8932c05ba87887ec602767043d00b9a24eac94aafdb2a2649e7a1d950051787b5a74d52bd4a2951ea950e974a8e1020e4ad48b2b10bb33099e4cb016ea1fd26580b751020f6283bc1401474e3ffca5e4cb016ea1e67a427ff95901e14fb1de1996908d55ae9c3fec595052126580b750f51bf6726c152c99602dd440e4cb016ea1decd06951e195932c05ba87e499602dd43da4cb016ea1ff26580b75104932c05ba87bc99602dd44024cb016ea20b26580b751061d5caec50131671ce4241bcacef0cf00be3ab9710d0836672970a4478dfb38dd20a47572bb1401aee047d350ae1e00bb4885abb811612c2d916b366562aca8fde54f15545c59d564199e09042ae2dd9ff3d0042948c464ee4165464fca3604916f50706e305daf6232829638e294920b0579d0c29c393364041901d03ade68b1176af39d01488c1d9df4c80351cd4f6e040bc767932b003455d2028a0114a10638a0020ec10913e054ef27b5720acd03eb5a4055681f407402c9640c820c0515e74381201094a4c62d002),
  (38948406272, 0x10b8596f50e685c2cb7a87dc2e165bd4451d50faef23550b8595330fb85c2ca9988a3aa1f56dc6aa170b2dea236cff9ea4b1dd0d1b929cc9042e165bd443e16a986181d10b54c30c0e485aa6186082b3fe7a0086a616a986181c50b54c14a10567fcf23f0d4c2d5305283883a5510391d4ee047d350b377023db9859bb811612c2fddc08fa6a250d5fe964d89b2b7d602b89ebb5ec4d5854471c525a015a56af34b185d76bd88ca0a88e38a52482b4ad5e706b0ba1d6f34588c50e95440e442b57f4474e188b1a18c0803074c082a20543a60431302a340fa03a0168767932b002c946019f1005),
  (39216841728, 0x499602dd447a4cb0136623d26580b7511f932c05ba8902d3c60ce4292170b2dea1c6cfbc1bbb1ad7533e6274d7499602dd44859f78306e35aea67ca8c9ae932c04d9890b3ee7508c77e4cb016ea244ac8b53fb24f5aa687494da015bd536a4596a9591792f2b53d0d1c97702b7ab4e48b2d52b14e25e56a7a13312ee2650eacb0ce132be44d8692d4f127fa512170b2dea2210b54c30c0e7729535158f3c2d530c30401ca54ad5036326580b7512385aa60a5080394a953986c64cb0136624726580b751241d5caec5013959de0bd0178acef0cf00bc3ab9710d08858f9b8f104b94097649e0f471637dce16438b1c0a90b277022c258602c9ace7424a134c48fcd0caf1235f2f8b776bd89ab0aa0e38a4b402bc2f9a32190feed7b11941541c714a4905785f346b3a1fc3ade68b118c1d2a881c8871acd3fe7012a50831c500187608489f030b590f9410565ac879fd82b340fa03a016cb206410602e71353641003),
  (13988103168, 0x499602dd44ae4cb016ea25819c27be2a12932c05ba896aaeafb16c8f06577bcf05ae3c0186bd419932c05ba897499602dd44bd94712cd544cac76dbc42dc932c05ba8982a60d0fceade46f10170260a93ec0b123c4501f84457797f382019188bf61ed367af237880b812e6623281156b1683e864b1055d5cf48956e5f8ae201c415779173f16e48de202e04b4480c4df7bc65d0241b64621f6c44f3e0ca0873de0abbc404af7d45af237880b812b622ada2d96b3340b12428982900e78e425237880b812c4877d4a6423a306e56003ec6ab4fdd614eac71ff6d8a0563b66f087e8e0002f381191844e6b2308aebcf9028f65762899d4e3a378c1eb26bd5de347401fa8cabcd6aa973fb6709194b9e5ffb530610f31b51e11f6ee04681d0ef54c1b1818e3abcd91f182815306877b1ec3af73f700a745dafa03c23a3b0753c80355d79f5890548f1685ff8b366ac2f53439340fa03a01c95306ae2705494601c0d00d),
  (21772731392, 0x102ab70681388155b83409a3c31c392c4d20556dd4c268f0c70c891348155b83409e3b811f4d44d9e18e185e26cedd397b813076e9ca1a098394a95aa0431ca54a9cc218e52a56a80d169a2fa45868bb811f4d4395dc08d7421e4d33097958f27702340e87934cc250463c83ade68b11b2ca57f5ab06c681f5c94030340fad690181a07d01d00ecb5694d4c876),
  (1937867776, 0x10b8596f513185c2c2b0898c2e165bd44e415c7e4e647eb54cd2cea0a5aa558f14f83341af0908856a951d753e0cd0687682210d1b929cc9d08f76ddf49a93fb9fd925e46bd6a4a04014fee6dd09791af5b1f2100499b2fbc65910b54adf4137652bf7ef10185e220f5e4b02f112ad7258ee047d350ca77023db9865bb811612c32ddc08fa6a252af3a1e208a677023e9a883bb811ae8441ddba752981a89a1745e40ea7702340e8853942a073a3d9a61615f91c0e50a5ea68f669857cb447005dc364e637cb1a18c0803ed03eb928062681f5ad2032340fa03a0191946d11a90f0501853a281b),
  (3816915968, 0x499602dd44c64cb01366262145e5392a0a0a0d22d98fc2a3f7db8c7e64cb016ea2643eb02bfd2a811ef2ad8a46499602dd44d07d60660a55023de5af748c932c04d989a33396e3ca8b24cb016ea26cac8b76c9251932c05ba8998fac0b006b2489f6e0bc83926580b751351f581984d64913edcf890724cb0136626aac5144de2fa5621c49f17c2b10bf9809c4f62f11b05cc808267f24652cfb45e79ea8f0a7d8ef78cb4846aad8c26a5b2e092f21e14fea1ef196908ea73184d4b67bb65e526580b7513736df6fa6421971d7792432cb8ebc71e196af21660989d6672970a45505e130bbc131dc08fa6a198ee047b730cc54b075754db0d4dd82344495885fcc0222ee047d351092ce3af1014022199d33ca7516dcbb5031a59c765282804433416f94ea2db9aee0635dba708c419eac8b2ad48a81aaafc3e0252bc8679da03152b1a4e904c7a427ff90ac3d21429f8563363f6ea01c0b206410603aac8b76c900f)]

private theorem rows10Batch1_checked :
    checkBatch 9 packed10 11 rows10Batch1 = true := by decide +kernel

private def rows10Batch2 : List (ℕ × ℕ) := [
  (10259366912, 0x499602dd44e428b7f8513e0145c0dbc9f0932c05ba89d2a3f216fc8d8b38e75f083459c75e2041a12f0441e58d499602dd44f194714ffd408ca3ca1932bb0bc259a5098328f1f9acaec2f0989bc260a93ee5c82362fe6f26f20e17f3820190724cb016ea276260463f931a70fb330f17d28c6c9a1cf859420c33b576a31b035f3e165081f3ad5dc989cde304e8b4661125c825fb0e6f641c2cfb4425a0d17ec42879070b3ed56e68352627378c139710de41f97d329507d42810290135fd3e01480ac929f036ddec0d41f9e55d535046d94701719140ca37d6d08a0563b6fba86c0dfffd970121dc08fa6a19ca95eeb6497e54af528a4bf340b1a74e4a55885fcc01b059eee91f4b02cf78eeda583b74ea530338f31afff7236ee04681d10b54c1c51d4bf3295118a6281530687d52fcca54116d8a036f46dad81fabc8679da0387608489f03c79d22a1b928681f5ad2033340fa03a0198767932b003caf3574a900e),
  (5658313728, 0x932c05ba8b6c99602dd45ba4cb016ea2e326580b75173932c05ba8bbc99602dd46024cb016ea2de5f6952c010911ef3c6c9d8499602dd45e24cb016ea3021ec506eca7b75119036553499602dd45e64cb016ea306e216fb96a9c932c05ba8bdc99602dd46124cb016ea2fb26580b75185932c05ba8c5499602dd45c24cb016ea2e526580b751744ad2eb2add9499602dd4609d3a2d0f074726580b75175932c05ba8bd23ce06890f2c3137e311752e911f555bab745021a41d00d7617d9a64e4cb016ea30d26580b7518b032e4ede9408565f1d2aa54f597ac5096420602963bb31e01e858258820d67ddca18824205ab2e81770c904a9e932c05ba8c38f8cee9f043a4cb016ea2ed26580b7517c66c7ebe50e2c99602dd45fa4cb016ea31126580b7518c932c05ba8bfc99602dd46264cb016ea31b26580b7518e2b5e1756c3fb40fae4a02b19ff4170815f0b8596f51495637f7f44b30749adfa40ac3ad6c796054744ed30a8803901af7cc410e4f8d606e38e36faa2c11671c591190912ad9b534c431671cebe051c7d6e13a32946b6de06e9541ef10b078a816fe9068a1a61681d6262be56c001258b0579d0c404333364040dc2343a3998de29c1d2a887688c0eb79a2c4458e01278580b83ade68b10505909fe5300f4a2746db00b9d23283ac14564e42e8d0acb22d67e0857681f407403e25149790e05128c0349601094a4c62d007),
  (21764441088, 0xd6f6b1c86c24cb016ea34ee918d3573920f4fc7479d6499602dd46a2170b2dea2d50b8596f517b85c2cb7a8ccc99602dd46a61681d626308d2a73de2983932c05ba8d542e165bd46864cb016ea35726580b751ac1b4e9d5a8b80622ca74ee9c6b73b75d31e37ce5fe518274d972601cf8da3aee505b91e332cd878e187d6dd0ba67440dfc81ce8deff8310602170b2dea32b0b81c66796b85a075898d342e07199e5fda07d282236326580b751ad859e8d42cc4b40fa3b2c7924cb016ea35d26580b751af1f6e9739830b40fae4a02c99ff417081670b8596f5152681f5caa921075ad8f2c0b16a5d182228cd2aee0f113d72952a73058b4d17cb242b56af2a2290f4d2afa22014702d1fca645d34d17d1782d440ecb4ed0d30b40eb131652b600092c57ac9c848022603a3998de2ac1d6f34588932c81900dc152513a36d806134b6cc680a8b579527c8583a6c165ec2b340fa03a01f528a4bc8702a94a4c62d009),
  (3003319296, 0x1f580d07877499602dd46f4bf5bfc3632026d1a6793bb932c05ba8e0c984cdb2c708bed266383203f7e54b5a7c728540e7550850e016526664c266d963883f7e44e80ee13ad92a19ddc99602dd470a4c266d96382e43c458eaa1932c05ba8e2051f3613e664287191652fa147d881797d932c05ba8e4499602dd46f847bb4b1e5044cbae1e928b3ebd3d70ac893fe7323c3ce4c266d9637d26580b751bf932c05ba8e1c984cdb2c70cb41e2d7286823fc29472921a8f856e9e00c92bb4eca7cdb63acbf328501850471031255e834141167292ee90d067065a1a78025dcaf48292932c05ba8e0499602dd47164c266d9638b26580b751c693099b658e3c99602dd472497daa75e5164ea2c3690f33e9af3faac89ae3298fa650640c7a9c53e4fd3a249103932c05ba8e3c984cdb2c71a4c266d9639326580b751ca681f5caa85a340fae4a02d59ff3c956168cff9d3170b5681f5caa9218749a3c840cc3ad6c7960667a495da08b8681f5bc98aeb3fe75418579a075d18f1745ca21d788c22c6a40bcc3bb40fadce4579a07d28222be3b07dff20bb6683551b04716352074e1c8f62f379f170cff6141d8ba2b57a5c5c3b97b1d83be30871c572f817656af6eb387266c7edd4047074a97eba0b83ade68b105c3b3c99580111d9c02bd810ac9c85e8216164e42e8d0b2b22d410785859168eefc2c8ecf26560081645a85f6014b27217a500a),
  (19646317568, 0x42e165bd46d2170b2dea3850b8585611c485c2cb7a8e9c99602dd4786170b2d903850b8585341c485c2cb640e9c99602d207861681849636f0b40c24b1d6932c05ba8f142d02c2dc75e1681616e3bb0b40c24b1e985c2cb7a8e642e16158473617038ccf36d0b40c24b1e75d418e4a47aaeffdbf86651720c0bf91e10b81b4d39c785a0585b8f2499602dd478d7506381b1eabbff6f879945c8302bac7842e06d29a71e168161143c926580b481e35d40caff46a260f402fa9217208fecd1a30b3ce0299df681f5caa85eb40fae4a02f59ff3c95617ccff9d3170bf681f5caa922075ad8f2c0e9e3596ef5170d03eb793163681f4a358b28ec1f7f142d4b1a902f30ded03eb739163681f4a088b28ec1f7fc82d4b1a903a70deed7afe6b13e67fb0a0ec62ac9c8480226471c572f818cb271cbb089a0eb79a2c41b0ece015ec088b1a902f30b058d481d38585916a083c2d2c8b4777e16ceda10a36042b27217a500b),
  (51858572288, 0x10b8596f51ba85c2cb7a8e442e161584722170b2dea3b50b8596c81c885c2c29a0e442e165b2076a168184963750b40c24b1da85a0585b8ed42e165bd4746170b0ac23a30b81c6679bc85a061258e8c2e07199e72a170369a73950b40c21e1d185c0e31d4e542e06d29a72a1679e37b378d03eb9550c9681f5c94064b3fe792ac3259ff3a62e192d03eb9552452c6dafd409f340fade4c5a1a07d28d62d03b07dfc50bf681f5b9c8b4340fa50445a0760fbfe417e56faf89713e1c7153f405f8e38ae5f02fc76700af604658d4817985a2c6a40e9c2d15abd2e2e168ad5edd670b4b21f9c34022),
  (23637197824, 0x32c2cde504f0c1ada584f7060d719127b82b01e21245e1835b5379ee0c1ae365cf705603c6408bdd189be934d2c40bc343b176205d8d7d8bb94a9922c8a9ca54a5ee454aa3b6fe913b743f61f3179b2c2d90d6acd9616821b566e87ec49a2f36585b247d59b2c2d059eacddc01594f416ca9caf9d11f654e578b08fb40fad69038da07d01d01c6a937dd9f9e8652c0d4a8dc2b4e28fb25d15a70bb392e8ad36600a0ce569c5239cba2b4e1788e5d15a6cc0c819cee047d351b50eb79162473875bcd16239ce83c1e9b078ace3fa188195671fd4fc0cb40fad690201a07d01d010076d0851b024),
  (13981910016, 0x499602dd47b8a1d8e4b23fe8cd339ab3da1f59f358a001429f19dc885a656588888e3c0186bd40f1e01730de00499602dd47bd98bbee1f574cc5c977fab8932c05ba8f831156e108ae157d2d58f430a93ec0b12145c28f5c1e0132c54b2d300a474b07cd3dca9e8f8954820c4c72256340facc9d3503c30a870d1560e89d360a447657b547e612c8e960f9a7bc11086d318d07f6e3ad8bda5c19b38be1290362208e7fc0b21a76b5603de52540a21622ada2d95d499602dd47c5527d71c643123a583e69f066c8014087014c0392746b4357959941ecaf216609989563b66da0c2aafa3cdb2124b8562b171c6eb520767975656840695cd956cda9a66b4e2ec6d501f4b55e88a0b9b770235ba0bab40eba26a380b809e0091f4ee047d351c0563b62f30c486af2b3282803ade68b11ec1d6f34588a0549f5679c248e22539e80a95f7f207e0bcb272174685e66c61fd4c45b40fa03a022c767932b005476d7632100d)]

private theorem rows10Batch2_checked :
    checkBatch 9 packed10 11 rows10Batch2 = true := by decide +kernel

private def rows10Batch3 : List (ℕ × ℕ) := [
  (21766538240, 0x35bdac722c10d007d72e09b4469dda50f9d493f10e87c03cc6a474130cfd0e7222d3b811f420891a5500201448e18e53c7a1877005653d0c34abe903c69dd6abafea34eaf02f5fd3914ae90aa79c8bb811f4205a9dc08d6e82f2d2a802ef9c477023e9a8e234a9cf78a5e43ade68b11fcca57f3e905c59390ba3430a69521152185a07d01d0120b524a16a890),
  (22571844608, 0x123a9547424029e09f194fa860d6d2c2fb4668d4db27eeb86685014092f2b52231620caf53e711f9d447a069580c969481fb276205db7ad8434cc828631207810c923820348ec3b53257524fc43a5514dfe37252ddd0fd64a49420891f241c7502cbd8c52140818d20d6ac1dc01594f426ca5809010e91f16cff9490b364040dc49439aa269e35ca937e2e59e6652c046a0c114f04f8ca66d9563fa35766730f20df9a04bcfd0531d03b811add05e8b7fc24601e4ee047d351c50eb7916248a875bcd1623fd57e288a807a8f16857887a59390ba3430340fad6901f9a07d01d012276d0851b029),
  (23645586432, 0x35b6ce709ee1e0fff2a11f0d6db8012f6ca369f6867e0240320c5bdb75343e0b55fb86398db2c40480641313dc400157163f075343e0b5883568c04711243401f5cb8523789b4032b37524fc43a24a32cab1c5059d0fd64a48e8084d50ebc2969ebdb84a3a42e165bd47c45192dd5c566ca9caf9d11e0b7725fa0d6b3640419047839aa269e35aaf1ea6e99b2398e6d77879bad575fd46c15e05ebfa744730f20df9794ea7c3029d13b811add05f02f10d61d200616948290f32dba635f4bc875bcd162400e83c1e9b07c912ed849061652c027b0491f21fd0d0185a07d01d012476d0851b02b),
  (30088037376, 0x5081a1d121b286326d98fd860d6d2c2f5119654d367a0c96a0b3db1c620579ebd87ad4aaf5ee88152727a5f58cb56f6417a0002cd06e9496860d6d2c2aa0306b69618324c9dc272b0d0c3d304962f8fb46ac1504dd0fd64a4888ee047d082265a955bd09123b8026b9a7c1dc01594f42432f06e860e20b76cf0d8f186af2b3dc48c39aa269e35eaf1ea6e99ac69a4e28c4769c63787585b959d84bc972e558d45c39a977023e840b5bb811add05f9a075d1351c2ee047d351c7681d728b48a075bcd162418e83bfb73076b57d21a205d5abe9185037b40fad6901fda07d01d01263b3c995802c),
  (21772829696, 0x123a954a123e0c1e4959160b2c3940fd004402abf42906183c930c2c16587284ca0088055837120ddc08fa6a406b52560d7a2985c2cb7a8fc1437ae1c87f4307f40947aaf0c70e4b1320c4594e9e308d6e76ebaaa0307f3fe0834188b2a2dc611adcee1ad54060fe8129069dc01594f408537c925091e29be496bc8f340fad690399a07d01d021ad03eb95524669a2fa458841c67db8d45c159ec2248730714d048e0ec38cfb75e0b82b3d845f8e60e29a0a2a1d8ee047d351cd681d728b473875bcd162448ed99691b04eb57952d68635abca93e431ac9c84802201a07d01d012c76d0851b026),
  (3810722816, 0x499602dd47ee4cb016ea3f8ca38abab40b11ef2aaba3d499602dd48024cb016903f8ca38ad1340b11ef2ad8a3d499602d20800b4181eea4d6065c919c522932c05ba901331712e3ebc64cb016ea40616e75a6fa2b932c05ba8fec99602dd47fa4cb016ea3ff26580b75201136f5b329710a2aa24e8bb8faf4f9a98201769fb5c42f6989b9c8e3a8c8f4c41aadc4dbd6d245c428aa89672ee3ebd3eade0805da7f3110bda626e8318ea323d329bab711ef9918b200cba3f0d8bcc69699e165fb26580b752042803c36a4919401e21a648cb8ebc778280cd8fdba810a578f5374ce805f25bcac109dc08fa6a282d03eb79317056328c391d19b75fe4483d8dbcb6dae318d03eb73917056328d039d19b75fea9c3d8dbcb707e3185a0c0f7525f3cacd5e9133231419ebc43c35811e3121617cd3fb88a81aaafb738222bc8679da09564e42f410c8b27217468643d2142b609eb363f6ea0254767932b005e8f02d18d00f),
  (10253173760, 0x499602dd4814a1404e9680e50a04a73407932c05ba903499602dd4820a140516680e50a04bdb407932c05a4103499602d208206bbbbb714d8d30ef13226f932c05ba90534c3b7e789be4caff3c241526580b7520c85c2cb7a8ffc2e1615847fe4cb016ea40f26580b752096989c292d7a42e165bd48397066a5c15610b85856120e5c1997dc55826869a0584e9a6270b595e90b8596c820e5c19a9ca55842e1614d0839706660d95609a1a689d13a69876ddb938499602dd482e4cb016ea41b2657f9e120d1d5c9a8e0920eae4d5244906bbb984921435ddddb890a4d3b5c840a124440a072135dc08fa6a286d03eb793175681f4a358ba8ec1f7f1437d34cbe00c19ad03eb739175681f4a088ba8ec1f7fc837d34cbe11a19ad03e8ecb1b3681d728b48b86af2b3dc275a07560b522e1abcbe8b09d0eb79a2c41f9d0783d3609564e42f410d0b2721746868681f5ad2041340fa03a0208767932b006474242a0400c),
  (11326915584, 0x1b39da9dcc30b417f78a7ac5a0c097b4772fb5b1a7622c99602dd4840b38e7cf88c0aedcb9cdaba651e517915e499602dd48450e609a085d726580b7520f35c09a46911b886f1226bee4cb016ea42526580b752142f27b91d17734cac65210be4cb016ea41c7c987b6659f32fa6208a33207d6e7da8a8bcccaa0864a2044c342be269864ac8214499602dd48544da80f9abc840b244baad819747470250b943c0890af64cb016ea42726580b75216224cef81a0d9af4f0582ace4cb016ea42f26580b75218296d67fb0d8abc867926401129d32b62f61abcbe8b0f754c1c7298be9cd0b0d3a124b7bd711f22ed03eb7931744bbd04915d48ec1f7f143787c6ef0cf234795f036aa95681f4a088bb0ec1f7fc836994a88fd714686eaf35228b681d728b48b1ba0c0b8435d5306806a2fe359622a08a00eb79a2c4200e22580ec0ad64e42f410d2b272174686a462833d7859336302c6a230767932b006674242a0400e)]

private theorem rows10Batch3_checked :
    checkBatch 9 packed10 11 rows10Batch3 = true := by decide +kernel

private def rows10Batch4 : List (ℕ × ℕ) := [
  (18037801984, 0x10b8596f520085c2c2b090042e165bd4821dc08fa6a4510b8596f521085c2c2b09083b811f4208a6170b2d904230b85853421185c2cb7a90cbb811f4d4511a07d6f26300d03e946b1801d83efe2868b40fadce460da07d2822306b52550ab9d71e13e051ca2b4a9c0d66681a54de38b340b27217a086c2c6a40e9c328fb5903321e87dacc7e90f4b5247875899),
  (19648414720, 0x10b8596f520285c2c2b0901c2e165bd48280d040db1256bbf8920d22385c2c2b090901a081c164ad77f1230c4470b858534212033df62789c9636d7ea0501a07d6f26302d03e946b18469ec3a53476340fadce4605a07d2822308d3d8744c8ec681f47658db875bc8b124700d07130f19c58d481798632c6a40e9c31b40fad6902107dae52b7032b9047b7f86e),
  (26090865664, 0xd2a889efa2b69543c2dd15c2e165bd4831dc08fa6a4570b8596f521485c2c2b090a3b811f4208ae170b2d904290b8585342145ab793c6d061636d7ea0509a07d6f2630ad03e946b1851d83efe286b340fadce4615a07d282230a3b07dff20d61e14420dca10901851ae358480c4bff1ac58d481798672c6a40e9c338fb5f1e3e19c7dafd56f0ce3b3c9958037),
  (26359301120, 0x4c98a3e93192840d1c9a02942071aed016474b2b4f47aabe98d95b2855f4b536d942d4aaa0268c865d396754e4b52a92f19f75a9540aecfbae165de1aadd70b2a8bd56e2ed0961613a6999046ed7e42e165bd4856170b0ac242aee047d0822c85c2cb6410b42e1614d0859dc01594f4323ab9351c122549cc732cef8cba6e69a49465d3967524ab1d4c2bf1ea02d3d072869b40fade4c619a07d28d630c3b07dfc50db681f5b9c8c4340fa5044620760fbfe41b0d03e8ecb1b9681d728b48d340eac16a46876700af607ab27217a086d5abe86cc038b40fad690219a07d01d010c3b3c9958039),
  (27969913856, 0xe18c2d3bb163d816d671ee390ee090eb196adeac603de7b02da473dc721dc10b5632d5bd57587bc7841aa9e40b23a595a7a3f5ab797add043568e282cbf6170b0ac24090b8596f520d5ec08d2b55cc2e165bd485e170b0ac2430bd8119fcab985c2cb6410bc2e1614d086047fe9ffb272a93977b89ad549cbb824d6b40fad6903a835797d16248b1d4c2bf1e969a4d9c248bb40fade4c61da07d28d63123b07dfc50d7681f5b9c8c3b40fa5044624760fbfe41ae9d05101b8d4681d728b48cb40eac16a46c76700af607c58d481798692c6a40e9c34b40fad690215a07d01d010e3b3c995803a),
  (3544384512, 0x499602dd486e4cb016ea438cce750eb44011ef2aaba42499602dd4880bed2669b26420603af7bdf24e3c8519fa499602dd4884892da43e55226d1aa8448d932c05ba911b885f806ab7e4cb016ea44926580b75225932c05ba90ec99602dd487a4cb016ea43f26580b752223c121c789729f63c619518cfaf4f9a98aa539e4830c6829d60219e3a868628270b704da1f5db5947d8f189241e1458b38bd82b4ca035c91d9942695a58621770da98abb04a7f07e2f2142e2f9fb0a499b3102a5bb26580b752261bf17c160f1b40fae4a032da07d6b481d8a97f6f4d96b54be5816ccb0749a924c12527d954f43ce7a42854397148a6f33e1d1a440a060a71cab7490d6392d03eb73918f651c56899d21b75ff26a5f8dbcb6ca02085fae041528245ace90915122db9aee0415a07560b51de1ac08eeb89f0e953a904229db32d2360d9229c3ddb0feb272174686f3e9aea66056ac9c72ec2228eda10a3605c76d76321011),
  (6765609984, 0x67f7b69ec4cb9fe965343a5cff7fe5a1d0373035da95499602dd48a0bed28d3e5525f697b5b2a9651ba5e2d7f499602dd48a4bf5c5207266275b38c648f1f6aca8c49589d6d6fb923c7dab93a925726580b7522b2cea7d129711675501d4b883401f5cb5e891273729daf932c05ba9139f8624d451999984018b8907e18b6794666660f798e240687dfa76bf089b7696159659ca4bba5e41902b356a551672a4829790640bc37295526580b7522c3f0c5c3420fc99602dd48a8d4b62f2d5726a5bb5caab91bde69c30f3ab1cbe42639cbf5c07d01985fae27100cc54be43dfce70749a924c11d21e373fe36acd90125317266c7f7958b9243717372734e685b1d23765f69469f2812fb4bdad940b40eba26a33d9a0d546c152d03e8ecb1cb352d8bcb5479b68380f8378d4b76b9551e6da16cde0de0e953a904222a5fdfd32091225db092100b27217468703ebd52cc0571f5eb23002b8eda10a36060b22d586d010),
  (9986835456, 0x499602dd48bd99cec4fe8a6cce750eb453932c05ba918c99602dd48c8fed8f3467e87f6c44e73f4206c911f904c99602dd48cdca13808b5fcc45602792b6549cc462d0b311577d44ad9527284eb42d26580b75236932c05ba9184995fe7848c24ca875cf45f26580b7523439010897a93b3391550514ca757c217944cce443ad45329d60219e5149950eb9e8c9a6562d92b607f6e00423f46986492ead21fdb72e18fd1a6190192b4926543ae7a3372878bb917f499602dd48d5527dbfe442ca93e99a22162ad7ccee0efb40fae4a033558e48b21310ac71ff40988681f5caa9248749a924c12127d954f43d07171a6adbb438b8edb4dda156cda9a677cab7490d63b6ee047d08191770235ba0c8b40eba26a3347c6eeb0b498eb55d7c81d2563b6cb6cc4075bc8b1228d58ed263b3101d6f34588a30e953a904241db32d2360d522a9f9de12eb272174687359390900446ac9c72ec2234eda10a3606a76d76321012)]

private theorem rows10Batch4_checked :
    checkBatch 9 packed10 11 rows10Batch4 = true := by decide +kernel

private def rows10Batch5 : List (ℕ × ℕ) := [
  (11060577280, 0x1a8e055bcc1cbed54baa7d05a0c097b45c932c05ba91bc99602dd48e0b8ed270891aac72d3f2adf54c1c6fc95b499602dd48e4ba00438c91e81d8a5dfb15932c05ba91d31157682cb5028f69fef42326580b7523c1e0180a22d3b3381cba72b0d47ad93760e91273729dbd2d06caf82d417db0b1d0fa19984018b9145a0f16b945c6660f798e54c9950eb9e8e07804a352d1a5c78dd72c8d1012aee92dd2b1da9200b7e4cb016ea47726543ae7a392e8135da6478f0a534756764ca875cf4741480a7242112ac4ba9b0f22b1c925063fcf2719266342a97de74f9c6681f5caa9250749a924c11921e373fe3aa59c988423c6489b2062de095635170e790e685b1d23b859c8c55158e770235ba0c92b1db747a3fd645ada4d1565a0da97358f3c9d8990cd096f00504e93553067cf838cb22d1fce8a30e953a904232a5f5bfd20a5225db092130b27217468743cc6bc70d212c9c72ec2239530714e1052b22d586d012),
  (18576770048, 0x6a1bdd2d23f66646f63a41b332334cd20d225f36ceb650b8596f522185c2c2b0910c2e165bd48ce170b2dea4530b8596f523985c2c2b091cc0aaea2a04d605572e2826a4ca4162631a38ee57bae9194dfe8543230a6ff88f1918d3281f062f869977e6d55db4cbbad1aaee17038ccf45837bcd3861e9681f5c9406ab40fad6903e9a07d01d01f4d03eb95524c729547740691c53113d0eb8e298f36075c558d45c39d777023e840c9bb811add064da075d1351b2d03e8ecb1cf681d728b47fb40eac16a3fced99691b070b5793dbe86559390ba343b2c9c8480224564e3976112276d0851b031),
  (19650511872, 0x19fdeda7b0d85c2cb7a90d3332334cd0f847f9b21e9110b8596f522385c2c2b09123102ff516858480641312570b8596f523a5ab4e253d089f6a109a3160a71b00f78c219fa1ce42d775218d42e901f6b668b916ca6ff88f18bebd7ed000ad54ea628dc16ec2e06d34e8993ff6d97357237bcd3861e1681f5c9406bb40fad6903e1a07d01d01f6d03eb95524d729545b20799d11cd5bce49225ec58873e90dc5cdc9c477023e840ca3b811add0655a075d1351b49d0202d48f5681d728b47f340eac16a400ed99691b074ca58057d06159390ba343bac9c8480224164e3976112476d0851b033),
  (26092962816, 0x19fdeda7b0266646f63a293332334cd14988228aba2550b8596f522585c2c2b0912c2e165bd48da170b2dea4570b8596f523c85c2c2b091e14e35754f238a71b00f791c1a00fae5b0238f1c6bba92333174625149998b7fea8a50b8596f522e85c0e333d12c2e06d34e89617038ccf456558975361dd681f5c9406c340fad6903f5a07d01d01fad03eb95524e69a4d7b3d239c54c8bd6ebce2a6af6375e558d45c39dd77023e840cb3b811add0659a075d1351b0d03e8ecb1d0681d728b47eb40eac16a3f4ed99691b072b57cf89f89b59390ba343cac9c8480225164e3976112876d0851b039),
  (23695918080, 0x5083248922f465b97619f8232dbe81cfc0a195b7623f4c40d497fb1062069bf5d88325ba93d4c6dd4ce15e562eea27b830ac57513d34e5628d6e414256746b725062b3a50856e77a2f7440ddd4ad6a32e2d588fc11971014c7e0ee047d0823562088d069883104421e4c41d4d8c43e62eca9caf9d1200b760cba0efabc83abf66b95e41495b35ccd90141524f29bf6c44d23ab3bd515cf2959de625e794ca98df0f9207295322f0d1394a94b286882de2e1413beee047d351d55792bf6d4d72bc94e22a6b8e83c1e9b07a8f1a502b89b652c027b04d340fad690261a07d01d01307421dfdb03d),
  (11851465728, 0x59c738af4cf2ce39d38a679bc1c0cd4d1d527dcbe1684685f4875cc82d060420303499602dd4954b4181e90c0d265809b3255549f55b61a4c99602dd4950d20e94eac1a81b95ba53783483ad23b06a06e583acde0b8f223b2c92262aa88fd33932c05ba92b098ad999f3984c56d75b9cc8f3d8ea2a03268cc824163134667960b18357978de26eaed9d7dfa2b47c4ecd860123e2758b3008a751edeb5e837a8149331667fd068c8ffa7582b11f1a1a075d1352589d60b18dc68681d728b4962a4fa56ec8107112bc3e0848f43ab480e63e4c3eee0701f2620c883819b1811fd1503b3c9958047),
  (13998949376, 0x5a0bf4634c029e0a8c46730cb6cd264dce4cb016ea4ae59c73af85f82e801fd426348e9655ea95c5fdca3b3a70a93ebb3e35e3e1eaf6c27aad57a228393ccbe9c7c49a85f6c4c7b4c02ed40f0c304171e3b3bd7e0bf625d5398c65b03da4e08207eed73e730805ef948dcc3fb48628a708f3d8ea2a1219237d49d87aafa5e9b2898d710acd13e0a9836ad12254bcfd24220bab446f1690bd9b183d3b43e37a8149330f4bcfd053217b40fa504487cf396e691424aa1ece89476549f52c691316dd42d327c07112c01c0928f43ab481143ce9298848a33fe7e0b827d18a153e81c23b3c9958049),
  (6757483520, 0x5215b9a5577443145ba25fa2079b7d12fd22a9f9ded3888628b1a4bf440f36cd25fa4553f95da703fa0afa06ca2c00df4855415de69ae2aa499602dd49664c269f824b253c3987ed333ebd5aa31ab1eb821ab3820f64acb11c107d7ab5fa3563d70436cf041ec9596d7821018ebba1c967332d294b1c39996a14d8e16fef42a2828b6e58571414a97c87bfa2e654e625a8ff3341aaaf48799b1fdad243c91028182ad66683551b10f3363fb3888792205062f5acd03e8ecb22d268efc1997d133676accbe876700af609a9154fcef16c48aa7f2b8b622ecbbcb03a116dda3581d03b3c995804b)]

private theorem rows10Batch5_checked :
    checkBatch 9 packed10 11 rows10Batch5 = true := by decide +kernel

private def rows10Batch6 : List (ℕ × ℕ) := [
  (11052450816, 0x6eb17c7557d2e3b49aba68168301ee57aa4cb016ea4b65c7693844d02d0604202f5499602d2096cf8f07990aa861edc971366622aed0599c499602dd4968e3b931eba8e6eb489b357d2ce4145934e971e37517340b41e29eebd459c8290c69d2e3c6eb96681683c55f97a8f8f50d6daa890ff7444b28487fbaecd941e5f61aa47e152fbce9f458d03eb95525166c80a0a8fa3341af84c8c1222034bb95891028182b2866835edc918244406e632b12205062f650979f747e5b03cbfe84bcfc2a60cf9f08b076700af60989154fcef19a48aa7f2b8cd1e748d95e91964e397611523b3c995804c),
  (38948408320, 0x10b8596f0a6958e00b85d8b2bb8360fab115ddd27bd588b1c01387b1657706a5d5622bbba416ab115e4a987e632af39e5af319872f85c00fd42e165bd49c1c4372010626e23029783136630e484d86331be12a6c31e1234d013f6cc61c747b0c6637c173d863c24692fa7ede1234d0140a38b89cbb8e61c5c4f3ec73073e3cc246f15e4b0961240af3a1e209203a82983992e42e165bd49996a9591672dcb53d0d1396e85c2ca999332d52b14be5b96a7a131f2dc2650eaa28d4132be43946a34c4233024fd284c40e604e7474f8be93d3a3a7f0249eac9c72ec24f934e006fb0c49a6247dd862),
  (1937869824, 0x10b8596f52735792c03a19f2bce86790cf95e4a977067caf39e52833e61eebc7e9292bc9512c0d1d5e73bc4068ec3e5d98525661f2d26492b3b811f4d49a9dc08d7424d4b21fb186a055916b693502bb811a0749b15e4afe213feaf3a18809ff57929c604ffabce748c27fd87baf1fa40eb272174693f593909004a0ac9c72ec25055e4b096a082af3a1e25041),
  (5121412096, 0x10b8596f52aa5792c03a15787be351c500c41299b48806af254bb82d276bd939758f340c360feb09dd92b14f7d0f2016748bd70bc437740f9abb826a2eb499ec5a59d584ee047d3531e78bc07bddebbbc38124afa02f9a359d3e6eec958a7bd6778702495eb075bcd1627b619b6d31b79f0b8596f527b76fec6d2140b514a1804ea1a868048978c1ff62c211847697c4fa940b536f3ec2ea03d3dbd85308d3aaaa853c60e8e6735cdf874aa21c85d03ade68b12e8d4340244b9469d555429ca08052bf646ad64d672ed15cb1e1dfec0ae5938e5d84ae9ec9464c4e3528c0348d03294a4c62d019),
  (7537331200, 0x932c05ba9544984d7e3aaa24cb016ea55526580b752ac932c05ba9584984d7e3aac24cb016ea55326580b752ab932c05ba956a569759452564c26bf1d5661f1092bf2cc9309afc7557499602dd4aca4c26bf1d5621a18a07cc726660f786e13c984d7e3aad64cb016ea56d26135f8eab7932c05ba95dc984d7e3aaa43d0e727b59926580b752ae932c05ba958c984d7e3aaca4c26bf1d55726135f8eaad932c05ba959a5584c5ef254331e91b08e526580b752b56570a509e13c99602dd4ade4c26bf1d56d26135f8eabb40639c8e573c99602dd4abe4cb016ea56926135f8eab42fc5733363580ed312e57947c523f4384326580b752b89309afc755cc99602dd4af0c1c47c7e8d63d5b2a02c21021f0f21ef2c99602dd4ae64c26bf1d57126135f8eabc932c05ba95d4984d7e3aaea4cb016ea57b26580b752be3a44682ec4e9d12c09d039cad785d522d65677a7b139c399aa2b0cc41cd0bfdb23fce70f569d140567782cb96b3a6a2d2087395af14e5ee70e5e12fc33107342ff950a039c3d5bb87fac87eb6909eddbfb1b485088e08697818939a1815d55323a7ded1c401da5f13ea5088dc3cd5f18946e8c4984801ce1ee4b4a983a399cd73801d2a88721760eb79a2c4bb2444e0d0a11122b061df088acd023050453a22123b82f9d223417617d64d672ed15eb1e1dfec0af5938e5d84afa514981000a128c0348d03494a4c62d01a),
  (22032845824, 0x35bdac64ac26eb551535eeb4469dd930fca5cad9913da1b75510943a01e6352160ac4013dcf8f4c33f439898ae1a00fac1bd2791bc9219e842e165bd4ad5b09d3a527b2f23792433eb6eaffa26df1bbcf5462ef65ae3aeff27a8f368b7733e0779ea8c5df9bc8de490cfc1e46f24867b803dae963b9f0f7c73e38b50e2c741ece8954f25b3275820226bdc1a976fecf9c13ebb7f63690a21a8dd824a74cd6d4fb53b9785a0758754a87bd14fa85e5ada9f6a7794270066d21940eb79a2c4c388095e468628e88848ee0c2b26b39768b13a6a2e180592c9c72ec258cb3ee918c1205eba81dd085),
  (23643458560, 0x1099cd1d00a4cb016ea5831fda304eac2932c05ba961c7f68c13ab11aa17e26688c1a00fac1c210d007d60d5694b95f97287dd493f0bd88c7afef4e0c15460dce4420a867e873131b43401f5837b235113b64a00932c05ba9610659b67831596ddb524e824d1778dabc3c0dbaa886e01499602dd4b123fb4609d586e9f4836443c6558fe8d609499602dd4b140f6c820584207b64102bd90283c41fe36ac87de3a0c2d895030bb61726580b752c620279e56d0f81ed9040aab43fa63ddf4011fda304eac62cfd8ca9c734143abc54a5c798b16cc2d4c417e6ac27d3987905dcc1ab22d8f34450798aeca573674d45a410e62b5e29cbdcd9cbc25f866b8db41c89235cd030fb67a7d76fec6d214605bc564c8624291c50be38f0b40eb0ea9758ed810e08a16f013aa860c3a399cd738e1d6f345898936fb20ef0212bce824342cce911a0bb0bcabf4513816558f0eff6059ac9c72ec259528a4c0800548bc3a6dd82a),
  (30085909504, 0x5081a1cca1d7838cbc74fe060d6d29ef596a5577c44801835b4a7aa90c1ada53e0d94b8671467b830f4c1138c052e1a002bed1be6d7fa5ee34974a3e102c306b69618eed12c03c840974fa41b2203a3c5a1ceb669d186bc6880b0b8596f52ba85a07587560340c360feb19dc08fa6a650b52abbe216d38a808fa4772d4aae0105bc7163a0f6732055c3fc08a15a955dbf8b8b4aaf4eba50072765087730558975360e93a6d9d2f53dbb7f63690a3cb1af1e2c1c10b40eb0ea9d593909004cd075bcd16263934b0b5dc1029a5858f18633a258152c571d35170c02b164e397612ce94a4c62d01b)]

private theorem rows10Batch6_checked :
    checkBatch 9 packed10 11 rows10Batch6 = true := by decide +kernel

private def rows10Batch7 : List (ℕ × ℕ) := [
  (55855713280, 0x10ed54cd89ec874850790f643b5533627b58ff6116a7cad33208b9c400c1ada53e078de26cf6ab1030f4c1138a8b863769ec18743f592261cb4aa2cb6f100306b69618a8b81ece574180c3d30496078daeef9b4b11d186bc688730b8596f52bd85c2cb7a95fac87de3a0c3d63b58f7761e6b9020ff8e469a4e28c4b734d270d5a5a47163a0f672e730f20bb9aa69c7379a0b4b4e39b5c85b87276508772e717329659aa3a6d9d2f53e42e165bd4a887578afe92290b40eb0eaa21c6ddb3408a0747339ae7293555815c0ba9aef6c8705d3a258152c569d35170c02b564e397612d09452604002c),
  (3808594944, 0x932c05ba964c99602dd4b2a4cb016ea5989b10dc17496932896bc167c99602dd4b5e4ca25af059526512d782cc932c05ba967a6c0c834525a4ca25af05af26580b752ce932c05ba968c9944b5e0b464cb016ea5b2cce44396c726660f786e39499602dd4b6e4cb016ea5a926580b752dc932896bc16e499602dd4b2e4cb016ea59b26580b752d0932896bc168499602dd4b62170b2dea5c8808265d6464932896bc169499602dd4b68fc31464fbcc5a423475c6a1a9ec74aa531a96cb284beca6098ab657926512d782dd85bf5c7c172499602dd4b4900e955208c926512d782da2d16cdf36351f847177b7986a5fa86094c6a5450392fb932c05ba96e94c2e924caf24cb016ea5a726512d782d33d24b19e347499602dd4b564cb016ea5bd26512d782de932c05ba96b499602dd4b7e4ca25af05bf26580b752e02c4232d40db1622d0e946d8e8960c4a748744b3ae139c2ad9b522ce3156e9210a718b116874a14eb272176f275681f5bc7540b40fa519aa0cdbaff60b5428b6e5c6d17f2c68587606d340c3ed9ea05a061b07f5068b59c43817f36f2dc1d5509635e3c583699ec57ea04c089532cd999544ad056b4ca96f6bbe329e071b7b6fe1de38e2b97c0ef57e193384c91d91b6f1c12cb16f058e08a58c53f1b0454a12fc14841ac9c85e822d564d672ed16ab27212009475938e5d84a5ac87e71180b9645ab0da05cb27217a501c),
  (7029820416, 0x932c05ba970c99602dd4b8a4caff3c25c47e188d7b525932c05ba976499602dd4bce4cb016ea5c72657f9e12e3932c05ba9742449cdc176b24cb016ea5e926580b752e5932c05ba974c99602dd4bb64cb016ea5ed2657f9e12e9932bfcf0976c995fe784bda4cb016ea5e126580b752f8932c05ba97e499602dd4b924caff3c25c87e18a327e42038e18dae93499602dd4bd64cb016ea5cd26580b752ea932c05ba9771f4d79fe70764caff3c25d52657f9e12ee3e9b0e5ae0e8f0a7d56a9be4cb016ea5f326580b752fd932c05ba973947ec5a650c062454f9393a7a49636dde528fdd19ca180c48d17f7274f493537bbcb26580b752f1932c05ba97d499602dd4bfa4cb016ea5d726580b752ef932c05ba97bc99602dd4bca4cb016ea5f64c8db292ab8932bfcf09794995fe784bec991ca18d57126580b752ff2c4232d40da9622d0e946cce8960c4a746744b3ae13a3486e2e60ce79cd0b63026e5225db0411507793ec24a605916ab3a9402c8b4cd34a00b3eeb4b44cab22d5868917473ac23d0882c87e6884a11643eedf2508af256ee490b5916b6934e91635e3c5833d9ec57ea04bc38dbc9eb0f71c7153f407b1aa9acc14a7071b7b6fe1ee38e2b97c0f635539fd294e1d91b6f1c12922b0143609658c53f1b0444a12fc148412c9c85e822dd64d672ed172b27212009495938e5d84a4ac87e71180bd645ab0da05ab27217a501d),
  (11324787712, 0x3fd602e3abaa4cb016ea6085a0c097b4647fac05c7590c7492b4fac1566b13f0ea58ccdd6599c9d489214ecedb47492b4fac1d998ba2e5a58ccbef375c855b0398a2242b32fb878725c6a37fb117fc37e912fda3832d7f8ab232121cea24f798480c02619466db420b5ab285c2cb7a975499602dd4c16170b2dea64259f6aa922b21a8720ce25193f3f090e4bd6e701fe593a1ea8e383bfe5b03988964bc99602dd4c1a3a495a7d60d26580b75308932c05ba9839e9b239516d83fa5c8cd4711d24ad3eb086208a1b2943328f284e4994ba063309742c96e535c294549f67770cf8d44e0d9041188228604512d03eb78ea86681f4a33544ac8b561a2461530718b6230d030fb67a9468186c1fd4c2c8b5b49a7506a27072b1fecf62bf502651c7153f40822c9c8480267c71c572f81fea9833e779d42c629f8d8232a4fb3bb854164e42f41178a93ece28153593909004a82c9c72ec254d645ab0da062a9838a6c031),
  (11861658624, 0x42e165bd4b1cfb2754558b2539b3ae9c6b0d0ac9a85678df8be07a87cad0a8106892568563ab446932c05ba985499602dd4c364cb016ea612ccbef375c57932c05ba987332fb87871b4a5f2f4f37d637e912fda2085c2cb7a969026d8b34b1a978280cc484c2c0353743e06c0bae8ca181ec300bbef8dadccfc7285526580b7530b85c2c2b0991499602dd4c3e16fd71f05dd0b7eb8f830585bf5c7c192825c5bcacac87c523f437e63e309ba59ef932c05ba9861f4e6e34f6803fb384c742126580b753107fce65389459622d0e946d0e8885050744ff9cca7127d549f674a0ccab1db2758385dc08fa6a4ecd03eb78ea88681f4a33546050ef566c5fc29012a092fcd030fb67a9168186c1fd4aac8b5b49a74cb1af1e2c1aecf62bf502661c7153f4082ac9c8480268071c572f8200b271cbb09a22c629f8d824ab1db27582c8b1a161d8174b26b39768bd593909004a8ac9c72ec2551645ab0da066b27217a501e),
  (15082884096, 0x67f7b656b859991bd3d8f2ccc8cd0ac790d0e38a6d7614b6b3fa28b64cb016ea6232657f9e1311489214eced4c99602dd4c4caeb4adc4a40ccbef375c4236b3ddcb21fb32fb8787108dad06d4487e37e912fda2885c2cb7a969c2e161584b4e16fd71f060326580b7531485c2cb7a975c2dfae3e0c313669c7e559f0b7ea76430c4d9a8c57567c99602dd4c5a16fd71f05df0b7eb8f83074d9a71b5d56c2dfa9d90c1d366a304f55b26580b75317932c05ba989499602dd4c553081a29825a9841060812d68973a6e12fae7633988970e8960c4a73e744b3ae139f4c6d7df50a28d44dbf843a1dde870bb4c0d03eb78ea8b681f4a335458ebccc2a245c2900d92d36cd030fb67a9768186c1fd4bac8b5b49a7546a26e0251cecf62bf502631c7153f40832c9c8480268471c572f820cb271cbb09a12c629f8d823a636befa84f4b1a161d817058d78f160b7593909004a92c9c72ec2549645ab0da0648bb5eae8026),
  (27967785984, 0x19fded95ac966646f4f62c14df2dcc71886f79a6f1436ccdd772dc5829c53995e310df2a3d1686caeb4adc4a3e1cf8cc813f62970ea5f5f342e165bd4b56170b0ac25ad0b8596f531c85c2cb7a9792e408d5aa4d2170b0ac26510b7eb8f82f25c848959c9a42dfa9d90ca13081a2984a0d3dd08880ee69f1f3158771d12c1894e78e89675c272c9aaa8bf209c2c6bc78d53ab40fade3aa6da07d28cd53a58d0b0ec0cb68187db3d4db40c360fea74b1af1e2c196cf62bf50268593909004d22c9c72ec2695284bf05210258d0b0ec0b42c6bc78b05a2c9c8480255d64e397612b0b27217a501f),
  (35215543296, 0x10b8596f52d785c2c2b096babc961148c6a16fd71f06050b8596f52f358ed6d9f582c2dfae3e0c3563b5702d60b0b7ea76430d55f6b04ed1fc2dfae3e0bd1e7484f3d43eb1e1b887b0779d20b0550fac786557ec1de6fc05f145ed8f71668a2d85bf5c7c189bcdf80be286de6fbe2c9436ee047d352775916ab3a948ac8b4cd34a45643f63c13acb22d5868919590fcd1094bac87ddbe4a5d769fac2719cb82f843da471c715cbe12fb63dc59a263c71c54fd01dad8f704d498f1c715cbe076aeca6c5b632964e42f4117cb26b39768c049213b144a32490aab925193ac654df0dcb22d586d034)]

private theorem rows10Batch7_checked :
    checkBatch 9 packed10 11 rows10Batch7 = true := by decide +kernel

private def rows10Batch8 : List (ℕ × ℕ) := [
  (36020849664, 0x499602dd4c60acef091288e5677a7b14474d11c7ec918c9944b5e0c64ad0a810688e568563ab447932c05ba98ca685753008c4aeb4adc4a3c539e24edc3c29d5f073e1e14e7920570f0a758081f87926580b7531b85c2cb7a96c42e161584b624cb016ea63526512d7831a85c2cb7a97aaf8adf8d6ac8f910d7c07c0be2b5b0dab23e441b921f008095971082216fd71f05ea7c7ab0f43e05f12505fd591f1e9f0e0f817c48fb2f5642017aad820885c2cb7a98a42dfae3e0c524cb016ea6392657f9e131c2c4232d40de1622d0e946f0e8960c4a736744b3ae139b1d5d68920ef8eb900df477d64e42ede4eeb22d5675295591699a694aac87ec78275d645ab0d1236b21f9a21295590fbb7c94aac87e705246d645ada4d3ae38e2b97c2600a661160cb58534c02fa5ac299868ab2d614d3125296b3b236de3826a5097e0a422164e42f4117eb26b39768bf49213b144a3a490aab9251d643f388c06cb22d586d036),
  (36826156032, 0x10b8596f52d985c2c2b096dbc2c00ee6ff1e11b5e617f90b8596f52f617f57562242c2dfae3e0c39ac152ac17fcd900f3aebeb7848c000dfbc2dfae3e0bda170b2dea61c2ff1c8ee4856c8ac61edf5b57f3659aff9e11544097eebddf191643f5eec1d8ca1fc397b9404fd9b1fbcd057ccee047d352785916ab3a9492c8b4cd34a51ac152ac179c2060281f9a0590fcd109492c87ddbe4a5040971f21340d5fcd966bce67b15fa81308e36f27ac3c071c54fd01e0d60a9560bb96afe6cb35dc881a84d2269164e42f41184b26b39768c2593909004aca490aab92530b7afb4dd1325c010c9a899),
  (37094591488, 0x499602dd4c74acef091289126580b7531e932c05ba98fc99602dd4c8cb6a2e8de5da538d8057c4b932c05ba9902449cdc17708d7db64548e27f49722844f932c05ba99234c262113178a758081f8a126580b7532685c2cb7a96d358b099b5298f944cd54974202554303fc23c87f7ce0ec99602dd4c864cb016ea64ad5fcd9744a30448e705df9881a84da07dc53964f87bca50ca37b942a17f8e474e4bc99602dd4c8963c32abf60d26580b75327255ec33956792b11910aab49b70c6d526926580b753282c4232d40dd9622d0e946e4e8960c4a740744b3ae139a486e2e60cf28eb900df4781a07d72a14f0b22d5675290591699a69498f8dde19e67d645ab0d1234b21f9a21296590fbb7c94c2b3099c1a455645ada4d3b0cf62bf502621c6de4f587a0e38a9fa03c8299861fd38c17cd3df21883b236de382625097e0a421964e42f41182b26b39768c3593909004ad2b33f5528591180385a6052b22d586d035),
  (43268606976, 0x10b8596f52dc85c2c2b096e3ce0440928ca170b2dea5f0f3811024a2079c07f4851042dfae3e0bf1e7022049470f380fe90a3879c088125143b811f4d49e5645aacea540b22d334d2a05d972297c6b340c3ed9ea95a061b07f54ab83354b4a4b1c715cbe1320e38a9fa03e471c572f81f2b27217a08c82c6bc78b063a4909d8a253d248555c929eb22d586d037),
  (43537042432, 0xf0b62fc9a062b3bc244a22959de9ec5115c43790e147a538a5003c7a29c53995e3d24490a767710e3c10045a5453a8d3bbc7e29d47b71e3f364842f6caf1b241f48e5780552f14423285c2cb7a97c8224a3d9e7bc112541f73df0b7eb8f82fe85bf5c7c18442dfa9d90c2216fd71f062e262cd2ec0dd699a8b04ca12d5bd419e5cd6ade5a7f2e6733f08499ea681f5ca853cac8b559d4a79645a669a53cb22d586891d68187db3d53340c360fea99645ada4d3b638e2b97c2651c7153f407d0e38ae5f03e93539bb5c0ceb27217a08c72c6bc78b06224909d8a2541248555c92a0b22d586d038),
  (44073913344, 0x10b8596f52c82b3bc244a20959de9ec5104342b26a1632568540834442b42b1d5a224453f9a0a4a8aea6f1caa3a53a8d3bbc3929d47b71e1cc2e165bd4b76170b0ac25babae2be0593c85c2cb7a97d42dfae3e0c3e16fd4ec861f0b7eb8f82fd0445d952c978222f10e64be16fd71f062c08670f660d42c45a1d28dd1d110a0a0e5ce888b9c872e3ae4037d1dd77023e9a93d2c8b559d4a89645a669a5443af330a891b68187db3d52340c360fea91645ada4d3b438e2b97c2661c7153f407d8e38ae5f03ed283e345810a58d0b0ec0c559359cbb464a4909d8a2545248555c92a2b22d586d03a),
  (45147655168, 0x19fded95b1d2b3bc244a2194df2dcc71703438e29b6465685408344229c53995e2524490a7676fcd7d549fc86ecfb9e3f54ad29d47b71e26c2e165bd4b7a170b0ac25bf0b7eb8f830385c2cb7a97d81401bf9a84216fd4ec86209cfe31bbab80283a6f1d1c2c786557ec2059e0429e25ab56f563499b699a83324a29d12c1894e756ade5e5d3303ae4037d1de2c6bc78d53c2c8b559d4a7d645a669a5423af330a891a590fcd10952ac87ddbe4a99645ada4d3b8cf62bf502671c7153f40808e38ae5f03f535399ff00f458d0b0ec0c22c6bc78b060ac9c8480256d248555c92aab22d586d039),
  (60180040704, 0x19fded95b1829be4a04e1a94df2dcc70d4a714a00786a538a732bc352bad2b7128e42e165bd4b82170b0ac25c10b8596f52ff85bf5c7c17f9621196a06dcb116874a36e744b06253933a259d709c99635e3c6a9dda07d6f1d54ed03e9466aa768187db3d53b40c360fea9c71c572f84d09425f8290842c68587605f1635e3c582f92484ec512ae9242aae4957)]

private theorem rows10Batch8_checked :
    checkBatch 9 packed10 11 rows10Batch8 = true := by decide +kernel

private def rows10Batch9 : List (ℕ × ℕ) := [
  (30094298112, 0xb5319b42a586673b12b65f8d6db7fef31999c108b397e35bdbdf8cc6650b8d4f69c1bb955792cf118edd0e2a7a1835b4b0e060c1e4983f032d4aaf69086d6a633634436ca172c32bdf2c567db11f0a3089cd647c92eb5eaf0816acec25e4c414ba69d73205ab3cc10ef105dc08fa6a5ac58d78ee489c3cc6d3dac711e5ffb54238964e424012d8b271cbb0997),
  (1933741056, 0x10b8596f533077023e9a99d2c9c84d90d81dc08d742674b271dea83607afc435ddbd2bc95120cd2194b00af1682f5f886bbb787afc3a93dbc3b7f67ce0aa1dbfb1b48550b21fb1869395916b691117bb811f4d4b853fb9fcde5dc6bd6a3654024fee6da39771af5b1a350093a2002c9630b26b39768ca593909004b82c9c72ec25c134471fb236e9a17455891f),
  (3007482880, 0x10b8596f53315792c03a1962c9c84d90d855e4a977066ccd069ae6b537a35a784e682f3ee5bd53f164e3af406e0480d450b4ce7a35a784e67bb7f67ce0aa5dbfb1b48556bc2df56541c5916b6911183b811f4d4b89018e46357acb22d54861ee04ca4d33a33393b2b77b009781ee35a7feb26b39768cc593909004b6ac9c72ec25c93c085a727285c9c029511f),
  (7570885632, 0x499602dd4cc24cb016ea6632657f9e133155e46b40aab48e8a20e0cce4745107066323a276a4331932c05ba999aa4166599558fa87b4da6b47d8f2bdf5eb3d65f66aaf59f63d826d7acf5984322bd726580b753383d24b1b91ac9e926a708d664cb016ea66923a28838334932c05ba999499602dd4cd64745107066d2657f9e133591d13b5219b0676afd96d264745107066526580b7533691d1441c19ac995fe784cda4744ed4866a146fba26b49932c05ba99bc8e8a20e0cde4cb016ea6732657f9e1339486ca7cf505a2e427d0a82cf492c6785547a49a98c2aa2ad9b522d1614c2e8c0a8b06a37d534628cd90124eaab66c7f793555956cdaa6cbf922207b6e408d030fb67aab68186c1fd55a2e94e294810a61749265fcee047d352e74410cf18d5d22b5c85baae9104478cb5748ad7bfa2aba1acd525c02824553f31a27522a9f9de1ce8e9f7b470e73d24b19e13d9e926a6309ed643f6370088acd02305044),
  (9986804736, 0x10b8596f532a85c2c2b09950dece58fd5d1ff39c4104e8f0949ec1b2a784a4696d9542e165bd4ccd94b0352a6c4ca580901362784a4f60d99a68a9b77c821c43790904dae21bb6b426d549f72f85043b7f67ce0ac1dbfb1b48560b22d6d2223377023e9a97434c329c12ac1a6192ae1560a983901094459359cbb46aac9c848025e964e397612f49a65efe68d5),
  (11865852928, 0x123a9663533a7fce6efa1963fe7377d0cd833af644f6df1db5079433a91d4b31a99daa53b5de7444d20eb47cbf6ccc200a1ce30bb6e606e77c2e165bd4cb0ba3d427abf6c3d3781a4e35ea27e24b289af4e6815308a75808679d90b8596f5336028041c91b78164308993bc957b0bd79d8e50f1587ab326532cf9106ac7f825f0f81ca1e040956a55ba4842a16518d93001f011269e6bb0115de4597886091103db721876fecf9c159bb7f63690ad4999778e342c9d1529994304410e28550c075bcd1627c558edbab21aea9838deb97959359cbb46bac9c848025e564e397612f876d76321040),
  (18039868416, 0x1dbfb3e70666f06b5627b6f7835a249db7b1157bdf4db1dbfb3e7055aedfd8da42ad5c04aed458d3b811f4d4bb13fe7c27264a9ff3be1132559359cbb4692c9c8480260964e397613049ff31fd89e2),
  (26092932096, 0x18822b1664b6c411358b25b240a2301b45c2e165bd4ce18822b4ea462c411455d1f6620899e48fb3b7f67ce0ad9dbfb1b4856cee047d352f0549f686c4522c9ace5da37164e42401316b271cbb098b)]

private theorem rows10Batch9_checked :
    checkBatch 9 packed10 11 rows10Batch9 = true := by decide +kernel

private def rows10Batch10 : List (ℕ × ℕ) := [
  (26898238464, 0x5509cbbbb7a29be4a04e6814df2dcc7341945da3db9eaca2ec059cf566646f4f6aa42e165bd4cbe170b0ac265e53c1631ce465aaf3a935a4ad4aaa2308bd88306fcd274af0318fcbf457817aea5fa0eadf1004c64e31bea58818718e185440c76fecf9c15bbb7f63690adddc08fa6a5e2b53186608a64a0f8d1a8902c9ace5da36d64e42401318b271cbb098c),
  (27971980288, 0x5509cbbbb783ed91705a6714df2dcc733d99c108b39ca174f4855ce666646f4f69f9f6c8b5db4fc6b6dc009c0c5a3a83b5b3e85c2cb7a99cad5bd58d27b9883064e741cb1fe097c3dc57817aea5ed26cee51a311cacef091b802aef22cbc40776fecf9c15cbb7f63690ae9dc08fa6a5e4c4181f4a8a14a0f8d1a88f2c9ace5da37964e42401314b271cbb098d),
  (15047461888, 0x6f0491d0254438846889bbb886e2046cdd5306f5fa6e723a964733700c3d2f7a69a862636e92d80c1fe7203c20b7e7ebd44f9550f1b3767648ea591badc030f4be04a6a1898dbb2360307f9c92f082df9faf3f3e5543c6cf89d8edfd9b2434191d4b2399b8ba43b946b94810716dd7666e50eeac7aef1f59f655a0114f04f8a6b095aeaf4378d6a93ebb3e2121f59f65a20114f04f8cab095aeaf4498d6a93ebb2c21268187cba1348e4ec9479478999703bf62ed030d0a7af41ef296c1d14875bcd16281158ed9028308ac76c80218459359aca071ac9accf4839964e3976139aa93ea591847),
  (23637396480, 0x123a2826236a91d141311b4c8e8a0988dae474504c46db23a282623680c3d2fabea3232ca94bb4510d7db5eec189798d117d137461ae326fb48e8a0976da030f4beb8a8c8cb2a53c514435f6d7df0625e63443b44dd186b8e4bec59d5215ce4a91d141311b6066ba661953c7bbb3fd7666cd9012532725668116c18e9f33538710195aeaf4378965236c6d2b275668116798e9f335384d0195aeaf4498965236c6fb32754c88f53d762b5d5eac1499528b30f3432d030d0a7ae81017534c09b07473295e8b15f86e14624aafc3709e92547ad98120a2ac9accf4839564e3976139ea94583c004c),
  (30079847424, 0xd2abd70a25354267a1eabbaa9ea2695320dd41576e696187a5ef4d2d0c3d2f63efc1ba82af12d2c30f4be04a5a187a5ed0df80c440f6f724ad5bd9f227ed6b839ab73d8975af558c401c9d925da20ad707354a7b12eb5eaf0880393b24bfc41264ee36bd8986dd53ea9475a061a14f5f4b27217a50e259390bd04712c9acd65039164d667a41d0b271cbb09d1),
  (1919290368, 0x10b8596f534377023e9a9b21f5e9e5f772028a5aa84ae6b271dea83696b715202a8dabc951146cddd69de8446d6bf4082d157d6c09c172a64340c3e5d09ad64d5f9eb5ca80826220bd55916adc94faac9abe5c6b9dba0c8d628caacd01d609f45e7dc7c9a0f86b023c627fc1f70731e7bcb26b3594108593599e9084abf0c99c272d3d1b45be72a91f620ed041),
  (7556434944, 0x499602dd4d0e4cb0136668726580b75344932c05ba9a348e8a1090d1e4745084868726580b753453ec79414f039eb2f973581e4cb0136668a7d8f29ebe073d65f66ab039ec95466792a4745084869126580b7534991d1420fda1c99602dc2d14fb1e5077c0e7acbe5d1e07932c04d75a29f63ca7f781cf597d9b3c0e7b2551a2e4a91d1420fda4499602dc2d264745084868926580b7534791d142121a3499602dd4d2100e9c65dc9523a28424349932c04d99a4201d39acb92a474504c469326580b7534a66c80a0a93623a7de5610211d3f0ed0810afc339f82e12a94eef95788d657ecf04dd1d3ef29e8108e9f875f40857e19cf7970954a7786cbc46b2bf68126ed030f97426c59357e7ad708eaf16f804dc9a2e139f5e2b26af971ae11d5e2ed109b9345c6686bc4f2b435d44e08c50a9f8a7029919d548282bf0dc9944295f86e4c1214b26b359410a593599e90851f50f725a971643f5b48094acd0230504a),
  (11851402240, 0x123a9663536491d4b2399b20d7589462d124752cc6a6cb0b8596f533e662ef496708a74557ba6ca998bbced5c229d15642fb2a285ad3c1d9842e165bc2cf998bbd2aac229d155ee0b2a662ef3c9b08a7455909aca8a16b4f2b6610b8596f534791d4b31a9b327454915eccd3a2a533b666d30ef6d226b3a2212522039d110a0a101ca751edc75c2a93ee3d920a3a221256a039d110a0c501ca751edeb5c2a93ee3cba0a68187cba1372c9abf3d6bd1645ab7253f0b26af971af45916aa454fc075bcd16282d34ed812e2809a76c08994059359aca086ac9accf4843564e3976136a94a4c62d043)]

private theorem rows10Batch10_checked :
    checkBatch 9 packed10 11 rows10Batch10 = true := by decide +kernel

private def rows10Batch11 : List (ℕ × ℕ) := [
  (13998885888, 0xb54190425737fce52aad9bc8ea598d4dca4752cc6a6e6ad0ae011e4c304e030867e2e0cdabe9360bb5014d9bfa32e8e0bcd041974792859d2b42b806b930c1380c729f8b8336af5cd82ed4054aafe8cba3832941065d1e4bc6750b8596f53483e4c52712e52c9c77aa0db03fb48628a9ee21b8b95aeb518d7b93deeab446f133085a07d28d658ea93ead5b1f0518d7b8f5eeab446f169085a07d28cd58ea93ead4d9f068187cba1382c9abf3d6bcc40c688af432b26af971af5549f52c8d1a875bcd1628355306d1c42f6a98368d017b59359aca087ac9accf4844164e39761368a93e99a203f),
  (18025417728, 0x1dbfb364868eee047d3536577023e9a9b9bb811edccdcc760fcb244d6b26afcf5aef1d5e2df00992c9abe5c6bbc7578bb44264ba79eb0713b1d83f1e80840ec1f964842164e397613709b7b0ae70a5),
  (26078481408, 0x2170b2de1684b56f4056a555ab79d8852ac2e165bd4d24e888495a800744428314005ab79696d030ec1f96489bdb0a5aa25570d852d350ab85ab7a90bc510ec1f8f40438760fcb2421c9d05061f8dd),
  (26883787776, 0x50c65d8551b44cdcb26abe9a4788184da93a8633e365eee047d353541b2024a9ef52750c67a2cbddc08fa616a83640495cdea76fecd921a4ad4aa5bf27d4e888494880a975ae202c5329d47b71d8e9d11092b50152eb5c4448a653a8f6f5b1d68187cba138ac9abf3d6bf164d5f2e35fc923e9bba0e9491f4de1874ac9acd65044c760fcb24222b271cbb09bb),
  (30105013248, 0x51f73c654c828fb9ff4a6443b553362948a6f92813c929c64a512ce54e3250c767294df2504b92538c94a769ca9c64a1b74e585c2cb7a9a52d5bd9f22814e292684981e714937a8c0f681f4a359641c524d0c903ce2926f6c81ed03e9466ac81d83f2c91382c9abf3d6bf564d5f2e35fa923e9bba0ea491f4de18750ec1f8f4043c760fcb2421eb271cbb09ba),
  (1923484672, 0x10b8596f535804a7ed97a69bb7f66576d85b591e96dafcedfd9b1fb756cee68de2bcbd1ad35d34d5e8d69bafa8cd9dcd18ad607a35a6ba696ac9c84facaa5a07d28cd594bbcab0aebe85916adf6495b3608ad9eb91785bd27f8c4b9153f915a75e7dc7dde33025b960e4bb9781ed91f86ab27217a08eb593599e90772c9c72ec26f90104c42f7287a67dc681b7),
  (7023758336, 0x499602dd4d624752c8dd6b126580b7535954bfca73b4d49944a590d724ca252c86b126580b7535a29bf6e2ae9c94e84b7ab4e64752c8dd6b67ae084abdf93ebd490aafc9ec9595ed7b24ca252c86bb26580b7535e91d1412edac499602dd4d6cfb1e5077bf27acbe5d1df991d4b2375ad0f826d7d34e47c581cffa728082b1cadec91d1412edaec8ea591bad7a4ca252c86b326580b7535c54b5852d74d499602dd4d74f62f503bbd92651296435e91d4b2375aea01d3dfa17b2474504bb6bd26580b7535f447d8843d8a2bf0dc8e0aa91d3f0ed087aafc338362cc485ee2d9d6fa4441044a899229c3d1e87ab27213eb2aa5938ef97966222c74a2ab7d1765e66e44c88e6878731457de2bd89662440a04c689921894e605beb26af971acc45d2a33d513222e307ccb7d1c11b9d857a8e1d7a9d2bd0eb79a2c42724441044a5ad1765e66e2d69102813196b45d2a33d4b59f63d921a9f1293bc83808a94a4c62d045),
  (11318725632, 0x59c738af4d3342fa316663b886f0a6acd469620fd36df23a9646eb6138ecc5a5ea414e84b61f5fc78031857d22b7e7c4ce50129d47a90e8248ea591bad80d20e9490c16975ae7684dc0432667a69cc8ea591bad88648e606a9df0b7eb4e435391d4b2375b194fd1f8137d96fcf628da16c45600db2ad1f59ec94201a4547afa7201221a1a1b93aa93ee2442113a22126d21e2c9c84facac152f8ec2a8e43b37efe093049d08d6718b9c7fbee9512c999778d1610d030d0a7adb5916b3f051c875bcd16284d58edb72e306b27217a08f249ebaad1cd72c9accf483e964e3976138a94a4c62d046)]

private theorem rows10Batch11_checked :
    checkBatch 9 packed10 11 rows10Batch11 = true := by decide +kernel

private def rows10Batch12 : List (ℕ × ℕ) := [
  (11855596544, 0x10b8596f534c576e67b6708bc108a80cd5e16fd69c86ae910d41c9d5f7afd6e731a642e165bd4d71aad1af666def5fadce635c76feccb11b7af590b378c44e8960c4a87ccd8fef2b31135e5f64521f2c9c84facacda07d28cd5a6b7e7d171ad768186853d6bac8b59f828e93f96b2465669407611b1a759390bd0479ac9accf483e139bf55c51e69a1a5ae70f8),
  (13466209280, 0x6f7f22b6d7e2ce39d366f648ea598c2dba4752cc616de538a5003d462d073c81ac494e84b61f608cbe9cebad2434b0f682d6f3e1eaf28a87ab1bfb08594cc139e114afca97c8b2d51732d81ea56f60c809456542e3b69a2746de3eb37559546489400647538fb294b756083fb485ceadec455cc1f2cf5661328bd8f24547afa72999b1fde5660014805eaaa163a22126d21daa5f21ea509da07d28cd59eb22d5bec9304878e2f9980abef15ec4c78e685bf2e6067c7b24c6ca65916b3f051d875bcd1628592218e137332b27217a08f4489400644d32c9accf483f0f2771fa033294a4c62d048),
  (15076822016, 0x537c9274d353d722a916fe1eca489ab7f4e001a5096b923a9647337591d4b2399bb94e84b7ab4ba4752c8e66ecb83373c44e0470cded6e61c2dfad390d3c4da8a072a6853a8cf0ee0477023db75aeae0cdceff3bcf87ac4a6a7723a9647337891d4b2399bc9f5fa5ebf3c964e3af406dee21b8811ad372ad395bd611d12c18950e8e9a91e4288c910c709ba2438b3d89e22b2c9c84facad53c13cbce8d4143bb0b122649d08d6718b1d36dbd0d11d22208546620b26af971ad71f185ab9d08875bcd1628615306cabc2d4a983654c19549ebaad1cd6ac9accf483ed64e3976138894a4c62d049),
  (26082675712, 0x216fd69c86a0f618986bb5085c2cb7a9af42dfad390d50e88849b486cb27213eb2bc4ea850c955e1ae9741f3108e9b6de86884d030d0a7ade59390bd048124f5d568e6a164d667a42069d0505c5903),
  (26351111168, 0x6e92ffbc57970c9314e52bbc1c5cf90954dd417e74ac071d98b4bd416953db52f4e14e29497b86d3b2a968d6a0ee047b6eb5e29eb00aa6f53104523724b56a552c883e6715015a5c8438eccf50e3d1d11093690e564e427d6576d03e9466adc4878e2f99839c781fbd5129a061a14f5be9407611b1ac59390bd0480a4f5d568e6a964d667a4208b271cbb09c9),
  (30109207552, 0x537c9274d2d29be4a04efc1fb8e2d4b394a714a0cda5a74db5bbbd3c1202bb1be9894e29497b7e047ef6f62a630b8596f535f3f6e54a0e72a43fdd0eec316b839ab73da715015a5c543a6a4790a221c524d23115164e427d657ad03e9466add4878e2f99861d36dbd0d111a061a14f5ba9407611b1a959390bd0482a4f5d568e6a564d667a420ab271cbb09c8),
  (18893638656, 0x10b8596f53670281c3996c10fb3aaf4b450d6ba84cec2868ec9e01e141b21ab3fefb126769933450110e3533b04b81e945556f195fe239afb2bb82d6acc8cd73acc4b8649757d4d6c5066c7f7959902c87ebe3ac8d703d4bd27f8b5691113bfc620c1af759027642dc99141ca54faf960cabed529b12758ed716b4ef2c9acd65049d57e8790f3caafbc445b1e5),
  (18094623744, 0xcab5340653c7fac13409b9c2e165bd4dcd4091722d6989d93014ab4c502435df5ae28122e490d313b2602b0698a0486bcc35c0c1c6bf3d983b486a216c493a99ef353da9d4d03e8a1f4d4b9d4450fa7533dea07b53a9a07ec43e9a973a9621f64baa2f2d89b3608b4a6c4d9b0456cf628b1dae0921ab58ed70400d58e164fa4039157e877ef3ceafbc445f9e7)]

private theorem rows10Batch12_checked :
    checkBatch 9 packed10 11 rows10Batch12 = true := by decide +kernel

private def rows10Batch13 : List (ℕ × ℕ) := [
  (19705236480, 0xb821b844d031f12f7d85b00153f9df3411903c7e749eccbe612e6503044392bb6970490efebf4b830fb2737a08088ec69660425b67eb95b03a9b0dc26c1d24d2b85e7a6ed666439ac43fbfae3ddf5a3db9af4efad53ea944d878cd8fed64b2271182f1a162389d42150c1d3b218352878b1dae0921aa549f711d8f22b22de21a6a964d667a4242afbc429d9e4),
  (21852720128, 0xb866858cce2089db6786760153fe442ce99630d8d49c50b8596f53746087ffd5e61859be265f3b191d7cb63986bf4b821853b0a9f555bd9d3a9b0dc26c312f392ba17a4979c924cbd9681f4a35986ab3bdc842f65c88f55e4616b738b390be07295351598633608b4a6c357e9700527c0b1dae0921a9549f56bf8d8aa757417e6a557e85143362b271cbb09e1),
  (23731768320, 0xcab5340654f296d63f27292d839a45153c3d163e5f9e4b738b77c50f152c4b58e7907a2c7ce33c96e716eefa1e2a5896bacf2932c05ba9bd3a9b0dc26c0559dee4337e66dad28d8c124d9dfb43df9ab3bdc842fccdb5a51c38249b3bf67ebf36231bfe8d8cb3608b4a6c09a061a14f632af256f161a65792b7820d32a7572a2677564d667a4244afbc429d9dd),
  (15078951936, 0x718df0405d34bcc68a272c25c3f5391960b8f1e1e2c4ea2f4b0ea6595637eb7972c28ce2f347964ba051714c4eabe671356582fd88606ae9b11571240d71527d7d2169eca58057d33b4b87ea74697aa60de8dcd3d2f31a280a5eca9c9e04b3b5916b49fda7ac9c77aa0d3da07d487a6b8a93ea9aa22454c1b2a611224553f95cafd645acfb8448b271cbb0a24),
  (1894648832, 0x2afb52b46e1d9ff3f43a688b1db01c225458ed5db912a2c9c848027f564e397613fa5909fe5304f),
  (2968390656, 0x1dc08fa6a70b232011f537b577050cc1bfaa60d4040dfd64e426c8678ca9cb321343125629dba6433fe7e874d0c4eb5f572990b60a2374d3357e1b9034fdac9c848027ed64e397613fcc31f68bd3de),
  (9410841600, 0x121ce3f0795164e426c8680b271dea834067fcfd0e9a32c9c85d1a7e964e42401402b271cbb0a01),
  (15047986176, 0xe19233d1b87622ae2481bfb1156cbf0dfc4da836f1c4a26d45034e2567fcfd0e9bf89b506df58944da8a072c4acff9fa18b7f77023e9a9c3b11571240d1d527da0496829d6112cbcd54eb0a3c3e6aaa4fb405cd053ac225859aa9d61477ecd5593909b21a0ac9c77aa0d059ff3f43a68ea93ebb3e203549f5d96101a3e3c2e0a9a564e42401406b271cbb0a03)]

private theorem rows10Batch13_checked :
    checkBatch 9 packed10 11 rows10Batch13 = true := by decide +kernel

private def rows10Batch14 : List (ℕ × ℕ) := [
  (3517844480, 0x3dfd6c1977499ff3d48d664b1db059ba5a0e6f801652a2c9c85e824cd645a432144eb26b0e8984f),
  (13449956352, 0xe1923b8db8470c91c04dc228e13a3e38b0e3b2d3cbba4974d9eeb65e4ba6cdb3b2f3113bb15d8a5dc08d739708ee046818b842e3c9d7dae931157307cccd5306d53f6a6a9836397b533e3d9550aa1a444150cb8592220c101c2ccff9ea46b33652c0d485b5ac8b4d220d4d645a5b006a6a98357a822959390bd049b243132960b012189b0d0580b22d2190a29),
  (1909234688, 0x2b33f8c00e1959a03ac14a6b22d215aa59),
  (1898055744, 0x42e165bd4e4e12deed4973d0b8596f53ad85bf5c7c1d6c99602dd4e42170b2dea74d0b8596f53b985b01aa01cb8759524bee9612deed49781094a14efba284b7bb525c942d9c4cf4ece12deed4975926512d7839185bf5c7c1d342e0a2724e5e16fd71f07721d50b0a0ba584b634bc5d1425a2629ef0212d1314f7250b7babcc3b3932c05ba9c8c25a2629eeb2170513927530b6035403a978bf6df24ce42d901844e6de2fdb7c9330f177fde799884a6f2e05d23c5fb6f925c5e2effbcf2e2388df4181691d8d843a0ab95b8c0c6e5a0765640682c6ee03cd68bc31d9cc6160a8964004bf4240adb84d672d03b1d65cf1631d8b9bd18a8bb7d845baf0cb1d6f536120f2fc4a6094d2b730823cb295beaa9ae5956bc824374823b2e2d6015e1d9df4c38af3c5fb6f92520767932b028eb8de3f4b8ad5c6841bf456a513a37681692873eb4a0b492d280bd87d3b6792c583da5149794416128c034960b079a85c94816),
  (3777103936, 0x932c05ba9c9c99602dd4e50075bcd1e33003ae9657173932896bc1cbc99602dd4e764ca25af072803b4c4b9198932c05ba9cb80ef149445ce4ca25af073a0444fc3c19c932c05ba9cc49944b5e0e61302d696833b26580b7539a932896bc1cd247b78e34f224cb016ea73726580b753a0932896bc1d0499602dd4e564cb016ea72d0b8596f53b085bf5c7c1d8499602dd4e7a170b2dea7510b8596f53bb932896bc1cc8969dbb883c5ad6926df5289be0ed84a7d932c05ba9cfb45027e4ca4e4cb016ea74326512d783a285bf5c7c1d4499602dd4e6616fd71f077625ae4cdf0f14dfe32a5d3eb5ab6d732a524ca25af073ed14e5be7293932c05ba9d149944b5e0e8537f8ce1b5109be0ef73a884d8ce7a1130a6f96f8509d936c7ef3b50e9b488003a87932c05ba9ce499602dd4e8e4ca25af074726580b753a42b4ed3b684995a243c2c24cea0a5aa412ce9d84655b8f2b505a4c84595a9e4b0c22ce70f569d0fc3b1b08741581cb09cc78b38ecac80d0595dc079ad17883b398c2c1542c80097e8490e54dfca859c763acb9e2ca3b1737a315476fb08b75e2163adea6c248f78e2c2029a98f26eb40ba4c72597385d2605ad2d0530b16011012be58c4a2a495f3b6792c584a8ecf2656052cb20640521145909fe5308a49212484829a513a376816d2873eb4a0b675052d5207d4a28286f83e25149794416528c034960b294a4c62d052),
  (1902250048, 0x10b8596f53d485c273945ea42e165bd4f9a170b2dea7b70b8596f53ed85c273945f6c2e165bd4f89dbbd9ac47b4eddaaebb3da85b3899e9efbb7d845bae4c763acb9e3023b1e15a018176fb08b75e28759bdb0aea03ad0acb7750edd78db6b961d9716b00c80ecefa61c5bc767932b02de76b13e7b084681f5bc99c69db3c962c224eda10a4811276d76321081),
  (7539394624, 0x499602dd4f524cb016ea7ab26580b753d88310902d1f948e88e868f6a4cb016ea7ad23a23a1a3d8932c05ba9ec87a3b1a7f1ec4dbde1e56088cd1302042e25cbabc196905da973890b4343efcf385a37a83792ab5932c05ba9ebc8e88e868f51d13bcba4828d31b4fb841491d11d0d1eb0c2d9de7f26cd23ffe2255e23deb6f847b91d11d0d1ec8d7794459082474474347aa60ffec492af1458e45ea4dc99602dd4f6a170b2dea7e4205bbaa242023166da95691fd180d5b0b977a3c8babd2323d92912b51c3e166b0c69b86b954e6c5d69df3f074eac65b48eba11c3f9d010be0e233d8a4654763610e835eeb54da0ab983b1713544d8b2b3f442aea871074e93312edf6116eb981d8eb2e78c68ec7856806256a8cba41754ee042f173a7307ff6249441a47ffc44a20765c5ac032a3b3be98717c1d9e4cac0bb1d06502a2248e83b5b8f10e76b13e7b08744ec312bc589db3c962c248eda10a4811874285c3b88c),
  (13981845568, 0x499602dd4f6ca1da44423fc1854385fbd80c2a74185ec499602dd4f7cd769b053584cb152cabc00932badd45ee0803a0b6b201a627d1355ed26575ba8bdd1aee180e5553a274d7f3115706770a456326575ba8be035db1be5d61499602dd4f719628f9d9800200d236a480932c05ba9eeb4c5a9f0ebd86bbb1f74554e89de5d2445932c05ba9f02e0d45f76ac6170b2dea7b50b84e728bda6991cf5856dc99602dd4f7a170b2dea7e90b84e728bf4770090f59f12e0ced1acad5706a27ff56b26580b753e11c3e166b0b60ec745ec46b43569ec717469a7c73c01731d96efa10d88e22496c85ac763610e835a1ab655d1ba31d953833cd8a69fa0c3c5cc71150a8d2d6edf6116eb9b1d8eb2e78c70ec78568063934cc3304322ee042f173a97700601e5d4bb75e36dae70765c5ac032e3b3be98717e1d9e4cac0bf1d07138ba1fce83b5b8f0fe76b13e7b088681f5bc99c71db3c962c24ceda10a4812676d76321083)]

private theorem rows10Batch14_checked :
    checkBatch 9 packed10 11 rows10Batch14 = true := by decide +kernel

private def rows10Batch15 : List (ℕ × ℕ) := [
  (20424296512, 0x499602dd4f9a4cb016ea7cf26580b753e9932badd45f4c98e61ef4f9a4cb016ea7d126580b753ea932badd45f5c99602dd4fb03d2d00b6b6695ca66ab5a3931cc3de9f40686281f32964c730f7a7d52638d7f0beb932badd45f4499602dd4fae4caeb7517d526575ba8bec4ae5e31fed187a5f7fbf6ce4c71afe17d01a17410c4a5931cc3de9f5c98e35fc2fa8bcad637a9365e58c11e49b729546a9a9085d89bcc2b6c7c8c60d58dc3e479003c6e59ee8907f48179b6521d26cbcdf47d0936178893d6adb1c3e166b0d29b810f22e791d69df3f0774cce750c2bc21c3f9d010d11b8e68c36790dc0719c63c8eb4d9a5f3ba1c3de593cd133397c56cf08dc71e6ca3c877aa892a19c45c6981fce2a2e3a3f74715dbec22dd79095cbc63fd944ae53355aca1df05afd0670765c5ac03248bc296c19c545e1fb2f8e29d06502a2268e82d03471348e90601707e3bd914dcd209db3c962c238eda10a4811c8ebe25ab07e),
  (22571780160, 0x499602dd4fb4a7d025413e926580b753ee0c2a74185f4c98e61ef4fb46585782d63d26580b753ef932c05ba9f9c99602dd4fd5a664d584b5c539e116acb91974705e58f0818e4da368a4c730f7a7df263987bd3f35c2bb4e1e01c99602dd4fc06589ba7a8fe05a40ce1ac3932c05ba9f886266504b24570ebdaf78062015c1a55c3931cc3de9f80cbca8b451fe4cb016ea7e405889655c200450a3b5637499602dd4fd081e9d25b402207a3e5a2ac1031cba7ecf498e61ef4fc80b4e341b841263987bd3f41c3e166b0cd0e19b929e69835624acf78297a00536bc9399aa2b0cd10e215a17e698763610e835ceb4d4c413b41d953833cd932b3f442aef47673185835cedf6116eb9a1d8eb2e78c60ec785680621dbec22dd796ee042f173aa0d58ea9a1dabb75e36dae68765c5ac032c3b3be98718c1d9e4cac0c41d06502a2260e82c3ffc12e76b13e7b086681f5bc99c79db3c962c250eda10a4811e76d76321086),
  (1900185664, 0x10b8596f541985a01da360d019abde444b83a9049d98a509ba50db4290d1b44a5208426e9436d04c346e722d8ab0974f52cc010e94ec551e842c4937770be16af53188041d6e848c44a858926eee0b875bcd1630321e8c25673e6d69de84ca1e84a383e1e0594c8abf1a7b0aba406223e41b7600d5aa777023e9aa57875051bbea6d64581b7e75a58db4dc798a0daf494814bbb5e9dd9b2c0adf295f6308b27213f43af0eb79a2c54135a7a60525c0b2129d0d2dc58c552711713b68429208393f4be78c388ed513ee22ae74c5ee9a1523b6792de4a31631549c452128bed4fd0c694a4c62d062),
  (3510798400, 0x499602dd4ffe170b2dea81e1b3154f3c53932c05baa00499602dd501616249bbb80f0b403b46c0c932c05baa00a60421a0e7d836af692689726580b75402932c05baa03499602dd500d23ec41d1b3726580b7540985c2cb7aa0dc2d00ed1b0713c83f80741e25a81eb793584dd286da10868da2529074f95cc2a77babc1d1aab2b4932c05baa03a3af89c3af6216249bbb8604ba6fb992c74f09fe1e174c99602dd50113621c3c84db26580b7540a0d1b44a5155c99602dd5020a6455c0943d26580b7540b2b3c1949cc71d411f6b8434ad4c66a52eab0a489c63b44c4c938a470162d2247849436ec01ab546ee047d354b10ea0a377d4eac8b036fcec0b1b69b8f31a1b5e929028b4a0a473c65815be52bec5ed64e427e875c1d6f3458a8468a0a7ab5400d4bf49cae8d6d6427a54f676d0852410a2985d1814b624a31cdf01a0ed513ee22b056f94afb1523b6792de4a51d91cb63452531324e2915894a4c62d064),
  (5121411136, 0x24abf3992b185a01da36103aa1ca01b1fdd6abafea89d09ba50db42d1e1391869f7c26e9436d055dd92b14f7d50974f52cc031c0195939f242c4937770ae16af5318800324a914347c858926eee0a34eaaaa14fe03ade68b17a2dd2c136ebd884a383e1e054325af69cf4075efdaec3e61b7600d5aa677023e9aa59075051bbea51a868048979258db4dc79830daf49481503b5e9dd9b2d0adf295f630ad3aaaa853cc0eb79a2c5439d9173014438b2129d0d2ee58c5527117369d555429d707f400fca6b0ed513ee22a074c5ee9a1552c84a7434a79631549c453128bed4fd0ce94a4c62d065),
  (5926717504, 0x499602dd503e4cb016ea8202a6c7f15bdd5997479e9fac99602dd504c4957e79555d26580b75411932c05baa09499602dd505012a04eaa8e0b35cb6a83f5932c05baa0ab44c608d50ee4cb016ea82f26580b7541885c2cb7aa0f42d00ed1b08849a3becc55c322b8539c7d84dd286da17498a878310424cb016ea82c096e852747084ba7a96602498a8783105616249bbb845262a1e0c40f19254888e3ec98a87831045dddf49f4971262a1e0c4141545d8ccdeec251c1f0f0124c543c18827262a1e0c4173b0be5a308795af0baa462563fbcca87661e810ad73a9285bc8e90d30f6efc00445036614a4e544d027ae84caf0ea0a377d442c8b036fceccb1b69b8f2f21b5e92902a276bd3bb365a95be52bec6256c166640b321d6f3458a883b22e602887964253a1a5e43d4ed4ed752eeefa4fa4b01ef8b599c8a250a722801a4b1b69b8f2a274c5ee9a1562c84a7434a89631549c453528bed4fd0d25c03785f928),
  (7537330240, 0x932c05baa0cc99602dd50687efcd03256326580b75420932c05baa12c99602dd50a24cb016ea83726580b7541d932c05baa10aaed0fa992a24cb016ea85224abf5b9ad0932c05baa11499602dd509a4cb016ea85606e62feade855f50d43654499602dd50b64cb016ea84f26580b7542f932c05baa18c99602dd50724cb016ea83c24cb01964921fd5f0bf158c99602dd50aa4c543c188381eec06e54b893150f0620d2561df7152ec49596e34925262a1e0c41993150f06215498a8783108123ec41d1b43262a1e0c428932c05baa0fc99602dd508c49a3c2aa5a126580b7542c932c05baa12498a878310764cb016ea85c07047a66de8932c05baa18498a878310b616249bbb847262a1e0c41b93150f06216498a87831089a2cdbcb9c87262a1e0c42b93150f06210c98a878310c24c543c18853262a1e0c42f2b5e6f3ac501d85f2d18440ad785d522fe5a0c3085a932c441b0f8bb1cd486bfe3f0b1a8df9513e5678329397e3a823ed708915a98cd4a5f96149138c76a56f26cfe0a039c37dd788a86dd80356a3da04f5d099621d4146efa8c2d1cd4f55499636d371e5f03747dc7d51e94148e78cb52b7ca57d8bfa561df7152d03ade68b15187645cc051102c84a7434be1631549c45d8eda10a482165909fe5309f4a14e45003524a31cdf01acb1b69b8f2a856f94afb1562c84a7434aa1d91cb63453928bed4fd0d494a4c62d066),
  (18006313024, 0x10b8596f542585a01da36140752093b31361374a1b686309ba50db41884ba7a96604c2c4937770a03add091889a1d6f3458c0d84a383e1e0486dd80356a94b1e4d3fe9641d4146efa922c6da6e3cc006e8fb8faa95daf4eecd96cb27213f43b70eb79a2c549164253a1a600eda10a4821876a89f7114f3a62f74d0ad9db3c96f253cb18aa4e22b294a4c62d06c)]

private theorem rows10Batch15_checked :
    checkBatch 9 packed10 11 rows10Batch15 = true := by decide +kernel

private def rows10Batch16 : List (ℕ × ℕ) := [
  (19616925760, 0x10b403b46c0585c2cb7aa0906cc553cf1424cb016ea8650b124dddc0585a01da3606a4900a0f367036af69268a10b124dddc32478167e36d2c2e165bd509a1680768d8541d4824ecc4f84dd286da1385e1f90290ee12e9ea5980d0b124dddc2a0eb74246227c25d3d4b303a128e0f8780c567832939863a823ed708995a98cd4a6196149138c77058b4891e1270dbb006ad4f963c9a7fd2cc3a828ddf52c3555e5803a00dd1f71f54fa505239e32d964e427e876c1d6f3458a961a88a75d5d01b7da46f83952518e6f80da98de7ddb9622b7ca57d8ada633c066a588ec8e5b1a2b470f0c0dd060),
  (2709686336, 0x1123963d5aa787a2b173953c48e58f56a9a1e8ac5ce54d123963d5aa5891cb1ead5243d158b9ca962472c7ab547123963d5a9c891cb1ead4ec48e58f56a6a2472c7ab533123963d5a9b891cb1ead50c48e58f56a8a2472c7ab53f123963d5a9e891cb1ead50448e58f56a611d7aebc6b25123963d5a93891cb1ead4a448e58f56a5a2472c7ab52b123963d5a97891cb1ead48448e58f56a4a2472c7ab5230f4562e72a387a2b17395143d158b9ca861e8ac5ce5410f4562e729e87a2b17394fc3d158b9ca761e8ac5ce5390f4562e729b87a2b17394cc3d158b9ca6a1e8ac5ce5310f4562e729787a2b17394ac3d158b9ca5a1e8ac5ce5290f4562e72934a5263146c943d158b9ca461e8ac5ce5250f4562e7290891cb1ead47c3d158b9ca3e2472c7ab51d123963d5a8d87a2b173947448e58f56a3137c1d8424c491ede32a4b3891cb1ead44448e58f56a2a2472c7ab513123963d5a8b891cb1ead42c48e58f56a1e2472c7ab50d0f4562e728c87a2b173945c3d158b9ca261e8ac5ce5150f4562e728846044f5c659a57e1061098a1e8ac5ce50d0f4562e728787a2b173942c48e58f56a122472c7ab5070f4562e7284891cb1ead40448e58f56a0a2472c7ab5030f4562e728187a2b17394143d158b9ca022472c7ab4fe5f69ded901a3bcd5c4480e9f5e9fafc0b936be46452c0703b16428b036d455f60619c3fcb2a01a8e89da5d60e477953a4d82e403b5da5c0e9a946db002c13c9f6a522c05fa64b5e8722fa553e60351da07b0a830d3858ef840607af2346d14e278b37dd85d97fca0618590ac59510f2a6921c249488c231d411a45da1b0b97ee538fae5ddfb118418420fb1533a4d2f460b20ecd6ed6c9f916ecbe131727420807c94b3b6792de4af9b7da4eb457cdc767b9a29694525e510b9475ebaef43825180703422929498c5a0e0980fd1128134d81e900809a55a028040513c86b9f7028945050df15c45bc374e0ae23af5d77a15d23ec41da0aa94a4c62d057),
  (1904379968, 0x10b8596f545f85c2cb7aa4615ab3feef16e12a1e5d98a50950f2eccaa84a87976624c2543cbb30fa12a1e5d99170950f2ecc831d7a710610d42e0a27251a0a776bbdd8cc1d6e848c45c29de5ec3e31c2537970314ca64519467d01a373ad8aca84a6f2e06200e00fc01c87470093fb043856783455aa71d995717948b40f8262363475e9c418384590012fd0f885c2cb7aa19959ed0606a7528c02cd1750b27213f43ba1d9addad94095745541a6f8ed9e4b7931ebbd18edd1902c8190148762e3420f743ad289d1bb417c92ac5c179673b6792de4aea514979442d128c0381a11294a4c62d06e),
  (2978121792, 0x499602dd50d6170b2dea8a90b8596f5484932c05baa1b499602dd50e6170b2dea8c10b8596f548d84a8797662da6c0f578e4ba12a1e5d994d0950f2ecc46932c05baa1d42543cbb322612a1e5d990126580b7543e85c2cb7aa3bc2e0a27251064cb016ea86e9816b4e5a3785c144e4a2b14eed69ab1c64cb016ea876cd0302dcc6f932c05baa1e329606a54fb2170513928d4cd066ff54594f032037968c99602dd50e136b8d3a855d26580b7543f0d1b9c8b566499602dd50f47007dc8a43d26580b754403a22c2350e50e2c6fb9ca9c76655c5e52ad03e0988d8e1d7a71060e2164004bf43ecada932373a274aa9b363a93a23e7258e3a626495fe660750949173c90b8596f54342b3da0c0d512518059a2e9964e427e87723b35bb5b2836b4f4ceb54114c0d968ae9137cb78414f86dd7fae196b36f2da764742513a37682fd2438492912692ac5c179684a28286f8af2514979442d5368f98a915a94a4c62d06f),
  (3783428160, 0x42e165bd50d6170b2dea8950b8596f547a932c05baa21499602dd5112170b2dea8b926580b75441932c05baa21c99602dd511617051392896916c1ce55aa776be24fd8f068d8f3b8bb64cb016ea88f26580b7544885c2cb7aa3142e165bd523e12a1e5d98b00a79327a20f84a8797664e868cdf780c464cb016ea88c0722eac8d2c778de073580499602dd5126170513928d656aead4ec790d5fefa623215ac0339f16536b8d40b5a0eed03707b040d1b4586171bbb5f127eb31dda06e0f5c4eed03707aca2b3bc1638831d2697a3065d5fe20308782567a8ff30f64c4c92d88cd93eb6062837871637dce5463b32ae2f297681f04c46c789365b3f83cd3021027b22ced5c8e994331c5a6609947a518059a2e9d64e427e877658b008b22845cd7289052fa6c4baf36a056d7fa056504b5e4124d2754d81e84ed3fa4870918c1e1289d1bb4180749a5e8c1674c5bae088a52514979442d931324b6228c9816af410b4),
  (5125605440, 0x499602dd512a170b2dea8aa065c9d633ea6683080463e499602dd5134bf5c4e325690b8596f54906683072363ec99602dd513a12a1e5d99485b72bcc7a0f26648a9f097245b332a36c612a1e5d98ff26580b754522d51a172574c99602dd512d9a0d7faaa508f280082dc135dd5a0b238499602dd51324cb016ea89e53bcba03c99932c05baa28245b3313afe897146b52bd050b8f35ec2c192548a1a4c94ef2f61f24a4cb016ea8a21a373ad8bf8266cf0275681347a29baab89fa81afd26b26580b754533a22c2350e4959e0d156a9876655c5e532d03e0988d931ef10a514be964004bf43f4ada9323739e74aa9b363ab3a23e7258e2a45b3313aec4750949173ca7acc25a9a8a2b3da0c0d4c2df9036d32d164e427e8778bf20e0bbcb302c6e299d47164253a1a64c2ee18f4b5425304b3719882e008f17488a513a37683112438492912292ac5c179643b6792de4b11adb7807654c7bc429452aa94a4c62d071),
  (5930911808, 0x499602dd51524cb016ea8ab0b8596f547b932c05baa2bc99602dd51681329a72b5a326580b7545666835f09a383d33a8e251ed785c823e8e0a93b7708c87894e042ba2b868dbb2eab46253810ae8a9129c085745585c2cb7aa31c2e165bd52499a0b805187100b33979c7d84a8797664dc99602dd51624cb016ea8b70950f2ecc8684a8797663ec4a70215d16e170513928d926580b7545919254888e4314ef1bda71b1e99d471292500b33979c9b894e042ba2cc253797030e2253810ae8b0f4cea3894632b3bc1638829d2697a306555fe203087806b6de04f19555418cbb1e013ed3afe841471637dce5443b32ae2f29b681f04c46ca112f40f9a650b20025fa1fced5c8e994342b3da0c0d46093477d98a2171de8205b283b35bb5b2882c6252334e6164253a1a651781f529686831e79a822a21301824b14da4870918c1dd289d1bb418a7b3d99350ba3b6792de4b1a514979442e8bf2e0bfd2c67cbb07b10c5),
  (7004653632, 0x932c05baa2fc99602dd518089b7653256926580b75467932c05baa36c99602dd51d24cb016ea8c259d5409daf6932c05baa34499602dd51ba4cb016ea8eb26580b75464932c05baa35499602dd51c1184b0f6285a9bfdc2b25e8549dbaa365023a9b3b750b64cb016ea8e526580b754769211b3b663ac99602dd518a4cb016ea8c726580b75469932c05baa37c908d9db31b64cb016ea8cb0b8596f54939211b3b6631919fcb152ad212a1e5d99272423676cc629211b3b66304908d9db31a64846ced98cf2423676cc5f932c05baa33499602dd51ae4cb016ea8e2a74b1217ca0932c05baa364908d9db31c64846ced98e126580b754739211b3b66394908d9db31b8fc31718d8492423676cc669211b3b66324908d9db31b1366e8307bd05bbd4182af69211b3b6635c908d9db31aa4846ced98c32423676cc682b3bc1638801d13b4c722a0ada931d432a5f697b05a942b3d47f987795743c67c714e7e6380513e38b89d159c71c58df7394e8eccab8bca75a07c1311b2a3af4e20c1c72c80097e88015b52646e73524dfacc37527447ce4b1c048b63f185cd1557a93867159dddb83186638b4cc1328c4a300b345d49867762f8a50766b76b651858c4a4669cd2c84a7434ca8ebdfbce0700b20640521de7692b9010a8490e12318392513a376831924384929116749a5e8c1653b6792de4b2a514979442ed28c0381a11694a4c62d072)]

private theorem rows10Batch16_checked :
    checkBatch 9 packed10 11 rows10Batch16 = true := by decide +kernel

private def rows10Batch17 : List (ℕ × ℕ) := [
  (9420572736, 0x499602dd51ea4cb016ea8f63eb3d545a22932c05baa3e499602dd51fa170b2dea8cf0b8596f5495932c05baa3ec99602dd51fe12a1e5d99504cdd766e300932c05baa400f7d36e7ac2a4cb016ea90526580b7548385c2cb7aa3c49953f9251e99a0c2011a528f2072eadc5932a7f24a3d94eed69ab2724cb016ea9032654fe4947c932a7f24a3f245b07208fee170513928ce53bb5deec940eb7424622ec9953f9251f64ca9fc928fe1a368b0c3f9267166bd98049953f9252007007e00e4612654fe494831c5c4e8ace48e2c6fb9ca9876655c5e526d03e0988d901ef162354cc964004bf43e8ada932373a074aa9b363aa1c5dd520ce4a56a33f22f30750949173ccf0ac2f0ad951c5a660995334c32464b66564e427e877a3b35bb5b2937765c7996c79db3c96f26447bca1c97332590320290fa1f1bba05d232513a37683052438492912892ac5c17966599c8b265e22514979443047c6ee81748494a4c62d073),
  (10225879104, 0x499602dd521078030cc67d423e160c5a22932c05baa42c99602dd5222170b2dea8bb2654fe4948466835f09a4d3bb2e3e5770c780aadb47d4916c1ce55b777698e96edf49953f9252164ca9fc9291126580b7548a85c2cb7aa34c2e165bd525a4cb016ea90cfab75181db184a879766500f061f69f4b24cb016ea91326580b7548703c8b61ad85499602dd522e170513928d2cd066ff549f77698e96eda49953f925219f5657b7fb62eecb8f95db31e0dc569e9649953f925225dd971f2bb4f2654fe4948b2b3bc1638821d2697a306595fe20308784567a8ff31044ad467fd1e707ffcfb9c93471637dce5423b32ae2f294681f04c46c8974d528c8f003f6460cb3a63caaff6ed951c5a6609950b48bd3f196516bc0586eb8c3b35bb5b2947765c7caed334416e0b9638ba6f28267801fb47a469d3687f154b2c6a4870918c1e5289d1bb41847826e34ea434adbf5951e22514979443092b519ff47863dcca1f3244),
  (11299620928, 0x932c05baa46499602dd52364cb016ea92126580b75495932c05baa4bc99602dd52864cb016ea91d26580b75491932a7f24a46499602dd52624cb016ea9441ec691925b4932a7f24a46c99602dd52692ac6d004b452654fe4949048b60d91adc499602dd52964ca9fc9292f2654fe494a1932c05baa54c99602dd523e4cb016ea92526580b75496932c05baa4cc99602dd528e4cb016ea9268079c6602f7932c05baa4dc99602dd529040d904c0bcf26580b7549d932c05baa53499602dd52824cb016ea95126580b754aa932c05baa4a49953f92523e4cb016ea93895636833db9932a7f24a49499602dd527a4cb016ea94f2654fe49499932a7f24a51c99602dd52ae4ca9fc9292726580b7549f599bcba5347c9953f92526e4ca9fc929483df2e986dae932a7f24a4ec9953f92529a4cb016ea9592654fe494aa2b3bc16387f9d13b4c722a8ada931d432caff101843be2b3d47f987f9cd4906ae760b15cb58a14638b89d159c61c58df7394e0eccab8bca61a07c1311b243af4e20c1c52c80097e87e15b52646e738e658b3ee76a38bbaa419c648b60e411de1555c5d26750b640a236b2a38b4cc1329c4a300b345d52558da00964c766b76b6530911fe1419d23b6792de4c90ebdfbce0714b20640521f87692b9010a9490e123183aa513a376830d2438492911e749a5e8c1664a28286f8b025149794430d28c0381a11a94a4c62d074),
  (18010507328, 0x10b8596f544285c2cb7aa2bc2e165bd52164cb016ea95b0b8596f546d85c2cb7aa4bc2543cbb313612a1e5d99470950f2ecc3984a8797663f3c31e0e3aba5e18da7845da8f2072eadc07863c1c7568956acba8d13de18da7846490b8289c94720eb7424622f425379703142129bcb81878240b43139032b3c1a2ad528eccab8bca79a07c1311b2c590012fd1015d45d5abd322e1d293a6a1d70e52b115249aa7669619e5c3a50b2d45159ed0606a5964e427e877e58b008b22893b6792de4c99640c80a43c9289d1bb418e9aa7669614f49562e0bcb11db3c96f258528a4bca217894a4c62d076),
  (18815813696, 0x10b8596f543681557c8463e42e165bd51f24cb016ea95d02aaf908c9981557c84637bd376fae51f1e950cfaf932f4a867d7c7c7a6edf5ca1b42e165bd51be170b2dea93300ababe1c7c84a8797664cc02aeaf870da12a1e5d98f90b8289c94738055d5f0e4cbd376fae5266015757c38de3eddb7939021205a189d50329606a5565c64b43eff5405027844d9021c58df739500eccab8bca81a07c1311b2e590012fd1021f6eabd3945159ed0606a298f809106b2e58b008b228a130549171500c761fd48a8116ebfe4c190944e8dda0c849562e0bcb0a5141437c58516f0e4402c28b8531618c8),
  (35190376512, 0x10b8596f544485c2cb7aa2d42e165bd5222170b2dea95d0b8596f547485c2cb7aa5095ab3feef16a12a1e5d99430950f2ecc4484a8797664415dd3e7051de1705139288e548924a34372b6ef301a2a14eed69ab0dca7e421ca86d0b8289c94762b5756a763b95ac0339f152129bcb8188e7445846a1c82b3c1a2ad520eccab8bca91a07c1311b303af4e20c1c80457654387a9d2aa6cd8e98e88f9c9638894601baeba52bba7ce0a1a159ed0606a54e8f9610d74c58b008b229504445ac0c7a9d91cb418711289d1bb4192921c249489049562e0bcb1a5141437c58d28a4bca217a94601c0d090),
  (19879069760, 0x20bf4be1898702aaf746cc278d69f29261c0d605956cec11c88ef78b61787e40a4160bc449eb62d875ba1231118766b538e80805519538446652bb5645c8340fade4ce495a7e7721360b8204587392),
  (1908574272, 0x2170b2dea9cc1d6e848c4cf0eb79a2c6603b74e0a812fc3add09188c41d6f3458c1c0eb79a2c5eb8ecd6ed6caa4b18948cd3f858c5543321c681f5bc99ca1db3c96f25b4eda10a481d676d7632109e)]

private theorem rows10Batch17_checked :
    checkBatch 9 packed10 11 rows10Batch17 = true := by decide +kernel

private def rows10Batch18 : List (ℕ × ℕ) := [
  (2982316096, 0x106284c754c08314263aa63340fae5555e5667b54e369eb32f3f0533f599747a0da6a86796d3cd7492787a5c978252df7c75760d1b44a5194bad575fd50d4adb5b1ae82e03ae9688a1f4c4c92d88f9875ba123118c3ade68b183c945f669c3d469d5a45c9660c928f52b02c640c863688073f9fa311ab681f5bc99c99db3c96f25c536b8c80e31e6de5b4ec8e2),
  (5129799744, 0x23ddf1e234d85c2cb7aa6b80ed312e5366170b2dea9bc1d6e82ca4f70d1b9c8b67f851f7b6917f95276e6a69981a373ad8cfe76e9c15025f3ad575fd5128adb5b1ae830065c9d633eb579c5f2f9f2075ba12311bc075bcd1e924ca135b61c140eb79a2c55716312919a801a755550a90858db4dc79aa2ce39d388cc1db3c96f26016bc8470e7725b6acd8e9ac),
  (5935106112, 0x950278232e7700b804a64b341af84d359785c823e9acedd68fcc51a0d1b1e7719742e165bd53a1bc311aa2978f4cea3894e876e9c15025e0e1619d46f699fb6c68a7da2a6c7ee8bda5997479e9f6bb75a3f3118c710e090e84609b3313aaaf0eb79a2c55796312919a809b9ced0428c673f31c028a166c809299d41db3c96f2605785c34327505f9705fe981),
  (9424767040, 0xb717586dcdb61f9600ca5eadc3f2b573680cbbf9e6982cd0671b74da652a2ece678c2e165bd53ad9a0cdfea9b61d6f3458cc176e9c15025ebad575fd51e8adb5b1ae8283eb18b64a20579c5f2f9e8875ba12311a40cbbf9e656250b71ec5c140eb79a2c558b4eb028431e8b18aa86644058db4dc79ac2ce3f51c8b99db3c96f25cceda10a481f23de2c46f1ac),
  (9961637952, 0x10b8596f54d501d74b4459503e7b64252f00cbbfa499f25537f4e8b755f8bf9ce67ec2e165bd53b1b059cab466cca545bdacc226972a8899d0e20fdd6d01c3ad84e59584afe5b6cfc833d6699e6ded875ba12311ada075f535834bd53911b2af0eb79a2c559b55f5faf8bb8b18aa86644676ccb4ad11e681f5bc99cc1db3c96f25d0eda10a481f09d13d267181),
  (11035379776, 0x123a659094c891d32c84a64b0fcaf8a92fa474cb2129982a69156f53791d32c84a63c8e9964253356a82cdb9a7434b4389334f91d32c84a658a9a456713a2474cb21298d23a659094ca85c2cb7aa6f85e135b7939d94a8bb399830b8596f54ed35c41cbf307075bcd16330c9a5c9f966763274e4232c666c7b143607b4cac64a31595fcb6d9f900176dcc0dabf77023e9aa209c59fc6a3044b00cff4f61e71770cd8c140eb74246236340ebea6b06528becd387b21d6f3458ab51035126e6179631550cc890dbf31b7235a73f629ba1af681f5bc99cbad5798fd6ea4eda10a481f65c04dd11914),
  (13182863424, 0x6ee814d7b6b35db71cfa6b231d622d15ed12cbfde3af65a0c32aae0a5c0393912a8b4c329c1335e474cb2129e70ea77103cf28753b881e7a1a41dfbc9829dc02e0129aecd061008d5191d32c84a79081e632693ce474cb2129e90b8596f54ee4badab7f277329516f6b43a474cb2129ea385608302c069ac7922225a25efde3b0495fcb6d9f8fe522536b0b1075a96564a2595b6b635d048b00cff4f620a9e8f85ac7f0eb74246239b40ebea6b0817066cc378401d6f3458ab702c8692fd5b9631550cc894a601c5f535c58db4dc79ae681f5bc99cd1db3c96f2618eda10a481fa5c04eea58fd),
  (15061911616, 0x499602dd53990d97cd9e6bab56ca8a45fe932c05baa75c99602dd53bcd20c469b66d26580b754e7932c05baa762a7a3e231425889f098ec0726580b754ed932c05baa78499602dd53b92eb6b9b1a1323786ba04ef4388a08d19bc99602dd53a1a66a56f7c2523786ba04ee932c05baa74a076165fd7be46f0d7409dae87f621a61291bc35d027648de1ae813ae4cb016ea9d523786ba04e9661bf408f01c8de1ae813a246f0d7409cecab82bd6dfe40ebd4c519b98458c820cd8fdd7a8cf6bb23786ba04e6299384ca11314cb79e4481112f53f7e56a97a006f8c201d838567cf895743c67c84c351f2907574cd61751dc211923bf20985a5e88593119c7115cdd83e2eb52cac946b4bd0034ae0896019fe9ec2d59c7d217840edd68fcc46b681d7d4d6109f0eef106ad43ade68b157458c4a466a042c62aa1991323b227054280e7dff6b020073f629ba1894365f396d3e9db3c96f2624eda10a48200945f6c408a0)]

private theorem rows10Batch18_checked :
    checkBatch 9 packed10 11 rows10Batch18 = true := by decide +kernel

private def rows10Batch19 : List (ℕ × ℕ) := [
  (18014701632, 0x1dc08fa6a9f30b8596f54d885c2cb7aa7042e165bd53bddc08fa6a88456dad8d74152c033fd3d873b75a3f311b43ade68b18543b35bb5b2b22c6da6e3cd4340fade4ce74ed9e4b792ee76d085240f0),
  (18820008000, 0x1a0125599af6ee0170094cc5f8573f8ebdbb74e0a813b9ca53be91800cfdb63453ee6b6d816e60009365b3f8ad03ade68b18583b35bb5b2b43b50e0a1451174b3ecf83c4ed9e4b792f076d085240f1),
  (19625314368, 0x123a9663551b8155d389a6b0cfb9d355616170b2dea9ac252df7c75850d0f676af0ebb811f4d53e90d7997fba2b02aba7134f085c2cb7aa783295dab23015a07c0f8d80ae4e5cfe1c1257f2db67e40bb811f4d510da6918e5c8e0ca545d9cc2a76eb47e6238340ebea6b0a8642e3f3784e76ccb4ad1225645bc5c1ceac9c84fd0e759426939b75676d085240f4),
  (19893749824, 0x1126e2f3bcce81557ba3668a56ec7e252f054a8f807a1aee0170094cd0ba5bbc266b8fe915754cb1e2a24bd998a070c07fee0e76e9c150276b94a7761b0043a828ddf7b8cfdb63453f16b69b2a2e0786a65feb3161ca531ed1808de92fda9c5976eb47e6230075bcd1630b8480969ed8425cab0acd8ea56450c8f9c9340fade4ce78ed9e4b792f6bc002f69ba7),
  (22041233472, 0xf626afe8b7077023e9aa7b3d89abfa2dd59426939ba5cd5a2f39334f0ea0ac41e79168aa88f6d30081313cec990b8596f54e276e9c15027634d1adfb2b05400b9d49584cfdb63453f0195ea78aa23b4d182080c4524cbd6d482658067fa7b0976eb47e622f875bcd1630c0766b76b65729a5c2b3811e2c6da6e3cd3b40fade4ce7ced9e4b7931476d085240f5),
  (23651846208, 0x10ed49d0c4cf3f70931725e310379f4d3320556b1ea9b6e52a3f354fc66703962e62148427b68cd982277168988bbff96fe60e089f883f27708ff10c1ed911b425fa297833ee74d554b91bdbc66267894b8c97752e170b2dea9b6ee047d354fc438481dd32732afee5bb8388c877b1066c6a607077ac669a48aa6230875051bbef7582368c987e4325b6811aba652b8e55603b40f81f1b01cec5c4d5158caceac654c780472fa8763c8169c6f3ef7594a81efd860edd68fcc461681d7d4d6180ecd6ed6cae8dbe97dd731a76ccb4ad1245645954d1cfac9c84fd0e7ced9e4b7931a76d085240f7),
  (26067765312, 0x68e89715b697864f077197231b7ec715e96a4d366bc2cee047d3551385c2cb7aa6e0d97af4d57addc02e0129b10b8596f54e376e9c150277942faf173025a07c0f8d80c32bbef80c3c57f2db67e3f34d231cb8bb570ef642b55c9a5eebd221076eb47e6239340ebea6b0a0766b76b657676ccb4ad1214d54e1facc0340fade4ce813526d36f32676d08524101),
  (26336200768, 0x68ef74e1361783e8575ec5a25cc2a733f5943472bdabaee0170094cb0ea0ac41e7a0f2a58d9b7b4ba50a798c390b8596f54e476e9c1502758fb79e3bf20c7dbcf8e7900b82a2c785c31d838567cf796923b6234b07dbd8e1b8fa89730a9cc5776eb47e6233b40ebea6b0b43ade68b15787948110d9e92e560c5b9d6340fade4ce84ed9e4b792fa76d08524103)]

private theorem rows10Batch19_checked :
    checkBatch 9 packed10 11 rows10Batch19 = true := by decide +kernel

private def rows10Batch20 : List (ℕ × ℕ) := [
  (30094297152, 0x123786ba04bf786516a5194c8de1ae812fa46f0d74097ad349c518b311adedefc663a7696ca44ce994207943a729da5ad4b33b7700b804a7a8d6ddfb10d0e46f0d7409789d534c96b3d76eb47e626a860d991e381d3a8863274aacc3f75a9e102e47f229b2642e165bd5395dba705409cc320b5010b1c5c3c09dd9542e1e040dcaa99fb6c68a7e83b070acf9f0285f371f605b40f81f1b0203ad84e5958cafe5b6cfc7a69a48aa6171a4997ada903cb00cff4f618edd68fcc468681d7d4d617875bcd162af9355584e019676ccb4ad1234d550909cb7340fade4ce8ced9e4b7931c76d08524106),
  (19904235584, 0x20bf4be1898302aaf746d0e78a892f6665c14716d2b305ca53bb0d8fab8b950fd4150bc449eb644bac9faa310d9c59cc3728fab7337486c15652bb5645d6340fade4ce94e84100f9350c7fb2bdd3ac),
  (2999093312, 0x8cd3df06d767700b804a6f8198da7e53792bf1333c99a1abfdd8a4f60bc449eb66f0676cdfcb7fd57d430c399a1a36ecbacdf44d0a1012bb3b811f4d51517135e65682623de55573d9652c0d4a9e9abb759f070e0766b538e8443b3c87c43d94afc4cb8a1c3284d273704da75531e28a873f9fa311a9681f5bc99d32d6247944e456bc823e674c5b6a98d29a9),
  (1937934400, 0x3c8b1755b4c85c2cb7aa823b75a3f3130e16af5318a0616e4d97337476eb47e6287abb696a57841222188459f8f5ff5387b5d2a9cc77e9bb3b811f4d5064ebd31c3061ad03e0988d9d1d7a403350b9d35ed6bd1e5dc02e012842bd510cb12d23ec7af6ee231af3ce89d1253a2d9c585b076ccb4ad119593909fa1d3964253a1a6c0eda10a4822c9fc0b4991c2),
  (3011676224, 0x123a966354c028e8d5c36bb42e165bd53fa4752cc6a9825cff83f9b2c85c2cb7aa82c8ea598d530922218fa7d3323a966354c376eb47e62871bc01ac955cc8fdd863c9d0cd066ff554029e1f40da9bc8ea598d5310a74bae73bfc6ca729aee0291d4b31aa629ae3298fb7fcaa54e79a6ba75ca6eea30f77023e9aa0d01636ce7ef81a07c1311b3c3af48066a1877023e9aa3b9c6453458f7521c7b3176169b03209fc7b0d5fefa622cbb805c0250883ade68b17c6d3280bfcc6a6509a4e6e1485dc364e6af4ed99695a23693ec98f39b1593909fa1d3328e2ae0ae88dbaff5c32fe6de5b4ec905),
  (5964466240, 0xd7edf206d7677023e9aa86c99602dd53f5e960b274a6e1a363cee4fa0d1b765d595c2e165bd541daf9eb465aecedd68fcc50d7a675b8629b89b45050888c1329a72b5a4bc2e411f460549dbb84645bb811f4d5079a07c1311b4626efb26a2237700b804a12026cd12f6b49781f52968c0449705221c23b665a5688e1136ec4d66fd018eb4ab73244bd17699c2),
  (9454127168, 0x7c1524edcdb91d4b31aa86918b9e610de594aed5919e85a0c32aaded85c2cb7aa84c8ea598d543981febea49c323a9663550f91d4b31aa889c7735bd5530f82edd9d9b6cd0671b755591d32c84a86c8ea598d544194a8bb399e85a0f3fd6ded69863fff6e4c8e99642543a474cb212a1e75ca6eea31077023e9aa101fdb10deafcda07c1311b3e3af48066a1677023e9aa3c1c6453458fc4eb99719662097256b54dc34888621164fbb805c025081a6192325b3c7f6dca10bf369863fff6ce8ebde364a858ed99695a23458db4dc79b2593909fa1d52d579881af28eda10a482343e376277a4d),
  (11333175360, 0x499602dd54124cb016eaa0a59c784a3df7932c05baa84c99602dd542c78060264b92538dbaee550932a7f24a822436b6b1b5c87917bc9ad2d2654fe49505932c05baa861672a473f7dd222193faae52654fe4950b932c05baa83499602dd541e4cb016eaa1459ed703f5f793150f062833115803919424c543c18a0b262a1e0c50a93150f06282498a878314264cb016eaa112654fe495061e58ee9f74b49953f92541ca748ef41aa059f07d6b5f7931388702830f0a535ef7264c4e21c0a0b262710e050445bdaaab509a43c6a2968d4b3918a24b3c9155741d4a545c05631d0995743c67c8ed213840986445c9cdfa54b8485da968191340f8262368475e900cd426eb55d7f549466bc84a265c8d57ba0b0c89224e4c0c94aeb27ea8c4942e4f94c325c167dac9ed6786b19d1d66449110c7d3a351d7bc6c9509a5123f6d428d1d49f03e22a562ca8879a22cfb593dacc9596aa51a6891d5317c222a945fba678a3)]

private theorem rows10Batch20_checked :
    checkBatch 9 packed10 11 rows10Batch20 = true := by decide +kernel

private def rows10Batch21 : List (ℕ × ℕ) := [
  (18044061760, 0x10b8596f54f985c2cb7aa7ec2e165bd540616af53189f30b8596f550b85abd4c62809bc015f3d55ca7c5c842bd6f0c7838eb2b29e2567daf5a755ae6bc7bddc08fa6a84a9d3fc2fa9ef681f04c46d234d19a73aba4a180fae5814d345ba022b2699405fe574bb805c02509da65dd3f356476ccb4ad11d4d53b34b0bbac9c84fd0ead3520b9172ee76d08524118),
  (19675646016, 0x8c71c21558544bb4e6cec2c0aae9c4d465d10046ecc3aea6c62286155a9537c570ab94aa354d43118e817ecb0a8978e6bad857441f9f6b0eb295dab230347164dd678a032bcb0dcc5066c7b2246d2b94aa354d269a6918e5c934ca545d9cc0d0eb742462538e2d5ef7f140657f7c118a08b73dada127652c0d4a9dbb40fade4cefd6ad83fdf77e8b786e9c127),
  (19944081472, 0x3c09b28950d17e0e076ac5bc1ee19c75e5c31bb92aabc35bb4eafcde196040ac27fb2fcf7097a65bd25fb53a80f15125eccca783683ace9d0fb76de4f148760e19237e6b827e6a25be5c1022c3a1cbb811f4d5218b3cd48068fad38b620cc370eb7424625311336a2a71c07dafd5a58da794509db9dd56450c8f9d2b40fade4cf00ed9e4b793327c841bf839d),
  (1967294528, 0xee047d355041f59eb9a595340fae5555fc47c2e4509b01a36894a5140cf5d8936bd0d786b93d81daaca28466a6f331b7c6b3f1a5c05931a93b811f4d5231dc08fa6a96e23df16e4934591606df9fbbb75a3f3127574b5d8864da6bd7532d4034fee15bf976adf8f5cdac74d7b1abca81276a89f711a4681f5bc99d71db3c96f266d39b3a5062189a15d4390e9),
  (3041036352, 0xee047d355058314263aa63819eec73d62de8d7fdb59ce1a36894a5127a35ff6d66cbc48ce20f311dbad1f989a256b00cbacf61bd5ad4319fbb811f4d5235dc08fa6a97023de55572ad591606df9fcbb75a3f3126d9b18aab58201d6f3458bf004cafcfba38b5a7a675b03012de20e258876a89f711a1681f5bc99d6964253a1a670bf601ae63045c9cb25d120),
  (3577907264, 0x123a966354d011eed2c7a6b8facf5516cb433cfc15faf67d92871bd4b2d07d1a5da048ea598d53446bc358c0c1234b3757535391d4b31aa6908f7cc7c9726474cb2129a0c0e57df351011f0bb0326bad5183c0b54033d7624daf67d94d0fcd4b35c5a32a74fc8e9964253446970126e6a63ab86235328681f03e360608f76962b12d9b1ec891b361766ee10ac077023e9aa473b811f4d52e4757865586508ebe270ebe976eb47e624fb40ebea6b0303ade68b17e223e0b2b6c4b0bb86c9ce5605da7ecf2b01289b98fc24a76a89f711a5681f5bc99d7b28c73616f0528a4c08024a6de5b6ae99a),
  (5188520000, 0x26d140e3df76ac174eaaa8b3418391b5a0b8f26aa4c261fd66ee35831a5bfbe82b39740cfa9385de07cd0bbaf653af01bacd9781f342eebd3b811f4d5241dc08fa6a9743eb19cc7497591606df9febb75a3f31265a4e206cea50b7e40db947f606daec3a27964253a1a7dd6fc698ba8fc76a89f7119f681f5bc99d8964253a1a678f8ac7cc276c3de1534b1ea),
  (9483487296, 0x1dc08fa6aa12d03eb9555810eb7416527c3b75a3f31349dc08fa6a92aee047d354bb591606df9fdbb75a3f31280b3f12d6058659094e869f63b544fb88d1b40fade4cec8b2129d0d33a76d763210a4)]

private theorem rows10Batch21_checked :
    checkBatch 9 packed10 11 rows10Batch21 = true := by decide +kernel

private def rows10Batch22 : List (ℕ × ℕ) := [
  (18073421888, 0x1dc08fa6aa170b8289c951385c144e4a8bc2d52718144ddc08fa6a92e58f269ff4ba1d5e19561923b75a3f3125da075f53581c3aea336b3243b544fb88cf340fade4ced8ed9e4b7933c76d08524126),
  (1904609344, 0x499602dd5472170b2deaa450b84e728d22932c05baa8fc984d855547e170b2a66a5526575ba8d1d66835f09a1bb3640494d0de17051392a4d0a35ee0d52c84f8a1f6a96068dbb2eac24358081f561326580b75520932c05baa8ec2e13959b4a99a0c1c8d86ecd8f6286c3785c24c85693068cdf780c243579a4406130a353e40d2c84f84a106964995d6ea34824cb016eaa3ccd066ff547166c7e21aa38b340c046b1c59b18aab58e326580b755210d1b9d6c56706b023c62b39df69c42d5caefb4324a2e52c3038cbd341d37c2a7e745a07d72aab4c58637ec3a6612b88f7c87a896d724643d4e9bcb5ee3a258600fe9266681f04c46d3095c73b163d44b6cf1cb1ea74df45361cd3a70526c0e6a64c66420671303de1103385863cce1a604df43cdc94126d7c95e4a0937cb75205049b5c66502825c8aeee4d2ea513fb5184f9289d1bb427c9301330b0964ca3c90405c26518c9ce2e132633210290981ef088148),
  (1894123584, 0x2170b2deaa66ee042d5557d77005f3d6bebb80487ad5dcb1a7fc9d8ca58d55de7c6567fd06b99f3875bcd162b2d78b9e4ea264bc5ae3219324a5260445ca964253a1a6f4b213fca637a94a4c62d0a5),
  (2967865408, 0xee042f1753d7700601e69ebb811f4d56220c509566a68b6b3703d32e5b590858d9742e165bd54d17821838a65cbc0f6239b2e770090f5abc3b811f4d54719b1f8bee8c6cd8c571cc63654e625a9f3340f9a5d518da075f5358c6cffa0d733e66b71a1fd9668fb56354ef7c7daf39697be91f6208eb934a5260445c9a7a5c79926413d28be923205ca369b289c),
  (15047460928, 0x499602dd54ce4cb016eaa685a0c2ec3e122d07ced3b09499602dd54e24cb016eaa6b26580b75536932badd469bc99602dd54e6474c1252a6d23a60929537932c05baa9d17db1848b8492eb6b9b19d726575ba8d3b932badd469ac99602dd54de4caeb751a6d26575ba8d3991d2acae69bc8e9565734da4caeb751a745f6bb171612932c05baa9da5d75b0b13ae474c1252a6b23a5595cd354d425302349c8e9824a54d2474c1252a7523a5595cd3a91d30494a99c8e9824a54e6474ab2b9a7323a609295380d5e990656b336341ba51a19b1a0a4e8ac9d614787c690eb7731d5858e2248fc08999b1e2c558d0cd8f1468c560eb5bbb0185a758a9c3b1a47115070944cee047d3551e681f359ba2b340ebf1731591e88438d5b6d03e6975468681d7d4d6341e7497672b6c3ade68b15ac3b3be9872261d9e4cac11315959d5a071cacae4a6938e91f2c544b9b4a5260445cd964253a1a71cb213fca638e94a4c62d0a7),
  (18000250944, 0x1dc085e2ea7eee00c03cd3f85c2cb7aa98c2e165bd54e1dc08fa6aa3ed03e6b3745b681d7e2e62d9634ff93b180b1aabbcf8c01d6f3458ad84a5262e75c8252930222e7929390d47384949de6411c2),
  (18537121856, 0x2170b2deaa5d06284c7557f8314263aac142e165bd54e45a9ea76225c1abd81ecb2558378587e451634ff93b19138192bb25681d6f3458ada2c8316ee0f12631b82e43c529390d47386949de6411c1),
  (22026782784, 0x6e5523c737577023e9aaafc189ff95d5d80d03faa39c10b84e728d2f03d624e56719f6a1bc5f388aa173626bf70b8596f553285c2cb7aa9d958941db30f9a07d6f26874b0706a9b4882000a57a9f034d182080c25a07cd66e8b456266705c38681f34baa3a16355779f1a83ade68b15ba5908ece11e14a5262e75c8a52930222e88b2129d0d3909ffb2819994)]

private theorem rows10Batch22_checked :
    checkBatch 9 packed10 11 rows10Batch22 = true := by decide +kernel

private def rows10Batch23 : List (ℕ × ℕ) := [
  (23637395520, 0x123a9165557d35ccb22299748ea459555ee0c4ff92ab0d23a9165557e5c1116b8ea2a3eb6577f41e47522caaaf88c6e02756057461ae326fbbc328bc3134d19696982a1a187b0f2456c770216aaa971f3144207a5ddc06fe95aba7f73c8eacc44ec4caa9f0196d59d7f1a65dc024052a721abd320cb2869c6dfb622e340fade4d0ecff0632d67d41ac03f38b222b11acece29b40f81f1b0f03ad6eec0620ad741a94c5d72951f9aa38a3ebe94f11ed1f5b2bbf924d03e69754752c6aaef3e39075bcd162b7d23db23073c891ebd06d9df47adeff60cc252930222e8129390d47392949de6411c6),
  (30079846464, 0x123a60aeb57791d30575abc12afffd892f8958afb3b97c187a5f57b5891d30575abac8e982bad5d830f4bd8fbf2ee00be7ad2f02c88f4752b861ec3c90d62474ab63daed23a55b1ed75770216aaa97861ec3a637e40b24fc464aead93f7605fc56c94be5efe3b80487ad4c5dc024052a701abd33ceb1c2b10fd20620340fade4d0f560e0d5369081d6ee63ab0f2b11acece20340f81f1b0f43ad6eec061eb06f0b0fc8469a4e28c56724aaa562915125510c5b8a8d03e6975476681d7d4d63b075bcd162b80b211d9c23c659062ddc1e34d5560f00b4a52930222e90b2129d0d3945909fe531ca),
  (3785754688, 0x106279ca8d4185c2cb7aaa0c99602dd54f20c4f3951a90eb55d7f55896cd763365bbc2e165bd5521a3444dc06eeee03cd68d897a40ff055ad075af643ac499b20282ab501abf912e2ef1c467b14915075b09cb2bbda07c1311b503b398c2c22a0eb79a2c573a7a5c8aa8b2d37cb7c8b59691ed93459b84a4d6c8a8dc252721a8e72d23de82023969e435d5a1bd),
  (13449431104, 0x499602dd551a4cb01366a8d26580b75549932c05baaa6c99602dd553e4cb016eaa8f26580b7554a932a7f24aa3499602dd55424cb01366a952654fc87546932c04d9aa849953f9255264cb016eaaa72654fe4954f932c05baaa4499602dd552e4cb016eaa9d26580b75551932c04d9aa5c996026cd53a4cb01366aa22064f2a3346932c05baaaa499602dd555a4cb016eaa992654fe49548932c05baaa949953f92552e4cb016eaaab2654fe49551932a7e43aa5c996026cd5564ca9f90eaa32654fe495540d5e4201180958941db32b0ac4a15e195897a004dcdab0d5fc8971808e233d8a48d59b1e2c55896cd8f1468c4b0eb61396578b40f826236b076731858458eb54da0ad27681f359ba3c3363023fb12d1f538e55922d03e697547866c6039e625a3ea731c32443ade68b15e23b3be98722e1d9e4cac116159691e847552935b22a37291f522a43b448fa8eaf1da252721a8e741293bcc8237294a4c62d0aa),
  (18012833856, 0x10b8596f553c129273a0a71094991b5740c4a49ee269c4252656a7d0385c2cb7aaa7c18a131d55ccdcd003316ee551418f1dfc2a8a1461efe340f82623111a07c0f8d8881d6c272cafd681f04c46d69d0072035480e658ac208b2d03afc5cc46399632f122cb40ebea6b1183ade68b15ea949ad9151ba4a5262e75c9252930222e4929390d47398949de6411b4),
  (22039365696, 0x15d1d6873750ae8ede69ba87f5e9b3ed0a170b2deaa8653d9ae13a5947e037f96b094dfb72e2d611f80ea71ac2537ee3c0b584ea6550659a05783dd80dde170b2deaa7e8f6cbe25e9185c2ca99a9fa3db30dafa46170b2deaaa923a9181757329cac675dad2b62867b57ed5b143ae2bf61d6bd90eb1647b65f12d0f23db30dae8792576c3a2a541d6ee63ab14681f04c4623b40f81f1b11c3ad84e595fed03e0988db069a35bf6572a4aed88d11dd1e3485f059892bb63f6477478d2500166075bcd162be8b211d9c23ce949ad9151bc4d53da5a0b8a6a9eb6b05c529390d473a2949de6411b6),
  (26334332992, 0x339e783736119cf3ebe9b0bb811f4d55648c9a958b6e253d9ae13a5a0c4595096b68ce8922b8d8431165eb1ada33a24df43617700b804aacc8ea2d9a36255b1a4e32bdac15b2798cfb56c6954eaf6b056c975b3ee170b2deaaac8fc0756a50891d2d49e6c4ab62867b57b55b143ae2bda1d6bd90eb1738cfb656d181c67dc7ce8c12576c3a2a561d6ee63ab17478b9ae618f23c5cf350c783ad84e595fcd03e0988daf69a4e17e6d423f01c7992511e3485f063c8fc0756a494478d250018f075bcd162bf8b211d9c23d0949ad9151bb4bd7e7d19e325ebf307cf1929390d4739c949de6411bb),
  (1919289408, 0x3c01c315b3d7700601e6a59f5e9e5f7730fc316644a80eb5589d757a7700601e6c281b98b00f849d6ab102aaf6ee00be7ad864aed093125f3b811f4d54899b1f8bee8aa58d55a63c9b4a5262e75fb826525b7aad0b1aabbcf926ca9cc2f33e90d60478c5680e235111c8845516e25a7e894a4c5cebad4a5260445d81596aa51a705781ed8ce77691f620ed0a6)]

private theorem rows10Batch23_checked :
    checkBatch 9 packed10 11 rows10Batch23 = true := by decide +kernel

private def rows10Batch24 : List (ℕ × ℕ) := [
  (18025416768, 0x166baeb5b684ee00c03cd5478cbaa47d2bbc65d4b3695ced60da9aa44ba7c329a92e2c6aad31e46ae9f0bc5a4b8b1aabbcf91a1ac08f18b1a3b50fe205d69da88061aeb523dbc2c73c45909fe531d6),
  (21783513152, 0x13d9a52446e29eca21f03634f650e551b1bb80300f3559a07c1311904d03e07c6c824c66501c91a1dac1b535494b1aab4c792a58d55de7c952c8316ee0f59da87f102ec8ed44030d7645909fe531d9),
  (26078480448, 0xee03cd68d4307dec8a5e5f019f241f54041f7b261b97c067c923f50191d32c84aba3614b544acd1dc018079a9e9b35124d4e34d9a8764a71b40f82623201a07c0f8d9003c20cb72a08681f04c46d91dac1b535499b0a5aa2555c58d55a63ca16c2969a855716355779f28539fc509f27859062ddc1e93b50fe205d99da88061aecd3a0a0c3f1a25909fe531da),
  (26883786816, 0x123a5a93cd8591d2d49e6c31a4796bccdb6474b5279b066b5a353b5f291d2d49e6c3c8e96a4f36086c8107d4be10b85953355e1f68f9caa8b1ad4dac01a56474ab63db0b23a5a93cd8491d2ad8f6c32e09664415c6474ab63db066b5a83595f27700601e6a848e956c7b60a170a8e2aabc1abc8402327681f5caaa28340fade4d1459b1a0dd2b841d6ee63ab03681f04c4640b4e39b5db1743579a44064eb56f6606bfd04515381e4f340f9acdd140b1aab4c795256224be2c512c6aaef3e52875bcd162c0cb211d9c23c091ec33d51e64a5262e75dc2d5f47edeef0b2129d0d3c05909fe531dc),
  (1923483712, 0xd7ed4436d7585c2cb7aab635b8a923162c495962e2a8b26580b7555f7701e6b46c5c18a131d54d869691863a8af46b4dd7d6c75a93e55abab40f81f1b2343ad84e5960ad03e0988db31d9cc61611d3363f10d5191a075f535926b9153f915b35e7dc7dde32025b960e4c15781ed98291a949ad9151d64a5260445dd9596aa51a70d0104c4927767a67dc681d6),
  (11318724672, 0x499602dd55b24751694dad8aedd6ba8df554c1c729afac99602dd55be4cb016eaada71dcd30e552932a7f24ab6499602dd55c24cb016eaadd23a5a77ad6c91d45a536b8abb6979f37d64cb016eaae52654fe4956f91d45a536b6c995ef55d5b24751694dadd26580b7557191d433446b61871ee02b54a4751694dae0a98340355f591d433446b7c8ea2d29b5ca4caf7aaeadb23a5a77ad6d4c0985acf5ac9952c0ad5b24caf7aaeae12654fe4957191d2acae6b648ea19a235c6474b4ef5ae12654b02b56f0eb5ec87583336405055245a07d6f268bacd9012535b80eb7731d5830e233d19c8ed9b1ec8918bad03e07c6c910d5e682f183340f826236e076731858476ee047d3552b66c7e2fba48b36315c73174e2f2cca2b78d03e697545d681d7d4d64897013e1d36f03ade68b160c388d428523b1d9e4cac11da47b6460e7612935b22a3b091f570c23bd4a5260445dea47b77e86761293bcc823b094a4c62d0ab),
  (18029611072, 0x7da8348150385c2a46baafc2e165bd55ac4806a6d49c10b8596f556f11fe9a83a80952fb149d5846dd63d42d2306284c7557529c0016dafcb40f82623221a07c0f8d9422403171192f681f04c46dd3b811f4d54b0ac4aab1587ed03afc5cc895ebf6120d68b40ebea6b2993ff6c557564949ad9151da4a5262e75d6252930222f013a03f1331e0949de6411d3),
  (19908659264, 0x50c65e0c58b91d45a536bfc8ea2d29b606170b2deaad123a8b4a6d803770f1602ac14dfb72e35b0d1e5cdefc326b572b0c5f129e2548a2f81fdc81f53440a18d3145b1671a068a06b391d433446bfbb80f2e9b5c2170a91aead123a86688d8035af7021b4b14dfc5d3d5b0d6aef254be275e9075730838a620d9dfc340fade4d1799b2024a6b8275eb513830629be5cf5ae1b40f81f1b288ebd32017610d03e0988dbc7294eec364e1c531f128fe0e29a5824b68d03e697545e681d7d4d6539d7af67b2c18b211d9c23ca949ad9151db38a63e251e6252930222efcb2129d0d3ca949de6411d4)]

private theorem rows10Batch24_checked :
    checkBatch 9 packed10 11 rows10Batch24 = true := by decide +kernel

private def rows10Batch25 : List (ℕ × ℕ) := [
  (26351110208, 0x123a8b668d8b0febc1d3eaec8ea2d9a36308c9a05676c6538d5d92d6d38ee69872a148e96a4f362da5522c59d361fd9cd88d5d91d2d49e6c60d6f710d9a924750d095b16c15b2798d020febfc6a6aebb80f2e9b5c88c9b16d06c6538d982956d1ae068b135248e956c7b62c3fb4856baba1d6bd90eb0838a990b95fc9d1384d451759b20282ab8a1d6ee63ab0838a4adcdadf340f81f1b2943ad84e59610d03e0988dbd69a4e17e6da9c54d7024fe4e29a5824b7c744e616f45d681d7d4d652875bcd162c20b211d9c23cc949ad9151dc5abe90a65e6a52930222f08b2129d0d3cc949de6411dc),
  (2965932096, 0x1b941fefc8085c2cb7aacf06eab22df201dc08fa6ab7c03ae3283c14186e041b16194c0e84c2f9007b70827828d6bc33c93f92990ebc85f20744f85c31edddcf67e37ea1a1fe2443d30e95451c63db741824acfc4346d16187a6eee7b3f1bec2ad9e7398f9c32d463c4f94aba409a63e70b8596f558e0f403ffa4c1c2e165bd56643d3d6ca9306b27217783cd2c5694575d98ecd6a7d1650b187a2ed7663b3c87c43ca2c5755b58cc351488e32f1c3f63585935458c554331986b5e19e49d787f3f8a326a8e96d4e96484d03eb7933c33b41770243d1640c820c904ed2412690f476d7632109b),
  (35190769728, 0x10b8596f55ad2b4b29b7e4442e165bd56e8ad59f86f910569656f3c8885c2ca99add15ab3feef2203a27bea9b649a5bb60b12a0e95440e6d915dd481b54aa17051392b60579356cd52a2b4cb04de423ce8f70228dcad6012c79085699641fc8479d1ed2351b95ac0339f211e747b811462ee047d3559877023db9acc0eb78e510769dc08fa6ab8e3af4e20c1da3a829839ad31d19809e2ee4addb88a2b1c747cab40bb93a3303df5dc95bb71f55638e8f9610d7723ae146701d75c2aaea6d240ebdfbce075cb1fd198248a74c143fe3c33a60a4a21e1a5125cd1426528a4bca248894601c0d099),
  (1908967488, 0x3f7e3fdcb6185c2cb7aae48fecc7c12d843ac02ecda1a480b09ee51a0eb7994b686b79ef3ec536e05184cd99a4de5d99514db0d1b4586196bb811f4d569d28a0a1647da3b35a6705a34a2fb5f11f6b942c32b300c1365775e928e4ecd64cc0318f4073ea29ae4cd8ffb668640c89ba8a6d03eb9553c5681f5bc99e3171d80b523a577d1f14e7745c9bc6cc8e9),
  (5130192960, 0x2170b2deab94f5f923c23717afc91e11bcbd7e48800de5dc08fa6ab523b35a6705a06984fe875618ecd6a7d1681a613f69958658c55433231681f5caa9e3b40fade4cf1cb2064106490945f6c408a4),
  (5667063872, 0x10b8596f55c877023e9aae643aba24d1469d4cf956ad44cd060e46cd20cf4b375ec642e165bd572dca09963a9f70285e4dd4e10d1b9d6c684bb811f4d5669dc08f6e6b36b21a5ad85c50bb3a906562bb811f4d56a9dc02e012b40945f6be23f51d9ad4fa2d0b4c4f99111b8647b2db656c944e8dda24f59390bbc1e3b40fade4cf20b20641064946de61c6c98b),
  (9425160256, 0xca393468d59607fa5fe2a9b295dab23564646ea7d09e8f05e384fd8c1926fe5827a0c8dd5db13d1e0bc6d1bb18324e00344f48715cea7ac53b811f4d56ac7d6200a18feee0170095a21f679b5863f8fac40f531fddc02dc8eb443ecf3a34c7f2c5755b59192e00ee2f3710b18aa866464d03eb9553c9681f5bc99e49e46a61ba7a8b20641064967938cece9ea),
  (13183256640, 0x53e765f568a77023e9aae6bc2540718cb5dc08f6e6b9af095000432d488df6d5ec53b805c0257299a0c2011aacca545d9cd11652a2ded68895ba7cf6966cadd3eebcb36b21a5ad85c418f6bdab18dbb811f4d56b1dc02e012b3eb833b7bdaac7700b723acfae0ced0e6ab0b18aa86646c58fe8cc124f681f5caa9e5b40fade4cf2cb206410649c9a6652eb0d0)]

private theorem rows10Batch25_checked :
    checkBatch 9 packed10 11 rows10Batch25 = true := by decide +kernel

private def rows10Batch26 : List (ℕ × ℕ) := [
  (3033040960, 0xf350b4c8d5d6f3d8487aaabccc9f9a35751c13212d9b4f05cb3d5d8147101caf66d0de5287b1570346d1618a2c37ab4ab455c6ac14655ab23b811f4d56d170046c1289cd5828cab5295bf1ffd4a27162b4a2baff0896cee5a93458c3d176bfc5c00b975a26ae005cb9b6fd6fc6791689ad03eb9553cc681f5bc99e70f6ed0ef4778fecf92ce76e3de107b51de),
  (3070462016, 0x10e77a3b4cae873d316ee5746e2714a2ea8e38ae5f0deda07d72aaa68056f2fe7ce802b7efdc67433fdac8a52f19fec04b9978c0dc420b53d652c0d4a9f1340fade4cf6d6a79a6237a8b53c2352bd4),
  (1908836416, 0x42e1654cd74c2f0fcb989a817cd3fb8cd45f8573f8dacb2a730bccf3d3ca4e5c243a9e945de5a1d),
  (1925613632, 0x3b5e8ac2b740129fb6af658d03afa9ace90d60478c5962c9c84fd0f58acb5528d4349e042bd13d6),
  (5146839104, 0x26525b7b890b8ebbc2f67a24acb1714ca1a8895c97092bf0dc8e0f419ff37eaa7b09e8db630c45),
  (5683710016, 0x40cd3f4557819ff21f1198eb013b5c85105fe4a70caf796304885a8fc7efca6bf6085909fe5320f),
  (5952145472, 0x369435bb8dfd6c08f4ce6c858faa226b775fe49c5159ba6df945608f99ff37eaa7aaa201f20aa2a),
  (1959168064, 0x3b5dc777b7743add0918a0ccd8c555acd35e7d181a669ac9c84fd0fa13d22244b7d076473111240)]

private theorem rows10Batch26_checked :
    checkBatch 9 packed10 11 rows10Batch26 = true := by decide +kernel

private def rows10Batch27 : List (ℕ × ℕ) := [
  (9475360832, 0x3b811f4d5764495ebe4b69c1abfdd8a5000eb742462852bf0dc8e0f9564e427e87d859094e86a37),
  (5205559360, 0x325b95b5d8bda07d72aaa92cff6041ecf367fb012e679ac9c85de0fbd64e427e87de58c4f28da3d),
  (6010865728, 0xd4eec18cc550f74236d5db1bbaddff712092beb44989089b8e0e29a2bf42597d54b5b9d1da1279340fae55552d9fec083d9e4cd8c555acee50e101865f82c9c85de0fc164e427e87e4565b5913215),
  (9500526656, 0x325accf8fab5a07d72aaa9aa852b0ff4e1542956bda70ac9c85de0fd564e427e87ea8ad1977092a),
  (5189044288, 0x3ccc864c78e1c430b311bea1cdf0086d8770c62c0db46102bb307ac7da07d6f267f4a938c9db59c),
  (6467816512, 0x126580b755e3932c05baaf2499602dd57964cb016eabcf1336293cde5899b149e6f244cd8a4f378e33ab035bbc926580b755e6932c05baaf445a1775797a22d0bbabcbcd0ed54cd8de48e9243e4af2c81b57f737a24cb016eabd30f765d7c5e8876aa66c6f2c64651dbb79e32328eddbd10fe673865e887f339c32f3c5729054d7961fcce70cbcd0fe673865e58940b49fef243f99ce197921fcce70cbc7230855965e391842acb2f248c2156597964610ab2cbcf1685dd5e5e58b42eeaf2f2474921f257924610ab2cbcd230855965e88ceac0d6ef44675606b779a40dabfb9bcb23786ba05e891842acb2f4c3b5533637a22b9482a6bcf15ca41535e8899b149e6f444a05a4ff796266c5279bcd0f765d7c5e48fdc4fefef1c7ee27f7f7923f713fbfbcb1fb89fdfde78ceac0d6ef2c81b57f737923f713fbfbcd1fb89fdfde88e9243e4af448de1ae817964832f887bd11fb89fdfde98940b49fef3c4a05a4ff7a21eecbaf8bcb1c68ebbe5e38e3475df2f2471a3aef979638d1d77cbcf23786ba05e48e3475df2f3471a3aef97a24832f887bcb0c96bda75e887bb2ebe2f3c64651dbb78e32328eddbc91919476ede5920cbe21ef2464651dbb79a192d7b4ebcb15ca41535e38ae520a9af24325af69d7922502d27fbc68e0483c50cf45569758877a1c298c505d8cbdc17015306a5c9fd3a9845b90ccb8bb23b06f8603bd2422ebde19e8aad2eb58cf4388a076877a020ac72a5d8beda700e5306df19e45a98476136f48bb24845d7ce3bd0e22823419e80c75c448ef3d6847754bb167fefd1ca60e7ec53745309218541d9764063af034679f5fcdeba3bcfaebf8532ec5f53d1c62983a44692414c1f5fd250a33cf4f65da41de7a1edba01763b6792de54c1e9ef7a6833cf44076691de945260401763d138c82467a518070343bd29498c5a19e9154fcc68b03d7229c48581f8eea96a2c103af531416088223c658b03ebfa4a14581e9ef7a682c0f44e320916094a4c62d0b0),
  (1904413760, 0x56c039bfe0d1af7b50e304075bcd1637a91c4e23779a81d1cce6bd601aaaf4822680d2e02b30d583a399cd769697ab9e0dcbf2adeb58492c42e165bd578d281b60f78c494148e4bc1c593909fa24724ffa631ab88b18948d659476cf25bcaa85de8c75a50e9da13f4d086ced25720226292a1add0aa33b6792de53fa514981005b528c0381a1d694a4c62d0ca),
  (2978155584, 0x10b8596f56062bac54c969fc3d158baecbd302d69cb4b66fe815c55351af7b42d305abfb7d2398591c4e2a7f9a70f4562ebb2e87a2b175d96abb8222657f471c572f8bf61d6f3458deb87a2b175d9643d158baecae1e8ac5d765434b8090a3591aa0b0941ac0ebdfbce0ca4225ba4c297e92f4c1c82ff3a554d96a341d236269cf6924ac40db8a6765883ec32885c2cb7aaf225036c1ef18128291c97834b27213f448c49ff4c635721631291acb30b2129d16554bc0f5e572a93e6075185ef8f8b633da8292430a83b31c92a1add0aa74a24b987940a514981005bd28c0381a1d894a4c62d0cb)]

private theorem rows10Batch27_checked :
    checkBatch 9 packed10 11 rows10Batch27 = true := by decide +kernel

private def rows10Batch28 : List (ℕ × ℕ) := [
  (3515026496, 0x10b8596f55f8864ecdeada842e165bd586d303c84aa4aeaf25369760c6a3ca457329c32766f56d3e193b37ab69d0c9d9bd5b4d6d1425039b015b00e6ff84071c572f8bf81d6f3458dec864ecdeada601d4b62515d559a03ea898e1cd8225cb511aa0b07d9aab4eaa65e0d62193b37ab6965677848dae02b69fd6d217a514981a312875e641a460e7677ca3b21249dc9d96ef225036c1ef17d28291c97832b27213f448d49ff4c635719631291acb396bd89f5a5987809cdf3b1336c63a57a2026c0c8344aa12422ebe720c7488d2482a74a24b9879412514981005b928c0381a1da9816af410ec),
  (3783461952, 0x10b8596f55ea1e6d5ff01aa15aad48133940f16c2ab4aa9158331069e1a5deda62a343294a5c8d4c33d42d316d055b5a2a03526d22e8565bc15b00e6ff84471c572f8bfa9e6033fd3352b54978be7e0747339af585a77209d26dc52401199b452adaee9b5a8bbb5f1290d65ddaf89486ac7488d2482be57f38b2da561d8c3e4c2c74ec8384ad41c58b538c212c76b1b64b2f1a5036c1ef18528291c97836b27213f448f49ff4c6357095745542cb90ed9e4b795569f2ccf1c2e23b427e9a10f26c0c8356b252422ebde1be7488d2482a34a24b9879402514981005c128c0381a1dc94a4c62d0cc),
  (5125639232, 0x10b8596f56072a2f3e316a5abbba506591d2430a83bd44065c9d5ecc41c715bdd30bc3d15d1ff44ca74ebaebb0055435846d855645bc5c27c2bb8222657bc71c572f8c002628a46a55129d780f3e830d5053e515b075efbb48a24882a7fcd36e6fcb0f306638ebdfbce0ca9a755550a9a092f4c1c82f13a554d96a3a9c64d71dcfc92b4bac517f0765883ec32785c2cb7aaf2a444e0d2f24d6fc81b72970b27213f44915f90704760e8ebdfbce0b3cb2129d16560d3aaaa8548f041acf079fa0f788529c7e12430a83b31892a1add0a9c3b6792de5482d7908e1cec07bc4294e34294a4c62d0cd),
  (5662510144, 0x10b8596f55f90f646bea34bb341af84d7c43a20e48aaba47efcd0a57c403a79512b1962b3ee1938122271231ad491583338cff69d555862bf9225e9e954d915af7ef4c027d43d6f2698864ecdeaeb10688a84ef5a5a7555618ad90c9d9bd5d611eb9801eaba9aa9d13d0cae193b37abac05677848dadf2b69fd6d218accd5b2bafa92b4bacab7fc7677ca3b21185c2cb7aaf325036c1ef1a56e1cd682924b5e423e15b449ff4c6357b0ebdfbce0b44b2129d16564d102d20852a5af211f0a422d77518452312422ebe720892a1add0aa13b6792de5492514981005ccf597a872772795c11b81d7),
  (5930945600, 0x10b8596f55eb57706b5bb052389282d53a07607fecb9b712952a874fb894a9543a7d44a54aa1d3e57e41c189afc55b5a2a034d6b7d305f2604251c1f0f84071c572f8c041d6f3458ded471361cee750747339af5886aabd208a0d12952a874fc0e8e6735da60ebdfbce0cb1e98f8abe9a87488d2482ba57f38b2da551d8c3e4c2c78f597a8727c41fb85e6921276b1b64b2f225036c1ef1ad5e7434e8846b27213f449449ff4c635798ebdfbce0b48b2129d16566dcee45c44663b427e9a10fb5be982f90712422ebde1bc92a1add0a8f3b6792de548a514981005d13d2f4b7475094a4c62d0ce),
  (6736251968, 0x499602dd57aa4cb016eabd653907a24d51932c05baaf8499602dd57da4cb016eabd83c8e9d76698932c05baaf8c99602dd57de4cb016eabdd26580b755f336c4e3d5278499602dd57d6192d7b4ebef0c96bda75f62ed226f259ac99602dd57b64cb016eabe50c96bda75f5126580a0701c99602dd57d0f4935384be70c96bda75f2864b5ed3af8c325af69d7c24cb016eabde38e2b97c603445ca6546f74325af69d7b493188abad30409866f6551352ddab859ac325af69d7b2192d7b4ebd70c96bda75ea490ff0dd1160e2c6fbaeb7cada7f5b484e91583338c902ae690965831d9df28ec84d25e983905fc926cc93a4723d928cc36102495881b714498d847c260cb1dab5c95e54a06d83de33a5052392f08164e427e8920a1e3b370de545b711ebe3922ecb37df09d15ae6d8b5fc353e3e34adf45b7247751624845d7ce3fd2430a83b31092a1add0aa63b6792de54b2370ef66aa991c3a03093108ea657868ff),
  (7004687424, 0x499602dd57e24cb016eabf26fe7c7a753a932c05baaff499602dd5812170b2deabd926580b755fa932c05baaffc3f99ce197f95e4a6cd4d290fe673865fa2dea34bc29d3c8643a2d7b21fcce70cbf30fe673865f885c2cb7ab04499602dd57ee4cb016eac009b5f9e5750a932c05baafe499602dd58064cb016eac0b26580b7560387f339c3302ab22de2e142a4cb016eabfb26580b7560287f339c3301c3f99ce1980a1fcce70cc030fe6738660087f339c32fec3f99ce197f21fcce70cbf6f2190e8b6083a258152d131d2234920af55fce2cb694cabc8d6814a62912f33e95e9b755da0289925e983905f474aa9b2d4761fcf12d895aa6fa3bae5248ecb107d8644b1dab5c95e44a06d83de3525052392f08964e427e892493fe98c6af54061bbeae35164253a2cad53d295acebc88e9ad46e476445ac8dd17d24845d7bc3692430a83b2fc7488d2482a23b6792de54a968944136a54d9ffcda65448ba2183097e),
  (7541558336, 0x499602dd581a4cb016eac0f26580b75609899b149e703c4cd8a4f38184ffec9c966b26580b7560a932c05bab07499602dd584937c92665a9c88291e2164d899b149e707c4cd8a4f3832266c5279c171336293ce08932c05bab04499602dd582e4cb016eac1f1336293ce12932c05bab061ec4f150f936266c5279c1cabf41ae754e899b149e7050dfff45c8cd64cb016eac1b094707c3dfd0eb79a2c6f7c99602dd58411de983fba6cfe9b86f05ef932c05bab08c4cd8a4f3841fd370de0bfb1336293ce0d3a22123dc9b959de1224ae95fce2cb693a7e3d1b8344b46c8b2682178c535dea4b58acef091b5ac926cc90d42f4a293034625aa07f743727498d847cb574cf41425fde34a06d83de3425052392f08564e427e892693fe98c6af41d7bf79c1699f55e6e43084f01438235e87d584b58c684da5eb03ef1a2ab4bac43d92422ebe71ec7488d24829d3b6792de54ba514981005d4c191f80e52e6a84ff4129d)]

private theorem rows10Batch28_checked :
    checkBatch 9 packed10 11 rows10Batch28 = true := by decide +kernel

private def rows10Batch29 : List (ℕ × ℕ) := [
  (9420606528, 0x10b8596f5609608b8bd7b46248615077a8471c56f74c32afedf48e6155916b6ac28c37e52fb554283ade68b1be0df94bed54f81d7bf79c196a4bd30720bc0e955365a8dca18f3ab0bfa3b2c41f619342e165bd579d879c4412976b27213f44986fca5f6aa4b164253a2cab0998b4cbe3f29218541d98b4950d6e854d1db3c96f2a14998b4cbe34694a4c62d0d0),
  (9957477440, 0xdb3199a753a66835f09b09b5b03adc1571b3c3e016ac658acfb864de894f6d6fabd0e38ae5f18143ade68b1be2f4d176115851d7bf79c1970266109d2b78ada7f5b485aa93ee5f54853b3be51d90842e165bd57a128291c97854b27213f449a2c6252359689db3c96f2ab8ed257202268921175f39034950d6e854f9db3c96f2a1d28c0381a1e094a4c62d0d1),
  (10225912896, 0xf47f3524d516c1672a8a650ec0ffd97369eee50909a8a3ae7242c4d9894ba6b12bcc251c1f0f80c3ade68b1be4325bbbd45806e76731a2699d2234920ae172614a0eb5cbc23f4674452c5a9c61096bb58db25979528291c97858b27213f449c6e76731a2321db3c96f2ab4ed25720226a921175ef0dd4950d6e85471db3c96f2a1928c0381a1e294a4c62d0d2),
  (11031219264, 0x735d6e03547fac1a1bb052ac68766161e3a49abcec290b8596f55fa932c05bab09c7493579d84c6fd867aabe6f4b47971e051926fd33a89c2e165bd582a4cb016eac289b694eaf5871c715bdd30d0d44eb1ad86a4cb016eac2b094707c3e0515df7047af98ebdf769144e4cb016eac2c779fd2fa2fc13af04ec56f2d5bc66ab7a1527dc86692e8ea98df8c28497a60e417e1d2aa6cb51cd24ac40db8a07d3a3becc5067fb012e6f425052392f0a164e427e892e320285fec721035126e6391da4ae4044d8f48dd48754a9218541d9864950d6e85529db3c96f2a2928c0381a1e48bb63abf0f2),
  (11299654720, 0x1b378355b5001fb31aa34b94edffc833764cb016eac3006e9b4766982b55a9026720ec0ffd973742877f99cd301480a8dd6970a35fecf5a842e165bd582e4cb016eac2f26580b7561966815a5f6fa499602dd586a1fce469cc33094707c3e010eb79a2c6fa43f9c8d3985de4337ca6c165a0f9ff4adc3a44692415e2a60e394da3cd9fd0e865786ae6308badc497a60e417c1d2aa6cb51c937d49c929328ea98d9ec5e76b1b64b2f325052392f0ad64e427e8932bfb068b5de62dfae9b4239222d0c8a8be110ce6d884f27b2bf7521933a4469241501db3c96f2a24d9fd0e865408bb63cdb193),
  (11836525632, 0x11319d912d3f7aa69bb16a58deceac72cf62633b225a7b0b8596f55ed2b55a9026712f2169065329af0d3a26ab4da53c6bf5626d16da5b696c2e165bd57ee170b2deac391319d912d4001ef708ff26c4c67644b4f9b4987245ac3094707c3dfc20a587dff018fa30f69f311b45acd31a6a0a30b3d82f22b3bc24495cabf9c596d27c14ac0585618bc68a2654412b3bc246d6aa49b324350c116e328f1a58bc7f9934c7767a0a12fef225052392f0a564e427e893658c4a46b2d35e430acaa35af18146ab1852422ebde1a8921175f38f53a44692414d9db3c96f2a2d28c0381a1e680532a44398),
  (18010541120, 0x5774f9bce0779ba6d4e59e9e961e3e5734dd30d852ac2b5f3eed95132c1ec2bb6bd3cd627722cd43ade68b1bec35414f9457f386a4e919b02ea2bee2c9bd400ab9ee5ec74f784a0bd84d535b64cfb95dd3e6f3795b082fa6a568b27213f44a249ff4c635751db3c96f2ac0ed09fa684429d09e1cb10e4950d6e854ca5125cc3ca1928a4c0802f094a4c62d0d5),
  (18547412032, 0x10b8596f55fe7a535d1066eb5b7189353d0a702bd23c2ed71109624c14a4ef42c67895b00e6ff8283ade68b1beefaa5021fcff0e8e6735da68902a4d1caf0ada7f5b4856a945c3c547c3b3be51d90a1d65c89797a0e9b38a298dac1c07c915a249ff4c635749db3c96f2ac4ed09fa68440921175f39024950d6e854f25125cc3ca1d28a4c0802ee94a4c62d0d6)]

private theorem rows10Batch29_checked :
    checkBatch 9 packed10 11 rows10Batch29 = true := by decide +kernel

private def rows10Batch30 : List (ℕ × ℕ) := [
  (18815847488, 0x10b8596f55f0705f834c2c3b7e378655631018cdbf5d64df8e915d5818c3933792b2382fc1a6153a128e0f87beafaa5022456a0e8e6735da71d2234920ad95fce2cb69567630f930b1f17403c72d1e3b58db25979c96e5e192940c1c07c95db96e6bce7e292b0704b177254ed09fa68444921175ef0dc4950d6e8546a5125cc3ca150d798c61764883347691d9),
  (19621153856, 0x1126c8184ce56f4dff1aa74148427b45329adb8cba29e50b8596f55ff893640c2672449b2061338ca702bd23c0058acfb864df29707edd660c2e165bd583a24d903099c5126c8184ce13970bfeba9f156acba7b81624d903099bc56c039bfe0e5dff9aac678449b206133803a399cd769e0983aa682b91c58df75d6e95b4feb69089528b84068fa7677ca3b218497a60e417e9d2aa6cb51b0e91b134e7b2b5786858bf385c2cb7aaf4a5036c1ef1d164e427e89422406146bc303b6792de55a9da13f4d08912422ebe71fc9218541d9874950d6e855225125cc3ca2128a4c0802f294a4c62d0d7),
  (19889589312, 0x126580b7561b8155d389af8c0aae9c4d84c40ec66879b90b8596f55f185c2cb7ab098ec0ffd9737122b06620d4d26580b7561d190ab90468bc2e165bd583e4cb016eac38a13cdac25660f6a9035326bc6b23a177cce06718a5ac62aa25fac64d84a383e1ef999d66aa0358c6a213e24ca659fb04642bb3a44692415dabf9c596d29d4310bce297458b538c21303dad244517cb8658b5517a0b44a209b85aac8b78b84a376b1b64b2f4197c945470b564e427e8946faa5035ae4236d84512e139b6c7a6d70c52422ebde1b259fb046429e3a44692414f28626f8052cd4310bce29648b7b5556918),
  (21768637504, 0xd5aa964c5462b69fd83a7d1c558f813515ab552c98b043952cf865fa5a955be734c07441c91557910524071ab658acfb864e3297320d1a7a28bee4a85934a2d4ad26ab4892154cd6a52b6ef2faea02bfb7d23984ca49e64eeab856c039bfe1284a383e1efbc3901c5335745d81e2984ae3edd195b4aa1f6e8e6fa5315b4feb6909946a013aab627677ca3b2166956a436a93249b324e91c1704cdec08f67c8d2ba63fc497e80776f41d367145319d64e427e894a93fe98c6afb2c84a74595d9da13f4d08947bed60c03a67c8d2ba63b34950d6e85499db3c96f2a7d28a4c0802fa94a4c62d0d8),
  (26063604800, 0xf07dba98b6844bdfbe26bf2754c4800d9c6cafbe16bd8350e1e7458229727109a7915dd3e6f38311e49e2d8d46afedf48e61484a383e1efb1aeb25b9d121400386b95b4b8254c82ad002aa8ad110aa4bd30720bb124d992748e2765883ec3233a6dc329af2ac9c84fd12a4ed9e4b7956e9a580e891c1490c2a0ecc124a86b742a40ed9e4b7951c94a4c62d0db),
  (35190410304, 0x5774f9bce062bac54c969eadd6a8bf6cbcdd6de12aa5ab52c1d193502b50c552ebc95b00e6ff82071c572f8bf050bbb287cc038034c649bc24bd30720bc8e955365a8be74f784a0bd4492b1036e2915dd3e6f3790e9b38a298c656b00ce7c1a49ff4c635771631291acb5d76533fc52569218541d98a4950d6e854da5125cc3ca4528a4c08030294601c0d0f8),
  (35727281216, 0x10b8596f560485c2cb7ab0c0168efb0f370a702bd23c28b829428a5174a06db246b215b00e6ff82c71c572f8bf2f632c37ab4d0e6c112e5a9159de1236b70ada7f5b485094526068c4d4ce52572d1c1d65c8979799281b60f78de9cccd8992b149ff4c635769631291acb65281b6862450921175f39014950d6e855025125cc3ca4928a4c08030094601c0d0f9),
  (36801023040, 0x3d304a55a5588cbd1b2e6dc465e8d9736953d1f12ab183952cf865fe88cbd1b2e6ec465e8d97370a702bd23be5094707c3e1d55f6c4b9ac0c2e165bd5848d81c8d32994e234ded64f33729e00d2b12d02ea335a5e232f46cb9b26b9cd31b60f057a16c8a9d15aa4bc5f3e439b044b96a6921fe1ba22b1c58df75d6e15b4feb6908128a4c0d189c3a925ec3b080457662495c1d2aa6cb51a51dea2b1d82871c653b047f1c715cbe2f425036c1ef1b528291c9784a05979ec8c9d2c62523596da5036d0c48a52422ebe71fa9218541d9853a446924152a5125cc3ca5128a4c08030694601c0d0fa)]

private theorem rows10Batch30_checked :
    checkBatch 9 packed10 11 rows10Batch30 = true := by decide +kernel

private def rows10Batch31 : List (ℕ × ℕ) := [
  (2994932800, 0x39a867ad4d5469241bb29b861b93a6982838d0e79cc2cd5837670ccf28d2af9899fa55a19e3934a223c80df9a7111e406fcd64bd5e33de690d913c4373a519509c14a7c1988d205e0a1bd57e34a74a3aa621634dc76790f889ab111e406fcd487a2b173a6994a0acafacfda75531e299e39a867ad4681e00c345d01819722f2af692ebef678806584eb235ac01d02653fe35b03e857ed09071c572f88d63b3c87c44686ac1bb38631232bcc81705d2ad0cec2806d3aa98f1462041ab4a99ed0f8b8f2fa80ce9fd0b311c0b27213f44332ce3aeca4c2274b9dc44e58b6d531ae30876d763210e0),
  (3531803712, 0x3952f47052f7513b4f5302ba2fbb55b81475adcf5ea5f107d1ff5d2e46ecc007a6f255a19d8532d545599f4a008ea98df8cde87a2b18a2973787df1eb4dd1bb2f484a601ac08f18dfa6f0fbe5629f23aa620af4c1b9cf7ff8a6f107d1ff5d2d4492d4de2baa300ebbb35d61e8ac628a5a3952e11a4760f403665d122d79047bafad6e1c26c37d61fb829ad2241d02653fe350ea94a6651b071c572f88d83b3c87c446a5b8a787de2fadc384caf151549f27fe912d4e2562851d5af20926a2a2d774d1f517ce935002c1c2b27213f44341e00c345ce21f63c4adee5cfd56b0b272e3d857b251c4),
  (5933042752, 0x3ad0ad11c401183c042e561926d8f4aea0dee45730e003ade68b1bf6358c896653e5b8735a0a740eba8cdacd3163b8a7bfaecb32e8ee352d57e1b75a23babf9c596d0f8eda10aa23da95a5d6513d4),
  (19891686464, 0xd12fa70c462a55d7b15ce54c1a0e531a2b1da36998d1d6abafeac36178893d6e054add8fb066f075bcd1638154310c0c99bc52de0411e535645bc5c21cac9c84fd10e55fce2cb68766db1e9b5c18),
  (1937968192, 0x9715ee01c4a90c53c05e3019270003ae98c96f35a0df0e9b70ca6c223b35a9f45355ea8865ad9b0eba8cdacdc1278f50b86eac04b27f3378593909fa230964253a2cb04eda10aa23dc76d7632112b),
  (3011710016, 0x5a20ca85b7f2b601253f2bb2960634d890dfcc0cdaba2539dc07ce6b48abf2606eeabc94cae588871c41368c40a93ee2445d069851c0d2e9bb811f4d5818e955365a9aa9157e4c0cc95914593aa6dbb74e0a818403ad0ad11a6e3b3c87c44ec5a9e11a4e9aa444327e2d3d705ee8e99cc93e9784dac6593909fa22fa4ff7a3fab0981f42bf67b43e2e3cbea12),
  (3817016384, 0x6fac95ab8459359b123188eccd310f7411c11c200cba9e97a5ba6310a402f3edc22c87d7fa589471c41368c442aca0c2362287522924312ac87234d1398b3aa81446a67382f4183534d819068a7306b023c6383528a418fba6ab228aef14e9389012899a09f8470fbf4d5bc3ef96ac1a944fdbb212c593909fa23125f0d1c7f00952ccf9018049e979426462),
  (5159193664, 0xdd6dbe02cd6d03eb9556354a2908f86ef2a4fa5099775dc08fa6ac0e7448dd984cc5914593aa6d0ecd6a7d14d876790f889ce76849b8ea553d24d4ca9001125c1a16bd8fb1ebd6a80076d7632112d)]

private theorem rows10Batch31_checked :
    checkBatch 9 packed10 11 rows10Batch31 = true := by decide +kernel

private def rows10Batch32 : List (ℕ × ℕ) := [
  (5696064576, 0x19478aa6ecc414899a02e394a4ef42c6f0bd1e5086b9ad6418e7bea7247efcd0a57b4d81abc2abfac87d7fa54d915af7ef4c066aa6a886b423ea1eb79110ac9c84fd11913621fecf80076d7632112e),
  (5964500032, 0x3ad010d5c62f7b8420a5d40eb71b371c4875a15a237441352da0b66c1d68086ab615e102f532602c87d7fa54d476790f889d4bc1d64eb4cf4a27edd9095ac9c84fd119928a3fd353dc9e94abff3d7),
  (9454160960, 0x8fd4efabd56d03eb9556388d473c162f0b0f3841d5765dc08fa6ac124a99a1bacd243f37de5ac630fb250a3539879c4412a1293c7a85c37949f4bc26d62ac9c84fd11b8b2129d165864cc594cb23c),
  (9991031872, 0x3d8f3ab6d02c45604686338eda85d430f23747b2a98d16418e7bea74744e482cccb549f72faa8091fa8a6df93476790f889e0a937cda0ce04a22ee878f7ac9c84fd11c0cb60255d82a76d7632112f),
  (10259467328, 0x1388de60dc74f7728484e264a07cf566eb85239a1a38ed64391a689ceb21c6a0c4d94a0598c912bbb74e0a8183028d7d815c067d7cfbb0d2e4a27edd9096ac9c84fd11c4b2129d16588945b3a2412e),
  (18044095552, 0xde00d641c5aca3ca32866c8764d9fc5c4ad56d5b4ae10e9ec26f9c0e9d55e4f433f192ddc2825f1d36e194d830766b53e8a72b55aa701b604d2d35c51002c9c84fd11d527fbd1fd5889d3cf24b221),
  (18580966464, 0xdd4833c4cdaca3ca3556718d13bbf2aeb9a3b93dcb8c5882a2aac9d66ba901264c14a4ef42c67a300efee25934766b53e8a746b9c1c4b4f9266e9d9d10a28c1a3b410b5460cd75082a76d085511ef),
  (19654708288, 0x111c6f043dd038cdfdc52ea1c558f813898ada81c60cacb26b381366938a63cd83131d3d894438a0ad80494fcac71afaadf5d41f68fc9cee8310544e513b03a7c7390a7671507179cdf54c8a4f9a873b811f4d5839822f87e6a7c716bae984df76e9c150307075a15a234ed8814a3e59d84cdd34322185abc342c5ecac9c84fd11d16ad83fdf7b24cd976dfa18)]

private theorem rows10Batch32_checked :
    checkBatch 9 packed10 11 rows10Batch32 = true := by decide +kernel

private def rows10Batch33 : List (ℕ × ℕ) := [
  (11826236480, 0x2170b2deac408dbf281b5db7afd8bb7b103b801c1738ec1183e969a7e117e3df7e4e0a40555669f86dd53d1d841645ad3a89a212ee82fd61054c1c80aa8fac9c84fd10055db99ed98f29fcba738401),
  (18805558336, 0x3bde01ff0e116db3183266a58d55de7cd3359cc3131b42631b82f64d560e0d5368908c01c660240),
  (26858622016, 0x42e165bd588cad785d5b6561185cd835150dbaa7a3b07b056c9cfafd964e427e8814b0706a9b443),
  (27932363840, 0x612b93a6712d5a6b6275d807ea8c94b3403f6fde019ad6b75df17ac056bc2eadb2e02aab2d7a839d12c1252cfc67219815ac41b754f4760b4ea995019f32495881b67cd64e427e8812ad757a1bc5c),
  (30079847488, 0x1704b5bf6704f14d532cb80040087adf2c2ab923b318c16b75df17696b825ac66358553d44d06632e0b22770d451a0078eda5a1b754f476084d4e836390da754d327e7b13aa68ad543cad757a1bc35),
  (11838819392, 0x5330ca7389c0b7f0fffca2bed88148b775a0e3c965bba77136875481610a13b0a408c08a24123e),
  (20428753984, 0x5efe07f38f1d79e331cca0b21fb1e55421d9adcb61a01641471bac552570a94aa42949de6411fa),
  (22039366720, 0x126580b75627556b6f6331023dd74973a0555adc818c408f75d7a2e810eb42a367163044ef9638a16b75db39c4ead8a17f9e2056c50e9ff101d1109356d3ce888543769eebcf198e649590fd8f2aa1958b919c593c37061a06a7c6e95fb22b4f0dc18762a9f1ba5801a2d3dd22b8c05c9259051c6eb1639fd734620b9cfeba84105d610a13b0a3a4cd94412b16)]

private theorem rows10Batch33_checked :
    checkBatch 9 packed10 11 rows10Batch33 = true := by decide +kernel

private def rows10Batch34 : List (ℕ × ℕ) := [
  (26334334016, 0x61471ac17140fd517c166d07ea8e83b36bc5354cb3758e88849ab69a74442a1bb4d02cd06f019a2e0b1d96550555a7a334ac4aad3d6e0562209a622e1141d25a314c7cce92d1c2a3e6adcec378d2a),
  (26871204928, 0x6e0c3b158992b7f6e64aea12d6e7fb60053ec7280e6527fe590bd0fd6b8393af7a0a7d8e30e437),
  (30092430400, 0x1e6f48a986fc0aa2b78365b055162c9b2da7fe708c4ded704b5bf66aab825aa7735575e78cc7325ae1e04730cf037061a06a7a1b830ec553d4ea9a693516a7696c97e7c93b4b56af3e492b854a551c),
  (1908804672, 0x20c5098eac4a9be0ef9c3845e07ad699c48d2e032ece0870b2ca78c1a94525a9bccf56680faa2680ecd6e5b0d14b18948d66622bbc61a14bf57e1b75a1ff964253a2cb89293bcc823f894a4c62d131),
  (3519417408, 0x3ad0a8d9c5b06284c756275e0e8f305c50c96f2d30df8e933a7a4c9eacc2676554149e226891b99d9f5a664d0d431384186b4079782b45772b2b3b97589164253a2cb95293bcc823f694a4c62d132),
  (3787852864, 0x122b06242d5034bbdb4c5d21a5e458a1be85bc616e2e196438d418a8e1d66ba38b6a1d98275e52b1d9f5a664d10b18948d6664940db4312594a4c3407503964253a2cb99293bcc823fa94a4c62d133),
  (7545949248, 0xeb55d7f562d48f4e16775586ad41f32dfd293bcc82d56a1dcd7c5e32932c05bab14bb801c87b8b64cb016eac509f3278256320eb42a365bf8e206a5f2d1d6438d418a901ab9610eb6b3d65ecd62999f3d1b08f93d5984328ea90388925b23371d9adcb61a38ecf26560cdcfafcc5f9a6691e9c2ce9ff2b2b3b97577964253a2cbbd293bcc823fea1dcd7ca465),
  (9961868352, 0x20c5098eac622ac466f85dc7b014ca931a3b801c1738e447d1e8046a87499d3d264d549f72faa6c340eab1f3829386e969ab0adce55aaf5eb54c1c80aa21252778a2f014b2129d165d294a4c62d134)]

private theorem rows10Batch34_checked :
    checkBatch 9 packed10 11 rows10Batch34 = true := by decide +kernel

private def rows10Batch35 : List (ℕ × ℕ) := [
  (10230303808, 0x20067e3d0cd4325650f7dde7a64f541b353b801c1738d85ac7d9f14aab21c6a0c54a1d98275e52a8fe75deaccd553abe448b0058c4a46b3354a4c34075031eb940d444d4b2129d165d494a4c62d135),
  (11840916544, 0x1dc08fa6ac546cfe890537b0eb1d6866eb23866f6ff8a0710352f967cb21c6a0c54c5ea9d13ca6435973090d945181148b1ae658c4a46b3374a4c34075029ffde2283480b2129d165d69e020e573d5),
  (13988400192, 0xeb55d63362577023e9ab15b6cc48ae18c164cb6fe3cd69e09abf2e6b891e5503f123b811edcd8c1b06c6471c56ee047d3563f91d2ad8f71205201723b844fb2c0f6e9aab21c6a0c54b5de7bfb9b03022cb567784524cbd99bc988702223964c681d563e703270de178f52c767932b06727f6e3cd54071d9be579188a52778a2f01cb2129d165e4463d7f812f2),
  (18014932032, 0x1e29157996febd75e68537b37f3a85c3181bf9d82298c16b7a481967c92b8550ce10152aeaf7a5e24ae15b3b84054abaf62978767d69993484a4ef307e00a52778a2f004b2129d165e6949de641202),
  (20430851136, 0x20c5098eac78a1885e715e234ca9824b5b28752613995475c806fa6ccb21c6a0c5520eb35d1c5b69d2674f49941293bd0b1ab0767d69993464a4c34075048ecdf2bc8c54b2129d165ee949de641201),
  (21773028416, 0xd5aa964c5d219d0cc8531894f6cbe0d9a867433ca0c6253db34c966a0eb42a36717a1c298d178ca1d938b19bac567b7a87e242b3dbf05f1224845d948d4d2422f7306a67499d3d26524a4ef42c6acae0a5f2315212570aa19c14732db5a4cdb495c2b677051ccb715db36c766b72d86923b37caf23174a4ef307e01a52778a2f00cb2129d165f83df2dfb7a2b),
  (22041463872, 0xeb55d7f56271ff7f0dab1a1544f79498d07fdfe30ec685513ee246344a4ef320b56c2e165bd58a1bd22367fc5123a9663563f91d4b239b1fa3089d4fcced1844f50a676b21c6a0c54f4b819e20aa7958b919c59452570aa19c1c8a0b7df3e0e495c2b677072282dfed7838766b72d86949498680ea0d4a4ef307e02252778a2f010b2129d165fa40edd05b2fd),
  (26067995712, 0x1ab568c286fa870a5da5e7043853175f3842e165bd58a53b2f78406a49d97b5183525c34fb5159a2d5ee1c62da52570aa19c1692b856cee0b4d4e5c5491425277983f025293bc51781259094e8b2f8)]

private theorem rows10Batch35_checked :
    checkBatch 9 packed10 11 rows10Batch35 = true := by decide +kernel

private def rows10Batch36 : List (ℕ × ℕ) := [
  (26336431168, 0xd74b81c17141541a47767d0aa0d4deb3e9a6363c958c9289fda3297a944fe9954bd590e35062a9b05a38ce355d2570aa19c1e92b856cee0f4a4c340750625277983f029293bc51781459094e8b2f9),
  (26873302080, 0xd73001ae7120fd5176767707edfd8233ca341c7f2f8dcd1d12e2b654944fe9954be590e35062aaad6ebb01f58514185bd1c00d03aac7ce124a4c3407504208b04acb0fd46a00b287b059094e8b2fb),
  (30094527552, 0xd5a6c7bb3826ad3621b9c13b811f4d58b170f023986fcb265bb75e6c5932dbf8f3634acad4e2e1872a59f66c603952d337630876736765bfa754d34accc13aa695c46529d53475e329590e35062aa2765fdadad453b2fdf5d6a29265eccde494ead124cda1a4ae154338192570ad9dc0c9498680ea0a1d9be579189a5277983f02d293bc51781659094e8b2ff),
  (1925581888, 0xb3968782c44169c60a2e5c1904aaf3aec075a151b2e01a07558f9bfa58d55de7ce95c8a9fc8ae4826525c2f3f0ebf492b6674bc0f6c674c6593909fa20da76a7976d125779561667ac94a4c62d139),
  (2999323712, 0x10b818bdee3091d4b239b1026c0c92cf7664752c8e6c444b9f867063b4efea6d3b3448ea591cd885dc00e0b9c6923a9647362326deeb0cf2c340c3ee6592470b2c6f4c209c41bb28d373ebd3cbca6bb40eab1f37f128a418fb9dab22d69d450404a7ee766fe8ebdfbce0cecf86f0535a70b272177840f593909fa20ca76a7a57d1193c085a728c0793ec8509f0),
  (3536194624, 0x74de7df265b59359b12336c8ea598d589835735e59c56db1e7d466204efea700b36bb801c173881218a7865cc3124670036263441a7a1b2db40fade4d7e1acb3df1cc98949de858d5a3f55ac2ee76340eab1f37ed28a418fb9d8b22d69d4505710a6a857262f54468e97ed77a32576bf03b37caf230c593909fa20d0ecf26560c2451550b246189dfd4ff041a),
  (3804630080, 0xb265b7f1e7077023db9b188758e6de377523de8202d58d9ed9e8a6314f971672f38499602dd58c1d6a39639c6edacfd487e37894a8c79b182513fa655399597e3f18a8c9b10dc175463ebd3cbca73336301cf38204ef34d5266cb22d69d45061c438a161a40e237d060cd97a04e2f7c109498680ea0e593909fa20e1596aa52cbb889f6e0625dc9e97942641c),
  (5146807360, 0x780ad916c567acbe5d1eae0d5cd6cbeee0c8241fd9781a061f732c947448df874c459390bbc28a0aac7144d7bd3671bf34aa0481503db4f559390bbc2082c9c84fd1075293bcc8241e94a4c62d13a)]

private theorem rows10Batch36_checked :
    checkBatch 9 packed10 11 rows10Batch36 = true := by decide +kernel

private def rows10Batch37 : List (ℕ × ℕ) := [
  (5952113728, 0x1dc08f6e6c64da2bb47cdd60eb7731d5c5368a24eef75819c2cd0b66e80ccaf8a5891f637bf8db98339132f6cdd645ad3a8a103ec97c69373243676291152c9c84fd107c90e12bb345494a4c62d13b),
  (9978645568, 0xe9bcfbe4cb4f62ee142e7b2b7d0e14ae7043ce38299eda07d6f26bf4d64da32c61c1926fe14a71b40eab1f37e9645ad3a8a18324731e0ce354c1c80aa2bac9c84fd109952f8ef818ae94a4c62d13c),
  (11052387392, 0x123a9647363191d4b239b193115802dd8e4aebac4e0cb4ee047b7363317f9bf23311c8e9565738c5dc08fa6ac7cc44f0f68e397700382e719b886f125d82904d35d2aa74d6021cfe60f4bae8f07277b40c3ee65949c429a691c147c4ce06861d41339ed069d2c8b5a75142d2eb581399dea9838e5346d59390bbc2092c9c84fd109552f8ebfd8da798fa752130),
  (18031709248, 0xada20676c609e2369dd65b8764e2c65c02e4130787961a061f732c98b5b5715934c0339b4a9abb1d25b70cd7f180f05c3d6bab81e95d3b3a59390bbc209ac9c84fd10a4767932b061a9ff32523223),
  (18568580160, 0xddd18804cd0b26b362467278a44b5a6ee1a175684d9a0e9335dd0bfc74d79c6ccd84a4ef42c6ae1b23af5fb804d6bf3fd5bfc6b9cca244d83d307e549082c9c84fd10ac767932b061c949de641210),
  (18837015616, 0x1382dc7e0c72a9838c376394604522eb552a73b18258ecb1a146099dcacbf1f8c5824d93dccdac11d25b70cd80cd9b96ceac066b39862636c4a4c340750aac9c84fd10b0acb5529664a45124db5325),
  (19642321984, 0x10ec9b3f8ddd3770f13e6eb1516dfcd79e4a2cf5100cd0b26b36246715c10d2776f01be26fd838dcad155665c4c714d2c1b5d87700382e711817a1aa9736da07d6f26c0874d79c6ccd74a4ef42c6aeb046b91d539d6b6ae2b2ac4714d2c1b4fe3a4b6e19b0296355779f3bd703d2f85a083b37caf231059390bbc20a2c9c84fd10a13a9e3db57d6949de641211),
  (22058241088, 0xdfa9568cc4112bb4ba95ce5b07e2633119bf5e9405880e8884948986bd77d0ea4ed517dca5c687b40c3ee65938e891bf0e98658d55de7ced231ffb5990bac9c85de105964e427e885c949de641217)]

private theorem rows10Batch37_checked :
    checkBatch 9 packed10 11 rows10Batch37 = true := by decide +kernel

private def rows10Batch38 : List (ℕ × ℕ) := [
  (26084772928, 0xd31287cbce10ed4febab8a3774583fb2f9a636c22d9c13b2f784069a7499aee85f92562f96565eb40c3ee6594d3b2a965769a7496dc335f94d4e5c549102c9c85de106164e427e88629a9a47b4a20),
  (3099987008, 0x20c509566c48e0e52c9d5db2a7b913a7189aadc691b97007b5a89765e3859637a60a477a89cfe6b0ec2029f17b57e7f2b06a1ab35b7c72d4657e1b91c202ac050ea57148b2129d1663c95d99f94bed),
  (5247470656, 0x2170b2deac6a72cc057067787b1fa57aee374519b997819b04acb2c8e3b0808ba61401e26209ac28ec2029f17c966b71c0dad8bf3f60c2d1457e1b91c206acd713d8afe0b2129d16646b602a57d3f7),
  (10079308864, 0x42e165bd58cdc4ce9c92c26d6021b3c61375d718d02f9aa73c60152b56028752b89ea1bcd4a844f),
  (10347744320, 0x40a40bde59e0b10ec9e29e6b21c6a0c58475d718d02f72513fb5188f56028752b89859094e8b321),
  (11153050688, 0xcb8d3874bb8ff5834376395d965b4673dc2e165bd58e5c4ce990ec289d16119855c6b010e7f2f8baa1f6655850f8b7fb17c34ebae31a05f14eb12c78626abf0dc8e10c96028752b89aaa1e366ec5e),
  (15179582528, 0x7167b13c384502e01a372e2327425997824cb016eac767f03886d6623fcda78eaf0274d03a2b8ae3a490f92c76aa1ef7d865c307113b29c235809ac717a865dc1a9ac2caa25fab64d7517ab071ec3022cb5d7f8313a2c985dab49dad7f36cd70c3521c1f060ec2022e9859d75c6340bd44cdb74b13284eb153876252befadd550196028752b89459094e8b328),
  (10091891776, 0x42e1654cd8f8fd6c631ab0ed7cb0aa06a63f5a99da6c3a70c1a66b700eae3345db389c2f7f455c0)]

private theorem rows10Batch38_checked :
    checkBatch 9 packed10 11 rows10Batch38 = true := by decide +kernel

private def rows10Batch39 : List (ℕ × ℕ) := [
  (2051411008, 0xfb4174eac7e4d006caf6205429009bae7861824a81740b1b9d762c98b0a40e4e4e22c44c22ae668e16594f18396e76244da6e0fb8398ace53b54c5e6209adcef4e0af753b53cbb6888bf3fc1753dc),
  (5272636480, 0x2cd847c8d8b0b1b9d762c9458898455cc72c44c3ece639daa62f31040ed531ea08209451fcaba3f),
  (1904806976, 0x395cf4a3e4c5755d59bf270e5ecac45930faa80b7bb9659cb41d24c51c715bdd30e4495be8ff360b3f126b298aaef7e4e3515891c61eda6c238262c6b3a46bded438c1f1256fa3fcd7471019f5e748d44ebfbd41e247187b69ae19ddf52cb6e6b5e182066325dbcc5492f5ad3bf3ca98d0b8596f56403a555741a149d236269d0b8e991c9d8852b27217784b73a555903a109d23634ad090e991d0e0842b27213f44b95e16c89760d8ebdfbce0c007c0f1a633e0bc0f5ad341b0896e1479f08f8b544ca7c164e42ef095eb27213f44b14a24b9a048b2efa3e29ce6528c0381a22c94a4c62d129),
  (35190803520, 0x395cf4a3e491c9f8ffff258e5ecac45924a14a0c6598c38e2b7ba61b285dd781e631429426db31871c572f8c3650bbb287cc638034c649bd1d414c1cd900e9555d06832748d89a741e3a64727620c9d2aac81d064e91b1a5683c74c8e8704195d819fa149c8ebdfbce0c0975baf69e27274c143fe4af3a60a4a2257a5125cd0246528495a9323894601c0d119),
  (35727674432, 0x4790e6594e72b44422666c0d6ee6ac784e22f51c54a2e568887d0cd71addce39ef88e37ab99787622f51c54a29117a8e2a51688a5b3fc28b1b015a4fb800d7d1e855c0047c00c8b4e788bd471528a8d762fe3784cad6012c79b0d62c0f6ad071aec60a7ef895ac0339f35e2296cff0a287499beba4283a4ce11f21024fb433a88652e5312a17f83af320d230385c2cb7ab219d2aaba0d0a8e91b134e85474c8e4ec4286b1607b5649357f3a4e3248e991d0e0840b84dba9dcb74bad5f6d5fe25052480486528540910234b27217784b63a60a4a225a0f81e34c66807c6ec65734094601c0d11a),
  (38948899904, 0x3952f6326525c03b10966e2e0a5f231371700ec0a19b8b8297aca4dc55fa3482ac53cdf86042cd1e718439d668117ce0e6cbd08be715465e9d266fae9094e933847c84a9a23b842a324d0b1b9c9191d414c1cd909b1ee7e07562d8fe576a2b16c7b9ea0d58b63f956a0ac47bcae46b418942a048811d3a60a1ff2591d30525112c93ac6ccc11ac9d5caf9f8d6),
  (5683743808, 0x26ff5ea038dd53a0e7e3afc7e187894d79),
  (13199936576, 0x306b62d05ab15996cfeaa34b22d69d44fb)]

private theorem rows10Batch39_checked :
    checkBatch 9 packed10 11 rows10Batch39 = true := by decide +kernel

private def rows10Batch40 : List (ℕ × ℕ) := [
  (14005242944, 0x301d7395b88945e96d1d99cb22d69d44fc),
  (1938230336, 0x482d85b55911278031fbc4a94520c7ddd13d92a92ff12ab22dd4d133d278f50b86e09e042b774cf),
  (3548843072, 0x22b43960fa0928174de1c4e949de858dd619503ab61bf9abdef1d6dcc53a40bdb6ee81b346cdcc8),
  (3817278528, 0x3363023fb915597e3f18ba49e042d395d21ac6748c1c3a503bbb92959010cbe604a8949de85d254),
  (5159455808, 0x2bc94d1eda0994b0352ac5a7d8f12c0e6b3ec78b227359f5eb1514cfcfaf5919267e88292038b42),
  (5696326720, 0x2a4fa5099a0cf05670b17087d8f12ede6a195032e3aee9df999e32d8164e427e89a6949de85d255),
  (9991294016, 0xaac9e44da2588c78010c6248790fe3681625175faf18aa4fb97d53e564e427e89aca97c77c0cf9),
  (1898125376, 0x10b64061164f85ae9420b278759bdb0b919e2fdb88f4a835414f945411aaaf4822a0b667bcf609646fe00cd067838049fd833c1d9e4cac129b3d8bee9190471b71b1c5de38e26b5e2ef4a5260446920ea96171cb947558c72e5ca76cf258b26a5de8c770cfe9da13f5847eced2572023f692d280bda633b6792c592ea5036ca70421282920d821094a4c62d13f)]

private theorem rows10Batch40_checked :
    checkBatch 9 packed10 11 rows10Batch40 = true := by decide +kernel

private def rows10Batch41 : List (ℕ × ℕ) := [
  (2971867200, 0x10b8596c86491fc0ec8c5978fefe95a2cbe193b36f768437c251ab60c1c000efdb0607405619ad06193b36f76810c9d9b7bb3f864b5ed5d9fc2d90184593216ba5082c981ab85182e4a864ecdbdd9f432766deecf6192d7b5767ad78081e33431aa0b0941a88d557ea60d46193b36f767838c0da7a2ff1d45695997a25149803b03128c0375d818766122f620367b17dd23200e36e3638bc871c4d6bc5e494a4c088d221d52c2e39718eab18e5cb8d6bd89e9d5c2b9b31ed726a36ebfd9ba059b796db5d02d27d5369e21a92d280bda684a28286f92fa5036ca7041d282920d820e94a4c62d140),
  (3777173568, 0x10b8596f56460da97cc3d9f06d82d49ecf924849212d1634102c5c5481a1262e62a42529318b5a286bdcff0f4a81989f187b690ccf457bdb4c2d90184594616ba5082ca29b19cf4227450c79e689b924560b66355d22d98e11aaef18719ac33229839c11da194c8abd8ed0ce1e188c24b275052d5226e49472cf42939d1bb74427fce8f931613fe58b538c227249e42b607208e36e3638bac71c4d6bc5d694a4c088d231d52c2e39738eab18e5cb9ced9e4b164d8d3b9b4b12e63b427eb08ff1da4ae4047f92484921228675052d522634a28286f92f25036ca70425282920d821294a4c62d141),
  (5119350848, 0x3eb74625b346630f83baf9331beb05d7c83a02b0cdab2cae4437de176578ff8ef0b87405619ad0a193b36f7ab0558fa354cda2ae6b7d266d42d90184593616ba5082c9a2048e3dd5496a7156c2aa40d5053e515946aabd208acb0c9d9b7bd570e8e674c59e874aa28e2cf5a76310aaa8238c0da7a2fe1d45695997c1eb81b53cfe0f597a7be7f01fb85e0aa2b67b17dd23210fe7890952747f57bf8a93ab5e42382dab1d52c2e39748eab18e5cba4ed9e4b164ded102d1815235af211c3a3d2d77516dd1e927d5369e22292d280bda653b6792c59321eb81b53ceb8f597a7be75c94a4c62d142),
  (6998399040, 0x499602dd592447c9a2f16688dc480ea4e746ec8d2d273c99602dd594a4cb016eac9526580b7564c932896d2b26255a03d1d5364cb016eac9b26512da564d4bbf3af3ea6c99602dd593e4cb016eaca726512da5653932c05bab25b3187c1dd80198df582ec00256214fa334657221bef0032bc7fc778024883d649c9326580b7565047549fc0673a3af763c339e4cb016eac9d26512da564e9220f592725499602dd59464883d649c9b243b0d54e4d9220f592728c9107ac9393248761aa9c992441eb24e4f3a258152d021d414b5489c1251cb3d0a4c5a2c9c8b42f2d1d2c15a178c8c8d796c047181b4f45f43a8ad2b32fa4b98969725c25c8dc6392e0ecc245ec408b1490edb640305d9f7fa1818323ea7d0c129498111a4c5f8a35294302fcbf864a181db3c962c9c1e09b8107c825bf6833042f2e021f682179de6ae0bc45d27d5369e22475052d522663b6792c593325cc4b4b92c12e46e31c96079b0d87f917),
  (9414318144, 0xde3bdec44e707ddeae8a79bd2d1dd573697e89eb68af81d015866b3f4a5262e767bb7859f5a539c3acded85c8ef4d0b12ccda0e95451c59f892bd89e0ae07515a5665ecb360d4e7bef3b30917b10033d8bee9190c49a67a7a57094a4c088d291d5631cb97b1db3c962c9b4ed25720240093ea9b4f10e4969405ed339db3c962c985282920d821c94a4c62d144),
  (11293366336, 0x24af646bb2f81036cd22f9257975da93ce040db348c290b8596f564712699f98597a49092425a3203c5fdbebe48bb63cdb6a080f17f6fb0a4081b66918012bcbb6a2ab70206d9a46177902ea026f73c81750138311787f3bdaf901e2fedf60084b7bb527244078bfb7d85de4429521c183f81d7252b73a8296a9138a6f92eeb92787f591f1a56e6ae6308bb201c606d3d17daff38f05779557db12329488ea98d9ec7549e42b607218e389ad78bed29498111a50bfa8dabade54459e810d74239d9c3f71d4f5a084601a65a0f9fc32993a8296a9133a5141437c988b474b0565328bb63cdb17a),
  (35184121920, 0x10b8596c86526630f83bb0a331beb05d85195c886fbc28caf1ff1de1458f0f1bca8cc2d90184594e16ba5082ca6f0015bb0b69784cdeb9db48e30369e8bf07515a5665f89452600ec0d4a300dd76068e84f52c190871b71b1c5da38e26b5e2ed1d52c2e39768eab18e5cbb5282920d827093ea9b4f1134969405ed3225141437c991281b65382189414906c10c),
  (1931679808, 0x6bb4415cc5a35eeba1e62d0eb79a2c6e9075bcd162df574c912b74e81d685688d480eb79a2c6a40eba8ce60da475efde706d2b7f9d0fcb6a593909fa291a738dbe6e4e0eda10aa23ea76d763211f5)]

private theorem rows10Batch41_checked :
    checkBatch 9 packed10 11 rows10Batch41 = true := by decide +kernel

private def rows10Batch42 : List (ℕ × ℕ) := [
  (3005421632, 0x38b8d7ac62c59359bdcb3bac9c856259dc6eec33e6c7437b3e64363a69d8bb60b1e0e35137798ac71c412fcc56ff80a4ad62a78bf6de0716875368dd355047c906b5666915832ded1248b666276893ad56275d9283ad0ad11a961d6f3458d4b60290ba97063012ce60b83177a3240ec8c76ad6e041f8593909fa2910fadc25babb13621b82e8189b03207740c),
  (3810728000, 0x10b8596f56545792c0823152bce869d18a95e4b096ad56af3a1e256ab8759ddfa6e92bc94cb998a95e7398acc54c0eafc52dda8759b6eb6e93b811f4d591964e42f4ad143ae9d1f2b6b1d7bc6c95b5bb810bc5d9183ad0ad11a981d6f3458d4c1d7519cc1b58ebdfbce0dad6a971abba8e944fdbb2272593909fa29225141437c9c91d531bfa3e88ebe276d1f4),
  (5152905280, 0x15e4b0532ccaaf3a1c096654a5262e76f13fde11095aac3a9b46e9aac949de7fecf84a5262e767c075a15a235383ade68b1a9ce1f72a6568b3b56b7020fcac9c84fd1494eda10aa23ec76d763211f6),
  (9447872576, 0x11b51766dc74b27215896788eda85eab0fa3747b4238e83a9b46e9aa24a99a1e7d134b886842ec1bb810bc5d9203ade68b1aa24ac45a4fd133b56b7020fbac9c84fd14a14671899981c76d763211f7),
  (1904547904, 0x1bc7ce9669c2c076e6ea988f315d2d2d407cc2e1db6a091582f8c6920e9543f1348875bcc8bda442dd4af5d6ec1773ac48b76893f06491ab9bfa0884d4d15ddc8872c16afbc42c660b29d3b15debf1550d7d3b5f959a03ea8a88552c8167b5b2adaeb175adc49f83248d5624fc19246ac74db3a28ae059390bd2b469d8c3d6b2b60ec8b25415ae76cee70dad73a6dba5f96b1d771f1ccf8928291c978b8949de2b8c5c3b1898219669d91734dcb30ed9e43485989e8d7fe8aca4f0215ead652529318b48b5289fda8c4ee92fd62941974a282775d3aa514972f064128c037c031e94a4c62d18f),
  (11031353408, 0x113d00c5d5310d985d6c34c8903947533922716c420a641b75652569989e8062ea99099e134873903a550fc4d321d6f322f69989408e8aa98b6cc697d54d0e30c9d69a8073f049a7d4029dc2688f00c4e2d88414c0e70df6fba8113d00c5d5302b11242f7009cd094bcb501b3c267eaa687444247badd3a44677ad6eac9c85e95a40ec8b25415ba76cee70dadd04cc22fc56aaf0cc52f71a9527dc86690c769e3eee3e35e80891e6351d1e3b920f8d53071bf290cbd44fb2dc6a5df6d48a63502b9cd502b55289fda8c4f492664ed619449557c918ca251413bae9d928c037c032894a4c62d194),
  (11020867648, 0x2170b2deacac86b5edfc5ce8314263ab3b2dc3f5b158d13b974abaa621480a917e0229b1ba42661ac23b9e05839386d0cd1a06d4dd39d15fc4ed6f02ce2da52778ae3111388b3f4a8b28f44213fb0d),
  (18537060416, 0x4262ec7a1960ac525365bfab6d82c60b2c38900fe69bb1cff82aeb16125552aba892949de69b21a)]

private theorem rows10Batch42_checked :
    checkBatch 9 packed10 11 rows10Batch42 = true := by decide +kernel

private def rows10Batch43 : List (ℕ × ℕ) := [
  (1906645056, 0x1e82d0fd0cb2edfd4f856704f46c0089c48c8259dece055f78858cc1094525ac8cc04a5260446b0075a1531ad6ced2411ac6b0493e3e524bf4a4ef15c61aa52721a8eb29293bcd3643894a4c62d21b),
  (3517257792, 0x13d63cf4fc529ed43933e295e30e4279c4368bcb474df8ecf4b8daa6658d49691d7d2c7ee3d7ebe8eba8bf9cd6875efde166b45c969e2c3653b528f401ef252721a8eb2d3d28c3872649e8d85b5932),
  (3785693248, 0x1e85b056acbcf426a32365e3805e4711be05239a0eee0d5f86e4cad3a1d1c7cc9b780e951df6dbc163ee34f6d64b2129c476b2a18f3e663564a4e1c42d8c252721a8eb25293bcd3643a94a4c62d21d),
  (5127870528, 0x123a9663565f75aaebfab3cbad3be18d9e5dc085e2ecdd23a286a3660688169a1b3cc8ea598d5981dbfa9f0acdcd0fbf3b1679864ece9ef2f8825393a9a7164e392b4bf2acc2673856948fb104767f2c9aba0197e523de7af19fcacd01f5456950cf839a6fca8645274b7e458abc9aad3891f6208ec8448f79ebc642252721a8eb64f5c0de229087acbd3df484),
  (5933176896, 0xd6688a2d66c7a0b613f72bbad3be18d9ad1b8706d7cb4edfd9da368191d48c0bb2cc8ea4605d959dbfa9f0acdabf1a0708e3791d48c0bb2c2bef2439181964e42f4ad227b2517c95342b2d37269a7ac9aba0197e1388468ca9d094a4c088d620eb42a635ae875bcd162d71b9ced429c107fe485ca44748f777ad620a52721a8eb5d433e0f928c694a4c62d21f),
  (7543789632, 0xee047d3565f75aaebfab343ad3be18d9a24cb016eacb526512be365a932c05bab2dbb810bc5d9a1dbfa9f0acd0dcee4d84e3d91d48c0bb2d9c4730f3d4e164e42f4ad24358c83c1b5d1acd2172dae9d9e971b54e1433e0f92a0ea1914fad5071d7517f39ae8ebdfbc2cd757f623521c9691ed9345ad83b528f401f0a52721a8eb61433e137083ca1914fda41e),
  (9422837824, 0x20c5098eacd095a68bc25d7380165ed7303b7f53e159cc47c2cc176a01480ab06e014a300dd7660ac9aba019815431e7c699fedce559fb5f954c1c7f421b252778ae30e529390d475a294a4c62d220),
  (11033450560, 0x70ab25fdcaeba67df525db1d9469927341bffefabb958e7e0934fa7e767a5c6d53750c7a00fa8695889217b80928c0375d984769208d635d3b4f1f771ee1cfc1275316d29390d475a494a4c62d223)]

private theorem rows10Batch43_checked :
    checkBatch 9 packed10 11 rows10Batch43 = true := by decide +kernel

private def rows10Batch44 : List (ℕ × ℕ) := [
  (11301886016, 0x20c5098eacee4f3298b25db4f00dfd6f3a1c00b2f6b984e9119deb65eb27217a569550c7a00fa792c9c725698002901522fa80dceced695ec4a4e1c42d8ca5293173b0dd29390d4759ea18f3e34c55),
  (11838756928, 0x20c5098eacf20f9edcf05d76cf09a1373a2878c10419bc781369024aeb27217a569626b95f499b7a7ac79f65849527dc866a8abfa8dd30dec4a4e1c42d8d23aa630db11529390d475a03fac94d7b05),
  (13180934208, 0x386c533565e6f1d7075f2d1a2337a4f9d24752cc6ad028c60f4bbe7a1a9d40dd338c2e165bd5968dd9c96c1ce8527e935ae6911fbcdab738b056c9e75a44e7fc1197a8658d7b980d3a386afcdfaaead6eba6c5a4524cbdabbbf453637484d0e224ced70e9d167a2f0ef57475efde166bc5c79addf48039f824ea6449cff82aeb20129390d475bc94a4c62d225),
  (13449369664, 0x690cfea7e2946801f32f37c466896639a1dbfb3b46cc4d61e884c6626b0005ce338c8ea4605d9a10e05ab64cdf23a9181766976fea7c2b38b5809a40182c9a8e4e8ec2cb27217a56974eb08479f023886de25582d64e392b4bfc9d6058c8dfe5935740330226a0f94aba5cb2129c476bc7fb9c3b743c54c1a0e5237a52778ae30f129390d475b879d1a1dc2dc),
  (15059982400, 0x3855586865977023e9ab3036cc4cba3981dc08fa6acc2db12ae7ce566c31faf3734bb810bc5d959b66265d1cc2edfd4f856698b56ba4a73a9c44b5f154bdac9be5bebf6b27217a56992403659069db886dda997ecb1a1b3dda769fe2c7b0e995938e4ad2ffa7f110c4d7fc3ade68b16be65d4301bbe03b4f1f771f025293173b0e129390d475ba7ee4f6a52dd),
  (26065836096, 0x1b6ab35c46f8ee042f1765976fea7c2b2cc2e165bd596d6a54debb6eab53149a9b752c6bdcc069a24aa22f48d5d24cbdabbbf6926cceb1dfb3b528f401eda5293173b0f9293bc57187c949c86a3ad5),
  (26334271552, 0xd7d4d59e71045f729a26b822f82cf135c231dbc0138f4e9119deb65a74968fdbb2d59390bd2b4db1060e115511882218aea14c417e86550a4a4e1c42d8da2dc6507afb116f0d9517d8949c86a3ad4),
  (30092367936, 0xb825adfb3815c1644239c086cde12f797cddcab63a6fc3ed7c2ace6c1f6507eb7362d5f48ceee0ddc085e2ecb0edfd4f856587702178bb2d962b2f35d5e1716bc016652b8bcba5732959390bd2b4e2765fdb8ed613b4b5a7b6b058d7b980d38495445e91aaa4997b5777e124d99d63bf0949c3885b1c3b528f401efa5293173b101293bc571880949c86a3ae0)]

private theorem rows10Batch44_checked :
    checkBatch 9 packed10 11 rows10Batch44 = true := by decide +kernel

private def rows10Batch45 : List (ℕ × ℕ) := [
  (11035547712, 0x2170b2deacb87cdc60e9dcf84cde691b2e3d80aa5458844cf09a439cab27217a569f128fbb74672b593693057f4a6c6e90998ad4e4cb505fd4a4e1c42d64276b7816716129390d4758e9c368668c58),
  (11046033472, 0x2170a91aecc0edfd9da367b1b7f89c4b30379fec13f8787163a930d32d64da4c16011b8346e5b4ca00169d39381645ad3a8ad67c3cb298ce04a5262e7643252778ae322123dbc2c761c7d7d8597488),
  (26078419008, 0xdbbc565d97c6ddde15ad24b8b57e65b2b5c5e2c58d95a5293173b22d293bc57191672817b273f6),
  (1923422272, 0x6eec3aeec6e1c921a6a66a0eb42b446ef948e4e744e24129fb65566a949de2b8d065916b4d3ab682652ab255f875efde166c0bc0f6cc14d04a4ef15c6479ff904275121018e3bfa7d094a4c62d22f),
  (2997164096, 0x11163afd2e6c77023e9ab3eac9c856259e55e4a6cd4c5d1163afd2e6b4efea6d3b350e9c12a9d8d0333d9614cde1d685688de079cb256bf381d110f111a715f864834c0e949de7fed652401a593a6dac9aba0197ad293bc571a0894a4c088d6c44331d83f29af544628382d77a3240ebd494a4c5cec7a4a4ef15c646112ad9d4abb48c589b0a60e6de5b6d7453),
  (3534035008, 0x3ad0466966c77023e9ab3b9da78bc71ae1b591ed4bcdf26580b756623313745135c499602dd5985d69d548acded69de8d86770f5401d67361dab2b82f550e23a23daa729b10dc75d6c2c7ee3d7ec32c9aba0197b1293bc571a0ab22d69a756c4f9a86502f6168fc412f4e4cbb536f0aa876a51e803f44a4ef15c646a47b7858eb690104c87091a662636eb3f4),
  (3802470464, 0x10b8596f566391d4b31ab2e3b7f6768d9a95e4b05e6d5923a9663565d91d4b31ab2f48ea4605d971dbfa9f0acd4d60cf2ed68091d48c0bb2f2c9acd8917a95f86e4cad3c7d8f12e95462b2d37269a9ac9aba0197a936220eceb9294a4c088d6d3ec7a6bfea31596aa38ed4d77959100d3a949c3885b1d4a4ef15c647252721a8ec7536220af0b4e94a4c62d230),
  (5144647744, 0x15e4b01aeccceb4ef86367a549f72e42f0c09d5b7edae0e8887888d34acc2673856a038254891bca52778ae3429645ad34eadc5909fe5325b3ebd62a2911252778ae3259293bcd3646e94a4c62d231)]

private theorem rows10Batch45_checked :
    checkBatch 9 packed10 11 rows10Batch45 = true := by decide +kernel

private def rows10Batch46 : List (ℕ × ℕ) := [
  (9439615040, 0xdeffa8d2cde519cd63b6b92913307a6eb843ce39a39f8e8887888d30d64da2d2617549f72e427a1d12d50597cd29498111ae24abd7abdcdc4a5262e763e252778ae328ccbe978e989e94a4c62d232),
  (9976485952, 0x1ff39c410c5c70aa97806bc470ebd33b0f85b9fa1979e0ed595c17a92765bdfbd57c2c7ee3d7ec1ad6ea77a77b9645ad34eae03af7ef0b3623b528f401f7a52778ae329129390d4764294a4c62d233),
  (11050227776, 0xee047d3565c799b75a8f1bad247b0d39d222071a03c68769e2f1c6b71bf619b9339c2e15235d98564e42b12cf6d568d658e261f652d06f19b886f13117b4ed595c17a9ec0fe968fe0539c3d5bbaaf159de6295a65ac9b4982c0094601baed0e224ced70e782c8b5a69d5bcf87964d79de76a51e803f34a5262e763ea52778ae32853a2a465d8548821b3b5a16),
  (11318663232, 0x123a966356777fce7039b2ac46c3973d9de170b2deaccb23a9663567879cb9accb32c8ea4605d9dd94b034d0cf911b097b167791d48c0bb3c3886f1acd91d64d66c48becb27217a56a04eb44375afb021d9b1ab555c436f12ac8e1480ab06d55593574032fb2529302235c13ad0719abec949c3885b2054c1c7f4294a52778ae328929390d476407f939453ca2),
  (13197711424, 0x1ff39c0e6d58c4115a486aa38547f0ff5e949fcce09adcd909c3a49f676acae0bd4d4d9a896a28b2d6eba6c5a5128c0375da22b22d69a75723b528f401fa88ffe0410c29293bc57195094a4c62d236),
  (18029549632, 0x2170a91aecc4ee047d3567e5a9536b770fa2088f3239cce8887888d2e74890798d134a4ef3ff6b3ac9aba0197d177ef5bc6bee882192a9d174a5262e763f252778ae326529390d47648949de69b238),
  (18566420544, 0x75a08cd2cd63b1d41cf6776c21059c6eb8d1ea4217898ed595c17a9670fe953d52e3ed2f836ac5b5a123ef580cb1aabb75a0a93b9f0d036f3b528f401f8252778ae326d29390d4764a949de69b23a),
  (18834856000, 0x1dbfb3b46cca13a33134e74549f72e435504e8e4b699d164d66c48be4afbc92d36a33ed2f836ac12c9aba0197c9ad883416d2c7da62b03d824a4e1c42d91a52778ae327129390d476466db1ed39c8a)]

private theorem rows10Batch46_checked :
    checkBatch 9 packed10 11 rows10Batch46 = true := by decide +kernel

private def rows10Batch47 : List (ℕ × ℕ) := [
  (19640162368, 0x123a286a366a86fbe8a27352ab3853a9ae9e0641ac9cdeee047d356781bdffaee33f41885b38d9bd64d66beecfcd2a8a2b8e781d382553b199c3d564b3564ed595c17aa247d5a1aee9739b1279aab4159de6295a5cba727ed5aa2949de7fed68593574032f9a52778ae342cf87964d7a167c8874e4c7f4a5262e763fa52778ae325cf87964d792e949de69b239),
  (21787646016, 0x1dc08fa6acbb1d773f586a91beb030cb32a706d45158f849bc91c86e276acae0bd4e2c6a4b48ec0b4e39b389a4c1395f51c6c658d55dbad093bd95294561a5293173b209293bc571940949de69b23c),
  (26082613312, 0x1dc08fa6acbcd8550b243891beaaaf733800f56d8ef9b1704a98ab6c276acae0bd464ffc8c4ed971d110f111a45716afccb654744b54165eb3b528f401f6a5293173b20d293bc5719549cfe27f5934),
  (26351048768, 0x101f2ba44d70e19274355e285c2cb7ab33a03e65ee3ae18822b4ea9f0744b05f85f059390bd2b50b056c975b5b9882218ae9f0744b54165f04a4e1c42d933056c9e62fed293bc571956949c86a3b26),
  (27961661504, 0x10ece6f08ddf876737846f03334213edae0a10344b0cee71d99f3663c11fbf2c6f1c0d478dfb5a01ab4cd012bbf0ece20eade02840f83b33b9cd828491619716b9ceea24744b05f85f659390bd2b512d5bd9f235b4ed595c17aa005092df75862b3bcc52b4aae2d60165448e896a82cbec949c3885b274bd7e8f61f4ad5bd9e6efe5293bc571952949c86a3b27),
  (18063104064, 0x42e165bd59c407af63019ba5622485ee136b625adbb4c25293173b2b4db791d068f86dad8100485),
  (19673716800, 0x1e35f3763bbc72bf306be79356080c8f3cc2e165bd59c807af66df9b4068d3841cda39aef1652b4b3d707da5860ac4490bdbe258d7cef2df13b528f401e89cfc12753134ed595ff589ab60de05fbfe),
  (23700248640, 0x537d4218de0932c05bab3a1e6c3b65fae4b4594672c72b527fe25e7863ecb78173c40df1e1678da4744710ace83e1d0168de02fcbf918b1ca9cbb2c355756b839ab7bec5628db94e1d4bf61f586b434aaf5cef7c9c59485d3be49709a6dc55d67ae0fb4b0d16343b67b8759bbcda53bec91e6b3b3b0855153f6e2271cfbfeedb140ed595ff58a0949c86a3b08)]

private theorem rows10Batch47_checked :
    checkBatch 9 packed10 11 rows10Batch47 = true := by decide +kernel

private def rows10Batch48 : List (ℕ × ℕ) := [
  (18071492672, 0x41885b38d9a407bd25a99c84ce69efbdfa496616072721da7bbc5315d53abe44895c6dad8100457),
  (18608363584, 0x1f5d96f53b9e3b04383ee561c31a83072b42e165bd59d40d0cb15f9c403de9301ce2385925012982c248a8754c8b1a1db3dbfe562929b2dff39fb3ca01e91da7bbc53168e7fc15758b4bf4afc57be3),
  (19682105408, 0x41885b38d9b16c2cd74f67a2a56c5595752b11242f6f61cfbe66b8f40ed3dde298aa91e701d1b05),
  (19950540864, 0x3e82f4171adc727da3c39c2b0737b1e5027020e85ab4a1d234f3b24a8d4445bf490e949c86a3b0a),
  (22634895424, 0x126580b756761c318ae532c1f2ef7025981408eba5dcacc7ff9c18e265c0f8d7ff132b65cee458847608707dcb097180c9fe765565572bb2b158a366a94bd00279ea29bed684dddb5f84eeec53e67f061fb82937f0113c747dbf87c372ed3d2f5849150ea983af0b3b057e04d5f0ffb9be91e6b3b3b0f5515404f21d2c1d194671513bca285b8a8949c86a3b0f),
  (3045398592, 0x2170b2deacfa9c31f2485ce85c2cb7ab3fa7cd17b4196964e42ef0c36b27217a56a42403212d287abf0c906983d23ec411d9f4bd01c501e924a4e1c42d81247d8823b10d29390d476006bd2005848b),
  (21835880512, 0x350eccabe74932c05bab3fb2862db3dadc672a5d4dce861191dc563e6429c86d35bc99602dd5a006a1e0e84ce832c76a8367f19cab49eb3a162a6c17d57964e42ef0c3a5699065855e59390bd2b53b4aaf4c8da55a69385ded481fdb9ca155e69c7367134aac9c72569874417c747cabc949c3885b034bb223ebadf1cfc127532052f5f97d2b7c949c86a3b03),
  (3055884352, 0x2170a91aed02f3933e5fe7479c99f2ff368d7bae87975dd748f9fcd22e0e98847e4d5dea4f3faf69ffc73f053e5645ad3a8b16692a5020b504d8b7ba82961dab2bfeb20cffe39f828846de2aa5f452)]

private theorem rows10Batch48_checked :
    checkBatch 9 packed10 11 rows10Batch48 = true := by decide +kernel

private def rows10Batch49 : List (ℕ × ℕ) := [
  (18625140800, 0x7635f0eacb8c32aa3ccdce1be924bb336aec65c7f39a40cfdb570a067366224f55a5b9c026266f3ae91f3f9a650026b4489c6d6848fbd5fe39fb3ca01e99da7bbc53220ed595ff58f63c2315ada10),
  (19698882624, 0x6a3c6fdacd437bdac8267d78d7d783eeb80f200d979c4e6be857aacabf52cedc4d95b9f730c67fbae91f3f9a5cac4490bdbee92880e92cdc3b528f401f226cee5136fa8ed595ff58fc3c29f53fa38),
  (21846366272, 0xdf4ef2fd98d3833ebda69c9ecf73b734e69c7367134d1da947a00f9531a574144449b883612222),
  (3785726016, 0xca665fd8e0cedad66466ac8c08a45d258),
  (5933209664, 0x1c79b5cb5af925fa0171cb632a017d65d5470416dc72dab33f44d94f4edad66466aea1e3aff5d3d),
  (5949986880, 0x26525c538dd645ad34eac29e8da310d79),
  (11060746304, 0x303fa5a3f8852f5f06e898a3af7ef38374),
  (1938135104, 0x1c5b52ecba1835811e31c601788956bdd434dd542432cac9c84fd14b475efde166ea9e042b774c0)]

private theorem rows10Batch49_checked :
    checkBatch 9 packed10 11 rows10Batch49 = true := by decide +kernel

private def rows10Batch50 : List (ℕ × ℕ) := [
  (3548747840, 0x667ddbbfa1cf9e18217cb0a945c3c55d844331c75f2c2529318a331875efde166ec808267bc4c6),
  (3817183296, 0x336405055a24f6216d20cbc808264385d34063a433ee98ecf0decade075efde166f09f35105a4d4),
  (9454327872, 0x1500f0f1fa0994b034d0cd6bb2cac51e6b456fa686f1da517f364333164e427e8a5c9d5fe3fed2e),
  (9991198784, 0x3c5162581a1d94b0352acdac14a3559e600be69fc5f1a2a60e4055304cb5fdf709bc6bd3ba934e0),
  (11064940608, 0x40cd3f455a1988ac01c8c408830aa1b6765c401fe0f1025ebe0f3930d28bf9b2199aa338bf2ccc3),
  (13212424256, 0x40cd3f455a2580fc17e2d02ca57cc77681654e6244340a529318a332d28bf9b2199688223c9bccb),
  (3529971776, 0x33fe7045da1c333d96c8ce0949de2b8dd801d706fe7382bce869d1580e2697cac6a49b10dc75d60),
  (5677455424, 0x27ab0cdd58f529498111a8880c73189588)]

private theorem rows10Batch50_checked :
    checkBatch 9 packed10 11 rows10Batch50 = true := by decide +kernel

private def rows10Batch51 : List (ℕ × ℕ) := [
  (1931941952, 0x48ea598d5a095e7398acc5aa945c0145d645681a1c714a52930223505278f51d86d2a0294a0d57d),
  (3005683776, 0x48c8047d5a0c4da1ee0d708abf466e95df1ac673ab1c225293173b341278f51d86d08082678f4d0),
  (3810990144, 0xd786b14b9155f86e4cad50808267bc5d2404151296e924f1c80deda9278f51d86d4949de85d25a),
  (5153167424, 0x1eb82145fa1594b034d0cc6a91af4296b848f79ebc6ec9f4d86c94cb50180fbd269c949de85d25b),
  (9448134720, 0x3b5eb6aa9a0d94b034d0cd4a2faf87ce620be69fdc71d25c4342175eccb5fde629b288286eb7d13),
  (10253441088, 0x3b5eca3d5a115916ea68c78c3ed68d66b65645938b31e24f1c80dedb529498111a8493c7a8ec36d),
  (11058747456, 0x3b810bc5da098822ad88c543aa7357663b1d539ad1b1da529318a334529498b9d9a293c7a8ec36c),
  (13206231104, 0x3c68b6f4b9158822b4ead56b27215e365d59390ac4b2ea529318a334929498b9d9a480ebf9c9371)]

private theorem rows10Batch51_checked :
    checkBatch 9 packed10 11 rows10Batch51 = true := by decide +kernel

private def rows10Batch52 : List (ℕ × ℕ) := [
  (5921085504, 0x2dcd253298c964e427e8aae9e8db6c551b),
  (10216052800, 0x2ff1d021f95564e427e8ab0872fb7efd19),
  (5160147008, 0x328f28d558b958edbe909eeb27213f457c),
  (3788806208, 0x2c8f1dd6f76928de76514a476d6b323372),
  (6766762048, 0x167ecfb498acb48d91089ecb23d4dd44c4),
  (7035197504, 0x27b52b3e38a10209fe04a789e926656573),
  (3786741824, 0x2502c2a31a0075ef1acb6f476d6b32336e),
  (1924470848, 0x2bf0c82598d929498111b0074280de3367)]

private theorem rows10Batch52_checked :
    checkBatch 9 packed10 11 rows10Batch52 = true := by decide +kernel

private def rows10Batch53 : List (ℕ × ℕ) := [
  (1910020160, 0x1224bb4298c964e427e8b127daf7dc151b),
  (2965587008, 0x1bcb0e9cd430de68efa6a1b341af6e5a559b2023f2d2a6e986a3a371471283eb66ca3bcc18db3651c4e2e5d9b28ef5158ecd986984f1daa13bd8ce4ef5346f6dedf8ab43884f55c55a1bdc832a2ad0e21c12d1569bb031ceaa9870069ec334e386a4e919a7434c278ed5061a5bbe36a823998eaf75b00f8bbe3f51487c68ee7a8a4fc28903e7f27d4649bf3f91d73b1722930eba888114988bdd026a93e4677d57549f5b6145876d4adb0a2c4d1296cfbc1e6894b6bfcbf344a5b3d90e9a253523fbf85490e9bfb45648cb27213f45a63b4177048a29da13f584514fc28903e75e7d4649bf3af),
  (1900233792, 0x10b8548d769185c0ecf7b48b341aefdda5a1681d626d487d958cbd4fb89249f4daa29621f04b340e248cfef6a8a5889d084d031f22dcabe883d1ef666f539ebf0ea61ac41d1abf40d657afadb086b1074733a63595b343880aadb12493e9b5442adaeeb1da73d31d4003581e98921c1ac10b8596f568d3a272dee6551d141acd32a9645adab0b66b272177859d3a6bdab164e9d36712eb2757a0b08ce928b27213f45b55c9643176d52f07f564d17015b487de60ebc1d167345c056e8187983aef517cdd23964e42ef0b1ab22d69d458f4a28288a8cda514981b466d0185dabe77494a4c62d247),
  (3510846528, 0x42e165bd5a764cb016ead2326575bad691406176dcab74984d7e4da564c26bf26d232612afcb691932c05bab4aa00e67afd5ba4cb016ead2726580b756979309afc9b4bc995d6eb5a5e4c255f96d2f26580b7569b932c05bab494995d6eb5a4a4cb016ead2d26135f93696932c05bab4a499602dd5a624c26bf26d3326575bad698930957e5b4c927391db55564c26bf26d2926580b756999309afc9b4c4995d6eb5a664c255f96d304989ad1f555932c05bab4d4984d7e4da6a4cb016ead3926575bad69c3a4d8f252d81d37f2fb96c0b41812ed5b65a0e18ceadb3f0a24ee62e9f51926eb175a07d6e72d1a744e5bdcca63a28359a6532c8b5b5616d164e42ef0b3c74d7b562ca63a6ce25d6532c8b5a75167964e427e8b6898f529c4e8e352ca21c56f9ab8a68eab7cd4b6a7215be6ae4a992adf45d966ced171eca2205264564e42ef0b1cb22d69d458e3bec5f54d3c1df70b6469e116dc437732c8bb2cd9d996),
  (5121459264, 0x10b81d9ef69385c2cb7ab52c2d03ac4da94696fefa0ad4915832ded001d9e42202e62444e0de34006a829f28ad43af7dda45cc893ecb4fac442e165bd5a38e8a0d669940b22d6d585b759390bbc2d01d36712eb281645ad3a8b40b27213f45b73b2027de91b9da13f5848dcb213fca64a0b27217785915916b4ea2c8a514981b467528c0349649094a4c62d248),
  (5658330176, 0x10b8596f569e23f784c927d9d363a9a3aca1681d626d46545e7bdbd4e932c05bab501d13e5fabac5e8d759e1c32554357bfd87932c05bab50c2e0767bda52170b2dead4cd03eb7396a54889c45f6b3127202de538476790880b9a53af01bad0a0a3ef6bdefac99602dd5a886fe00cd04b6749b1e4a5af3a6fe5f72d61f63d7ad51b8ade7bc44b82588fd75e5c277023e843471d141acd32a1645adab0b6cb272177859f3d92b49cef3ac8b5a75168564e427e8b703206a85b2d4268f450c95b16427f94c944e9c11a94796b27217785905916b4ea2c91ab94444aa6928c0349649494a4c62d249),
  (18006361152, 0x10b8548d769785c0ecf7b4bbd378cb2b5c4a702bd7dc325887c12ccff2c44e84267fbd24af19761c3a357e81ace1d1cce98d677a6f19656b242e165bd5a3ce89cb7b993274506b34c992c6e1179ad11d35ed58b25ce9b3897592eb27213f45bb5ca584f36e01da0bb8248e0ed09fac2470b27217785973a6fe6eeacb25141445467928a4c0da33c94a4c62d24b),
  (18543232064, 0xde9bdca254a2b444be7ea295a2a9c9f515bd37b944b08546273b75652a324187ab2a3db60b2dad1ab452849ad455474f9b5672aa4af79ab3c2e15235da621703b3ded3026567f98d71871dd1952b31621f04b3404b113a109a02b52a6bd9df50e8d5fa06b4074733a635a0e1a939ec6c6749b1e4a5ae3a6fe5f72d59d230a640fa8e91b12407d47f8a19043fd77023e843479d1396f7328ce8a0d669946b27217785a43a6bdab16481d36712eb24164e427e8b78b8217a64db63b41770491c9da13f5848e4e9c11a94792b27217785963a6fe6eeac9a5141445467d28a4c0da33e94a4c62d24c)]

private theorem rows10Batch53_checked :
    checkBatch 9 packed10 11 rows10Batch53 = true := by decide +kernel

private def rows10Batch54 : List (ℕ × ℕ) := [
  (19616973888, 0x10b8596f569f2a852172ab11543148f55886f136806d2b1267c65e5038932839f281c499f197940a24cf8cbca011267c65e4ff8932839f27fc2e15235da661703b3ded32bbfa8d8850c7a4d30af6851621f04b33f8b113a1099fc7ee5432e4e18933e32f280c49941cf9404e1a93a466f209d204ce49f3a6fe5f72d69d11df6b8face891ba7c7d6588fd75e5be85c2cb7ab481d1396f73248e8a0d66992458dc22f359e3a6bdab16509d36712eb28564e427e8b74b952aedfda0103396a7d08881a7b1be844e937c2d0794749b1e775945916b4ea2cc25141445468128a4c0da34094a4c62d24d),
  (21764457536, 0x39982b3069e2b455393ea20ea1291f9a8dec2dcb2e69c744f97eaeb02aa4af79ab242e0767bda6a1681d626d4edb4b4ee73796da5a67c1b19d26c79296a8e9bf97dcb52748d89203ec2c47ebaf2df9d37c2bb1a38e8a0d66992c58dc22f359f3a6ce25d64aac9c84fd16f4ed09fac247874e08d4a3c73a4d8f3bac89d37f377564128a4c0da34694a4c62d24e),
  (51829228608, 0x39982b3069d29ec8edaab014f6cb435580a8c4e76eac05464830f56038c8eaad2c442e15235da721703b3ded38f3adc704a5b79b48d9152d9d26c792969ce9bf97dcb4e748c29903e63a46c4901f31d37c2bb1a34e89cb7b991874506b34c8c3a6bdab16461d36712eb23170cdd2c94a074e08d4a3c53a4d8f3bac69d37f377563528a0a22a3489452606d1a4),
  (1908622400, 0x1dc06d78fd563259ac7c5d6192dddea2eb0d557ea60e2128a096e1a9094525ac8d485e82c260a842e4b2196f72012bb7892afa09612b3157d593909fa2d42514144547d528a4c0da3ea8077775d3e7),
  (5129847872, 0x199d690d0cbaee047d086ae192ddc282f08688a85a3765dc08fa10d3c74506b34cd259390bbc2e6251496b2353876790f88b967684fd6125b59390bbc2cd2c9c84fd16a928a4c0da3ec76d76321250),
  (6740460608, 0x10b8596f56a891d4b31ab55aac933859ada4752cc6ad58d03eb7936ae6997afa571c48ea59821ab1a07d6e72d5cd32f5f1de3891d4b31ab56bad575fd5a29a07d6f26d3cb5699b6ae0939a180abb51340fadce5a796ad3367bc12734302bf6a24a292d646a6ac8b5a75172864969dee670b27217a559b59390bbc2cdac9c84fd16a49a3d09a65e094601c0d251),
  (18014749760, 0xdd480e26cd46ea6c63366a5c3ab31e6f085dcff0a38e182358678a9459d50614d7b2cebe29a6bda51412dc354528a4b591aa2c451e5e9dcd51a71a711f72c9c84fd16b928a0a22a3ee9452606d1f7),
  (19625362496, 0x10ecc9a4bdda5c3ab523eeb2e1caac9f758ada84366cb856d6e0d365c785975066ec95b508781970adadc200cb8f0b2e9dfdd97701b5e3f56b046af671531dc08fa6ad3eb8662808cd75c31b47466bbb811f421a7d70cc4fb79aeb86368bbcd74a2825b86a7a51496b2353d70cc5011b94a34e2f6f3f151a7178a9f8ac9c84fd16b47c679dff4323e373de7a19)]

private theorem rows10Batch54_checked :
    checkBatch 9 packed10 11 rows10Batch54 = true := by decide +kernel

private def rows10Batch55 : List (ℕ × ℕ) := [
  (21772846144, 0xada93276d50d6403542b8829ed9686b3194f6cb65198ce9363ceeb90749a5eb069e4ea654fb1969d2697c29a793a99533865a94525ac8d563a4d8f252cd1d26c79dd66964e427e8b5e9452606d1f9),
  (5792547904, 0x2170b2dead5d23a966086aa375ed424b328c898fecdadddaf64e66d46eb55d7f56a0197626d430abb811f421a94fe93b860a2cd5fd4ad55f059390bd2ad2ac8b5b5616fd64e427e8b824cd9dff9326),
  (5130110016, 0x43b4636db915a07d6e72d5068f4cbe56ab347a67b4b55ac9c85de172164e427e8b9068f590c568b),
  (3544430656, 0x93b93d49b7c),
  (3529979968, 0x93c01f00b7d),
  (1904610496, 0x56bf66cfb8749e00c81316a5125b5098b52782f124c5a944accd262d4a52604472a160b638a6e18b1f7191370c7388111138539c568189c2a49664a58d1d24b5e44c68e94601668e464a5260447232878ebf22d112826691a686949c88cd3434a0a4a0e9a1a5277a174d0d29498c5a4e69301330b26e49fef38a135a4ffa5b709ad28c0381a4d494a4c62d26a),
  (5662706880, 0x9301f624e2f46eb5d9eb1aa3ba58ef58d528292831c5c949de858e2e8c8e6ccab16a376b67498d51ddb04a4c6a94a4c088e558c8ca1da716a4bf40306d252bfbe8caa92bfb4d3996075fb814bcb03a4c07d8a4d2528c02cd1c8e94a4c088e475fd88b54f03afdb1b22781d29498c5a4e893fa64bfa6f49809985938a4ffa5b709bd28c0381a4da94a4c62d26d),
  (3785755840, 0x22b464cd0e2d3d576fb270a9413348d37e4a0a4a0e9bf252722334cf1293bd0ba678890a67da365)]

private theorem rows10Batch55_checked :
    checkBatch 9 packed10 11 rows10Batch55 = true := by decide +kernel

private def rows10Batch56 : List (ℕ × ℕ) := [
  (7543852224, 0x43b2b15fa09293bd0b1c548c03aef5b7f4a0a4a0e9bfa47a936d6cf9293bd0ba67c890d135c364),
  (13449432256, 0x46aca7c6fa11832f2467ca88c60ef36e3c46307a3e71e248489790d01242452d068093c4fcd5b66),
  (1904547008, 0x580f1773dd3893f06491c215fbfd34f9c0ad340495ce11238b27d3844a526044731a374ff6fee0d1d3fda437065901c0993822c3ce6219c11d65c8979398ebb8f8e69cc93c7a69a5ea4a4b2a8e2f52878ebefed652826647f662949c88a03584a0a4a0e9ac252779a5acc529498c5a66092fd00eeabe49e00d62154a512b3c6caa528bed83055094a4c62d2a8),
  (5125772480, 0x57766e64e382bc5822ab1c248825c9b99e3112223bccc949de7fa6648c44888ef32c6208c61d99a3104630ecca94a4c088e648c44888ef31a4bf403bace125f89ec9bea86b747bf5094a520b036f821b2f8bb342525dd2b04bea9496551c5f02665deabb4d1aa2072e3558d52bb7c2aac92f621582b6497e807755b21b2f8bb32550d6e8f7e92a94a4c62d2ac),
  (5662643392, 0xdae81f2062489c44a7031c44e2253818d4b0c6899ecdf138894e06372c7ebcc8f1d44e2253818e517e54b68c6c94a4c088e652c3ce6219c216aa889dad251c11ba83c249b38e5ee5513b3dde302739d27169193b9278f4d34bec9496551c5f23edaa4d2e9ca52779a5acd529498c5a666926b6d012b8495bd36cd5ba512b3c6cad128bed83056094a4c62d2ad),
  (5931078848, 0x57bac958e71898f4a1cb38c4c7a50e59c91054ff40cdd131e943966f898f4a1cb3695a68092b9ccb08997fac7294a4c088e66898f4a1cb3816a8d1288d7937cc3808d30763d41b94eb45d9bfa82ff1d771f1cd3bd278f4d34bee9496551c5f15fd88b5defcafdb1b3237ad29498c5a6689256d0042bc497e807755da512b3c6cac928bed83056294a4c62d2ae),
  (7541691584, 0x6fe7c47d62438050da331244c6e704d754b0efc36bcda58d4486ae37898dce09aea1618d133d9b6262978f9ba858fd7991e37898dce09ae9a48615616ce528a4bd56bda763d41b94ec3b414de72741d8a293933b128c03811bda767bbc604e84a0a4a0e9ae252779a5acd929498c5a66c921175ef2b9490c2ac2d5ca512b3c6cacd28bed83056694a4c62d2af),
  (3785692352, 0xeab19d20e312892db387048ef30636b824f4a3195dc0a52722280d2cb858a25b97e74794fc0cbf)]

private theorem rows10Batch56_checked :
    checkBatch 9 packed10 11 rows10Batch56 = true := by decide +kernel

private def rows10Batch57 : List (ℕ × ℕ) := [
  (5933176000, 0x22ed8e3d1a20fb1ec90dc468f02cbe8e7d50ee6910b2fa479ebf7186d293bcd2d6565ca268324bd),
  (7006917824, 0x1c7436223b011dea2b14cee8b6ed30fe243f7de37af362495b4010cbd293bcd2d65488b94ca433d),
  (10228143296, 0x3e6744fd7b012892db38c4c890dc18ae793446f7c3f361a2ab2b1695cb7b30fa0aea74794fc0cbe),
  (11301885120, 0x44448cc49a1928a09d8fc401185cc16e575b87eb607182771224bd4fd2939114069874794fc0cbc),
  (18818077888, 0x1bf24441da1d120b07fbcda8906e3bae685d179982f38248615dc0d412939114069a949de696b2e),
  (1938101440, 0x2444e0dd1a1ce958232eba08f02cbe8e5c3448885a72c1d36e194d395217cbc6b65894601c0d33a),
  (10259600576, 0x43abc56f7b08f5cc2c20cd2882920106694486e0c573d9da77c32f390e9b70ca69c66cfd52224e3),
  (11333342400, 0x12249a735af8e9121306c7eb8d4b8f6e565dc1552fb2b1da77c32f388e9a94d799c49fcb5bbd4c2)]

private theorem rows10Batch57_checked :
    checkBatch 9 packed10 11 rows10Batch57 = true := by decide +kernel

private def rows10Batch58 : List (ℕ × ℕ) := [
  (7065638080, 0x2fdbde9cb9bd29482c0dc2ea19396e6d7a),
  (18876798144, 0x24c60f151b092579f9b1ce493b93cf467245bb2e7933925290581b86123cf5fb8c308c73dbfde18),
  (3045397696, 0x35f81b61ba2528a09d8fc6293c858246313441aeed32f16899296ad5128a09d8f6c293c85824361),
  (3582268608, 0x2f4070f1ba153625da59bc09c31f5a3de034d9ed277161d13ead033d50367e9a798e8076b7f04c7),
  (5192881344, 0x2f422321fb10e9ef1049c708dd3fdbfe3e61f276fcb5d1aa14410361cd4e8a569b1893c85824363),
  (5729752256, 0x197c769f7b10d32aceedc5e8ad7c353e78478165f473c1d13ead033ccdfb0d5849e68e2039bd362),
  (5998187712, 0x6ad72e7bb04f5cc2c20ce2882a7fa0671448688caf3f1da77c32f374e938b48c9b86a4eaed14dc),
  (7071929536, 0xb6dedeefb013890c14dc6ab8e3b107e794603a23771c9da77c32f36929482c0dc287d7e62a2d7f)]

private theorem rows10Batch58_checked :
    checkBatch 9 packed10 11 rows10Batch58 = true := by decide +kernel

private def rows10Batch59 : List (ℕ × ℕ) := [
  (7608800448, 0x36072c37b0138076f29c489be544bce262c31a267b3a203a93e7d328ecee03ae9e45c96ec4a36f),
  (22104315072, 0x1b229991ba1580ecfc97ccac11b4bf0e7a60d616cbb32a20a480f560529482c0dc2a887c2fead81),
  (7539503296, 0x9452606d37b),
  (3785994432, 0x9452606d388),
  (3781865664, 0x9452606d389),
  (11298058432, 0x6db48622dde),
  (1917096072, 0x113ccc98fd6b0e89cd8e3599fbbfd98540a24ae5deead61c8a8d30eb389d7266feb5a000a35114083a54f140d661d6f3458eb3893eb6ffeb5c4f33263f5a62799931fad513880dd756a6d9616606b74495cbbdd5a62537d55fad513ae4cdfd696d73b888ab744da6449d5aa24fadbffad2585fd0aedba2c0db671add42e165bd5abcb0ed5c65b745900140b5ba3aedef3a9ff1618b749b6d174c93585b6e76c0859d3fe2c0f3cadada1d7caefe4ff9743fbe26b6e5879baaadb42c819041ada1db5d8c84ff8ed00d55ab8e767bc9e4bce3af95dfc9e71da13f585718ed254ed179c76d763213ce),
  (3798241416, 0x2170ab8d8d727c8d94b261e0eb79a2c75cbce74be659b9000535d9a02ee03cd406b33ebd3c8d6808e1fe0389a60acb54246ac637099a1ae983b665addad92000a6bb3214eda10aa2b627d7a791ac85)]

private theorem rows10Batch59_checked :
    checkBatch 9 packed10 11 rows10Batch59 = true := by decide +kernel

private def rows10Batch60 : List (ℕ × ℕ) := [
  (1925484680, 0x75b2e510cf2d831fff85e176f54d56b5c0ebdfbce19e4ecf4d3f5afe767bc9e4d6c5c99de07ee60e1fe22c1a58ed228efdafe7692a768d6c3b6042ce9fba000a3511228eda10aa2b6676d763213f7),
  (2999226504, 0x2170ab8d8d7852259f9d5e139cfabd535d1c0123dd1998add45942b9ad03d47d2eb42c617ca06c60ecb8b7c1a997aa2390fc324d1754badf53b665addae21db3c9651700eda10aa2b6c76d763213fa),
  (3536097416, 0x2170b2dead7ad81b68976a91d7bda57b3d1cc1be8119e9a07d4f79d607630130a6a53b487cb96c09d8c22071a94ed228efdb025909fe5356e3b676202adf9db3c96516fceda10aa2b6e76d763213fb),
  (5146710152, 0x35536329d74523c2538ea90d60478c75d0d557a3ed9904957e07b6c6eb5528006b51269060cdb19a8f502057d5ca08a409d646a5bbd315f53ed0708c11a1e926b4f4c7ceda10aa2b727a6829ed31f),
  (9441677448, 0x1116ccc636791c64c94f35cc45b3318d9ea22d998c6cf9114e4fb36791c70381135c8eb65ca219edb65e9926cccedea9aad6b71d7bf79c33d8fac327ff574cc264ba6aaad03d47d2eb31f63d3c1eaea7f85f7357c4b1e6419eade9a8446f8ea5410dd42ca8627f0c04757c4b213fca6ade76ccb5bb5c33b6042ce9fe2086ea165268eda10aa2b7476d763213fc),
  (9978548360, 0x123a8b6406ba91d45b2035cc3d74aba5aea47516c80d772391d8bc6ba91c8ec5e35cc8ea1eeddae61eb9e0c0d750f5d2ae96bb91c8cf19b5c9590e43915a1d6abafead685fcdd735d712b2d37342b41590f2db55a0ecf793c9ae2d6b671d7eb42fe708df6b89596aa3c55a0ed254ed1ae25f891b7d3fd3b6042ce9fe97e255818ff4eda10aa2b7676d763213fd),
  (11052290184, 0x123a66ce66b67701e6a035e48e99b399ae1dc0467b6d7ad60f43ece6491d3367335bbb80e4addaf2474c64bad708f5305d26bb91d3192eb5b8e1edf8dda89a07d4f79d623b2ddfe46a74eb4464eaf80e1ef310da896019b53fd6850a7e310e9b1d9716f8353a75a0fa457c0b213fca6ae476cec4055c23b665addae29db3c9651708eda10aa2b7a7f939a0a498),
  (11333243016, 0x499602dd5afd0e8e81a4cea7f30e0ab6754989dca073a9ce7902854c8e8501bd8a6476d76321532)]

private theorem rows10Batch60_checked :
    checkBatch 9 packed10 11 rows10Batch60 = true := by decide +kernel

private def rows10Batch61 : List (ℕ × ℕ) := [
  (1996722312, 0xe38ae5f0e2d40387c106fca01a2edd37e500cf4421bf1da3a2d5d5dced1de98caee76926327577),
  (3875770504, 0x418a131d5af90e77a420cac873d31cd6561acd4e7532d9c3bfa5b54c4ed1c6671aec7692518ed76),
  (3802501256, 0xe237b129984e8500c3cabe9c41bb1fd40),
  (7023726728, 0x24a28d9679f0ed1ebcfaae876d7632155b),
  (7560597640, 0xe011953d96938e348d69fa9e8dc0434fa),
  (3836055688, 0xe00fbf8d9bcfb25033fa8a739f69a157a),
  (5983539336, 0x3b5dcce3fb04ed8d6684cfc730786cce7e359fda3233f1ce779a1959cedad6658ace71355ce8d67),
  (11889119368, 0x340fa9ef3aecedacca40b1476d6b32c566)]

private theorem rows10Batch61_checked :
    checkBatch 9 packed10 11 rows10Batch61 = true := by decide +kernel

private def rows10Batch62 : List (ℕ × ℕ) := [
  (3569717384, 0xd667d30d998edad6658ad471356e81564),
  (5717201032, 0x418a131d5b08ed8d6684cf6388de27b6723afd7cacb3d9ce779a19570edad6658ad67428bde155c),
  (1988464776, 0x48ea598d5b00f8be1c14ce826d1a7096395d6eaa51b3b9db5a3fed608ed228efdb167692595cd85),
  (5209690248, 0x2a46ec7f3b109b6b3a97cf0ca9b419a6bc26dc54e1f3c1da3d339360cedad1ff6b087692595cd83),
  (6820302984, 0x30c949621b0d13d37a52d6e89ec06836b7654d8c54f5e9b73ae825408bf5db632a2c5fb06155516),
  (10224014472, 0x1ad0191659b93c141a34ac67692b9014f1),
  (26330141832, 0x2eedd81dd968e8022d069fa926cceda61c),
  (11333244040, 0x69b48a125cf)]

private theorem rows10Batch62_checked :
    checkBatch 9 packed10 11 rows10Batch62 = true := by decide +kernel

private def rows10Batch63 : List (ℕ × ℕ) := [
  (15091340424, 0x769df0cbb80),
  (5964665992, 0x76d763215d7),
  (10259633288, 0x69b3da4a61e),
  (11320857736, 0x51d172fa5dc),
  (10255504520, 0x69b3da7761f),
  (5159457928, 0x7684e3fadce),
  (15062471816, 0x76829bce5db),
  (3544913032, 0x7684e3fade1)]

private theorem rows10Batch63_checked :
    checkBatch 9 packed10 11 rows10Batch63 = true := by decide +kernel

private def rows10Batch64 : List (ℕ × ℕ) := [
  (9987363976, 0x75f275736a9),
  (7576065160, 0x946f3375b8a),
  (1921197192, 0x1137a52645d92be84d9beec162d24c8d9f4e31444fcc7b124973575d92c5aa1736ec15f4b7d2f760b16f3126cfa4fda95676802c5bc37d6ec1d67800cb41174bb7a3fb9674746192d073b4153da6821d681111b410ebe57798b9259094e8b6a43a3b52d36839da13af23410edaec642b927682a7b4cb73af95de62ce9da13af232dce9923a58b4676d7632159d),
  (2994939016, 0x57773f92dd91cdb7c04357249fe75b9af4a8123132ccd13ccd60f63e4a52630035ec4f33583d8f4aa473812ccc3af73f706ae2c5bc37d6ec9d3fa1675728e9f0b2a5a12578449ad6a52c6da6f3b539d681111b428e9923a58b9659094e8b6a53a3b52d36851da13af23424edaec642b9474fe859d59f3af95de62d01da13af232ece9923a58b4076d7632159f),
  (5142422664, 0x56ddd461e3e2bbdeca9b3f1601330119f8aefdbd86cfc5807d17467e56681182b5dbd31e9f93999eaa29461ccd131e882167d898dc158b3e9d3d854fb42ce9f0b2a5a169be8e110d714dafe3aceb8a6fa41f83a993d2f32eabee9e53165b5f74f4a4a02afba794043ad7dcceaf3e28aa674fe859d5a43b4153da65d1da13af232e8ed24d5eab4476d763215a2),
  (26334143624, 0x2edcad95d9993b4af010ac88fafac6ce19),
  (3802342536, 0xeab19d21a1ce91847b3c68bb7fddf565c5c6f1fc0f341d35e5a0140cfb1e25159b0747bf509d0d),
  (5949826184, 0x16313d23ba153161cf0fd5c6e320dd4de0371a28f46f01db3bc403450eda0e771a28747bf509d10)]

private theorem rows10Batch64_checked :
    checkBatch 9 packed10 11 rows10Batch64 = true := by decide +kernel

private def rows10Batch65 : List (ℕ × ℕ) := [
  (7023568008, 0xebdecbb5b04fb1e7f39c66b87e22ca6b9344884f17389d3d81e59404f64ac718c266bd6e44fcf4),
  (7560438920, 0xecd603fda20d5105bcac4680b1ff02e7f35534f7db11970a910c343ceda0e771a2a5c58317ed0f),
  (11318535304, 0x4519f6693a14e9ec0f2cbb256f2751d67a38bcb1b56ec8a36df82cde4e9af2d00a002652fd6cb79),
  (11855406216, 0x1b7a356c9b0d595e4f3ad6ea742c37deb729b34766f569d1381eef444cc342a809c26de8d3c34e1),
  (19908469896, 0x4471b83ada21775afa6ecfa05a7911367302c8608c3399d3d81e593fce9af2d009fe76d073b8d17),
  (3536004232, 0x3c5fb7797a14aca8f686cca7645d1816ae1835f1cf35c164253a2da8ced09d7919f07692b9015cc),
  (6757229704, 0x12f99faa5b10f5c134b9c70b22d6d856bc3e1bf5f771c1d26cc02d734d4a9bec2d187692b9015cd),
  (5933442184, 0x40a179375b0d643f4099d7aacd023056bd354cc4c0b33ac9c85e95ac0e66aa6d1d426de61c716a1)]

private theorem rows10Batch65_checked :
    checkBatch 9 packed10 11 rows10Batch65 = true := by decide +kernel

private def rows10Batch66 : List (ℕ × ℕ) := [
  (13449634952, 0x1bb3ff90b99164e42f4ad647177158c518),
  (10247120008, 0x763e43bc6aa),
  (3536528520, 0x7684ebc8de2)]

private theorem rows10Batch66_checked :
    checkBatch 9 packed10 11 rows10Batch66 = true := by decide +kernel

private def rows10 : List (ℕ × ℕ) :=
  rows10Batch0 ++
  rows10Batch1 ++
  rows10Batch2 ++
  rows10Batch3 ++
  rows10Batch4 ++
  rows10Batch5 ++
  rows10Batch6 ++
  rows10Batch7 ++
  rows10Batch8 ++
  rows10Batch9 ++
  rows10Batch10 ++
  rows10Batch11 ++
  rows10Batch12 ++
  rows10Batch13 ++
  rows10Batch14 ++
  rows10Batch15 ++
  rows10Batch16 ++
  rows10Batch17 ++
  rows10Batch18 ++
  rows10Batch19 ++
  rows10Batch20 ++
  rows10Batch21 ++
  rows10Batch22 ++
  rows10Batch23 ++
  rows10Batch24 ++
  rows10Batch25 ++
  rows10Batch26 ++
  rows10Batch27 ++
  rows10Batch28 ++
  rows10Batch29 ++
  rows10Batch30 ++
  rows10Batch31 ++
  rows10Batch32 ++
  rows10Batch33 ++
  rows10Batch34 ++
  rows10Batch35 ++
  rows10Batch36 ++
  rows10Batch37 ++
  rows10Batch38 ++
  rows10Batch39 ++
  rows10Batch40 ++
  rows10Batch41 ++
  rows10Batch42 ++
  rows10Batch43 ++
  rows10Batch44 ++
  rows10Batch45 ++
  rows10Batch46 ++
  rows10Batch47 ++
  rows10Batch48 ++
  rows10Batch49 ++
  rows10Batch50 ++
  rows10Batch51 ++
  rows10Batch52 ++
  rows10Batch53 ++
  rows10Batch54 ++
  rows10Batch55 ++
  rows10Batch56 ++
  rows10Batch57 ++
  rows10Batch58 ++
  rows10Batch59 ++
  rows10Batch60 ++
  rows10Batch61 ++
  rows10Batch62 ++
  rows10Batch63 ++
  rows10Batch64 ++
  rows10Batch65 ++
  rows10Batch66

private theorem covers10 : Covers 10 packed10.codes := by
  apply extendPackedLevel (rows := rows10) (indexWidth := 11) (by decide) covers9 rfl
  unfold rows10
  apply checkBatch_append rows10Batch0_checked
  apply checkBatch_append rows10Batch1_checked
  apply checkBatch_append rows10Batch2_checked
  apply checkBatch_append rows10Batch3_checked
  apply checkBatch_append rows10Batch4_checked
  apply checkBatch_append rows10Batch5_checked
  apply checkBatch_append rows10Batch6_checked
  apply checkBatch_append rows10Batch7_checked
  apply checkBatch_append rows10Batch8_checked
  apply checkBatch_append rows10Batch9_checked
  apply checkBatch_append rows10Batch10_checked
  apply checkBatch_append rows10Batch11_checked
  apply checkBatch_append rows10Batch12_checked
  apply checkBatch_append rows10Batch13_checked
  apply checkBatch_append rows10Batch14_checked
  apply checkBatch_append rows10Batch15_checked
  apply checkBatch_append rows10Batch16_checked
  apply checkBatch_append rows10Batch17_checked
  apply checkBatch_append rows10Batch18_checked
  apply checkBatch_append rows10Batch19_checked
  apply checkBatch_append rows10Batch20_checked
  apply checkBatch_append rows10Batch21_checked
  apply checkBatch_append rows10Batch22_checked
  apply checkBatch_append rows10Batch23_checked
  apply checkBatch_append rows10Batch24_checked
  apply checkBatch_append rows10Batch25_checked
  apply checkBatch_append rows10Batch26_checked
  apply checkBatch_append rows10Batch27_checked
  apply checkBatch_append rows10Batch28_checked
  apply checkBatch_append rows10Batch29_checked
  apply checkBatch_append rows10Batch30_checked
  apply checkBatch_append rows10Batch31_checked
  apply checkBatch_append rows10Batch32_checked
  apply checkBatch_append rows10Batch33_checked
  apply checkBatch_append rows10Batch34_checked
  apply checkBatch_append rows10Batch35_checked
  apply checkBatch_append rows10Batch36_checked
  apply checkBatch_append rows10Batch37_checked
  apply checkBatch_append rows10Batch38_checked
  apply checkBatch_append rows10Batch39_checked
  apply checkBatch_append rows10Batch40_checked
  apply checkBatch_append rows10Batch41_checked
  apply checkBatch_append rows10Batch42_checked
  apply checkBatch_append rows10Batch43_checked
  apply checkBatch_append rows10Batch44_checked
  apply checkBatch_append rows10Batch45_checked
  apply checkBatch_append rows10Batch46_checked
  apply checkBatch_append rows10Batch47_checked
  apply checkBatch_append rows10Batch48_checked
  apply checkBatch_append rows10Batch49_checked
  apply checkBatch_append rows10Batch50_checked
  apply checkBatch_append rows10Batch51_checked
  apply checkBatch_append rows10Batch52_checked
  apply checkBatch_append rows10Batch53_checked
  apply checkBatch_append rows10Batch54_checked
  apply checkBatch_append rows10Batch55_checked
  apply checkBatch_append rows10Batch56_checked
  apply checkBatch_append rows10Batch57_checked
  apply checkBatch_append rows10Batch58_checked
  apply checkBatch_append rows10Batch59_checked
  apply checkBatch_append rows10Batch60_checked
  apply checkBatch_append rows10Batch61_checked
  apply checkBatch_append rows10Batch62_checked
  apply checkBatch_append rows10Batch63_checked
  apply checkBatch_append rows10Batch64_checked
  apply checkBatch_append rows10Batch65_checked
  exact rows10Batch66_checked


end

/-- The checked connected subcubic catalog at orders one through ten. -/
def catalog : ℕ → List ℕ
  | 1 => [0]
  | 2 => order2
  | 3 => order3
  | 4 => order4
  | 5 => order5
  | 6 => order6
  | 7 => packed7.codes
  | 8 => packed8.codes
  | 9 => packed9.codes
  | 10 => packed10.codes
  | _ => []

/-- Every connected subcubic graph of order one through ten has a catalog representative. -/
theorem covers_through_ten (n : ℕ) (h₁ : 1 ≤ n) (h₁₀ : n ≤ 10) :
    Covers n (catalog n) := by
  have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covers_one
  · exact covers2
  · exact covers3
  · exact covers4
  · exact covers5
  · exact covers6
  · exact covers7
  · exact covers8
  · exact covers9
  · exact covers10

#print axioms covers_through_ten

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCatalog
