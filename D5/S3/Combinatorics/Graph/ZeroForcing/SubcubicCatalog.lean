/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog
   mirror-E: none
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Checked vertex augmentations certify a connected subcubic graph catalog. -/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Augmentation certificates for connected subcubic graphs -/

public section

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

@[no_expose] instance (n code : ℕ) : DecidableRel (decode n code).Adj := fun x y => by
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
@[expose] def Certificates (n : ℕ) := Finset (Fin n) → ℕ × ℕ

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
@[expose] def Covers (n : ℕ) (codes : List ℕ) : Prop :=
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

/-- Checked augmentation rows extend coverage by one vertex. -/
theorem covers_succ {n : ℕ} (hn : 0 < n) {parents children : List ℕ}
    (hprev : Covers n parents)
    (hrows : ∀ p ∈ parents, ∃ row : Certificates n, checkRow children p row = true) :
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
  obtain ⟨row, hrow⟩ := hrows p hp
  unfold checkRow at hrow
  have hc := (of_decide_eq_true hrow) N (candidate_of_allowed hallowed) hallowed
  obtain ⟨ei⟩ := checkedIso hc.2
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
  exact ⟨(row N).1, hc.1, ⟨ef.trans ei⟩⟩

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

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCatalog
