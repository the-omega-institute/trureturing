/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum
   mirror-E: none
   anchors: [mathlib/module/Mathlib.Data.List.Sublists]
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum.order35_minimum; instance=D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.catalog
   digest: The least order of a zero-forcing log-concavity failure with subcubic complement is 35. -/

import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCatalog
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicSizeReduction
import Mathlib.Data.List.Sublists

/-! # The least order of a subcubic-complement zero-forcing counterexample -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum

open Finset SimpleGraph SubcubicCatalog SubcubicComponentCounts SubcubicLogConcavity

private def maskSet (n w : ℕ) : Finset (Fin n) :=
  univ.filter fun v => w.testBit v.val

private def listMask {n : ℕ} : List (Fin n) → ℕ
  | [] => 0
  | v :: vs => 2 ^ v.val ||| listMask vs

private theorem maskSet_insert (n w : ℕ) (v : Fin n) :
    maskSet n (2 ^ v.val ||| w) = insert v (maskSet n w) := by
  ext u
  simp only [maskSet, mem_filter, mem_univ, true_and, Nat.testBit_or,
    Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, Fin.val_inj, mem_insert]
  exact or_congr eq_comm Iff.rfl

private theorem maskSet_listMask {n : ℕ} (s : List (Fin n)) :
    maskSet n (listMask s) = s.toFinset := by
  induction s with
  | nil => simp [maskSet, listMask]
  | cons v vs ih => rw [listMask, maskSet_insert, ih, List.toFinset_cons]

private theorem maskSet_singleton {n : ℕ} (v : Fin n) :
    maskSet n (2 ^ v.val) = {v} := by
  simpa [listMask] using maskSet_listMask [v]

private theorem listMask_testBit_of_ge {n : ℕ} (s : List (Fin n)) (i : ℕ) (hi : n ≤ i) :
    (listMask s).testBit i = false := by
  induction s with
  | nil => simp [listMask]
  | cons v vs ih =>
    simp [listMask, Nat.testBit_or, ih, Nat.ne_of_lt (v.isLt.trans_le hi)]

private theorem maskSet_eq_iff {n x y : ℕ}
    (hx : ∀ i, n ≤ i → x.testBit i = false) (hy : ∀ i, n ≤ i → y.testBit i = false) :
    maskSet n x = maskSet n y ↔ x = y := by
  refine ⟨fun h => Nat.eq_of_testBit_eq fun i => ?_, fun h => h ▸ rfl⟩
  by_cases hi : i < n
  · have hm := Finset.ext_iff.mp h ⟨i, hi⟩
    exact Bool.eq_iff_iff.mpr (by simpa only [maskSet, mem_filter, mem_univ, true_and] using hm)
  · rw [hx i (by omega), hy i (by omega)]

private def adjacencyList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (G.Adj u v)

private theorem mem_adjacencyList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : v ∈ adjacencyList G u ↔ v ∈ G.neighborFinset u := by
  simp [adjacencyList]

private theorem exists_sublist {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) (S : Finset (Fin n)) :
    (∃ s ∈ (adjacencyList G u).sublistsLen k, s.toFinset = S) ↔
      S ⊆ G.neighborFinset u ∧ S.card = k := by
  have hnd : (adjacencyList G u).Nodup := (List.nodup_finRange _).filter _
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hs
    exact ⟨fun v hv => (mem_adjacencyList G u v).mp (hsub.subset (List.mem_toFinset.mp hv)),
      (List.toFinset_card_of_nodup (hnd.sublist hsub)).trans hlen⟩
  · rintro ⟨hsub, hcard⟩
    let s := (adjacencyList G u).filter fun v => decide (v ∈ S)
    have hs : s.toFinset = S := by
      ext v
      simp only [s, List.mem_toFinset, List.mem_filter, mem_adjacencyList, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨hsub h, h⟩⟩
    refine ⟨s, List.mem_sublistsLen.mpr ⟨List.filter_sublist, ?_⟩, hs⟩
    rw [← List.toFinset_card_of_nodup (hnd.filter _), hs, hcard]

private def residueMasks {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rank : ℕ) (u : Fin n) (prev : List ℕ) : List ℕ :=
  (((adjacencyList G u).sublistsLen rank).map listMask).filter prev.contains

private def successMasks {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → List ℕ
  | 0 => (List.finRange n).map fun v => 2 ^ v.val
  | k + 1 => List.dedup ((List.finRange n).flatMap fun u =>
      (residueMasks G (k + 1) u (successMasks G k)).flatMap fun s =>
        (adjacencyList Gᶜ u).map fun v => 2 ^ v.val ||| s)

private theorem localFamily_card_rank {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k : ℕ} {S : Finset (Fin n)} (hS : S ∈ localFamily G k) : S.card = k + 1 := by
  induction k generalizing S with
  | zero =>
    obtain ⟨u, _, rfl⟩ := mem_image.mp hS
    simp
  | succ k ih =>
    simp only [localFamily, mem_biUnion, mem_univ, true_and, mem_filter, mem_image,
      mem_neighborFinset] at hS
    obtain ⟨u, T, ⟨hT, hsub⟩, w, hw, rfl⟩ := hS
    rw [card_insert_of_notMem (fun h => (compl_adj _ _ _).mp hw |>.2
      ((mem_neighborFinset _ _ _).mp (hsub h))), ih hT]

private theorem residueMasks_spec {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {prev : List ℕ} (hwidth : ∀ x ∈ prev, ∀ i, n ≤ i → x.testBit i = false)
    (hprev : ∀ S, (∃ x ∈ prev, maskSet n x = S) ↔ S ∈ localFamily G k)
    (u : Fin n) (S : Finset (Fin n)) :
    (∃ x ∈ residueMasks G (k + 1) u prev, maskSet n x = S) ↔
      S ∈ localFamily G k ∧ S ⊆ G.neighborFinset u := by
  simp only [residueMasks, List.mem_filter, List.mem_map, List.contains_iff_mem]
  constructor
  · rintro ⟨_, ⟨⟨l, hl, rfl⟩, hp⟩, hs⟩
    exact ⟨(hprev S).mp ⟨_, hp, hs⟩, ((exists_sublist G u S).mp
      ⟨l, hl, (maskSet_listMask l).symm.trans hs⟩).1⟩
  · rintro ⟨hm, hs⟩
    obtain ⟨l, hl, hls⟩ := (exists_sublist G u S).mpr ⟨hs, localFamily_card_rank G hm⟩
    obtain ⟨x, hx, he⟩ := (hprev S).mpr hm
    have ht := (maskSet_listMask l).trans hls
    have eq := (maskSet_eq_iff (listMask_testBit_of_ge l) (hwidth x hx)).mp (ht.trans he.symm)
    exact ⟨_, ⟨⟨l, hl, rfl⟩, eq ▸ hx⟩, ht⟩

private theorem successMasks_width {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (x : ℕ) (hx : x ∈ successMasks G k) (i : ℕ) (hi : n ≤ i) :
    x.testBit i = false := by
  cases k with
  | zero =>
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    simp [Nat.ne_of_lt (v.isLt.trans_le hi)]
  | succ k =>
    simp only [successMasks, List.mem_dedup, List.mem_flatMap,
      List.mem_map, List.mem_finRange, true_and, residueMasks, List.mem_filter] at hx
    obtain ⟨u, s, ⟨⟨l, hl, rfl⟩, _⟩, v, hv, rfl⟩ := hx
    simp [Nat.testBit_or, Nat.ne_of_lt (v.isLt.trans_le hi),
      listMask_testBit_of_ge l i hi]

private theorem successMasks_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset (Fin n)) :
    (∃ x ∈ successMasks G k, maskSet n x = S) ↔ S ∈ localFamily G k := by
  induction k generalizing S with
  | zero =>
    simp only [successMasks, localFamily, mem_image, List.mem_map, List.mem_finRange,
      mem_univ, true_and, exists_exists_eq_and, maskSet_singleton]
  | succ k ih =>
    simp only [successMasks, List.mem_dedup, List.mem_flatMap,
      List.mem_map, List.mem_finRange, true_and, localFamily, mem_biUnion, mem_filter,
      mem_image, mem_univ, mem_adjacencyList]
    constructor
    · rintro ⟨x, ⟨u, r, hr, w, hw, rfl⟩, he⟩
      rw [maskSet_insert] at he
      exact ⟨u, maskSet n r, (residueMasks_spec (successMasks_width G k) ih u _).mp
        ⟨r, hr, rfl⟩, w, hw, he⟩
    · rintro ⟨u, T, hT, w, hw, rfl⟩
      obtain ⟨r, hr, rfl⟩ := (residueMasks_spec (successMasks_width G k) ih u T).mpr hT
      exact ⟨_, ⟨u, r, hr, w, hw, rfl⟩, maskSet_insert n r w⟩

private def outsideMasks {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) : List ℕ :=
  List.dedup ((List.finRange n).flatMap fun u => residueMasks G (k + 1) u (successMasks G k))

private theorem outsideMasks_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset (Fin n)) :
    (∃ x ∈ outsideMasks G k, maskSet n x = S) ↔ S ∈ localResidues G k := by
  simp only [outsideMasks, List.mem_dedup, List.mem_flatMap,
    List.mem_finRange, true_and, localResidues, mem_filter]
  constructor
  · rintro ⟨r, ⟨u, hr⟩, he⟩
    obtain ⟨hS, hu⟩ := (residueMasks_spec (successMasks_width G k) (successMasks_spec G k) u S).mp
      ⟨r, hr, he⟩
    exact ⟨hS, u, hu⟩
  · rintro ⟨hS, u, hu⟩
    obtain ⟨r, hr, he⟩ := (residueMasks_spec (successMasks_width G k) (successMasks_spec G k) u S).mpr
      ⟨hS, hu⟩
    exact ⟨r, ⟨u, hr⟩, he⟩

private theorem count_mask_list {n : ℕ} {xs : List ℕ} {F : Finset (Finset (Fin n))}
    (hnd : xs.Nodup) (hw : ∀ x ∈ xs, ∀ i, n ≤ i → x.testBit i = false)
    (hf : ∀ S, (∃ x ∈ xs, maskSet n x = S) ↔ S ∈ F) : xs.length = F.card := by
  have h : xs.toFinset.image (maskSet n) = F := by
    ext S
    simpa only [mem_image, List.mem_toFinset] using hf S
  rw [← h, card_image_of_injOn, List.toFinset_card_of_nodup hnd]
  intro x hx y hy hxy
  exact (maskSet_eq_iff (hw x (List.mem_toFinset.mp hx)) (hw y (List.mem_toFinset.mp hy))).mp hxy

private theorem count_success {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    (successMasks G (k + 1)).length = (localFamily G (k + 1)).card :=
  count_mask_list (by rw [successMasks]; exact List.nodup_dedup _)
    (successMasks_width G _) (successMasks_spec G _)

private theorem count_outside {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    (outsideMasks G k).length = (localResidues G k).card := by
  apply count_mask_list (by rw [outsideMasks]; exact List.nodup_dedup _)
    _ (outsideMasks_spec G k)
  intro x hx
  simp only [outsideMasks, List.mem_dedup, List.mem_flatMap,
    List.mem_finRange, true_and, residueMasks, List.mem_filter, List.mem_map] at hx
  obtain ⟨_, ⟨l, _, rfl⟩, _⟩ := hx
  exact listMask_testBit_of_ge l

private abbrev scoreHolds (m n q a t b : ℕ) : Prop :=
  n.choose 2 * (b + (n - m) * t) ≤ (a + (n - m) * q) ^ 2

private def checkScore (m code profile : ℕ) : Bool :=
  let G := decode m code
  let q := profile % 256
  let a := profile / 256 % 256
  let t := profile / 65536 % 256
  let b := profile / 16777216
  ((outsideMasks G 1).length == q) &&
    ((successMasks G 2).length == a) &&
    ((outsideMasks G 2).length == t) &&
    ((successMasks G 3).length == b) &&
    (List.range 35).all fun n => n < max 5 m ||
      decide (scoreHolds m n q a t b)

private def representativeBound (m code : ℕ) : Prop :=
  ∀ n, max 5 m ≤ n → n < 35 →
    scoreHolds m n ((localResidues (decode m code) 1).card)
      ((localFamily (decode m code) 2).card) ((localResidues (decode m code) 2).card)
      ((localFamily (decode m code) 3).card)

private theorem checkedScore {m code profile : ℕ} (h : checkScore m code profile = true) :
    representativeBound m code := by
  simp only [checkScore, Bool.and_eq_true, beq_iff_eq, count_success, count_outside] at h
  rcases h with ⟨⟨⟨⟨hq, ha⟩, ht⟩, hb⟩, hscore⟩
  intro n hn hn'
  rw [hq, ha, ht, hb]
  have hresult := List.all_eq_true.mp hscore n (List.mem_range.mpr hn')
  simpa only [Bool.or_eq_true, decide_eq_true_eq, not_lt_of_ge hn, false_or] using hresult

private def checkScores (m : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  rows.all fun (code, profile) => checkScore m code profile

private theorem checkScores_append {m : ℕ} {xs ys : List (ℕ × ℕ)}
    (hx : checkScores m xs = true) (hy : checkScores m ys = true) :
    checkScores m (xs ++ ys) = true := by
  simpa only [checkScores, List.all_append, Bool.and_eq_true] using ⟨hx, hy⟩

private theorem checkedScores {m : ℕ} {rows : List (ℕ × ℕ)}
    (hm : rows.map Prod.fst = catalog m) (hs : checkScores m rows = true) :
    ∀ code ∈ catalog m, representativeBound m code := by
  intro code hc
  obtain ⟨⟨k, p⟩, hk, rfl⟩ := List.mem_map.mp (hm.symm ▸ hc)
  exact checkedScore (List.all_eq_true.mp hs _ hk)

private theorem small_component_bound
    (hfinite : ∀ m, 1 ≤ m → m ≤ 10 → ∀ code ∈ catalog m, representativeBound m code)
    (n : ℕ) (hn : 5 ≤ n) (hn' : n < 35)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3)
    (C : H.ConnectedComponent) (hC : (vertices H C).card ≤ 10) :
    n.choose 2 * componentCount H 4 C ≤ componentCount H 3 C ^ 2 := by
  let m := (vertices H C).card
  have hm : m ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (vertices H C)
  have hm₁ : 1 ≤ m := card_pos.mpr ⟨C.out, (mem_vertices H C _).mpr C.out_eq⟩
  let _ : Fintype C := Fintype.ofFinite C
  have hcard : Fintype.card C = m := by
    let e : C ≃ (vertices H C : Type _) :=
      Equiv.subtypeEquivRight fun v => (mem_vertices H C v).symm
    rw [Fintype.card_congr e, Fintype.card_coe]
  let e := Fintype.equivFinOfCardEq hcard
  let G := C.toSimpleGraph.comap e.symm
  let f : Fin m ↪ Fin n := e.symm.toEmbedding.trans (Function.Embedding.subtype C.supp)
  let _ : DecidableRel G.Adj := fun a b => by
    dsimp [G, ConnectedComponent.toSimpleGraph, SimpleGraph.induce, SimpleGraph.comap]
    infer_instance
  let iso : G ≃g C.toSimpleGraph := ⟨e.symm, fun {_ _} => Iff.rfl⟩
  have hd (v : Fin m) : (G.neighborFinset v).card ≤ 3 := by
    have hsub : (G.neighborFinset v).map f ⊆ H.neighborFinset (f v) := by
      intro u hu
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hu
      exact (mem_neighborFinset H _ _).mpr ((mem_neighborFinset G _ _).mp hw)
    rw [← card_map f]
    exact (card_le_card hsub).trans (hH _)
  obtain ⟨code, hc, ⟨rep⟩⟩ :=
    covers_through_ten m hm₁ hC G (iso.connected_iff.mpr C.connected_toSimpleGraph) hd
  have h := hfinite m hm₁ hC code hc n (max_le hn hm) hn'
  let repIso := rep.symm.trans iso
  have h3 := component_count_of_iso (decode m code) repIso hH (by simpa using hn) 1 (by decide)
  have h4 := component_count_of_iso (decode m code) repIso hH (by simpa using hn) 2 (by decide)
  rw [h3, h4]
  simpa only [scoreHolds, Fintype.card_fin] using h

-- Each row records the mask and four byte-sized profile counts.
section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000
set_option linter.style.longLine false

private def scores1Batch0 : List (ℕ × ℕ) := [
  (0, 0)]
private theorem scores1Batch0_checked :
    checkScores 1 scores1Batch0 = true := by decide +kernel

private def scores1 : List (ℕ × ℕ) :=
  scores1Batch0

private theorem scores1_checked : ∀ code ∈ catalog 1, representativeBound 1 code := by
  apply checkedScores (rows := scores1) (by decide +kernel)
  unfold scores1
  exact scores1Batch0_checked

private def scores2Batch0 : List (ℕ × ℕ) := [
  (1, 0)]
private theorem scores2Batch0_checked :
    checkScores 2 scores2Batch0 = true := by decide +kernel

private def scores2 : List (ℕ × ℕ) :=
  scores2Batch0

private theorem scores2_checked : ∀ code ∈ catalog 2, representativeBound 2 code := by
  apply checkedScores (rows := scores2) (by decide +kernel)
  unfold scores2
  exact scores2Batch0_checked

private def scores3Batch0 : List (ℕ × ℕ) := [
  (6, 0), (7, 0)]
private theorem scores3Batch0_checked :
    checkScores 3 scores3Batch0 = true := by decide +kernel

private def scores3 : List (ℕ × ℕ) :=
  scores3Batch0

private theorem scores3_checked : ∀ code ∈ catalog 3, representativeBound 3 code := by
  apply checkedScores (rows := scores3) (by decide +kernel)
  unfold scores3
  exact scores3Batch0_checked

private def scores4Batch0 : List (ℕ × ℕ) := [
  (56, 0), (26, 514), (58, 516),
  (30, 0), (62, 4), (63, 0)]
private theorem scores4Batch0_checked :
    checkScores 4 scores4Batch0 = true := by decide +kernel

private def scores4 : List (ℕ × ℕ) :=
  scores4Batch0

private theorem scores4_checked : ∀ code ∈ catalog 4, representativeBound 4 code := by
  apply checkedScores (rows := scores4) (by decide +kernel)
  unfold scores4
  exact scores4Batch0_checked

private def scores5Batch0 : List (ℕ × ℕ) := [
  (456, 1027), (472, 1283), (856, 1799),
  (504, 0), (210, 1283), (466, 1541),
  (410, 1285), (474, 33687815), (490, 1287),
  (478, 1030)]
private theorem scores5Batch0_checked :
    checkScores 5 scores5Batch0 = true := by decide +kernel

private def scores5 : List (ℕ × ℕ) :=
  scores5Batch0

private theorem scores5_checked : ∀ code ∈ catalog 5, representativeBound 5 code := by
  apply checkedScores (rows := scores5) (by decide +kernel)
  unfold scores5
  exact scores5Batch0_checked

private def scores6Batch0 : List (ℕ × ℕ) := [
  (13504, 2052), (28864, 2052), (11712, 2565),
  (7304, 2821), (7368, 67244038), (14536, 2823),
  (21704, 3849), (3464, 2564), (7560, 2564),
  (11656, 3078), (19848, 3592), (25992, 2566),
  (14792, 2567), (7384, 2564), (6488, 3590),
  (7512, 67244550)]
private theorem scores6Batch0_checked :
    checkScores 6 scores6Batch0 = true := by decide +kernel

private def scores6Batch1 : List (ℕ × ℕ) := [
  (13656, 67244297), (14680, 3594), (25944, 3081),
  (26968, 84087049), (7640, 3076), (11736, 2568),
  (7672, 0), (7506, 3080), (11602, 3080),
  (11730, 100930060), (7578, 100930058), (11674, 3083),
  (14810, 101061132)]
private theorem scores6Batch1_checked :
    checkScores 6 scores6Batch1 = true := by decide +kernel

private def scores6 : List (ℕ × ℕ) :=
  scores6Batch0 ++
  scores6Batch1

private theorem scores6_checked : ∀ code ∈ catalog 6, representativeBound 6 code := by
  apply checkedScores (rows := scores6) (by decide +kernel)
  unfold scores6
  apply checkScores_append scores6Batch0_checked
  exact scores6Batch1_checked

private def scores7Batch0 : List (ℕ × ℕ) := [
  (826368, 3077), (461888, 3845), (366656, 4614),
  (1349696, 4358), (859200, 5129), (243776, 4614),
  (636992, 4615), (464064, 5896), (922816, 5385),
  (1840320, 134421000), (241856, 4101), (700608, 6153),
  (929984, 3845), (1618112, 5385), (367808, 5639),
  (472256, 5896)]
private theorem scores7Batch0_checked :
    checkScores 7 scores7Batch0 = true := by decide +kernel

private def scores7Batch1 : List (ℕ × ℕ) := [
  (734400, 6412), (931008, 4873), (233608, 4614),
  (201864, 4357), (234632, 100800519), (365704, 5897),
  (464008, 5128), (627848, 5384), (726152, 5383),
  (1152136, 6154), (924808, 5643), (240776, 168041739),
  (734344, 6153), (399560, 5383), (235720, 134421512),
  (366792, 134421514)]
private theorem scores7Batch1_checked :
    checkScores 7 scores7Batch1 = true := by decide +kernel

private def scores7Batch2 : List (ℕ × ℕ) := [
  (432328, 6923), (465096, 100800777), (628936, 5642),
  (694472, 6412), (727240, 100801034), (1153224, 134421515),
  (1218760, 6412), (239816, 134421002), (243912, 168041483),
  (702664, 6159), (235912, 4101), (366984, 4871),
  (236936, 5126), (466312, 5641), (630152, 201661964),
  (728456, 5129)]
private theorem scores7Batch2_checked :
    checkScores 7 scores7Batch2 = true := by decide +kernel

private def scores7Batch3 : List (ℕ × ℕ) := [
  (826760, 5900), (241032, 168042251), (634248, 168042254),
  (699784, 7183), (830856, 5901), (367176, 5641),
  (1153608, 6411), (1350216, 4873), (244168, 5129),
  (235864, 168042505), (366936, 6412), (432472, 134421773),
  (244056, 235282445), (637272, 168042001), (239954, 5899),
  (470354, 6416)]
private theorem scores7Batch3_checked :
    checkScores 7 scores7Batch3 = true := by decide +kernel

private def scores7 : List (ℕ × ℕ) :=
  scores7Batch0 ++
  scores7Batch1 ++
  scores7Batch2 ++
  scores7Batch3

private theorem scores7_checked : ∀ code ∈ catalog 7, representativeBound 7 code := by
  apply checkedScores (rows := scores7) (by decide +kernel)
  unfold scores7
  apply checkScores_append scores7Batch0_checked
  apply checkScores_append scores7Batch1_checked
  apply checkScores_append scores7Batch2_checked
  exact scores7Batch3_checked

private def scores8Batch0 : List (ℕ × ℕ) := [
  (117670912, 5638), (40305664, 6407), (54692864, 6150),
  (44436480, 6919), (109448192, 6663), (235277312, 6151),
  (117672960, 6663), (46566400, 8970), (105286656, 8714),
  (109480960, 8459), (15600640, 5638), (28183552, 6919),
  (30186496, 8714), (23234624, 7688), (29526080, 7175),
  (15075392, 6919)]
private theorem scores8Batch0_checked :
    checkScores 8 scores8Batch0 = true := by decide +kernel

private def scores8Batch1 : List (ℕ × ℕ) := [
  (140904512, 6407), (23300160, 235153418), (117672000, 9226),
  (29788224, 7175), (46565440, 8202), (80119872, 8457),
  (105285696, 7688), (23268416, 184755465), (27462720, 9226),
  (58920000, 8457), (153291840, 8715), (15076416, 134357512),
  (27659328, 6919), (29756480, 6406), (46533696, 7945),
  (77990976, 9483)]
private theorem scores8Batch1_checked :
    checkScores 8 scores8Batch1 = true := by decide +kernel

private def scores8Batch2 : List (ℕ × ℕ) := [
  (140905536, 134357000), (145099840, 9483), (147196992, 9482),
  (170265664, 8202), (172362816, 7433), (203820096, 8459),
  (15141952, 235153930), (59182144, 8201), (78056512, 10254),
  (109513792, 134358283), (10819648, 6662), (15013952, 134357512),
  (27596864, 8713), (40179776, 7945), (44374080, 8200),
  (73734208, 8971)]
private theorem scores8Batch2_checked :
    checkScores 8 scores8Batch2 = true := by decide +kernel

private def scores8Batch3 : List (ℕ × ℕ) := [
  (77928512, 8970), (86317120, 8202), (103094336, 8201),
  (203757632, 184755209), (86218816, 8203), (117676096, 9226),
  (15046720, 235153930), (59086912, 9484), (73766976, 235154189),
  (77961280, 10254), (86349888, 184755980), (92641344, 10253),
  (103127104, 9998), (109418560, 10765), (117807168, 9229),
  (15145024, 8200)]
private theorem scores8Batch3_checked :
    checkScores 8 scores8Batch3 = true := by decide +kernel

private def scores8Batch4 : List (ℕ × ℕ) := [
  (52893760, 7688), (86448192, 7690), (103225408, 8201),
  (92903488, 10764), (74225728, 11278), (86808640, 184755979),
  (103585856, 8203), (153306176, 7689), (40322112, 8202),
  (14923840, 8200), (15076544, 6150), (27659456, 6150),
  (140905664, 5638), (145099968, 8714), (170265792, 134357771),
  (23270592, 184757003)]
private theorem scores8Batch4_checked :
    checkScores 8 scores8Batch4 = true := by decide +kernel

private def scores8Batch5 : List (ℕ × ℕ) := [
  (58922176, 9229), (25498816, 8200), (15013056, 184755977),
  (27595968, 134359050), (40178880, 8715), (44373184, 134358795),
  (59053248, 8716), (73733312, 184756748), (80024768, 9997),
  (86316224, 10509), (88413376, 134358539), (92607680, 10252),
  (103093440, 8971), (105190592, 184756236), (109384896, 184756491),
  (117773504, 184755979)]
private theorem scores8Batch5_checked :
    checkScores 8 scores8Batch5 = true := by decide +kernel

private def scores8Batch6 : List (ℕ × ℕ) := [
  (203756736, 9998), (210048192, 10509), (235214016, 235153674),
  (15144128, 285552395), (23532736, 235155468), (44504256, 184757519),
  (46601408, 235154703), (103224512, 10254), (117904576, 184756750),
  (15602880, 235153933), (89003200, 9232), (14921920, 7431),
  (23310528, 9738), (27504832, 235154442), (40087744, 8202),
  (58962112, 134358027)]
private theorem scores8Batch6_checked :
    checkScores 8 scores8Batch6 = true := by decide +kernel

private def scores8Batch7 : List (ℕ × ℕ) := [
  (73642176, 8715), (77836480, 235154701), (103002304, 184757007),
  (109293760, 9230), (117682368, 10253), (78295232, 235155472),
  (88780992, 12304), (74330304, 9226), (93204672, 7690),
  (15152320, 335950860), (27735232, 9738), (15160512, 386347279),
  (14938304, 8203), (29797824, 436746252), (14913672, 8457),
  (29593736, 235153420)]
private theorem scores8Batch7_checked :
    checkScores 8 scores8Batch7 = true := by decide +kernel

private def scores8Batch8 : List (ℕ × ℕ) := [
  (117674120, 10764), (15044744, 235153932), (109416584, 9738),
  (15078536, 184755723), (23467144, 9741), (105092232, 184757519),
  (88446088, 335949070), (15144072, 285551373), (27726984, 285551629),
  (29824136, 8971), (40309896, 10512), (44504200, 184756494),
  (59184264, 235153422), (73864328, 10257), (103224456, 11280),
  (80319624, 11281)]
private theorem scores8Batch8_checked :
    checkScores 8 scores8Batch8 = true := by decide +kernel

private def scores8Batch9 : List (ℕ × ℕ) := [
  (105485448, 9743), (15406216, 285552397), (23794824, 11792),
  (30086280, 235154446), (40572040, 10254), (74126472, 11537),
  (80417928, 235154959), (88806536, 134360078), (105583752, 9742),
  (14886024, 134358538), (23274632, 8971), (27468936, 8970),
  (40051848, 9740), (44246152, 8971), (140715144, 9997),
  (15279240, 9227)]
private theorem scores8Batch9_checked :
    checkScores 8 scores8Batch9 = true := by decide +kernel

private def scores8Batch10 : List (ℕ × ℕ) := [
  (15410312, 184757517), (23798920, 10766), (27993224, 10252),
  (40576136, 9741), (55352456, 235154963), (15604872, 9486),
  (23993480, 235154450), (30284936, 335948816), (55161992, 10770),
  (15414408, 335950864), (23803016, 11281), (15079624, 235154188),
  (23468232, 184757518), (40245448, 9741), (44439752, 10256),
  (46569672, 184758290)]
private theorem scores8Batch10_checked :
    checkScores 8 scores8Batch10 = true := by decide +kernel

private def scores8Batch11 : List (ℕ × ℕ) := [
  (54958280, 235155986), (59152584, 335949584), (88512712, 11796),
  (27728072, 285552912), (44505288, 184757266), (59185352, 335949326),
  (59186376, 403189776), (27629960, 9742), (52795784, 134359567),
  (103127432, 10254), (109418888, 9228), (27741576, 335950356),
  (27646344, 10258), (29615496, 10002), (14883400, 7176),
  (23272008, 8202)]
private theorem scores8Batch11_checked :
    checkScores 8 scores8Batch11 = true := by decide +kernel

private def scores8Batch12 : List (ℕ × ℕ) := [
  (73603656, 134359309), (24320584, 10254)]
private theorem scores8Batch12_checked :
    checkScores 8 scores8Batch12 = true := by decide +kernel

private def scores8 : List (ℕ × ℕ) :=
  scores8Batch0 ++
  scores8Batch1 ++
  scores8Batch2 ++
  scores8Batch3 ++
  scores8Batch4 ++
  scores8Batch5 ++
  scores8Batch6 ++
  scores8Batch7 ++
  scores8Batch8 ++
  scores8Batch9 ++
  scores8Batch10 ++
  scores8Batch11 ++
  scores8Batch12

private theorem scores8_checked : ∀ code ∈ catalog 8, representativeBound 8 code := by
  apply checkedScores (rows := scores8) (by decide +kernel)
  unfold scores8
  apply checkScores_append scores8Batch0_checked
  apply checkScores_append scores8Batch1_checked
  apply checkScores_append scores8Batch2_checked
  apply checkScores_append scores8Batch3_checked
  apply checkScores_append scores8Batch4_checked
  apply checkScores_append scores8Batch5_checked
  apply checkScores_append scores8Batch6_checked
  apply checkScores_append scores8Batch7_checked
  apply checkScores_append scores8Batch8_checked
  apply checkScores_append scores8Batch9_checked
  apply checkScores_append scores8Batch10_checked
  apply checkScores_append scores8Batch11_checked
  exact scores8Batch12_checked

private def scores9Batch0 : List (ℕ × ℕ) := [
  (13449134080, 8455), (30092132352, 8968), (9990930432, 9224),
  (11326947328, 12812), (3070459904, 9224), (5932909568, 10761),
  (13449102336, 9736), (1937835008, 9224), (7528875008, 8967),
  (5930845184, 9992), (38948406272, 10249), (39216841728, 9736),
  (13988103168, 12299), (21772731392, 12812), (1937867776, 167914505),
  (3816915968, 9992)]
private theorem scores9Batch0_checked :
    checkScores 9 scores9Batch0 = true := by decide +kernel

private def scores9Batch1 : List (ℕ × ℕ) := [
  (10259366912, 10762), (5658313728, 10248), (21764441088, 10761),
  (3003319296, 9736), (19646317568, 9224), (51858572288, 8456),
  (23637197824, 9736), (13981910016, 12555), (21766538240, 12813),
  (22571844608, 13836), (23645586432, 12300), (30088037376, 13324),
  (21772829696, 10761), (3810722816, 9736), (10253173760, 8711),
  (11326915584, 11787)]
private theorem scores9Batch1_checked :
    checkScores 9 scores9Batch1 = true := by decide +kernel

private def scores9Batch2 : List (ℕ × ℕ) := [
  (18037801984, 12812), (19648414720, 235089930), (26090865664, 11019),
  (26359301120, 12811), (27969913856, 11275), (3544384512, 12555),
  (6765609984, 9992), (9986835456, 11017), (11060577280, 11786),
  (18576770048, 12043), (19650511872, 12044), (26092962816, 11018),
  (23695918080, 11530), (11851465728, 12043), (13998949376, 13838),
  (6757483520, 12299)]
private theorem scores9Batch2_checked :
    checkScores 9 scores9Batch2 = true := by decide +kernel

private def scores9Batch3 : List (ℕ × ℕ) := [
  (11052450816, 11786), (38948408320, 9224), (1937869824, 8199),
  (5121412096, 235090442), (7537331200, 12042), (22032845824, 12300),
  (23643458560, 12555), (30085909504, 235090442), (55855713280, 13324),
  (3808594944, 12042), (7029820416, 9223), (11324787712, 12555),
  (11861658624, 11787), (15082884096, 9736), (27967785984, 235090186),
  (35215543296, 167914505)]
private theorem scores9Batch3_checked :
    checkScores 9 scores9Batch3 = true := by decide +kernel

private def scores9Batch4 : List (ℕ × ℕ) := [
  (36020849664, 11530), (36826156032, 13068), (37094591488, 13323),
  (43268606976, 11788), (43537042432, 11787), (44073913344, 11019),
  (45147655168, 13324), (60180040704, 235089418), (30094298112, 235092749),
  (1933741056, 235090442), (3007482880, 302266379), (7570885632, 11786),
  (9986804736, 167916556), (11865852928, 13070), (18039868416, 235091981),
  (26092932096, 12300)]
private theorem scores9Batch4_checked :
    checkScores 9 scores9Batch4 = true := by decide +kernel

private def scores9Batch5 : List (ℕ × ℕ) := [
  (26898238464, 235091468), (27971980288, 235091725), (15047461888, 12299),
  (23637396480, 12811), (30079847424, 13068), (1919290368, 11273),
  (7556434944, 8711), (11851402240, 9736), (13998885888, 11275),
  (18025417728, 10761), (26078481408, 235090957), (26883787776, 13324),
  (30105013248, 10507), (1923484672, 302266123), (7023758336, 14349),
  (11318725632, 14862)]
private theorem scores9Batch5_checked :
    checkScores 9 scores9Batch5 = true := by decide +kernel

private def scores9Batch6 : List (ℕ × ℕ) := [
  (11855596544, 167917069), (13466209280, 14606), (15076822016, 13838),
  (26082675712, 14352), (26351111168, 15119), (30109207552, 13583),
  (18893638656, 16911), (18094623744, 13324), (19705236480, 15631),
  (21852720128, 13839), (23731768320, 14094), (15078951936, 14865),
  (1894648832, 9736), (2968390656, 13580), (9410841600, 11275),
  (15047986176, 11787)]
private theorem scores9Batch6_checked :
    checkScores 9 scores9Batch6 = true := by decide +kernel

private def scores9Batch7 : List (ℕ × ℕ) := [
  (3517844480, 11273), (13449956352, 14350), (1909234688, 13580),
  (1898055744, 10505), (3777103936, 9992), (1902250048, 302265611),
  (7539394624, 11787), (13981845568, 12811), (20424296512, 11786),
  (22571780160, 12298), (1900185664, 167915786), (3510798400, 167915273),
  (5121411136, 13068), (5926717504, 12043), (7537330240, 11530),
  (18006313024, 13581)]
private theorem scores9Batch7_checked :
    checkScores 9 scores9Batch7 = true := by decide +kernel

private def scores9Batch8 : List (ℕ × ℕ) := [
  (19616925760, 13580), (2709686336, 9479), (1904379968, 235090186),
  (2978121792, 12555), (3783428160, 167915017), (5125605440, 12811),
  (5930911808, 11531), (7004653632, 11786), (9420572736, 11786),
  (10225879104, 11274), (11299620928, 11529), (18010507328, 12812),
  (18815813696, 12300), (35190376512, 12044), (19879069760, 235091982),
  (1908574272, 369441548)]
private theorem scores9Batch8_checked :
    checkScores 9 scores9Batch8 = true := by decide +kernel

private def scores9Batch9 : List (ℕ × ℕ) := [
  (2982316096, 235093005), (5129799744, 15375), (5935106112, 302266637),
  (9424767040, 15119), (9961637952, 235091981), (11035379776, 14094),
  (13182863424, 15118), (15061911616, 13325), (18014701632, 14864),
  (18820008000, 302266894), (19625314368, 14863), (19893749824, 235091469),
  (22041233472, 167917069), (23651846208, 167916556), (26067765312, 15375),
  (26336200768, 14351)]
private theorem scores9Batch9_checked :
    checkScores 9 scores9Batch9 = true := by decide +kernel

private def scores9Batch10 : List (ℕ × ℕ) := [
  (30094297152, 167917580), (19904235584, 14864), (2999093312, 13839),
  (1937934400, 235091469), (3011676224, 13326), (5964466240, 302266125),
  (9454127168, 13325), (11333175360, 13324), (18044061760, 14351),
  (19675646016, 15374), (19944081472, 14607), (1967294528, 167918349),
  (3041036352, 235092749), (3577907264, 167917067), (5188520000, 15631),
  (9483487296, 13325)]
private theorem scores9Batch10_checked :
    checkScores 9 scores9Batch10 = true := by decide +kernel

private def scores9Batch11 : List (ℕ × ℕ) := [
  (18073421888, 16144), (1904609344, 9480), (1894123584, 11786),
  (2967865408, 302267405), (15047460928, 14093), (18000250944, 302266382),
  (18537121856, 302267150), (22026782784, 13583), (23637395520, 15118),
  (30079846464, 15118), (3785754688, 11273), (13449431104, 11273),
  (18012833856, 11532), (22039365696, 12555), (26334332992, 11786),
  (1919289408, 302266893)]
private theorem scores9Batch11_checked :
    checkScores 9 scores9Batch11 = true := by decide +kernel

private def scores9Batch12 : List (ℕ × ℕ) := [
  (18025416768, 302266125), (21783513152, 11788), (26078480448, 13582),
  (26883786816, 15373), (1923483712, 302266637), (11318724672, 13579),
  (18029611072, 14351), (19908659264, 14605), (26351110208, 13580),
  (2965932096, 12299), (35190769728, 10506), (1908967488, 235091980),
  (5130192960, 12300), (5667063872, 13324), (9425160256, 13069),
  (13183256640, 12299)]
private theorem scores9Batch12_checked :
    checkScores 9 scores9Batch12 = true := by decide +kernel

private def scores9Batch13 : List (ℕ × ℕ) := [
  (3033040960, 14862), (3070462016, 302267920), (1908836416, 436617485),
  (1925613632, 436616719), (5146839104, 302268177), (5683710016, 436616719),
  (5952145472, 13069), (1959168064, 436617999), (9475360832, 15120),
  (5205559360, 302267664), (6010865728, 302268176), (9500526656, 13583),
  (5189044288, 15888), (6467816512, 11529), (1904413760, 302266123),
  (2978155584, 235092236)]
private theorem scores9Batch13_checked :
    checkScores 9 scores9Batch13 = true := by decide +kernel

private def scores9Batch14 : List (ℕ × ℕ) := [
  (3515026496, 167917580), (3783461952, 235090954), (5125639232, 235092236),
  (5662510144, 14606), (5930945600, 235091468), (6736251968, 14605),
  (7004687424, 13581), (7541558336, 167916811), (9420606528, 13068),
  (9957477440, 14351), (10225912896, 235091981), (11031219264, 14606),
  (11299654720, 14350), (11836525632, 167916556), (18010541120, 235091981),
  (18547412032, 14095)]
private theorem scores9Batch14_checked :
    checkScores 9 scores9Batch14 = true := by decide +kernel

private def scores9Batch15 : List (ℕ × ℕ) := [
  (18815847488, 12556), (19621153856, 13070), (19889589312, 14094),
  (21768637504, 14350), (26063604800, 235092493), (35190410304, 235091725),
  (35727281216, 14863), (36801023040, 14606), (2994932800, 235091980),
  (3531803712, 13838), (5933042752, 235093264), (19891686464, 16658),
  (1937968192, 302267406), (3011710016, 235093263), (3817016384, 302267661),
  (5159193664, 235093776)]
private theorem scores9Batch15_checked :
    checkScores 9 scores9Batch15 = true := by decide +kernel

private def scores9Batch16 : List (ℕ × ℕ) := [
  (5696064576, 302268432), (5964500032, 369442318), (9454160960, 14607),
  (9991031872, 15378), (10259467328, 235094288), (18044095552, 235094032),
  (18580966464, 15122), (19654708288, 14097), (11826236480, 402996238),
  (18805558336, 369443087), (26858622016, 235093777), (27932363840, 235094800),
  (30079847488, 302268686), (11838819392, 12813), (20428753984, 12556),
  (22039366720, 13838)]
private theorem scores9Batch16_checked :
    checkScores 9 scores9Batch16 = true := by decide +kernel

private def scores9Batch17 : List (ℕ × ℕ) := [
  (26334334016, 14863), (26871204928, 235093777), (30092430400, 235092749),
  (1908804672, 369442060), (3519417408, 13836), (3787852864, 10248),
  (7545949248, 12811), (9961868352, 167919120), (10230303808, 302267406),
  (11840916544, 12300), (13988400192, 335821325), (18014932032, 235091213),
  (20430851136, 12043), (21773028416, 14350), (22041463872, 12302),
  (26067995712, 14607)]
private theorem scores9Batch17_checked :
    checkScores 9 scores9Batch17 = true := by decide +kernel

private def scores9Batch18 : List (ℕ × ℕ) := [
  (26336431168, 13327), (26873302080, 235093264), (30094527552, 167917324),
  (1925581888, 369441550), (2999323712, 235093007), (3536194624, 167918095),
  (3804630080, 302267149), (5146807360, 369442062), (5952113728, 12812),
  (9978645568, 15122), (11052387392, 15633), (18031709248, 235092752),
  (18568580160, 15378), (18837015616, 302268176), (19642321984, 15889),
  (22058241088, 302266896)]
private theorem scores9Batch18_checked :
    checkScores 9 scores9Batch18 = true := by decide +kernel

private def scores9Batch19 : List (ℕ × ℕ) := [
  (26084772928, 16146), (3099987008, 235094288), (5247470656, 235095312),
  (10079308864, 16915), (10347744320, 302268945), (11153050688, 17682),
  (15179582528, 167919887), (10091891776, 15632), (2051411008, 235092752),
  (5272636480, 369441294), (1904806976, 235091212), (35190803520, 235090444),
  (35727674432, 14606), (38948899904, 13070), (5683743808, 436619026),
  (13199936576, 235093777)]
private theorem scores9Batch19_checked :
    checkScores 9 scores9Batch19 = true := by decide +kernel

private def scores9Batch20 : List (ℕ × ℕ) := [
  (14005242944, 503791888), (1938230336, 436617743), (3548843072, 14607),
  (3817278528, 12555), (5159455808, 235093520), (5696326720, 369444113),
  (9991294016, 235094547), (1898125376, 9480), (2971867200, 167914761),
  (3777173568, 8967), (5119350848, 12043), (6998399040, 11018),
  (9414318144, 167917325), (11293366336, 167917324), (35184121920, 12556),
  (1931679808, 12043)]
private theorem scores9Batch20_checked :
    checkScores 9 scores9Batch20 = true := by decide +kernel

private def scores9Batch21 : List (ℕ × ℕ) := [
  (3005421632, 235091724), (3810728000, 10761), (5152905280, 12300),
  (9447872576, 167919888), (1904547904, 235092236), (11031353408, 13070),
  (11020867648, 235092752), (18537060416, 369441807), (1906645056, 369443342),
  (3517257792, 13836), (3785693248, 369442060), (5127870528, 16657),
  (5933176896, 235093519), (7543789632, 302267919), (9422837824, 16146),
  (11033450560, 302267408)]
private theorem scores9Batch21_checked :
    checkScores 9 scores9Batch21 = true := by decide +kernel

private def scores9Batch22 : List (ℕ × ℕ) := [
  (11301886016, 235093776), (11838756928, 302268176), (13180934208, 15889),
  (13449369664, 16401), (15059982400, 14353), (26065836096, 235093008),
  (26334271552, 14863), (30092367936, 235094543), (11035547712, 302266638),
  (11046033472, 15378), (26078419008, 302268433), (1923422272, 369442830),
  (2997164096, 167919631), (3534035008, 302268687), (3802470464, 235092492),
  (5144647744, 14607)]
private theorem scores9Batch22_checked :
    checkScores 9 scores9Batch22 = true := by decide +kernel

private def scores9Batch23 : List (ℕ × ℕ) := [
  (9439615040, 16402), (9976485952, 302268688), (11050227776, 15377),
  (11318663232, 167919118), (13197711424, 14351), (18029549632, 16914),
  (18566420544, 302268176), (18834856000, 235094031), (19640162368, 16657),
  (21787646016, 14351), (26082613312, 235094032), (26351048768, 14862),
  (27961661504, 235094030), (18063104064, 16403), (19673716800, 17170),
  (23700248640, 17425)]
private theorem scores9Batch23_checked :
    checkScores 9 scores9Batch23 = true := by decide +kernel

private def scores9Batch24 : List (ℕ × ℕ) := [
  (18071492672, 15123), (18608363584, 14098), (19682105408, 302268433),
  (19950540864, 14096), (22634895424, 15377), (3045398592, 235093776),
  (21835880512, 16144), (3055884352, 167919120), (18625140800, 15634),
  (19698882624, 16914), (21846366272, 14864), (3785726016, 503793166),
  (5933209664, 470172689), (5949986880, 369443858), (11060746304, 436616978),
  (1938135104, 369443601)]
private theorem scores9Batch24_checked :
    checkScores 9 scores9Batch24 = true := by decide +kernel

private def scores9Batch25 : List (ℕ × ℕ) := [
  (3548747840, 436618257), (3817183296, 436617999), (9454327872, 302269459),
  (9991198784, 16149), (11064940608, 302267923), (13212424256, 15893),
  (3529971776, 302270225), (5677455424, 235094289), (1931941952, 15631),
  (3005683776, 436618511), (3810990144, 11786), (5153167424, 167919376),
  (9448134720, 235095571), (10253441088, 13837), (11058747456, 302267408),
  (13206231104, 13839)]
private theorem scores9Batch25_checked :
    checkScores 9 scores9Batch25 = true := by decide +kernel

private def scores9Batch26 : List (ℕ × ℕ) := [
  (5921085504, 14608), (10216052800, 15119), (5160147008, 302270228),
  (3788806208, 11532), (6766762048, 436618002), (7035197504, 14096),
  (3786741824, 503792400), (1924470848, 436619538), (1910020160, 15376),
  (2965587008, 11274), (1900233792, 167916555), (3510846528, 13580),
  (5121459264, 12556), (5658330176, 12811), (18006361152, 13838),
  (18543232064, 13837)]
private theorem scores9Batch26_checked :
    checkScores 9 scores9Batch26 = true := by decide +kernel

private def scores9Batch27 : List (ℕ × ℕ) := [
  (19616973888, 13069), (21764457536, 12812), (51829228608, 235091468),
  (1908622400, 12811), (5129847872, 167917837), (6740460608, 12299),
  (18014749760, 235093007), (19625362496, 12557), (21772846144, 12812),
  (5792547904, 16399), (5130110016, 11531), (3544430656, 570968081),
  (3529979968, 15119), (1904610496, 8455), (5662706880, 167916300),
  (3785755840, 13580)]
private theorem scores9Batch27_checked :
    checkScores 9 scores9Batch27 = true := by decide +kernel

private def scores9Batch28 : List (ℕ × ℕ) := [
  (7543852224, 167917069), (13449432256, 11531), (1904547008, 302267917),
  (5125772480, 14350), (5662643392, 235093519), (5931078848, 15633),
  (7541691584, 235092495), (3785692352, 436619023), (5933176000, 235095059),
  (7006917824, 402998033), (10228143296, 302269715), (11301885120, 470172177),
  (18818077888, 235095571), (1938101440, 369442577), (10259600576, 15637),
  (11333342400, 235093011)]
private theorem scores9Batch28_checked :
    checkScores 9 scores9Batch28 = true := by decide +kernel

private def scores9Batch29 : List (ℕ × ℕ) := [
  (7065638080, 235095316), (18876798144, 18453), (3045397696, 302269457),
  (3582268608, 436618257), (5192881344, 16402), (5729752256, 302269715),
  (5998187712, 17429), (7071929536, 235096083), (7608800448, 302268947),
  (22104315072, 16914), (7539503296, 235093521), (3785994432, 15120),
  (3781865664, 503794195), (11298058432, 436620309), (1917096072, 12556),
  (3798241416, 16146)]
private theorem scores9Batch29_checked :
    checkScores 9 scores9Batch29 = true := by decide +kernel

private def scores9Batch30 : List (ℕ × ℕ) := [
  (1925484680, 302268175), (2999226504, 15119), (3536097416, 14350),
  (5146710152, 13838), (9441677448, 15632), (9978548360, 15119),
  (11052290184, 14861), (11333243016, 14357), (1996722312, 16143),
  (3875770504, 302268691), (3802501256, 302268692), (7023726728, 302269204),
  (7560597640, 302268948), (3836055688, 302269972), (5983539336, 18197),
  (11889119368, 15891)]
private theorem scores9Batch30_checked :
    checkScores 9 scores9Batch30 = true := by decide +kernel

private def scores9Batch31 : List (ℕ × ℕ) := [
  (3569717384, 16403), (5717201032, 17429), (1988464776, 302270483),
  (5209690248, 302269714), (6820302984, 15633), (10224014472, 17174),
  (26330141832, 235094036), (11333244040, 436617237), (15091340424, 570967827),
  (5964665992, 302270487), (10259633288, 16921), (11320857736, 436619797),
  (10255504520, 302271255), (5159457928, 302269207), (15062471816, 537347605),
  (3544913032, 235095060)]
private theorem scores9Batch31_checked :
    checkScores 9 scores9Batch31 = true := by decide +kernel

private def scores9Batch32 : List (ℕ × ℕ) := [
  (9987363976, 15891), (7576065160, 16659), (1921197192, 235092494),
  (2994939016, 14094), (5142422664, 15120), (26334143624, 16659),
  (3802342536, 235094547), (5949826184, 369443344), (7023568008, 16917),
  (7560438920, 302268947), (11318535304, 15378), (11855406216, 14866),
  (19908469896, 17685), (3536004232, 235094800), (6757229704, 167919376),
  (5933442184, 15887)]
private theorem scores9Batch32_checked :
    checkScores 9 scores9Batch32 = true := by decide +kernel

private def scores9Batch33 : List (ℕ × ℕ) := [
  (13449634952, 15376), (10247120008, 302269972), (3536528520, 14607)]
private theorem scores9Batch33_checked :
    checkScores 9 scores9Batch33 = true := by decide +kernel

private def scores9 : List (ℕ × ℕ) :=
  scores9Batch0 ++
  scores9Batch1 ++
  scores9Batch2 ++
  scores9Batch3 ++
  scores9Batch4 ++
  scores9Batch5 ++
  scores9Batch6 ++
  scores9Batch7 ++
  scores9Batch8 ++
  scores9Batch9 ++
  scores9Batch10 ++
  scores9Batch11 ++
  scores9Batch12 ++
  scores9Batch13 ++
  scores9Batch14 ++
  scores9Batch15 ++
  scores9Batch16 ++
  scores9Batch17 ++
  scores9Batch18 ++
  scores9Batch19 ++
  scores9Batch20 ++
  scores9Batch21 ++
  scores9Batch22 ++
  scores9Batch23 ++
  scores9Batch24 ++
  scores9Batch25 ++
  scores9Batch26 ++
  scores9Batch27 ++
  scores9Batch28 ++
  scores9Batch29 ++
  scores9Batch30 ++
  scores9Batch31 ++
  scores9Batch32 ++
  scores9Batch33

private theorem scores9_checked : ∀ code ∈ catalog 9, representativeBound 9 code := by
  apply checkedScores (rows := scores9) (by decide +kernel)
  unfold scores9
  apply checkScores_append scores9Batch0_checked
  apply checkScores_append scores9Batch1_checked
  apply checkScores_append scores9Batch2_checked
  apply checkScores_append scores9Batch3_checked
  apply checkScores_append scores9Batch4_checked
  apply checkScores_append scores9Batch5_checked
  apply checkScores_append scores9Batch6_checked
  apply checkScores_append scores9Batch7_checked
  apply checkScores_append scores9Batch8_checked
  apply checkScores_append scores9Batch9_checked
  apply checkScores_append scores9Batch10_checked
  apply checkScores_append scores9Batch11_checked
  apply checkScores_append scores9Batch12_checked
  apply checkScores_append scores9Batch13_checked
  apply checkScores_append scores9Batch14_checked
  apply checkScores_append scores9Batch15_checked
  apply checkScores_append scores9Batch16_checked
  apply checkScores_append scores9Batch17_checked
  apply checkScores_append scores9Batch18_checked
  apply checkScores_append scores9Batch19_checked
  apply checkScores_append scores9Batch20_checked
  apply checkScores_append scores9Batch21_checked
  apply checkScores_append scores9Batch22_checked
  apply checkScores_append scores9Batch23_checked
  apply checkScores_append scores9Batch24_checked
  apply checkScores_append scores9Batch25_checked
  apply checkScores_append scores9Batch26_checked
  apply checkScores_append scores9Batch27_checked
  apply checkScores_append scores9Batch28_checked
  apply checkScores_append scores9Batch29_checked
  apply checkScores_append scores9Batch30_checked
  apply checkScores_append scores9Batch31_checked
  apply checkScores_append scores9Batch32_checked
  exact scores9Batch33_checked

private def scores10Batch0 : List (ℕ × ℕ) := [
  (5031568867328, 12041), (7700345815040, 11784), (2618862632960, 12809),
  (12097593311232, 14090), (6741232222208, 13065), (11070559256576, 13322),
  (15399886290944, 12809), (2549612576768, 13321), (2824490483712, 14346),
  (11070827692032, 13834), (770959245312, 12553), (9429613314048, 12041),
  (7698489835520, 13065), (6877077340160, 17165), (7701711060992, 15372),
  (2823433519104, 14346)]
private theorem scores10Batch0_checked :
    checkScores 10 scores10Batch0 = true := by decide +kernel

private def scores10Batch1 : List (ℕ × ℕ) := [
  (906804363264, 12809), (1456560177152, 17165), (4755095060480, 15115),
  (3576107728896, 12296), (2892671057920, 13577), (7153278615552, 14346),
  (19866381811712, 13578), (19935101288448, 13321), (24195708846080, 13834),
  (2412171591680, 285425419), (3030646882304, 16652), (15400152694784, 285425419),
  (977115643904, 15371), (1801749364736, 13577), (5237723201536, 15372),
  (13758938316800, 285425163)]
private theorem scores10Batch1_checked :
    checkScores 10 scores10Batch1 = true := by decide +kernel

private def scores10Batch2 : List (ℕ × ℕ) := [
  (1456019177472, 13065), (5785346211840, 12553), (14306561327104, 11785),
  (30799235743744, 10761), (7698485706752, 13065), (12096532217856, 12809),
  (6877073211392, 14346), (15398288326656, 13834), (2891880431616, 16908),
  (6740171128832, 18189), (7152487989248, 17421), (7702243803136, 16653),
  (15398825197568, 18190), (975251275776, 12040), (1525007089664, 16652),
  (1937323950080, 13065)]
private theorem scores10Batch2_checked :
    checkScores 10 scores10Batch2 = true := by decide +kernel

private def scores10Batch3 : List (ℕ × ℕ) := [
  (3586591391744, 13321), (4823541972992, 16140), (5235858833408, 12553),
  (5785614647296, 16397), (9015430053888, 201472010), (9221588484096, 17164),
  (10046222204928, 16140), (13276037611520, 15117), (13344757088256, 15372),
  (13482196041728, 17165), (14306829762560, 15629), (11086409596928, 18446),
  (9032341487616, 12809), (9169780441088, 17933), (9994414161920, 16141),
  (5236129366016, 14860)]
private theorem scores10Batch3_checked :
    checkScores 10 scores10Batch3 = true := by decide +kernel

private def scores10Batch4 : List (ℕ × ℕ) := [
  (5785885179904, 18448), (2407119552512, 14346), (7700129873920, 16909),
  (5232134291456, 14346), (1796697325568, 16396), (2896208953344, 19471),
  (5095232208896, 20240), (6057304883200, 16909), (6744499650560, 18959),
  (7156816510976, 19216), (1317540036608, 13065), (3379124338688, 16396),
  (5578147594240, 18189), (7708451373056, 15884), (3584739737600, 22034),
  (758984704000, 14346)]
private theorem scores10Batch4_checked :
    checkScores 10 scores10Batch4 = true := by decide +kernel

private def scores10Batch5 : List (ℕ × ℕ) := [
  (3576483250176, 15884), (3576374035456, 14858), (968792015872, 14346),
  (2618059457536, 13065), (1308364964864, 15371), (1926840255488, 13577),
  (1308901835776, 14602), (1789938172928, 13833), (762367247360, 14090),
  (968525677568, 13321), (17804797477888, 13322), (18010955908096, 12809),
  (10036006945792, 17935), (1309438706688, 18446), (5570046264320, 17677),
  (7700350043136, 16908)]
private theorem scores10Batch5_checked :
    checkScores 10 scores10Batch5 = true := by decide +kernel

private def scores10Batch6 : List (ℕ × ℕ) := [
  (9968092775424, 18958), (10036812252160, 17166), (488026211328, 201473547),
  (762904118272, 285426956), (900343071744, 201474315), (2412171559936, 16909),
  (3030646850560, 16396), (4611194815488, 16653), (4748633768960, 201473034),
  (5023511675904, 16909), (5229670106112, 16140), (6878937547776, 15115),
  (9009241326592, 17678), (13269848884224, 17677), (488563082240, 285425163),
  (763440989184, 17421)]
private theorem scores10Batch6_checked :
    checkScores 10 scores10Batch6 = true := by decide +kernel

private def scores10Batch7 : List (ℕ × ℕ) := [
  (1794233140224, 13577), (2412708430848, 16652), (2893744768000, 16396),
  (4611731686400, 15371), (5092768023552, 15883), (6742035465216, 14858),
  (9009778197504, 16653), (9490814534656, 16141), (11140081976320, 201472522),
  (13339105231872, 14603), (1325544834048, 18702), (486430278656, 13834),
  (761308185600, 13577), (9007645393920, 14090), (10447264744448, 18189),
  (12096532186112, 17677)]
private theorem scores10Batch7_checked :
    checkScores 10 scores10Batch7 = true := by decide +kernel

private def scores10Batch8 : List (ℕ × ℕ) := [
  (10036558496768, 14602), (486161843200, 369378572), (3028782482432, 13577),
  (6877073179648, 16908), (9007376958464, 369377804), (11137680737280, 15885),
  (11275119690752, 18701), (12099753411584, 15372), (15398288294912, 16396),
  (486698714112, 369378316), (1792368772096, 16652), (2891880399872, 16652),
  (3441636213760, 15884), (5090903655424, 16395), (5640659469312, 15627),
  (6740171097088, 16139)]
private theorem scores10Batch8_checked :
    checkScores 10 scores10Batch8 = true := by decide +kernel

private def scores10Batch9 : List (ℕ × ℕ) := [
  (9007913829376, 16910), (9488950166528, 17933), (10038705980416, 16397),
  (11138217608192, 17421), (13337240863744, 16652), (1313211483136, 13065),
  (9009792877568, 14090), (14303071634432, 15883), (10043000947712, 16908),
  (9015430022144, 16653), (10046222173184, 15115), (1309497426944, 15884),
  (1333602092032, 369381391), (7700366820352, 16652), (486969246720, 537284622),
  (3854223606784, 18703)]
private theorem scores10Batch9_checked :
    checkScores 10 scores10Batch9 = true := by decide +kernel

private def scores10Batch10 : List (ℕ × ℕ) := [
  (7152758490112, 18703), (3446201713664, 369380623), (2418630788096, 369379599),
  (5099227251712, 18446), (4626243978240, 17422), (482974172160, 15115),
  (2407119520768, 369379854), (7148763415552, 19215), (3439522284544, 16140),
  (5638545540096, 15883), (6738057167872, 16139), (5095232177152, 18189),
  (1308903965696, 285426187), (1446342919168, 17421), (1515062395904, 285425931),
  (1721220826112, 16908)]
private theorem scores10Batch10_checked :
    checkScores 10 scores10Batch10 = true := by decide +kernel

private def scores10Batch11 : List (ℕ × ℕ) := [
  (3851524604928, 16139), (5775669953536, 16397), (9967558034432, 16653),
  (18763651056640, 17421), (762369377280, 285425675), (899808330752, 16652),
  (968527807488, 201473034), (1724442051584, 13321), (1793161528320, 12809),
  (1930600481792, 12552), (2892673156096, 15628), (3030112109568, 15627),
  (5022976934912, 17165), (9421023446016, 16397), (17804799607808, 285424907),
  (17942238561280, 15884)]
private theorem scores10Batch11_checked :
    checkScores 10 scores10Batch11 = true := by decide +kernel

private def scores10Batch12 : List (ℕ × ℕ) := [
  (18010958038016, 201472522), (18217116468224, 17933), (18285835944960, 17421),
  (18423274898432, 17676), (19866383909888, 16140), (19935103386624, 14860),
  (20072542340096, 15115), (22065407165440, 16141), (22134126642176, 15629),
  (26463453676544, 15373), (488565212160, 369378572), (763443119104, 285429006),
  (969601549312, 369379340), (2412710560768, 285427981), (2618868990976, 285426957),
  (3855819572224, 15883)]
private theorem scores10Batch12_checked :
    checkScores 10 scores10Batch12 = true := by decide +kernel

private def scores10Batch13 : List (ℕ × ℕ) := [
  (4611733816320, 17165), (4749172769792, 18704), (4817892246528, 285427726),
  (6742037595136, 201475853), (6879476548608, 201474573), (9009780327424, 285427726),
  (9147219280896, 18192), (9422097187840, 18448), (11071364629504, 18703),
  (11140084106240, 18447), (11552400966656, 18703), (13270387885056, 285428238),
  (13339107361792, 16397), (13476546315264, 285427214), (13751424222208, 285427982),
  (15400691663872, 285425931)]
private theorem scores10Batch13_checked :
    checkScores 10 scores10Batch13 = true := by decide +kernel

private def scores10Batch14 : List (ℕ × ℕ) := [
  (1317493900288, 285428750), (9976147969024, 19216), (14295555474432, 285429775),
  (10036558529536, 17421), (14297166087168, 18190), (5570060977152, 17677),
  (9968107488256, 17165), (12098411267072, 16652), (14297434522624, 17165),
  (9213535421440, 285430287), (11137680770048, 285426958), (486967182336, 453331725),
  (761845089280, 285429006), (899284042752, 201477134), (968003519488, 369379084),
  (3854221542400, 18702)]
private theorem scores10Batch14_checked :
    checkScores 10 scores10Batch14 = true := by decide +kernel

private def scores10Batch15 : List (ℕ × ℕ) := [
  (4747574739968, 19729), (4816294216704, 369380367), (5022452646912, 20240),
  (5228611077120, 201475854), (5572208460800, 19984), (6877878518784, 201475598),
  (7152756425728, 201476109), (7702512239616, 201475341), (9008182297600, 285428495),
  (9145621251072, 20241), (9420499158016, 20240), (9970254971904, 19216),
  (10451291309056, 19727), (11069766599680, 20240), (11138486076416, 18192),
  (11550802936832, 19983)]
private theorem scores10Batch15_checked :
    checkScores 10 scores10Batch15 = true := by decide +kernel

private def scores10Batch16 : List (ℕ × ℕ) := [
  (12100558750720, 18447), (13268789855232, 20497), (13337509331968, 19217),
  (13474948285440, 19473), (13749826192384, 19984), (14299582006272, 18448),
  (15399093634048, 201476878), (488577795072, 402933772), (900894655488, 15883),
  (969614132224, 15114), (1313211515904, 201473034), (3443515294720, 15115),
  (4749185352704, 201477903), (9009792910336, 201474059), (9147231863808, 285428751),
  (9971865584640, 16141)]
private theorem scores10Batch16_checked :
    checkScores 10 scores10Batch16 = true := by decide +kernel

private def scores10Batch17 : List (ℕ × ℕ) := [
  (10040585061376, 15628), (11071377212416, 17421), (11140096689152, 16140),
  (13270400467968, 18190), (9974549939200, 19472), (10455586276352, 20239),
  (494483375104, 285427726), (906800235520, 15628), (4755090932736, 19472),
  (9015698490368, 285426958), (9153137443840, 20240), (9977771164672, 17423),
  (11146002269184, 369378830), (13276306048000, 18448), (520253178880, 285428751),
  (1344886899712, 369378828)]
private theorem scores10Batch17_checked :
    checkScores 10 scores10Batch17 = true := by decide +kernel

private def scores10Batch18 : List (ℕ × ℕ) := [
  (2444398527488, 285428494), (4780860736512, 21265), (5605494457344, 19472),
  (6911164515328, 201477134), (7735798236160, 201474829), (795667956736, 201478158),
  (4781397607424, 22034), (5056275514368, 22801), (18763709776896, 15628),
  (488623932416, 285426701), (6679240475648, 18449), (495024440320, 453333520),
  (769902347264, 369381647), (2419169788928, 285431314), (2556608742400, 369383186),
  (4755631997952, 21268)]
private theorem scores10Batch18_checked :
    checkScores 10 scores10Batch18 = true := by decide +kernel

private def scores10Batch19 : List (ℕ × ℕ) := [
  (5030509904896, 21779), (484853253120, 537285134), (897170113536, 18958),
  (965889590272, 14858), (4745460810752, 285431314), (4814180287488, 453333776),
  (5570094531584, 19728), (7700398310400, 201475597), (4749218907136, 16653),
  (491295704064, 453331727), (2415441052672, 453332495), (2621599482880, 16653),
  (4751903261696, 19987), (1308098757632, 14090), (17804799706112, 12041),
  (487760004096, 12297)]
private theorem scores10Batch19_checked :
    checkScores 10 scores10Batch19 = true := by decide +kernel

private def scores10Batch20 : List (ℕ × ℕ) := [
  (762637911040, 285425675), (968796341248, 13065), (2411905352704, 15372),
  (2618063782912, 11784), (4610928608256, 201475854), (1316688692224, 17421),
  (485620909056, 201474059), (897937769472, 16908), (1310254629888, 201473803),
  (1447693583360, 201473546), (1516413060096, 201473290), (1928729920512, 16139),
  (2409766257664, 17165), (3440558408704, 15884), (3577997362176, 15627),
  (4608789513216, 17678)]
private theorem scores10Batch20_checked :
    checkScores 10 scores10Batch20 = true := by decide +kernel

private def scores10Batch21 : List (ℕ × ℕ) := [
  (4746228466688, 17421), (5021106373632, 16653), (5570862187520, 201474059),
  (5777020617728, 16908), (6051898524672, 16140), (6670373815296, 17421),
  (7701165966336, 16140), (13267443581952, 285426444), (14298235732992, 285425931),
  (17802929046528, 17934), (17940368000000, 18189), (22063536604160, 18190),
  (623865168896, 12808), (486426215424, 285425675), (898743075840, 16396),
  (1723376796672, 15883)]
private theorem scores10Batch21_checked :
    checkScores 10 scores10Batch21 = true := by decide +kernel

private def scores10Batch22 : List (ℕ × ℕ) := [
  (2822888424448, 15370), (4609594819584, 16653), (9007641330688, 17421),
  (9145080284160, 16141), (9419958191104, 17164), (9969714004992, 16396),
  (11069225632768, 15883), (13268248888320, 285425675), (26462388421632, 17165),
  (1309180888064, 20496), (5569788445696, 19216), (7700092224512, 19727),
  (14297161991168, 285429006), (486694650880, 453331981), (761572557824, 201477134),
  (899011511296, 369380878)]
private theorem scores10Batch22_checked :
    checkScores 10 scores10Batch22 = true := by decide +kernel

private def scores10Batch23 : List (ℕ × ℕ) := [
  (967730988032, 285427468), (1311328371712, 285429006), (1517486801920, 369379340),
  (2410839999488, 19984), (2616998429696, 285428238), (2891876336640, 201476365),
  (3853949010944, 18190), (4609863255040, 19729), (4747302208512, 369380623),
  (5022180115456, 18448), (5090899592192, 201477134), (5571935929344, 285427726),
  (6052972266496, 17935), (6671447557120, 19472), (7152483894272, 18959),
  (7702239708160, 18191)]
private theorem scores10Batch23_checked :
    checkScores 10 scores10Batch23 = true := by decide +kernel

private def scores10Batch24 : List (ℕ × ℕ) := [
  (9007909766144, 20753), (9145348719616, 369380623), (9214068196352, 285429775),
  (9420226626560, 20240), (9969982440448, 285428750), (11069494068224, 19984),
  (11138213544960, 20496), (11275652498432, 18448), (11550530405376, 20239),
  (12100286219264, 18703), (13268517323776, 285428495), (13337236800512, 18446),
  (13749553660928, 285429262), (14299309474816, 285427982), (15398821102592, 285429006),
  (488573699072, 285429006)]
private theorem scores10Batch24_checked :
    checkScores 10 scores10Batch24 = true := by decide +kernel

private def scores10Batch25 : List (ℕ × ℕ) := [
  (900890559488, 369380622), (2412719047680, 18958), (3374791721984, 18445),
  (4611742303232, 19984), (5024059163648, 18192), (5573814977536, 18447),
  (6673326605312, 18702), (13270396371968, 285428750), (1315623339008, 20240),
  (5576230896640, 19728), (14303604442112, 285428493), (494210843648, 201477390),
  (1318844564480, 285428750), (2418356192256, 17678), (4617379447808, 21009),
  (4754818401280, 20752)]
private theorem scores10Batch25_checked :
    checkScores 10 scores10Batch25 = true := by decide +kernel

private def scores10Batch26 : List (ℕ × ℕ) := [
  (5029696308224, 19984), (5579452122112, 285429006), (6060488459264, 18446),
  (6678963749888, 17934), (13276033516544, 285429775), (14306825667584, 285428237),
  (9984746390528, 20496), (777678685184, 201476623), (9024015893504, 20242),
  (9161454846976, 19217), (9436332753920, 21009), (9986088567808, 285429775),
  (11085600195584, 20753), (11291758625792, 19472), (11566636532736, 20752),
  (12116392346624, 19472)]
private theorem scores10Batch26_checked :
    checkScores 10 scores10Batch26 = true := by decide +kernel

private def scores10Batch27 : List (ℕ × ℕ) := [
  (779557733376, 285428239), (9163333895168, 18704), (11087479243776, 18703),
  (3850220274688, 12296), (5018451379200, 15885), (6049243530240, 13321),
  (7148755158016, 16652), (9004181029888, 369378316), (9210339460096, 14346),
  (11546801669120, 17420), (13264788587520, 14861), (13745824924672, 17933),
  (15395092366336, 15884), (758917563392, 15627), (965075993600, 369378828),
  (2889221342208, 369379342)]
private theorem scores10Batch27_checked :
    checkScores 10 scores10Batch27 = true := by decide +kernel

private def scores10Batch28 : List (ℕ × ℕ) := [
  (3576416109568, 18446), (4607208260608, 369380879), (5019525121024, 369379855),
  (5088244597760, 369380623), (5569280934912, 18960), (5775439365120, 19727),
  (6874950992896, 19983), (7699584713728, 19215), (13265862329344, 18705),
  (13472020759552, 20240), (15396166108160, 20240), (484844962816, 14858),
  (5020330427392, 15373), (5570086241280, 16140), (6669597869056, 15627),
  (9968132752384, 16652)]
private theorem scores10Batch28_checked :
    checkScores 10 scores10Batch28 = true := by decide +kernel

private def scores10Batch29 : List (ℕ × ℕ) := [
  (11067644380160, 15371), (13266667635712, 16909), (1933591118848, 15114),
  (5025967571968, 19472), (5232126002176, 19214), (6056759723008, 15627),
  (9011697222656, 369379342), (9149136176128, 18703), (9630172513280, 20238),
  (11073281524736, 16141), (13272304780288, 18448), (13478463210496, 18446),
  (13753341117440, 20239), (9157726110720, 18960), (9432604017664, 22033),
  (11288029889536, 19471)]
private theorem scores10Batch29_checked :
    checkScores 10 scores10Batch29 = true := by decide +kernel

private def scores10Batch30 : List (ℕ × ℕ) := [
  (11562907796480, 22544), (9021897769984, 18961), (9434214630400, 369380111),
  (11152201548800, 20496), (9159605158912, 20496), (9984238879744, 21776),
  (11083750507520, 20495), (9025924301824, 17421), (11087508603904, 15371),
  (9028340220928, 18704), (9440657081344, 19984), (11089924523008, 15373),
  (967733085184, 369382928), (2617000526848, 285430546), (495018247168, 453333776),
  (4755625804800, 21268)]
private theorem scores10Batch30_checked :
    checkScores 10 scores10Batch30 = true := by decide +kernel

private def scores10Batch31 : List (ℕ × ℕ) := [
  (5030503711744, 285430289), (6061295862784, 19986), (1448238842880, 570841104),
  (2547750470656, 285432082), (1522863899648, 17420), (494219232256, 19214),
  (2418364580864, 201477647), (4617387836416, 285432082), (5579460510720, 285429006),
  (6678972138496, 17934), (4812295046144, 16397), (484847059968, 18702),
  (759724966912, 537285134), (965883397120, 14602), (1515639211008, 17933),
  (2615150838784, 17677)]
private theorem scores10Batch31_checked :
    checkScores 10 scores10Batch31 = true := by decide +kernel

private def scores10Batch32 : List (ℕ × ℕ) := [
  (4608015664128, 285431314), (4814174094336, 17165), (5020332524544, 369379855),
  (5570088338432, 285428238), (7700392117248, 18191), (491289510912, 15885),
  (2415434859520, 369380111), (2621593289728, 13065), (4614458115072, 285429521),
  (4820616545280, 15884), (5026774975488, 285428750), (6057567126528, 16396),
  (6676042417152, 17424), (7157078754304, 17680), (2622667031552, 369381135),
  (2828825461760, 537285136)]
private theorem scores10Batch32_checked :
    checkScores 10 scores10Batch32 = true := by decide +kernel

private def scores10Batch33 : List (ℕ × ℕ) := [
  (4615531856896, 21524), (4752970810368, 21779), (5577604531200, 285430545),
  (5783762961408, 21778), (6677116158976, 21012), (6745835635712, 369382930),
  (6883274589184, 21523), (7158152496128, 369381394), (7707908310016, 19987),
  (4619289953280, 19472), (5019529315328, 537285137), (484580721664, 453334800),
  (759458628608, 537286672), (965617058816, 537285134), (1515372872704, 369382159),
  (2614884500480, 285430801)]
private theorem scores10Batch33_checked :
    checkScores 10 scores10Batch33 = true := by decide +kernel

private def scores10Batch34 : List (ℕ × ℕ) := [
  (4607749325824, 22036), (4745188279296, 369383186), (4813907756032, 19985),
  (5020066186240, 369381906), (5569822000128, 20755), (6669333627904, 22035),
  (7700125778944, 21010), (1793472005120, 14858), (4610970551296, 19985),
  (4748409504768, 19728), (6054079562752, 17678), (6672554853376, 19472),
  (6878713283584, 19727), (488607253504, 285428750), (6673360159744, 18446),
  (491023172608, 453333263)]
private theorem scores10Batch34_checked :
    checkScores 10 scores10Batch34 = true := by decide +kernel

private def scores10Batch35 : List (ℕ × ℕ) := [
  (972059509760, 369381390), (2415168521216, 18960), (4614191776768, 21267),
  (4751630730240, 369382417), (4820350206976, 17935), (6057300788224, 17934),
  (6675776078848, 18960), (2416242263040, 19985), (4615265518592, 22804),
  (4752704472064, 22803), (5027582379008, 369382674), (5783496623104, 22033),
  (6676849820672, 19985), (2420354778112, 369382418), (487095206912, 18191),
  (2832684221440, 537284368)]
private theorem scores10Batch35_checked :
    checkScores 10 scores10Batch35 = true := by decide +kernel

private def scores10Batch36 : List (ℕ × ℕ) := [
  (486828868608, 537286929), (1308368077824, 16140), (9967022146560, 16396),
  (762370360320, 15115), (9421024429056, 14347), (26463454659584, 13323),
  (9968095888384, 16396), (488029324288, 201474572), (2412174672896, 16141),
  (2549613626368, 16652), (2824491533312, 17677), (9009244439552, 17679),
  (9146683393024, 17934), (9421561299968, 18191), (11070828741632, 16653),
  (2445997540352, 17421)]
private theorem scores10Batch36_checked :
    checkScores 10 scores10Batch36 = true := by decide +kernel

private def scores10Batch37 : List (ℕ × ℕ) := [
  (2411117708288, 285429263), (2823434568704, 17677), (2621593322496, 14861),
  (898483291136, 18446), (973924140032, 17421), (2554472104960, 453335827),
  (3035508442112, 17165), (2419180635136, 369384981), (896352584704, 705190928),
  (968830157824, 17677), (973125125120, 16908), (2416234136576, 285431570),
  (1446355504128, 12809), (486430313472, 12553), (761308220416, 12296),
  (898747173888, 201472778)]
private theorem scores10Batch37_checked :
    checkScores 10 scores10Batch37 = true := by decide +kernel

private def scores10Batch38 : List (ℕ × ℕ) := [
  (1723380894720, 15627), (2548014615552, 201476110), (2822892522496, 201476365),
  (9007645428736, 12809), (9145084382208, 16397), (9419962289152, 16140),
  (9969718103040, 15372), (11069229730816, 201476366), (26462392519680, 285425163),
  (10036558531584, 16909), (488577797120, 201472522), (900894657536, 14602),
  (1313211517952, 11784), (2550162099200, 402936079), (9009792912384, 12809),
  (9147231865856, 285427470)]
private theorem scores10Batch38_checked :
    checkScores 10 scores10Batch38 = true := by decide +kernel

private def scores10Batch39 : List (ℕ × ℕ) := [
  (9971865586688, 14860), (11071377214464, 201476366), (795667958784, 16908),
  (488611351552, 11272), (2550195653632, 201474829), (762369444864, 285428237),
  (3030112177152, 17935), (17804799675392, 285427469), (18217116535808, 20239),
  (19866383977472, 18191), (20072542407680, 16911), (1308912421888, 285428237),
  (1515070852096, 19471), (3576655154176, 18447), (1654657289216, 15370),
  (486426184704, 369379084)]
private theorem scores10Batch39_checked :
    checkScores 10 scores10Batch39 = true := by decide +kernel

private def scores10Batch40 : List (ℕ × ℕ) := [
  (761304091648, 285426699), (898743045120, 285428237), (967462521856, 201476109),
  (1723376765952, 18958), (1792096242688, 201475596), (2410571533312, 17165),
  (2548010486784, 285428238), (2616729963520, 18960), (3029046823936, 17679),
  (3372644207616, 19215), (3441363684352, 18959), (3578802637824, 201475341),
  (3853680544768, 17934), (6671179090944, 16909), (6739898567680, 285428238),
  (7152215428096, 285427469)]
private theorem scores10Batch40_checked :
    checkScores 10 scores10Batch40 = true := by decide +kernel

private def scores10Batch41 : List (ℕ × ℕ) := [
  (9007641299968, 285429006), (9145080253440, 285427982), (9213799730176, 19728),
  (9419958160384, 19471), (9626116590592, 19215), (9969713974272, 18703),
  (10038433451008, 19727), (10175872404480, 201476109), (10450750311424, 19470),
  (11069225602048, 285428494), (11137945078784, 17677), (11275384032256, 285427726),
  (11550261939200, 285428493), (12100017753088, 285427981), (13268248857600, 19216),
  (13336968334336, 19472)]
private theorem scores10Batch41_checked :
    checkScores 10 scores10Batch41 = true := by decide +kernel

private def scores10Batch42 : List (ℕ × ℕ) := [
  (13474407287808, 19472), (13749285194752, 19471), (14299041008640, 18703),
  (15398552636416, 369379084), (26462388390912, 18192), (26531107867648, 19728),
  (26943424728064, 19727), (28592692169728, 285428750), (488573668352, 369382159),
  (900890528768, 453334031), (1313207389184, 285431056), (1450646342656, 369381390),
  (2412719016960, 20240), (2550157970432, 285431057), (2618877447168, 21779),
  (3031194307584, 369381649)]
private theorem scores10Batch42_checked :
    checkScores 10 scores10Batch42 = true := by decide +kernel

private def scores10Batch43 : List (ℕ × ℕ) := [
  (4611742272512, 285431057), (4817900702720, 21523), (5024059132928, 21523),
  (5092778609664, 285429777), (5230217563136, 369382417), (5642534423552, 20242),
  (6673326574592, 19984), (6742046051328, 285431057), (6879485004800, 285430545),
  (7154362911744, 285429521), (7704118725632, 285429776), (13270396341248, 21779),
  (13476554771456, 21267), (14301188492288, 20498), (15400700120064, 369381903),
  (14305483459584, 21011)]
private theorem scores10Batch43_checked :
    checkScores 10 scores10Batch43 = true := by decide +kernel

private def scores10Batch44 : List (ℕ × ℕ) := [
  (12115050138624, 285431825), (779557702656, 369381648), (985716132864, 285430545),
  (2428825144320, 20241), (2909861481472, 285431826), (11156198689792, 20497),
  (11293637643264, 285430545), (3025586523136, 369380367), (11271923731456, 369379343),
  (484844932096, 453332493), (759722839040, 453334031), (965881269248, 18189),
  (1309478652928, 285431056), (1515637083136, 369382928), (1721795513344, 201479184),
  (2546429234176, 285430801)]
private theorem scores10Batch44_checked :
    checkScores 10 scores10Batch44 = true := by decide +kernel

private def scores10Batch45 : List (ℕ × ℕ) := [
  (2615148710912, 369382417), (2821307141120, 21523), (3027465571328, 369381393),
  (3852099292160, 201477904), (6669597838336, 19984), (7150634175488, 285429521),
  (7700389989376, 285430544), (9006060047360, 285430545), (9212218477568, 369382161),
  (9418376907776, 22291), (9487096384512, 369383185), (9968132721664, 22034),
  (11067644349440, 22035), (11273802779648, 19987), (11548680686592, 21523),
  (12098436500480, 22290)]
private theorem scores10Batch45_checked :
    checkScores 10 scores10Batch45 = true := by decide +kernel

private def scores10Batch46 : List (ℕ × ℕ) := [
  (15396971383808, 285431569), (488066157568, 285426187), (762944064512, 453332493),
  (900383017984, 402935822), (969102494720, 369381390), (1725016738816, 17933),
  (1793736215552, 13833), (1931175169024, 17164), (2549650459648, 201475853),
  (2824528366592, 201478417), (2893247843328, 369381135), (3855320517632, 16653),
  (4611234761728, 285428494), (5023551622144, 201479441), (5092271098880, 369381135),
  (6054343773184, 17677)]
private theorem scores10Batch46_checked :
    checkScores 10 scores10Batch46 = true := by decide +kernel

private def scores10Batch47 : List (ℕ × ℕ) := [
  (6672819063808, 17165), (6878977494016, 285427981), (7153855400960, 486887183),
  (9009281272832, 285427470), (9146720226304, 201475853), (9215439703040, 17935),
  (9421598133248, 285430545), (10452390284288, 16396), (11070865574912, 19216),
  (11139585051648, 18448), (11277024005120, 18447), (11551901912064, 285430289),
  (13269888830464, 19472), (13338608307200, 17424), (13476047260672, 19471),
  (15400192609280, 285428494)]
private theorem scores10Batch47_checked :
    checkScores 10 scores10Batch47 = true := by decide +kernel

private def scores10Batch48 : List (ℕ × ℕ) := [
  (903604243456, 285430801), (6057564998656, 19215), (9149941451776, 285430033),
  (13754146393088, 23827), (767239031808, 537284880), (5096566066176, 369382674),
  (5783760833536, 23314), (6058638740480, 201479697), (13480342227968, 23315),
  (1729848577024, 201477649), (4753505553408, 19473), (5646858750976, 20242),
  (6059175611392, 201477905), (9151552064512, 285430034), (9426429971456, 21268),
  (13343440145408, 21267)]
private theorem scores10Batch48_checked :
    checkScores 10 scores10Batch48 = true := by decide +kernel

private def scores10Batch49 : List (ℕ × ℕ) := [
  (14305512819712, 22035), (908436081664, 402935311), (6062396836864, 18702),
  (9154773289984, 201476878), (9223492766720, 19471), (10460443347968, 16909),
  (13346661370880, 18960), (13484100324352, 19984), (517057186816, 453331725),
  (2578641488896, 285430033), (2647360965632, 369381649), (6701810093056, 19472),
  (7182846430208, 285431825), (518130928640, 285430799), (1342764649472, 285431313),
  (2442276277248, 21009)]
private theorem scores10Batch49_checked :
    checkScores 10 scores10Batch49 = true := by decide +kernel

private def scores10Batch50 : List (ℕ × ℕ) := [
  (2579715230720, 201480977), (2923312614400, 369383442), (3610507381760, 22034),
  (4641299532800, 285433106), (5053616393216, 23060), (5122335869952, 369382930),
  (6702883834880, 22289), (6909042265088, 285433105), (7733675985920, 285432081),
  (1446921800704, 570843154), (2546433428480, 570842131), (2821311335424, 369384725),
  (3027469765632, 537286419), (4745456684032, 285431826), (5020334590976, 369385493),
  (6875760462848, 570842131)]
private theorem scores10Batch50_checked :
    checkScores 10 scores10Batch50 = true := by decide +kernel

private def scores10Batch51 : List (ℕ × ℕ) := [
  (488607222784, 369381903), (763485129728, 537287184), (1794277280768, 16908),
  (2550191524864, 285430545), (2618911001600, 21011), (2893788908544, 453335570),
  (3031227862016, 453334546), (3855861582848, 19216), (6673360129024, 19472),
  (7154396466176, 570840594), (488108100608, 453334547), (1450180774912, 285431572),
  (965602577408, 285430031), (2614870019072, 570841619), (3027186879488, 285428495),
  (4813893274624, 570842643)]
private theorem scores10Batch51_checked :
    checkScores 10 scores10Batch51 = true := by decide +kernel

private def scores10Batch52 : List (ℕ × ℕ) := [
  (5226210135040, 201476622), (5638526995456, 369381391), (6738038623232, 369382418),
  (488592772096, 201477390), (1313226492928, 13321), (1450665446400, 537285646),
  (2412738120704, 15884), (3031213411328, 17165), (3580969225216, 369380367),
  (6673345678336, 285430033), (7704137829376, 16400), (965069900800, 537287953),
  (3026654202880, 570841363), (4813360598016, 285433365), (5225677458432, 201479442),
  (5637994318848, 285432084)]
private theorem scores10Batch52_checked :
    checkScores 10 scores10Batch52 = true := by decide +kernel

private def scores10Batch53 : List (ℕ × ℕ) := [
  (6874944900096, 285433109), (967217384448, 570841616), (4815508081664, 369384723),
  (5090385988608, 369384466), (6877092383744, 369383955), (761864260608, 570843154),
  (1311620074496, 621238287), (4610154957824, 570841619), (488060095488, 453336850),
  (1312693816320, 537287184), (1450132769792, 21008), (1518852246528, 537288722),
  (3030680734720, 285432084), (3580436548608, 369383700), (6672813001728, 23574),
  (7703605152768, 21526)]
private theorem scores10Batch53_checked :
    checkScores 10 scores10Batch53 = true := by decide +kernel

private def scores10Batch54 : List (ℕ × ℕ) := [
  (900410510336, 453336339), (969129987072, 453336339), (4748701207552, 369385237),
  (5229737544704, 22548), (486229281792, 201476879), (4609397885952, 18702),
  (5227873176576, 16909), (4812345576448, 537289236), (484897590272, 537287441),
  (897214450688, 21009), (965933927424, 17933), (1928006601728, 20752),
  (4608066194432, 369382162), (5226541485056, 21008), (1311678794752, 621238289),
  (4610213678080, 369384213)]
private theorem scores10Batch54_checked :
    checkScores 10 scores10Batch54 = true := by decide +kernel

private def scores10Batch55 : List (ℕ × ℕ) := [
  (896415435776, 537286673), (5225742470144, 19473), (1310879779840, 15885),
  (4609414663168, 20241), (5572024208384, 537286164), (900173532160, 453335315),
  (1449929346048, 537287187), (1724807252992, 19985), (1930965683200, 537286673),
  (5229500566528, 21524), (1947877116928, 621237521), (3031196470272, 369382675),
  (977120168960, 705191443), (975522139136, 20241), (969629142016, 285433106),
  (3031213444096, 285431058)]
private theorem scores10Batch55_checked :
    checkScores 10 scores10Batch55 = true := by decide +kernel

private def scores10Batch56 : List (ℕ × ℕ) := [
  (1525827406848, 705191701), (969096465408, 705194516), (761848007680, 705192978),
  (1723920681984, 705192978), (2823432309760, 621241108), (757852933120, 18958),
  (1719925607424, 201477134), (3850229386240, 16909), (969617280000, 21266),
  (969613151232, 705192981), (965884414976, 22805), (1931701754880, 23058),
  (1930074823680, 839544340), (757810202688, 369378316), (3850186655808, 16908),
  (10447256422464, 16139)]
private theorem scores10Batch56_checked :
    checkScores 10 scores10Batch56 = true := by decide +kernel

private def scores10Batch57 : List (ℕ × ℕ) := [
  (9210307938368, 369380368), (11271892240448, 18961), (9211381680192, 285427983),
  (484813441088, 369381391), (759691348032, 453331725), (965849778240, 15627),
  (1515605592128, 369380366), (2546397743168, 19216), (2821275650112, 285427982),
  (3027434080320, 369379598), (3371031464000, 19983), (6669566347328, 19471),
  (7700358498368, 18958), (9006028556352, 19985), (9212186986560, 369379855),
  (10036820707392, 201475854)]
private theorem scores10Batch57_checked :
    checkScores 10 scores10Batch57 = true := by decide +kernel

private def scores10Batch58 : List (ℕ × ℕ) := [
  (11067612858432, 20496), (11136332335168, 19216), (11273771288640, 18448),
  (12098405009472, 201476365), (15396939892800, 19727), (9213529163840, 19729),
  (488034666560, 18448), (900351526976, 285427470), (969071003712, 369379854),
  (2549618968640, 18703), (4748642224192, 17934), (9146688735296, 19472),
  (9217824131136, 19729), (491255892032, 369381135), (766133798976, 201477134),
  (903572752448, 201476109)]
private theorem scores10Batch58_checked :
    checkScores 10 scores10Batch58 = true := by decide +kernel

private def scores10Batch59 : List (ℕ × ℕ) := [
  (972292229184, 369380622), (1315889612864, 20496), (2415401240640, 17678),
  (4614424496192, 19984), (5026741356608, 201476108), (6057533507648, 18189),
  (9012471007296, 21265), (9149909960768, 20240), (13273078564928, 20751),
  (492329633856, 19984), (904646494272, 285427725), (973365971008, 369380110),
  (1454402308160, 19726), (4752937191488, 18445), (5783729342528, 17932),
  (9150983702592, 19727)]
private theorem scores10Batch59_checked :
    checkScores 10 scores10Batch59 = true := by decide +kernel

private def scores10Batch60 : List (ℕ × ℕ) := [
  (9219703179328, 19216), (10181775853632, 201475596), (13480310736960, 17677),
  (483756476480, 15884), (896073336896, 15371), (484830218304, 369380366),
  (759708125248, 285427981), (1309463939136, 18190), (1721780799552, 17677),
  (2408975566912, 19215), (2546414520384, 18447), (3371048241216, 18189),
  (766150576192, 19471), (903589529664, 18446), (492346411072, 19215),
  (965585537088, 621237775)]
private theorem scores10Batch60_checked :
    checkScores 10 scores10Batch60 = true := by decide +kernel

private def scores10Batch61 : List (ℕ × ℕ) := [
  (1517488834624, 369382931), (2617000462400, 23060), (2548549421120, 19988),
  (4747572676672, 21780), (488575731776, 369382418), (763453638720, 17422),
  (900892592192, 537284880), (969612068928, 537285648), (1313209452608, 369382418),
  (2550160033856, 19987), (3580952184896, 369382417), (495018182720, 369382418),
  (1525810333760, 369381906), (1800688240704, 285429521), (3587394635840, 18702),
  (4618186786880, 369383697)]
private theorem scores10Batch61_checked :
    checkScores 10 scores10Batch61 = true := by decide +kernel

private def scores10Batch62 : List (ℕ × ℕ) := [
  (5648978937920, 20243), (7710563240000, 369382417), (496091924544, 369381905),
  (1526884075584, 19475), (2629885364288, 23060), (4828908619840, 20754),
  (501460633664, 369383954), (776338540608, 17677), (913777494080, 537286160),
  (1326094354496, 369382928), (1463533307968, 22547), (1532252784704, 21779),
  (4762068191296, 20241), (503608117312, 369383698), (1328241838144, 369382161),
  (1465680791616, 369383442)]
private theorem scores10Batch62_checked :
    checkScores 10 scores10Batch62 = true := by decide +kernel

private def scores10Batch63 : List (ℕ × ℕ) := [
  (1534400268352, 369382930), (1809278175296, 285429520), (1946717128768, 369382417),
  (2565192419392, 21523), (3595984570432, 369383441), (4764215674944, 20241),
  (1513760098368, 369382931), (491289446464, 369384466), (766167353408, 285432081),
  (903606306880, 285431056), (1315923167296, 21009), (1453362120768, 19984),
  (4614458050624, 23315), (4751897004096, 22546), (492363188288, 22547),
  (965583472704, 537285134)]
private theorem scores10Batch63_checked :
    checkScores 10 scores10Batch63 = true := by decide +kernel

private def scores10Batch64 : List (ℕ × ℕ) := [
  (4813874169920, 369382930), (5088752076864, 570839568), (5638507890752, 369381903),
  (6738019518528, 285431569), (7150336378944, 285429265), (9211920681024, 285431570),
  (10036554401856, 201479953), (11273504983104, 486887439), (12098138703936, 402935822),
  (13335089285184, 285432082), (13747406145600, 285430546), (15396673587264, 486888463),
  (967730956352, 486888719), (9214068164672, 285432850), (10038701885504, 201480210),
  (899279915072, 285430289)]
private theorem scores10Batch64_checked :
    checkScores 10 scores10Batch64 = true := by decide +kernel

private def scores10Batch65 : List (ℕ × ℕ) := [
  (1449035728960, 453333776), (2823425263680, 20498), (5022448519232, 22035),
  (9145617123392, 285430034), (9420495030336, 21779), (9970250844224, 21268),
  (10176409274432, 369381394), (11069762472000, 285430801), (13268785727552, 22548),
  (488573667392, 285430289), (763451574336, 285430033), (900890527808, 453332495),
  (969610004544, 453333263), (1450646341696, 453333263), (1519365818432, 369382417),
  (1931682678848, 17165)]
private theorem scores10Batch65_checked :
    checkScores 10 scores10Batch65 = true := by decide +kernel

private def scores10Batch66 : List (ℕ × ℕ) := [
  (2412719016000, 21522), (2550157969472, 285429520), (2825035876416, 19730),
  (3031194306624, 369381392), (3580950120512, 369381392), (4611742271552, 21523),
  (5024059131968, 21011), (6673326573632, 21522), (9009788782656, 21779),
  (9147227736128, 285429521), (9215947212864, 21267), (9422105643072, 20755),
  (9628264073280, 369381905), (9971861456960, 20755), (10178019887168, 369380881),
  (11071373084736, 201478160)]
private theorem scores10Batch66_checked :
    checkScores 10 scores10Batch66 = true := by decide +kernel

private def scores10Batch67 : List (ℕ × ℕ) := [
  (11277531514944, 201477136), (13270396340288, 21779), (9228026808384, 24084),
  (487504119872, 285427725), (762382026816, 18191), (965050796096, 453334544),
  (4813341493312, 21780), (5225658353728, 285430546), (7149803702336, 19987),
  (9211388004416, 22292), (10036021725248, 21011), (10173460678720, 22291),
  (11272972306496, 22547), (12097606027328, 22546), (13334556608576, 285430290),
  (13746873468992, 285430546)]
private theorem scores10Batch67_checked :
    checkScores 10 scores10Batch67 = true := by decide +kernel

private def scores10Batch68 : List (ℕ × ℕ) := [
  (15396140910656, 285431825), (2821281974336, 285430545), (4607988369472, 201478930),
  (5020305229888, 285430802), (9006034880576, 285429778), (9418351740992, 369382418),
  (10036827031616, 285430033), (11067619182656, 285430545), (13266642438208, 453334288),
  (13335361914944, 453332752), (967198279744, 201479697), (3028782581824, 201479440),
  (5777561651264, 369382930), (9213535488064, 23316), (9488413395008, 23059),
  (10175608162368, 22548)]
private theorem scores10Batch68_checked :
    checkScores 10 scores10Batch68 = true := by decide +kernel

private def scores10Batch69 : List (ℕ × ℕ) := [
  (11275119790144, 23571), (11549997697088, 23570), (13336704092224, 285431314),
  (15398288394304, 285431825), (761845155904, 21011), (1311600969792, 369382674),
  (2823429457984, 21010), (4610135853120, 20756), (5640928004160, 453332496),
  (6053244864576, 285429265), (9008182364224, 19732), (10038974515264, 369381650),
  (968808892480, 285431569), (2618076334144, 22033), (9215146100800, 23059),
  (488040990784, 285430289)]
private theorem scores10Batch69_checked :
    checkScores 10 scores10Batch69 = true := by decide +kernel

private def scores10Batch70 : List (ℕ × ℕ) := [
  (762918897728, 369381905), (900357851200, 369380879), (969077327936, 453333519),
  (1518833141824, 369382417), (1724991572032, 369382417), (1793711048768, 17677),
  (1931150002240, 453333007), (2412186339392, 21266), (2549625292864, 285430544),
  (2618344769600, 21522), (2824503199808, 20242), (3030661630016, 285429776),
  (3580417443904, 19986), (4611209594944, 21267), (4748648548416, 19728),
  (4817368025152, 22035)]
private theorem scores10Batch70_checked :
    checkScores 10 scores10Batch70 = true := by decide +kernel

private def scores10Batch71 : List (ℕ × ℕ) := [
  (5023526455360, 21011), (5229684885568, 285431057), (6672793897024, 21778),
  (6878952327232, 21522), (9009256106048, 19731), (9146695059520, 285431057),
  (11070840408128, 21266), (763455768640, 285429777), (2412723210304, 201477391),
  (5642538616896, 486886927), (971493247040, 201479441), (1521249060928, 21267),
  (4819783944256, 22036), (5094661851200, 21011), (9217830455360, 23060),
  (9492708362304, 22803)]
private theorem scores10Batch71_checked :
    checkScores 10 scores10Batch71 = true := by decide +kernel

private def scores10Batch72 : List (ℕ × ℕ) := [
  (10042464176192, 22035), (10179903129664, 22034), (11141975803968, 19985),
  (13340999059520, 285431314), (766140123200, 22547), (4614430820416, 22036),
  (5095467157568, 20755), (6744734599232, 18961), (9012477331520, 21268),
  (10043269482560, 21523), (13273084889152, 369382673), (13341804365888, 369382674),
  (492335958080, 285431569), (767213865024, 369383185), (904652818496, 369381134),
  (973372295232, 453333775)]
private theorem scores10Batch72_checked :
    checkScores 10 scores10Batch72 = true := by decide +kernel

private def scores10Batch73 : List (ℕ × ℕ) := [
  (1316969678912, 22546), (1454408632384, 285431055), (1523128109120, 21522),
  (1798006016064, 369382416), (1935444969536, 285429519), (2416481306688, 19728),
  (2622639736896, 19728), (4615504562240, 22547), (4752943515712, 20239),
  (4821662992448, 22291), (5027821422656, 21266), (5096540899392, 369382161),
  (5233979852864, 285430288), (5646296713280, 201478928), (5783735666752, 201478927),
  (6058613573696, 201477135)]
private theorem scores10Batch73_checked :
    checkScores 10 scores10Batch73 = true := by decide +kernel

private def scores10Batch74 : List (ℕ × ℕ) := [
  (6745808341056, 19216), (9013551073344, 21267), (9150990026816, 285430800),
  (9219709503552, 22291), (9494587410496, 369383185), (9975623747648, 21777),
  (10044343224384, 21778), (10181782177856, 21521), (11143854852160, 19728),
  (13274158630976, 285431312), (13342878107712, 285431057), (13480317061184, 19471),
  (14304950782016, 285429005), (9226420389952, 22549), (9021067266112, 20757),
  (483762800704, 285427982)]
private theorem scores10Batch74_checked :
    checkScores 10 scores10Batch74 = true := by decide +kernel

private def scores10Batch75 : List (ℕ × ℕ) := [
  (758640707648, 201475853), (896079661120, 285427469), (1308396521536, 19472),
  (1720713381952, 19215), (2407908149312, 19215), (2820225009728, 17934),
  (17801070938176, 19984), (492352735296, 285431313), (767230642240, 285430800),
  (904669595712, 285429775), (1316986456128, 22803), (2416498083904, 19728),
  (3588460021824, 654793235), (6749555951680, 285432853), (6886994905152, 369384981),
  (7711628625984, 621239825)]
private theorem scores10Batch75_checked :
    checkScores 10 scores10Batch75 = true := by decide +kernel

private def scores10Batch76 : List (ℕ × ℕ) := [
  (969612101696, 537287443), (4817902798912, 22551), (5092780705856, 369382677),
  (5642536519744, 369382933), (5779975473216, 537286931), (6054853380160, 537285651),
  (973907068992, 537287443), (2898052417600, 537287699), (3035491371072, 19985),
  (3585247184960, 369383956), (5234514626624, 369383701), (6746343114816, 22551),
  (6883782068288, 369384469), (7158659975232, 369382933), (5640930101312, 705189906),
  (969079425088, 621238545)]
private theorem scores10Batch76_checked :
    checkScores 10 scores10Batch76 = true := by decide +kernel

private def scores10Batch77 : List (ℕ × ℕ) := [
  (973374392384, 621239569), (5096542996544, 654793747), (6745810438208, 285431314),
  (1724995766336, 537288211), (1931154196544, 621238801), (2549629487168, 570841618),
  (5023530649664, 369384725), (1317510744128, 285432852), (4616045627456, 285432341),
  (1456560310336, 285433621), (5785887344704, 285433621), (6060765251648, 285432852),
  (6679240542272, 24087), (6885398972480, 23575), (1319658227776, 22807),
  (2831486715968, 21526)]
private theorem scores10Batch77_checked :
    checkScores 10 scores10Batch77 = true := by decide +kernel

private def scores10Batch78 : List (ℕ × ℕ) := [
  (4618193111104, 22551), (5580265785408, 21012), (5648985262144, 285430549),
  (6679777413184, 22295), (6748496889920, 21783), (7710569564224, 453334291),
  (496098248768, 453335314), (1458170923072, 285432340), (1526890399808, 369383188),
  (1801768306752, 537286418), (1939207260224, 537286674), (2420243597376, 22550),
  (2557682550848, 285431060), (2832560457792, 369382932), (3382316271680, 369383956),
  (4619266852928, 22806)]
private theorem scores10Batch78_checked :
    checkScores 10 scores10Batch78 = true := by decide +kernel

private def scores10Batch79 : List (ℕ × ℕ) := [
  (5031583713344, 22294), (4817919576128, 23576), (1523679660096, 369384213),
  (3447825008704, 369384981), (4822214543424, 23575), (5646848264256, 537287699),
  (5638799394880, 537287444), (4817386899520, 369385494), (2622658611264, 285432594),
  (4608021923904, 285432341), (5020338784320, 369383957), (5570094598208, 285431058),
  (6051130935360, 621237521), (4610169407552, 369383958), (766173677632, 23318),
  (1315929491520, 24087)]
private theorem scores10Batch79_checked :
    checkScores 10 scores10Batch79 = true := by decide +kernel

private def scores10Batch80 : List (ℕ × ℕ) := [
  (3446233270336, 21268), (4614464374848, 23575), (5576537049152, 21011),
  (5645256525888, 285432341), (492369512512, 285432852), (767247419456, 369384212),
  (973405849664, 537287698), (1523161663552, 369384980), (1935478523968, 19215),
  (2416514861120, 21267), (2622673291328, 21523), (4615538116672, 24086),
  (5027854977088, 22549), (1519418247232, 369384469), (5092831037504, 22550),
  (5642586851392, 369384213)]
private theorem scores10Batch80_checked :
    checkScores 10 scores10Batch80 = true := by decide +kernel

private def scores10Batch81 : List (ℕ × ℕ) := [
  (5780025804864, 537286930), (6742098479168, 21268), (1446955354176, 570843666),
  (6669635586112, 285433621), (1449102837824, 453337107), (3579406616640, 369383957),
  (4747637721152, 23572), (6671783069760, 24343), (4751932688448, 21522),
  (5027884337216, 20753), (1518952679488, 369383443), (965984028736, 20754),
  (757818853440, 369380879), (1788611004480, 18704), (3850195306560, 18959),
  (4606109550656, 570839056)]
private theorem scores10Batch81_checked :
    checkScores 10 scores10Batch81 = true := by decide +kernel

private def scores10Batch82 : List (ℕ × ℕ) := [
  (13264763619392, 16910), (13745799956544, 16653), (486162171968, 369379854),
  (898479032384, 15884), (967198509120, 14859), (1448234846272, 16397),
  (2547746474048, 18703), (3028782811200, 14858), (4746769729600, 201479441),
  (4815489206336, 201478416), (761576949824, 19472), (2891880728640, 17933),
  (4609867647040, 201478417), (900347594816, 453335315), (4748638292032, 369384725),
  (6672783640640, 22550)]
private theorem scores10Batch82_checked :
    checkScores 10 scores10Batch82 = true := by decide +kernel

private def scores10Batch83 : List (ℕ × ℕ) := [
  (1800680114240, 21526), (4618178660416, 369383445), (5648970811456, 20503),
  (496083798080, 20240), (770961705024, 369383956), (908400658496, 453335314),
  (1458156472384, 369384468), (1526875949120, 369383444), (4619252402240, 369384468),
  (4756691355712, 369384980), (5031569262656, 22806), (5650044553280, 21270),
  (4607990696000, 19474), (1792639633472, 654793491), (3854223935552, 285431060),
  (5640930330688, 654792979)]
private theorem scores10Batch83_checked :
    checkScores 10 scores10Batch83 = true := by decide +kernel

private def scores10Batch84 : List (ℕ × ℕ) := [
  (6053247191104, 369383445), (971495573568, 21009), (5232103131200, 18959),
  (5644419991616, 21523), (2896446228544, 285431314), (5095469484096, 369384981),
  (494485768256, 369384210), (906802628672, 16139), (975522105408, 20496),
  (1319119489088, 369382161), (1456558442560, 369382673), (1525277919296, 570841618),
  (1937594779712, 18447), (2418631116864, 18960), (2624789547072, 201478929),
  (4617654372416, 20499)]
private theorem scores10Batch84_checked :
    checkScores 10 scores10Batch84 = true := by decide +kernel

private def scores10Batch85 : List (ℕ × ℕ) := [
  (4755093325888, 453335569), (4823812802624, 285433364), (5236129663040, 18958),
  (5579727046720, 19986), (5648446523456, 369382929), (5785885476928, 285432083),
  (6747958151232, 19472), (1927675250752, 19473), (5226210134080, 19984),
  (6738038622272, 22035), (972045027392, 201480468), (3445946189888, 369384469),
  (4820335724608, 24087), (5095213631552, 24598), (7156797933632, 24598),
  (5636920576064, 369383702)]
private theorem scores10Batch85_checked :
    checkScores 10 scores10Batch85 = true := by decide +kernel

private def scores10Batch86 : List (ℕ × ℕ) := [
  (965069899840, 453336851), (1927142574144, 453335315), (3026654201920, 285432852),
  (6050311178304, 23575), (4815508080704, 22549), (971512350784, 201481748),
  (3445413513280, 22036), (4819803048000, 24855), (5094680954944, 25366),
  (766159226944, 24598), (1315915040832, 22036), (4614449924160, 23575),
  (492355061824, 369386004), (904671922240, 453335825), (1729305643072, 21522),
  (4615523665984, 24342)]
private theorem scores10Batch86_checked :
    checkScores 10 scores10Batch86 = true := by decide +kernel

private def scores10Batch87 : List (ℕ × ℕ) := [
  (4752962619456, 369385491), (4821682096192, 23829), (5577596340288, 22034),
  (901010294848, 18961), (3449268078656, 369383445), (1457208559680, 369384725),
  (1525928036416, 369383701), (3587512338496, 21777), (3862390245440, 369386516),
  (759817439296, 537287956), (1311720736832, 369385238), (1312794478656, 369385493),
  (1450233432128, 369385237), (1793830815808, 21521), (1931269769280, 537287955),
  (492455725120, 369385749)]
private theorem scores10Batch87_checked :
    checkScores 10 scores10Batch87 = true := by decide +kernel

private def scores10Batch88 : List (ℕ × ℕ) := [
  (973492062272, 537288211), (2416601073728, 22804), (494603208768, 369386005),
  (1319236929600, 369386773), (1456675883072, 369384980), (1525395359808, 369385749),
  (1800273266752, 369386516), (2624906987584, 22548), (757953071168, 369383443),
  (897281558592, 20753), (3445539342400, 21012), (491407149120, 369385493),
  (2415552497728, 22548), (484270704704, 285427469), (759148611648, 18446),
  (896587565120, 201475084)]
private theorem scores10Batch88_checked :
    checkScores 10 scores10Batch88 = true := by decide +kernel

private def scores10Batch89 : List (ℕ × ℕ) := [
  (1308904425536, 17421), (1446343379008, 16909), (1721221285952, 17164),
  (2408416053312, 18702), (2545855006784, 17422), (2820732913728, 17677),
  (9005485819968, 18703), (9142924773440, 18191), (17801578842176, 17935),
  (765591062592, 18190), (1446880249920, 285429775), (1721758156864, 201477646),
  (13338302515264, 21778), (492860639296, 285429520), (767738546240, 19985),
  (1317494360128, 19728)]
private theorem scores10Batch89_checked :
    checkScores 10 scores10Batch89 = true := by decide +kernel

private def scores10Batch90 : List (ℕ × ℕ) := [
  (1454933313600, 19472), (1729811220544, 19727), (2417005987904, 20754),
  (2554444941376, 369381392), (9014075754560, 21010), (1480166246464, 22289),
  (484283287616, 14603), (484820158528, 369380878), (897137018944, 16908),
  (1309453879360, 16909), (1446892832832, 201476878), (2408965507136, 17934),
  (3371038181440, 16908), (9006035273792, 17423), (9143474227264, 285429776),
  (9968107948096, 17421)]
private theorem scores10Batch90_checked :
    checkScores 10 scores10Batch90 = true := by decide +kernel

private def scores10Batch91 : List (ℕ × ℕ) := [
  (11067619575872, 18446), (1521249454144, 22035), (10042464569408, 21011),
  (491262609472, 369381904), (766140516416, 21265), (903579469888, 201477134),
  (1315896330304, 20240), (1453335283776, 18703), (1728213190720, 19726),
  (2415407958080, 18703), (9012477724736, 21010), (9149916678208, 20241),
  (9424794585152, 21008), (9974550399040, 19727), (791910320192, 21522),
  (1341666134080, 21521)]
private theorem scores10Batch91_checked :
    checkScores 10 scores10Batch91 = true := by decide +kernel

private def scores10Batch92 : List (ℕ × ℕ) := [
  (1479105087552, 20497), (1753982994496, 21264), (3403250436160, 22032),
  (524548606016, 21266), (1349182326848, 19472), (1486621280320, 19983),
  (484329424960, 16909), (17801637562432, 15885), (1446897027136, 18702),
  (492877416512, 453334289), (1317511137344, 18960), (1454950090816, 285430801),
  (1446947358784, 369383954), (3371092707392, 285431570), (3379111888960, 369384985),
  (3583399659584, 537286679)]
private theorem scores10Batch92_checked :
    checkScores 10 scores10Batch92 = true := by decide +kernel

private def scores10Batch93 : List (ℕ × ℕ) := [
  (2554486556736, 537287446), (3038704470080, 705191956), (975522138176, 19984),
  (769902676032, 621240084), (1800694827072, 537287702), (3862279129152, 738745878),
  (973924108352, 22292), (2625339033664, 369386265), (766173939776, 537289494),
  (2415441381440, 285432341), (1931735369792, 17423), (3585239255104, 738746647),
  (3859588745280, 537289751), (3585247709248, 537289238), (2625322518592, 537289751),
  (973374916672, 705194004)]
private theorem scores10Batch93_checked :
    checkScores 10 scores10Batch93 = true := by decide +kernel

private def scores10Batch94 : List (ℕ × ℕ) := [
  (1523130730560, 537290262), (2623191812160, 369384982), (2622659135552, 20497),
  (487504153664, 369381134), (762382060608, 285430032), (1312137874496, 285430544),
  (1449576827968, 21522), (2411649502272, 19471), (2549088455744, 21010),
  (5022989618240, 19218), (968808926272, 369384722), (1518564740160, 285432852),
  (1793442647104, 369384724), (3030393228352, 285432340), (3442710088768, 369384980),
  (3855026949184, 537286930)]
private theorem scores10Batch94_checked :
    checkScores 10 scores10Batch94 = true := by decide +kernel

private def scores10Batch95 : List (ℕ × ℕ) := [
  (4817099623488, 23315), (5091977530432, 24342), (5229416483904, 285433876),
  (5641733344320, 23830), (5779172297792, 24086), (6741244972096, 22547),
  (9215146134592, 285434132), (9490024041536, 24086), (900357884992, 285432340),
  (1450113698880, 23830), (2824503233600, 22550), (3030661663808, 285431316),
  (3580417477696, 285431828), (3855295384640, 453334546), (4748648582208, 22806),
  (5023526489152, 20758)]
private theorem scores10Batch95_checked :
    checkScores 10 scores10Batch95 = true := by decide +kernel

private def scores10Batch96 : List (ℕ × ℕ) := [
  (5229684919360, 285431828), (5779440733248, 22806), (6054318640192, 369382932),
  (6878952361024, 369384212), (9146695093312, 23574), (10177487244352, 23062),
  (763455802432, 570841618), (1313211616320, 486890002), (1794247953472, 453335570),
  (2412723244096, 201479185), (2825040104512, 285432596), (2893759581248, 285433364),
  (3443515395136, 486890514), (3855832255552, 537286672), (5024063360064, 285430548),
  (5092782836800, 285432084)]
private theorem scores10Batch96_checked :
    checkScores 10 scores10Batch96 = true := by decide +kernel

private def scores10Batch97 : List (ℕ × ℕ) := [
  (7154367138880, 570841362), (7704122952768, 570840336), (9422109871168, 369383956),
  (5096272497728, 23575), (5233711451200, 285434133), (13480048659520, 23316),
  (14304682380352, 285433620), (5233979886656, 285432853), (9150990060608, 24599),
  (9632026397760, 22292), (10181782211648, 24598), (913242786880, 285433109),
  (3043546565696, 285431573), (9984213716032, 24598), (5779493162048, 24091),
  (5779226823744, 369387289)]
private theorem scores10Batch97_checked :
    checkScores 10 scores10Batch97 = true := by decide +kernel

private def scores10Batch98 : List (ℕ × ℕ) := [
  (3030651374656, 654794006), (3580407188544, 537287702), (3855285095488, 705191444),
  (6878942071872, 369385496), (5092772547648, 654794774), (977120136256, 705191442),
  (5091174517824, 369385240), (984112041024, 21524), (5642543041600, 19988),
  (6673335192640, 23060), (3027455315008, 369382674), (3577211128896, 738746132),
  (7700379733056, 537287187), (969629109312, 285431570), (2618896550976, 570844182),
  (6742065155136, 369383957)]
private theorem scores10Batch98_checked :
    checkScores 10 scores10Batch98 = true := by decide +kernel

private def scores10Batch99 : List (ℕ × ℕ) := [
  (3852095327296, 738746132), (969129987136, 453337110), (1793763707968, 21780),
  (2549747158080, 24346), (3580539309120, 285433368), (1313333447744, 570844182),
  (1725650308160, 537289750), (1794369784896, 537288726), (2412845075520, 285433109),
  (2825161935936, 369386776), (3443637226560, 570844182), (908532780096, 654795542),
  (967332727872, 285431569), (1792771755072, 369384469), (2823563906112, 23575),
  (3577343249472, 570841110)]
private theorem scores10Batch99_checked :
    checkScores 10 scores10Batch99 = true := by decide +kernel

private def scores10Batch100 : List (ℕ × ℕ) := [
  (484283321408, 285426701), (896600181824, 14603), (1446355995712, 18191),
  (9142937390144, 201478160), (3855836482624, 839541780), (969648737344, 19473),
  (968802637888, 285427469), (2892947986496, 486891026), (3442703800384, 402938386),
  (900351596608, 285429777), (1724985317440, 453332495), (1931143747648, 369381905),
  (2824496945216, 486888722), (3374252759104, 201479956), (3855289096256, 570840082),
  (6672787642432, 19728)]
private theorem scores10Batch100_checked :
    checkScores 10 scores10Batch100 = true := by decide +kernel

private def scores10Batch101 : List (ℕ × ℕ) := [
  (6878946072640, 18703), (7153823979584, 18192), (9146688804928, 21011),
  (11070834153536, 201481236), (968836192320, 15372), (2892981540928, 201478929),
  (2825029752896, 369383960), (3855821903936, 738746390), (6673320450112, 537288726),
  (7704112601152, 537288726), (3374798149696, 369385496), (6673333033024, 654794774),
  (2823165384768, 453336854), (5571944454208, 369383955), (6671456081984, 537289236),
  (1927675189312, 369387032)]
private theorem scores10Batch101_checked :
    checkScores 10 scores10Batch101 = true := by decide +kernel

private def scores10Batch102 : List (ℕ × ℕ) := [
  (3851820537920, 23834), (3851824732224, 369384728), (5638531127360, 369387032),
  (968827934784, 369384467), (2618095376448, 22548), (2892973283392, 285433621),
  (3030412236864, 23575), (6741263980608, 23060), (900943124544, 369386008),
  (4749233821760, 23066), (968861489216, 453338134), (900410447936, 654795542),
  (4748701145152, 654796054), (763508365376, 285433624), (1313264179264, 25114),
  (1725581039680, 369386520)]
private theorem scores10Batch102_checked :
    checkScores 10 scores10Batch102 = true := by decide +kernel

private def scores10Batch103 : List (ℕ × ℕ) := [
  (1794300516416, 453338134), (4611799062592, 24858), (5024115923008, 25114),
  (5642591213632, 25114), (779614492736, 369386776), (4749246404672, 21018),
  (503671232576, 369384472), (899078756416, 654796310), (5022247360576, 369387544),
  (898546079808, 369387032), (1723179800640, 24087), (4746836777024, 24602),
  (5227873114176, 369386007), (761643997248, 285434904), (4609934694464, 25882),
  (777750124608, 369387032)]
private theorem scores10Batch103_checked :
    checkScores 10 scores10Batch103 = true := by decide +kernel

private def scores10Batch104 : List (ℕ × ℕ) := [
  (983908554816, 621240083), (1790299150400, 285433624), (3855016728640, 369384982),
  (3577194780736, 705194520), (2615151466560, 19472), (1725527431232, 537289751),
  (1930075347008, 906650648), (1927944640576, 537290010), (1927676237888, 369387548),
  (1927928125504, 621241624), (968796357696, 16396), (2618063799360, 16397),
  (6741232403520, 201479954), (484278748224, 285430031), (1308912469056, 19727),
  (4607447352384, 20753)]
private theorem scores10Batch104_checked :
    checkScores 10 scores10Batch104 = true := by decide +kernel

private def scores10Batch105 : List (ℕ × ℕ) := [
  (5019764212800, 19473), (1515339334720, 285433108), (1927656195136, 369384980),
  (3439484683328, 21523), (3576923636800, 21523), (5088752124992, 285432595),
  (5226191078464, 369384211), (5638507938880, 24342), (5775946892352, 23830),
  (6050824799296, 22550), (7700092240960, 22035), (13335089333312, 22034),
  (14297162007616, 285433876), (897132479552, 453334287), (1446888293440, 285430287),
  (5020301083712, 369381905)]
private theorem scores10Batch105_checked :
    checkScores 10 scores10Batch105 = true := by decide +kernel

private def scores10Batch106 : List (ℕ × ℕ) := [
  (5090899608640, 201480465), (13337236816960, 21777), (13749553677376, 285432593),
  (1737872327744, 285432594), (776336524352, 285432595), (1326092338240, 22803),
  (1463531291712, 22291), (9984746406976, 23315), (1721774588992, 17421),
  (4822214591552, 22037), (2631781270592, 369385750), (2615150855232, 20241),
  (2890028762176, 369383955), (7150636319808, 19988), (1447022511168, 453336595),
  (490738061448, 18447)]
private theorem scores10Batch106_checked :
    checkScores 10 scores10Batch106 = true := by decide +kernel

private def scores10Batch107 : List (ℕ × ℕ) := [
  (1515356197000, 21009), (3439501545608, 21520), (5638524801160, 20497),
  (972042834056, 23573), (1521798647944, 22034), (2621310275720, 20497),
  (3587394801800, 20496), (4824345383048, 24087), (5786418057352, 369386005),
  (1934386040968, 25882), (3033897668744, 24599), (3583653482632, 23574),
  (1728233902216, 369386261), (906821406856, 23060), (3861473628296, 738746394),
  (3378587603080, 20510)]
private theorem scores10Batch107_checked :
    checkScores 10 scores10Batch107 = true := by decide +kernel

private def scores10Batch108 : List (ℕ × ℕ) := [
  (3862264385672, 738748954), (3037123154056, 25886), (2626416906376, 24606),
  (5648983205000, 23576), (3458549884040, 369386521)]
private theorem scores10Batch108_checked :
    checkScores 10 scores10Batch108 = true := by decide +kernel

private def scores10 : List (ℕ × ℕ) :=
  scores10Batch0 ++
  scores10Batch1 ++
  scores10Batch2 ++
  scores10Batch3 ++
  scores10Batch4 ++
  scores10Batch5 ++
  scores10Batch6 ++
  scores10Batch7 ++
  scores10Batch8 ++
  scores10Batch9 ++
  scores10Batch10 ++
  scores10Batch11 ++
  scores10Batch12 ++
  scores10Batch13 ++
  scores10Batch14 ++
  scores10Batch15 ++
  scores10Batch16 ++
  scores10Batch17 ++
  scores10Batch18 ++
  scores10Batch19 ++
  scores10Batch20 ++
  scores10Batch21 ++
  scores10Batch22 ++
  scores10Batch23 ++
  scores10Batch24 ++
  scores10Batch25 ++
  scores10Batch26 ++
  scores10Batch27 ++
  scores10Batch28 ++
  scores10Batch29 ++
  scores10Batch30 ++
  scores10Batch31 ++
  scores10Batch32 ++
  scores10Batch33 ++
  scores10Batch34 ++
  scores10Batch35 ++
  scores10Batch36 ++
  scores10Batch37 ++
  scores10Batch38 ++
  scores10Batch39 ++
  scores10Batch40 ++
  scores10Batch41 ++
  scores10Batch42 ++
  scores10Batch43 ++
  scores10Batch44 ++
  scores10Batch45 ++
  scores10Batch46 ++
  scores10Batch47 ++
  scores10Batch48 ++
  scores10Batch49 ++
  scores10Batch50 ++
  scores10Batch51 ++
  scores10Batch52 ++
  scores10Batch53 ++
  scores10Batch54 ++
  scores10Batch55 ++
  scores10Batch56 ++
  scores10Batch57 ++
  scores10Batch58 ++
  scores10Batch59 ++
  scores10Batch60 ++
  scores10Batch61 ++
  scores10Batch62 ++
  scores10Batch63 ++
  scores10Batch64 ++
  scores10Batch65 ++
  scores10Batch66 ++
  scores10Batch67 ++
  scores10Batch68 ++
  scores10Batch69 ++
  scores10Batch70 ++
  scores10Batch71 ++
  scores10Batch72 ++
  scores10Batch73 ++
  scores10Batch74 ++
  scores10Batch75 ++
  scores10Batch76 ++
  scores10Batch77 ++
  scores10Batch78 ++
  scores10Batch79 ++
  scores10Batch80 ++
  scores10Batch81 ++
  scores10Batch82 ++
  scores10Batch83 ++
  scores10Batch84 ++
  scores10Batch85 ++
  scores10Batch86 ++
  scores10Batch87 ++
  scores10Batch88 ++
  scores10Batch89 ++
  scores10Batch90 ++
  scores10Batch91 ++
  scores10Batch92 ++
  scores10Batch93 ++
  scores10Batch94 ++
  scores10Batch95 ++
  scores10Batch96 ++
  scores10Batch97 ++
  scores10Batch98 ++
  scores10Batch99 ++
  scores10Batch100 ++
  scores10Batch101 ++
  scores10Batch102 ++
  scores10Batch103 ++
  scores10Batch104 ++
  scores10Batch105 ++
  scores10Batch106 ++
  scores10Batch107 ++
  scores10Batch108

private theorem scores10_checked : ∀ code ∈ catalog 10, representativeBound 10 code := by
  apply checkedScores (rows := scores10) (by decide +kernel)
  unfold scores10
  apply checkScores_append scores10Batch0_checked
  apply checkScores_append scores10Batch1_checked
  apply checkScores_append scores10Batch2_checked
  apply checkScores_append scores10Batch3_checked
  apply checkScores_append scores10Batch4_checked
  apply checkScores_append scores10Batch5_checked
  apply checkScores_append scores10Batch6_checked
  apply checkScores_append scores10Batch7_checked
  apply checkScores_append scores10Batch8_checked
  apply checkScores_append scores10Batch9_checked
  apply checkScores_append scores10Batch10_checked
  apply checkScores_append scores10Batch11_checked
  apply checkScores_append scores10Batch12_checked
  apply checkScores_append scores10Batch13_checked
  apply checkScores_append scores10Batch14_checked
  apply checkScores_append scores10Batch15_checked
  apply checkScores_append scores10Batch16_checked
  apply checkScores_append scores10Batch17_checked
  apply checkScores_append scores10Batch18_checked
  apply checkScores_append scores10Batch19_checked
  apply checkScores_append scores10Batch20_checked
  apply checkScores_append scores10Batch21_checked
  apply checkScores_append scores10Batch22_checked
  apply checkScores_append scores10Batch23_checked
  apply checkScores_append scores10Batch24_checked
  apply checkScores_append scores10Batch25_checked
  apply checkScores_append scores10Batch26_checked
  apply checkScores_append scores10Batch27_checked
  apply checkScores_append scores10Batch28_checked
  apply checkScores_append scores10Batch29_checked
  apply checkScores_append scores10Batch30_checked
  apply checkScores_append scores10Batch31_checked
  apply checkScores_append scores10Batch32_checked
  apply checkScores_append scores10Batch33_checked
  apply checkScores_append scores10Batch34_checked
  apply checkScores_append scores10Batch35_checked
  apply checkScores_append scores10Batch36_checked
  apply checkScores_append scores10Batch37_checked
  apply checkScores_append scores10Batch38_checked
  apply checkScores_append scores10Batch39_checked
  apply checkScores_append scores10Batch40_checked
  apply checkScores_append scores10Batch41_checked
  apply checkScores_append scores10Batch42_checked
  apply checkScores_append scores10Batch43_checked
  apply checkScores_append scores10Batch44_checked
  apply checkScores_append scores10Batch45_checked
  apply checkScores_append scores10Batch46_checked
  apply checkScores_append scores10Batch47_checked
  apply checkScores_append scores10Batch48_checked
  apply checkScores_append scores10Batch49_checked
  apply checkScores_append scores10Batch50_checked
  apply checkScores_append scores10Batch51_checked
  apply checkScores_append scores10Batch52_checked
  apply checkScores_append scores10Batch53_checked
  apply checkScores_append scores10Batch54_checked
  apply checkScores_append scores10Batch55_checked
  apply checkScores_append scores10Batch56_checked
  apply checkScores_append scores10Batch57_checked
  apply checkScores_append scores10Batch58_checked
  apply checkScores_append scores10Batch59_checked
  apply checkScores_append scores10Batch60_checked
  apply checkScores_append scores10Batch61_checked
  apply checkScores_append scores10Batch62_checked
  apply checkScores_append scores10Batch63_checked
  apply checkScores_append scores10Batch64_checked
  apply checkScores_append scores10Batch65_checked
  apply checkScores_append scores10Batch66_checked
  apply checkScores_append scores10Batch67_checked
  apply checkScores_append scores10Batch68_checked
  apply checkScores_append scores10Batch69_checked
  apply checkScores_append scores10Batch70_checked
  apply checkScores_append scores10Batch71_checked
  apply checkScores_append scores10Batch72_checked
  apply checkScores_append scores10Batch73_checked
  apply checkScores_append scores10Batch74_checked
  apply checkScores_append scores10Batch75_checked
  apply checkScores_append scores10Batch76_checked
  apply checkScores_append scores10Batch77_checked
  apply checkScores_append scores10Batch78_checked
  apply checkScores_append scores10Batch79_checked
  apply checkScores_append scores10Batch80_checked
  apply checkScores_append scores10Batch81_checked
  apply checkScores_append scores10Batch82_checked
  apply checkScores_append scores10Batch83_checked
  apply checkScores_append scores10Batch84_checked
  apply checkScores_append scores10Batch85_checked
  apply checkScores_append scores10Batch86_checked
  apply checkScores_append scores10Batch87_checked
  apply checkScores_append scores10Batch88_checked
  apply checkScores_append scores10Batch89_checked
  apply checkScores_append scores10Batch90_checked
  apply checkScores_append scores10Batch91_checked
  apply checkScores_append scores10Batch92_checked
  apply checkScores_append scores10Batch93_checked
  apply checkScores_append scores10Batch94_checked
  apply checkScores_append scores10Batch95_checked
  apply checkScores_append scores10Batch96_checked
  apply checkScores_append scores10Batch97_checked
  apply checkScores_append scores10Batch98_checked
  apply checkScores_append scores10Batch99_checked
  apply checkScores_append scores10Batch100_checked
  apply checkScores_append scores10Batch101_checked
  apply checkScores_append scores10Batch102_checked
  apply checkScores_append scores10Batch103_checked
  apply checkScores_append scores10Batch104_checked
  apply checkScores_append scores10Batch105_checked
  apply checkScores_append scores10Batch106_checked
  apply checkScores_append scores10Batch107_checked
  exact scores10Batch108_checked


end

/-- The order-35 witness has least order among all ordinary zero-forcing
log-concavity failures for simple graphs with subcubic complements. -/
theorem order35_minimum :
    IsLeast {n : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      (∀ u, (H.neighborFinset u).card ≤ 3) ∧
        ∃ i : ℕ, whiteCoefficient Hᶜ (i + 1) ^ 2 <
          whiteCoefficient Hᶜ i * whiteCoefficient Hᶜ (i + 2)} 35 := by
  apply SubcubicSizeReduction.order35_minimum_of_small_component_bound
  apply small_component_bound
  intro m hm₁ hm₁₀
  interval_cases m
  · exact scores1_checked
  · exact scores2_checked
  · exact scores3_checked
  · exact scores4_checked
  · exact scores5_checked
  · exact scores6_checked
  · exact scores7_checked
  · exact scores8_checked
  · exact scores9_checked
  · exact scores10_checked

#print axioms order35_minimum

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum
