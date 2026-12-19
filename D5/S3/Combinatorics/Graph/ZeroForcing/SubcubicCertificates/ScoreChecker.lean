/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCertificates/ScoreChecker
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-replayed-certificate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum.scores1_checked; instance=D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCertificates/ScoresOneThroughEight.scores1_valid
   digest: Certified bit-mask profile counts and score inequalities. -/

import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCatalog
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicComponentCounts
import Mathlib.Data.List.Sublists
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum

open Finset SimpleGraph SubcubicCatalog SubcubicComponentCounts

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

namespace SubcubicScore

private theorem cubic_nonneg (base step curvature drag k limit : ℝ)
    (hbase : 0 ≤ base) (hstep : 0 ≤ step) (hdrag : 0 ≤ drag)
    (hk : 1 ≤ k) (hklimit : k ≤ limit)
    (hlimit : 0 ≤ base + limit * (step + (limit - 1) * (curvature - drag * limit))) :
    0 ≤ base + k * (step + (k - 1) * (curvature - drag * k)) := by
  by_contra! hnegative
  have hkpos : 0 < k := by linarith
  let middle := step + (k - 1) * (curvature - drag * k)
  have hmiddle : middle < 0 := by
    by_contra! h
    have hp := mul_nonneg hkpos.le h
    change base + k * middle < 0 at hnegative
    linarith
  have hcurvature : curvature - drag * k ≤ 0 := by
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr hk) h.le
    dsimp [middle] at hmiddle
    linarith
  have hfactor : curvature - drag * limit ≤ curvature - drag * k := by
    have hm := mul_le_mul_of_nonneg_left hklimit hdrag
    linarith
  have hlimitpos : 0 ≤ limit := hkpos.le.trans hklimit
  have hproduct :
      (limit - 1) * (curvature - drag * limit) ≤ (k - 1) * (curvature - drag * k) :=
    (mul_le_mul_of_nonneg_left hfactor (sub_nonneg.mpr (hk.trans hklimit))).trans
      (mul_le_mul_of_nonpos_right (by linarith : k - 1 ≤ limit - 1) hcurvature)
  have hs : step + (limit - 1) * (curvature - drag * limit) ≤ middle := by
    dsimp [middle]
    linarith
  have hprod := (mul_le_mul_of_nonneg_left hs hlimitpos).trans
    (mul_le_mul_of_nonpos_right hklimit hmiddle.le)
  change base + k * middle < 0 at hnegative
  linarith

private def scaledScore (m q a t b n : ℝ) : ℝ :=
  2 * (a + (n - m) * q) ^ 2 - n * (n - 1) * (b + (n - m) * t)

private theorem scaledScore_expand (m q a t b start k : ℝ) :
    scaledScore m q a t b (start + k) = scaledScore m q a t b start +
      k * ((scaledScore m q a t b (start + 1) - scaledScore m q a t b start) +
        (k - 1) * ((2 * q ^ 2 - (b + (start - m) * t) - 2 * start * t) - t * k)) := by
  unfold scaledScore
  ring

private theorem scaledScore_nonneg_between (m q a t b start bound n : ℝ)
    (ht : 0 ≤ t) (hn : n = start ∨ start + 1 ≤ n) (hnb : n ≤ bound)
    (hstart : 0 ≤ scaledScore m q a t b start)
    (hfirst : scaledScore m q a t b start ≤ scaledScore m q a t b (start + 1))
    (hbound : 0 ≤ scaledScore m q a t b bound) :
    0 ≤ scaledScore m q a t b n := by
  rcases hn with rfl | hn
  · exact hstart
  · have ha : start + (n - start) = n := by ring
    have hb : start + (bound - start) = bound := by ring
    rw [← ha, scaledScore_expand]
    rw [← hb, scaledScore_expand] at hbound
    exact cubic_nonneg _ _ _ _ _ _ hstart (sub_nonneg.mpr hfirst) ht
      (by linarith) (by linarith) hbound

private def scoreLeft (m t b n : ℕ) : ℕ := n.choose 2 * (b + (n - m) * t)

private def scoreRight (m q a n : ℕ) : ℕ := (a + (n - m) * q) ^ 2

private theorem scaledScore_cast (m q a t b n : ℕ) (hmn : m ≤ n) :
    scaledScore m q a t b n =
      2 * ((scoreRight m q a n : ℝ) - (scoreLeft m t b n : ℝ)) := by
  unfold scaledScore scoreRight scoreLeft
  push_cast [Nat.cast_sub hmn]
  rw [Nat.cast_choose_two]
  ring

private theorem score_nonneg_between (m q a t b start bound n : ℕ)
    (hmstart : m ≤ start) (hstartn : start ≤ n) (hnb : n ≤ bound)
    (hstart : scoreLeft m t b start ≤ scoreRight m q a start)
    (hfirst : scoreRight m q a start + scoreLeft m t b (start + 1) ≤
      scoreRight m q a (start + 1) + scoreLeft m t b start)
    (hbound : scoreLeft m t b bound ≤ scoreRight m q a bound) :
    scoreLeft m t b n ≤ scoreRight m q a n := by
  have hn : (n : ℝ) = start ∨ (start : ℝ) + 1 ≤ n := by
    rcases eq_or_lt_of_le hstartn with heq | hlt
    · exact Or.inl (by exact_mod_cast heq.symm)
    · right
      exact_mod_cast (Nat.succ_le_of_lt hlt)
  have h := scaledScore_nonneg_between m q a t b start bound n (by positivity) hn
    (by exact_mod_cast hnb)
  rw [scaledScore_cast m q a t b start hmstart,
    ← Nat.cast_succ, scaledScore_cast m q a t b (start + 1) (by omega),
    scaledScore_cast m q a t b bound (by omega),
    scaledScore_cast m q a t b n (by omega)] at h
  have hs : (scoreLeft m t b start : ℝ) ≤ scoreRight m q a start := by exact_mod_cast hstart
  have hf : (scoreRight m q a start : ℝ) + scoreLeft m t b (start + 1) ≤
      (scoreRight m q a (start + 1) : ℝ) + scoreLeft m t b start := by
    exact_mod_cast hfirst
  have hb : (scoreLeft m t b bound : ℝ) ≤ scoreRight m q a bound := by exact_mod_cast hbound
  have hh := h (by linarith) (by linarith) (by linarith)
  have result : (scoreLeft m t b n : ℝ) ≤ scoreRight m q a n := by linarith
  exact_mod_cast result


end SubcubicScore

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
    let start := max 5 m
    decide (scoreHolds m start q a t b) &&
      decide (SubcubicScore.scoreRight m q a start + SubcubicScore.scoreLeft m t b (start + 1) ≤
        SubcubicScore.scoreRight m q a (start + 1) + SubcubicScore.scoreLeft m t b start) &&
      decide (scoreHolds m 34 q a t b)

private def representativeBound (m code : ℕ) : Prop :=
  ∀ n, max 5 m ≤ n → n < 35 →
    scoreHolds m n ((localResidues (decode m code) 1).card)
      ((localFamily (decode m code) 2).card) ((localResidues (decode m code) 2).card)
      ((localFamily (decode m code) 3).card)

private theorem checkedScore {m code profile : ℕ} (h : checkScore m code profile = true) :
    representativeBound m code := by
  simp only [checkScore, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    count_success, count_outside] at h
  rcases h with ⟨⟨⟨⟨hq, ha⟩, ht⟩, hb⟩, ⟨⟨hstart, hfirst⟩, hlast⟩⟩
  intro n hn hn'
  rw [hq, ha, ht, hb]
  exact SubcubicScore.score_nonneg_between _ _ _ _ _ _ _ _
    (le_max_right 5 m) hn (by omega) hstart hfirst hlast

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

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum
