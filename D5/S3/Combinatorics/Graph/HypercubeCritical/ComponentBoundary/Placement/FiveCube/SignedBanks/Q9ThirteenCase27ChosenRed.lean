/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase27ChosenRed
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-case27-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two signed free fields give an exact word enumeration of the chosen red layer. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27WordCapacity
import Mathlib.Data.List.GetD

/-! The Case 27 word list encodes exactly the even red vertices. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27WordCapacity

open scoped BigOperators
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open BalancedCriticalSpectrum (Q IsSwitching)
open Q9ChosenBankTransport (lift)
open Q9IsotropicHuang (parity)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ModThreeTransverseCompression (freeAction freeTwist)
open Q9FiveCubeStarSupport (center leaf freeAction_center freeAction_pair freeAction_zero_off_rows)
open Q9SharedContactCNF (Word)
open Q9ThirteenCase27Factors (redMode)
open Q9ThirteenCase43Factors (chosenField)
open Q9ThirteenCase43LeafCounts (Pair)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private star_twist_support chosen_iff profile pairs from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43LeafIncidence
open private bankWord inBank bankWord_decode bankWord_reconstruct mem_bankWord from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenRankOneCapacity
open private indices leafWord pairWord mode oddFree evenFree from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27WordCapacity
open private pairWord_comm from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FiveCubeStarSupport

local notation "𝔽₃" => ZMod 3

private theorem leaf_encoding : ∀ i : Fin 5,
    cubeBitVec 5 (leafWord i) = leaf i ∧ (leafWord i).cpop.toNat % 2 = 0 := by
  decide +kernel

private theorem center_encoding :
    cubeBitVec 5 (31 : BitVec 5) = center ∧ (31 : BitVec 5).cpop.toNat % 2 = 1 := by
  decide +kernel

private theorem pair_encoding : ∀ i j : Fin 5, i < j →
    cubeBitVec 5 (pairWord i j) = Q9FiveCubeStarSupport.pairWord (i, j) ∧
      (pairWord i j).cpop.toNat % 2 = 1 := by
  decide +kernel

private theorem mask_encoding : ∀ p : Mask,
    ((BitVec.ofNat 4 p.val).cpop.toNat % 2 == 1) = cubeParity (cubeMask p) ∧
      (BitVec.ofNat 4 p.val).cpop.toNat % 2 = (if cubeParity (cubeMask p) then 1 else 0) := by
  decide +kernel

private theorem mem_chosenRed_bank (xs : List Pair) (p : Mask) (u : BitVec 5) :
    bankWord p.val u ∈ chosenRed xs ↔
      u ∈ (if (BitVec.ofNat 4 p.val).cpop.toNat % 2 == 1 then oddFree xs p else evenFree xs p) := by
  let support (q : Mask) :=
    if (BitVec.ofNat 4 q.val).cpop.toNat % 2 == 1 then oddFree xs q else evenFree xs q
  change bankWord p.val u ∈ (List.finRange 16).flatMap (fun q => inBank q.val (support q)) ↔
    u ∈ support p
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨hpq, hu⟩ := (mem_bankWord p q.val q.isLt (support q) u).mp hq
    have he : p = q := Fin.ext hpq
    simpa only [he] using hu
  · intro hu
    exact ⟨p, (mem_bankWord p p.val p.isLt (support p) u).mpr ⟨rfl, hu⟩⟩

private theorem mem_evenFree_iff {xs : List Pair} {p : Mask} {u : BitVec 5} :
    u ∈ evenFree xs p ↔ ∃ i : Fin 5, u = leafWord i ∧ mode xs p i ≠ 0 := by
  simp only [evenFree, List.mem_map, List.mem_filter, decide_eq_true_eq, indices,
    List.mem_finRange, true_and]
  exact ⟨fun ⟨i, hi, hu⟩ => ⟨i, hu.symm, hi⟩, fun ⟨i, hu, hi⟩ => ⟨i, hi, hu.symm⟩⟩

private theorem mem_oddFree_iff {xs : List Pair} {p : Mask} {u : BitVec 5} :
    u ∈ oddFree xs p ↔
      (u = 31 ∧ (indices.map (mode xs p)).sum ≠ 0) ∨
        ∃ i j : Fin 5, i < j ∧ u = pairWord i j ∧ mode xs p i ≠ mode xs p j := by
  have hcenter : u ∈ (if (indices.map (mode xs p)).sum ≠ 0 then [31] else []) ↔
      u = 31 ∧ (indices.map (mode xs p)).sum ≠ 0 := by
    by_cases h : (indices.map (mode xs p)).sum ≠ 0 <;> simp [h]
  rw [oddFree, List.mem_append, hcenter]
  apply or_congr Iff.rfl
  simp only [List.mem_flatMap, List.mem_filterMap, indices, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, h⟩
    by_cases hij : i < j ∧ mode xs p i ≠ mode xs p j
    · rw [if_pos hij, Option.some.injEq] at h
      exact ⟨i, j, hij.1, h.symm, hij.2⟩
    · simp [hij] at h
  · rintro ⟨i, j, hij, hu, hne⟩
    exact ⟨i, j, by rw [if_pos (And.intro hij hne), hu]⟩

private theorem mem_evenFree_field {xs : List Pair} {p : Mask} {f : Q 5 → 𝔽₃}
    (hf : ∀ v, (∀ i, v ≠ leaf i) → f v = 0)
    (hlabel : ∀ i, mode xs p i = f (leaf i)) (u : BitVec 5) :
    u ∈ evenFree xs p ↔ u.cpop.toNat % 2 = 0 ∧ f (cubeBitVec 5 u) ≠ 0 := by
  rw [mem_evenFree_iff]
  constructor
  · rintro ⟨i, rfl, hi⟩
    exact ⟨(leaf_encoding i).2, by simpa only [(leaf_encoding i).1, hlabel i] using hi⟩
  · rintro ⟨_, hn⟩
    by_cases hu : ∃ i, cubeBitVec 5 u = leaf i
    · obtain ⟨i, hu⟩ := hu
      have he : u = leafWord i := (cubeBitVec 5).injective (hu.trans (leaf_encoding i).1.symm)
      exact ⟨i, he, by rwa [hlabel i, ← hu]⟩
    · exact (hn (hf _ (fun i hi => hu ⟨i, hi⟩))).elim

private theorem mem_oddFree_field {xs : List Pair} {p : Mask} {f : Q 5 → 𝔽₃}
    (hf : ∀ v, (∀ i, v ≠ leaf i) → f v = 0)
    (hlabel : ∀ i, mode xs p i = f (leaf i)) (u : BitVec 5) :
    u ∈ oddFree xs p ↔ u.cpop.toNat % 2 = 1 ∧ freeAction f (cubeBitVec 5 u) ≠ 0 := by
  rw [mem_oddFree_iff]
  have hsum : (indices.map (mode xs p)).sum = ∑ i : Fin 5, f (leaf i) := by
    rw [indices, ← List.ofFn_eq_map, List.sum_ofFn]
    exact Finset.sum_congr rfl (fun i _ => hlabel i)
  have hpair (i j : Fin 5) (hij : i < j) :
      freeAction f (Q9FiveCubeStarSupport.pairWord (i, j)) ≠ 0 ↔
        mode xs p i ≠ mode xs p j := by
    rw [freeAction_pair hf hij, hlabel i, hlabel j]
    exact not_congr (sub_eq_zero.trans eq_comm)
  constructor
  · rintro (⟨rfl, hn⟩ | ⟨i, j, hij, rfl, hn⟩)
    · refine ⟨center_encoding.2, ?_⟩
      rwa [center_encoding.1, freeAction_center f, ← hsum]
    · rw [(pair_encoding i j hij).1]
      exact ⟨(pair_encoding i j hij).2, (hpair i j hij).mpr hn⟩
  · rintro ⟨_, hn⟩
    by_cases hc : cubeBitVec 5 u = center
    · left
      refine ⟨(cubeBitVec 5).injective (hc.trans center_encoding.1.symm), ?_⟩
      rwa [hsum, ← freeAction_center f, ← hc]
    · right
      have hrow (i j : Fin 5) (hij : i < j)
          (hu : cubeBitVec 5 u = Q9FiveCubeStarSupport.pairWord (i, j)) :
          ∃ i j : Fin 5, i < j ∧ u = pairWord i j ∧ mode xs p i ≠ mode xs p j :=
        ⟨i, j, hij, (cubeBitVec 5).injective (hu.trans (pair_encoding i j hij).1.symm),
          (hpair i j hij).mp (by rwa [← hu])⟩
      by_contra hnone
      apply hn (freeAction_zero_off_rows hf hc ?_)
      intro i j hij hu
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hnone (hrow i j hlt hu)
      · exact hnone (hrow j i hgt (hu.trans (pairWord_comm i j)))

open Classical in
/-- The two Case 27 star modes enumerate all and only the chosen red words. -/
theorem mem_chosenRed_iff {R : Finset (Q 9)} {σ : Q 9 → ℝ} (hs : IsSwitching R σ)
    (x y : Q 5 → 𝔽₃)
    (hx : ∀ v, (∀ i, v ≠ leaf i) → x v = 0)
    (hy : ∀ v, (∀ i, v ≠ leaf i) → y v = 0)
    (hmode : ∀ p : Mask, chosenField R σ (cubeMask p) =
      if cubeParity (cubeMask p) then freeTwist (fun v => redMode (x v) (y v) p)
      else fun v => redMode (x v) (y v) p)
    (w : Word) :
    w ∈ chosenRed (List.ofFn (pairs x y)) ↔
      cubeBitVec 9 w ∈ R ∧ parity (cubeBitVec 9 w) = false := by
  let xs := List.ofFn (pairs x y)
  let p : Mask := ⟨w.toNat / 32, (bankWord_reconstruct w).2⟩
  let u := BitVec.ofNat 5 w.toNat
  let f : Q 5 → 𝔽₃ := fun v => redMode (x v) (y v) p
  have hw : bankWord p.val u = w := (bankWord_reconstruct w).1
  have hf (v : Q 5) (hv : ∀ i, v ≠ leaf i) : f v = 0 := by
    change redMode (x v) (y v) p = 0
    rw [hx v hv, hy v hv]
    exact (show ∀ q : Mask, redMode 0 0 q = 0 by decide +kernel) p
  have hlen : xs.length = 5 := (profile x y).property
  have hlabel (i : Fin 5) : mode xs p i = f (leaf i) := by
    have hi : i.val < xs.length := hlen.symm ▸ i.isLt
    rw [mode, List.getD_eq_getElem _ _ hi]
    simp only [xs, List.getElem_ofFn, pairs, f]
  have hchosen :
      (lift (cubeBitVec 5 u) (cubeMask p) ∈ R ∧
        parity (lift (cubeBitVec 5 u) (cubeMask p)) = false) ↔
      parity (lift (cubeBitVec 5 u) (cubeMask p)) = false ∧
        chosenField R σ (cubeMask p) (cubeBitVec 5 u) ≠ 0 :=
    ⟨fun ⟨hm, hp⟩ => ⟨hp, (chosen_iff hs hp).mp hm⟩,
      fun ⟨hp, hn⟩ => ⟨(chosen_iff hs hp).mpr hn, hp⟩⟩
  have hparity : parity (lift (cubeBitVec 5 u) (cubeMask p)) = false ↔
      u.cpop.toNat % 2 = (BitVec.ofNat 4 p.val).cpop.toNat % 2 := by
    rw [← (bankWord_decode p u).1]
    exact (bankWord_decode p u).2.2.2
  change w ∈ chosenRed xs ↔ _
  rw [← hw, mem_chosenRed_bank, (bankWord_decode p u).1, hchosen, hparity,
    (mask_encoding p).1, (mask_encoding p).2, hmode p]
  change u ∈ (if cubeParity (cubeMask p) then oddFree xs p else evenFree xs p) ↔
    u.cpop.toNat % 2 = (if cubeParity (cubeMask p) then 1 else 0) ∧
      (if cubeParity (cubeMask p) then freeTwist f else f) (cubeBitVec 5 u) ≠ 0
  by_cases hp : cubeParity (cubeMask p) = true
  · simpa only [if_pos hp, star_twist_support hf (cubeBitVec 5 u)] using
      (mem_oddFree_field hf hlabel u)
  · simpa only [if_neg hp] using (mem_evenFree_field hf hlabel u)

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27WordCapacity
