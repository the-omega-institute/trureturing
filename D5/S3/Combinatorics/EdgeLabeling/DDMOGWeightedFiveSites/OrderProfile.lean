/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/OrderProfile
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/OrderProfile
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/OrderProfile.five_sites_order_profile; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/OrderProfile.check_residual_profiles
   digest: Exact five-site minima from ornament order eighteen onward. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.OrderProfile

/-! The five-site minimum in the original unshifted join of Definition 1.5
and Question 1.11 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites

open Finset AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments (Balanced group magnitudes edgeless_ddm)
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment unshiftedAttachment_iff)
open DDMOGWeightedTwoSites.AttachmentBalance (balances)
open DDMOGWeightedThreeSites.OrderBounds
  (active mem_active card_magnitudes highLabelEquiv inNeighbors outNeighbors
    weight_eq_neighbor_sums)
open DDMOGWeightedThreeSites.Threshold (pad pad_attachment)
open DDMOGWeightedThreeSites.Threshold.CoreData (label label_bijOn)
open private label_injective from D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
open private degree_saturation site_sizes from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcStructure
open private ActualLabel label_bounds site_bounds TriplePacking triple_packing_exists
  sum_minimum sum_Ico_offset ofArcs edgeCount_ofArcs
  TriplePacking.first TriplePacking.second TriplePacking.last TriplePacking.sign
  TriplePacking.magnitude TriplePacking.first_weight TriplePacking.second_weight
  TriplePacking.last_weight TriplePacking.ordered TriplePacking.add TriplePacking.cover from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.OrderProfile

private structure Triple where
  first : ℕ
  second : ℕ
  last : ℕ
  deriving DecidableEq

private def Triple.labels (t : Triple) : List ℕ := [t.last, t.first, t.second]

/-- The possible pair-side and singleton-side labels after allowing all slack in
the extremal sum inequality to occur at one endpoint. -/
private def pairPool (n k : ℕ) := List.range' (n + 1) (10 + (5 * k - (5 * n + 65)))
private def singletonPool (n k : ℕ) :=
  List.range' (n + k - 4 - (5 * k - (5 * n + 65))) (5 + (5 * k - (5 * n + 65)))

private def pairings : List ℕ → List ℕ → List (List Triple)
  | _, [] => [[]]
  | pairs, z :: rest => pairs.flatMap fun x =>
      let y := z - x
      if x < y && pairs.contains y then
        (pairings ((pairs.erase x).erase y) rest).map (Triple.mk x y z :: ·)
      else []

private theorem pairings_complete (first second : ℕ → ℕ) (zs pairs : List ℕ)
    (disjoint : (zs.flatMap fun z => [first z, second z]).Nodup)
    (ordered : ∀ z ∈ zs, first z < second z)
    (balance : ∀ z ∈ zs, first z + second z = z)
    (within : ∀ z ∈ zs, first z ∈ pairs ∧ second z ∈ pairs) :
    (zs.map fun z => Triple.mk (first z) (second z) z) ∈ pairings pairs zs := by
  induction zs generalizing pairs with
  | nil => simp [pairings]
  | cons z rest ih =>
    have hx := (within z (by simp)).1
    have hy := (within z (by simp)).2
    have hab := ordered z (by simp)
    have hy' : z - first z = second z := by have := balance z (by simp); omega
    have hd := List.nodup_append.mp (show ([first z, second z] ++
      rest.flatMap (fun y => [first y, second y])).Nodup from disjoint)
    simp only [pairings, List.map_cons, List.mem_flatMap]
    refine ⟨first z, hx, ?_⟩
    have hc : pairs.contains (second z) = true := List.contains_iff_mem.mpr hy
    simp only [hy', hab, hc, decide_true, Bool.and_self, ite_true, List.mem_map]
    refine ⟨_, ih _ hd.2.1 (fun y hy => ordered y (by simp [hy]))
      (fun y hy => balance y (by simp [hy])) ?_, rfl⟩
    intro y hym
    have hyMem := within y (by simp [hym])
    have outside (u : ℕ) (hu : u ∈ [first y, second y]) :
        first z ≠ u ∧ second z ≠ u := by
      have hm : u ∈ rest.flatMap fun z => [first z, second z] :=
        List.mem_flatMap.mpr ⟨y, hym, hu⟩
      exact ⟨hd.2.2 _ (by simp) _ hm, hd.2.2 _ (by simp) _ hm⟩
    obtain ⟨h₁, h₂⟩ := outside (first y) (by simp)
    obtain ⟨h₃, h₄⟩ := outside (second y) (by simp)
    exact ⟨(List.mem_erase_of_ne h₂.symm).mpr
        ((List.mem_erase_of_ne h₁.symm).mpr hyMem.1),
      (List.mem_erase_of_ne h₄.symm).mpr ((List.mem_erase_of_ne h₃.symm).mpr hyMem.2)⟩

/-- Choose the signs of the first entries and force the last from the required sum. -/
private def signedOrders (available : List ℕ) (total : ℤ) : ℕ → List (List ℤ)
  | 0 => if total = 0 then [[]] else []
  | 1 => if available.contains total.natAbs then [[total]] else []
  | count + 2 => available.flatMap fun (a : ℕ) =>
      [(a : ℤ), -(a : ℤ)].flatMap fun s =>
        (signedOrders (available.erase a) (total - s) (count + 1)).map (s :: ·)

private theorem signedOrders_complete (weights : List ℤ) (available : List ℕ)
    (distinct : (weights.map Int.natAbs).Nodup)
    (within : ∀ w ∈ weights, w.natAbs ∈ available) :
    weights ∈ signedOrders available weights.sum weights.length := by
  induction weights generalizing available with
  | nil => simp [signedOrders]
  | cons s rest ih =>
    cases rest with
    | nil => simpa [signedOrders] using within s (by simp)
    | cons w tail =>
      have hs := within s (by simp)
      have nd := List.nodup_cons.mp distinct
      have decision : s ∈ [(s.natAbs : ℤ), -(s.natAbs : ℤ)] := by
        obtain h | h := Int.natAbs_eq s
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h))
      simp only [List.length_cons, List.sum_cons, signedOrders, List.mem_flatMap]
      refine ⟨s.natAbs, hs, s, decision, List.mem_map.mpr ⟨w :: tail, ?_, rfl⟩⟩
      rw [add_sub_cancel_left]
      exact ih _ nd.2 fun t ht =>
        (List.mem_erase_of_ne (fun he : t.natAbs = s.natAbs =>
          nd.1 (he ▸ List.mem_map_of_mem ht))).mpr
          (within t (List.mem_cons_of_mem _ ht))

private def rowWeight (t : Triple) (s : ℤ) (a : ℕ) : ℤ :=
  if a == t.last then -s else if a == t.first || a == t.second then s else 0

-- Each actual label has one four-bit field. Code 0 denotes a missing label,
-- and code 8 + s denotes a present label of signed weight s.
private def encodeTriple (t : Triple) (s : ℤ) : ℕ :=
  let same := (8 + s).toNat
  let opposite := (8 - s).toNat
  (same <<< (4 * t.first)) ||| (same <<< (4 * t.second)) ||| (opposite <<< (4 * t.last))

private def pack : List (Triple × ℤ) → ℕ
  | [] => 0
  | (t, s) :: rest => encodeTriple t s ||| pack rest

private def weightCode (packed a : ℕ) : ℕ := (packed / 16 ^ a) % 16

private theorem weightCode_shiftRight (packed a : ℕ) :
    weightCode packed a = (packed >>> (4 * a)) % 16 := by
  rw [weightCode, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

private theorem weightCode_or (a b v : ℕ) :
    weightCode (a ||| b) v = weightCode a v ||| weightCode b v := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [weightCode_shiftRight, show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_or,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  cases decide (i < 4) <;> rfl

private theorem weightCode_shift (d a b : ℕ) (small : d < 16) :
    weightCode (d <<< (4 * a)) b = if a = b then d else 0 := by
  by_cases same : a = b
  · subst b
    rw [weightCode_shiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_div_cancel
      _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt small, ite_eq_left rfl]
  · rw [ite_eq_right same]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [weightCode_shiftRight, show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases hi : i < 4
    · simp only [hi, decide_true, Bool.true_and]
      rcases lt_or_gt_of_ne same with ab | ba
      · have h : 4 ≤ 4 * b + i - 4 * a := by omega
        have hd := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h)
        simp [Nat.testBit_lt_two_pow hd]
      · have h : ¬ 4 * a ≤ 4 * b + i := by omega
        simp [h]
    · simp [hi]

private theorem code_encode (t : Triple) (s : ℤ) (v : ℕ) (digits : -7 ≤ s ∧ s ≤ 7)
    (distinct : t.labels.Nodup) :
    weightCode (encodeTriple t s) v =
      if v ∈ t.labels then (8 + rowWeight t s v).toNat else 0 := by
  have pos : (8 + s).toNat < 16 := by omega
  have neg : (8 - s).toNat < 16 := by omega
  simp only [encodeTriple, weightCode_or, weightCode_shift _ _ _ pos,
    weightCode_shift _ _ _ neg]
  have nd : t.last ≠ t.first ∧ t.last ≠ t.second ∧ t.first ≠ t.second := by
    simpa [Triple.labels, and_assoc] using distinct
  simp only [rowWeight, Triple.labels, List.mem_cons, List.not_mem_nil, or_false,
    beq_iff_eq, Bool.or_eq_true]
  by_cases last : v = t.last
  · subst v
    simp [nd.1, nd.2.1, Ne.symm nd.1, Ne.symm nd.2.1, sub_eq_add_neg]
  · by_cases first : v = t.first
    · subst v
      simp [last, Ne.symm last, nd.2.2, Ne.symm nd.2.2]
    · by_cases second : v = t.second
      · subst v
        simp [last, first, Ne.symm last, Ne.symm first]
      · simp [last, first, second, Ne.symm last, Ne.symm first, Ne.symm second]

private theorem packed_zero {rows : List (Triple × ℤ)} {a : ℕ}
    (digits : ∀ r ∈ rows, (-7 ≤ r.2 ∧ r.2 ≤ 7) ∧ r.1.labels.Nodup)
    (miss : a ∉ rows.flatMap (fun r => r.1.labels)) : weightCode (pack rows) a = 0 := by
  induction rows with
  | nil => simp [pack, weightCode]
  | cons r rest ih =>
    rcases r with ⟨t, s⟩
    have hd := digits (t, s) (by simp)
    simp only [List.flatMap_cons, List.mem_append, not_or] at miss
    simp [pack, weightCode_or, code_encode _ _ _ hd.1 hd.2, miss.1,
      ih (fun r hr => digits r (List.mem_cons_of_mem _ hr)) miss.2]

private theorem packed_eq {rows : List (Triple × ℤ)} {a : ℕ} {w : ℤ}
    (digits : ∀ r ∈ rows, (-7 ≤ r.2 ∧ r.2 ≤ 7) ∧ r.1.labels.Nodup)
    (hit : a ∈ rows.flatMap (fun r => r.1.labels))
    (value : ∀ r ∈ rows, a ∈ r.1.labels → rowWeight r.1 r.2 a = w) :
    weightCode (pack rows) a = (8 + w).toNat := by
  induction rows with
  | nil => simp at hit
  | cons r rest ih =>
    rcases r with ⟨t, s⟩
    have hd := digits (t, s) (by simp)
    have ds : ∀ r ∈ rest, (-7 ≤ r.2 ∧ r.2 ≤ 7) ∧ r.1.labels.Nodup :=
      fun r hr => digits r (List.mem_cons_of_mem _ hr)
    have vs : ∀ r ∈ rest, a ∈ r.1.labels → rowWeight r.1 r.2 a = w :=
      fun r hr => value r (List.mem_cons_of_mem _ hr)
    simp only [pack, weightCode_or, code_encode _ _ _ hd.1 hd.2]
    by_cases h : a ∈ rest.flatMap (fun r => r.1.labels)
    · rw [ih ds h vs]
      by_cases hm : a ∈ t.labels
      · simp [hm, value (t, s) (by simp) hm]
      · simp [hm]
    · have hm : a ∈ t.labels := by simpa [h] using hit
      simp [hm, packed_zero ds h, value (t, s) (by simp) hm]

private def trace (packed : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, a, b =>
      let c := a + 8 - weightCode packed b
      c != a && c != b && weightCode packed c != 0 && trace packed fuel b c

private def traceAll (labels : List ℕ) (packed : ℕ) : Bool :=
  labels.all fun a => labels.any fun b => a != b && trace packed 12 a b

/-- Force the numeric weight table before using it at several trace positions. -/
private def checkTable (labels : List ℕ) : ℕ → Bool
  | 0 => traceAll labels 0
  | packed + 1 => traceAll labels (packed + 1)

private theorem checkTable_eq (labels : List ℕ) (packed : ℕ) :
    checkTable labels packed = traceAll labels packed := by
  cases packed <;> rfl

private def passes (triples : List Triple) (weights : List ℤ) : Bool :=
  checkTable (triples.reverse.flatMap Triple.labels) (pack (triples.zip weights))

private theorem zipRows (l : List ℕ) (t : ℕ → Triple) (s : ℕ → ℤ) :
    (l.map t).zip (l.map s) = l.map (fun z => (t z, s z)) := by
  induction l with
  | nil => rfl
  | cons z l ih => simp [ih]

private theorem passes_of_perm {X : Type} (p : Equiv.Perm X) (L : X → ℕ) (w : X → ℤ)
    (zs : List ℕ) (t : ℕ → Triple) (s : ℕ → ℤ)
    (inj : Function.Injective L) (bounded : ∀ x, -7 ≤ w x ∧ w x ≤ 7)
    (fixed : ∀ x, p x ≠ x) (digon : ∀ x, p (p x) ≠ x)
    (weight : ∀ x, w x = (L (p.symm x) : ℤ) - L (p x))
    (labels : ∀ a, a ∈ (zs.map t).flatMap Triple.labels ↔ ∃ x, L x = a)
    (digits : ∀ z ∈ zs, (-7 ≤ s z ∧ s z ≤ 7) ∧ (t z).labels.Nodup)
    (lookup : ∀ x z, z ∈ zs → L x ∈ (t z).labels → rowWeight (t z) (s z) (L x) = w x) :
    passes (zs.map t) (zs.map s) = true := by
  let packed := pack ((zs.map t).zip (zs.map s))
  have readWeight (x : X) : weightCode packed (L x) = (8 + w x).toNat := by
    dsimp only [packed]
    rw [zipRows]
    apply packed_eq
    · intro r hr
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
      exact digits z hz
    · simpa only [List.flatMap_map, Function.comp_def] using (labels (L x)).mpr ⟨x, rfl⟩
    · intro r hr hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
      exact lookup x z hz hx
  have walks (fuel : ℕ) (x : X) : trace packed fuel (L x) (L (p x)) = true := by
    induction fuel generalizing x with
    | zero => rfl
    | succ m ih =>
      have step := weight (p x)
      rw [p.symm_apply_apply] at step
      have hw := bounded (p x)
      have hw' := bounded (p (p x))
      have next : L x + 8 - (8 + w (p x)).toNat = L (p (p x)) := by omega
      have nonzero : (8 + w (p (p x))).toNat ≠ 0 := by omega
      have h₁ : L (p (p x)) ≠ L x := fun e => digon x (inj e)
      have h₂ : L (p (p x)) ≠ L (p x) := fun e => fixed (p x) (inj e)
      simp [trace, readWeight, next, h₁, h₂, nonzero, ih]
  rw [passes, checkTable_eq, traceAll]
  have mem (a : ℕ) : a ∈ (zs.map t).reverse.flatMap Triple.labels ↔ ∃ x, L x = a := by
    simpa only [List.mem_flatMap, List.mem_reverse] using labels a
  simp only [List.all_eq_true, List.any_eq_true, mem, Bool.and_eq_true, bne_iff_ne]
  rintro a ⟨x, rfl⟩
  exact ⟨L (p x), ⟨p x, rfl⟩, (fun e => fixed x (inj e.symm)), walks 12 x⟩

private def balancedPackings (n k : ℕ) : List (List Triple) :=
  let pairSets := ((pairPool n k).sublistsLen 10).filter (fun xs => xs.sum ≤ 5 * (n + k) - 10)
  let lastSets := ((singletonPool n k).sublistsLen 5).filter (fun xs => 10 * n + 55 ≤ xs.sum)
  pairSets.flatMap fun pairs => lastSets.flatMap fun zs =>
    if pairs.sum = zs.sum then pairings pairs zs else []

private def searchPacking (n : ℕ) (triples : List Triple) : Bool :=
  (signedOrders (List.range' 1 n) 0 5).any (passes triples)

private def searchProfile (n k : ℕ) : Bool := (balancedPackings n k).any (searchPacking n)

private theorem search_complete {n k : ℕ} {pairs zs : List ℕ} (first second : ℕ → ℕ)
    (sign : ℕ → ℤ)
    (hpairs : pairs ∈ (pairPool n k).sublistsLen 10)
    (hzs : zs ∈ (singletonPool n k).sublistsLen 5)
    (lo : 10 * n + 55 ≤ zs.sum) (hi : pairs.sum ≤ 5 * (n + k) - 10)
    (sameSum : pairs.sum = zs.sum)
    (disjoint : (zs.flatMap fun z => [first z, second z]).Nodup)
    (ordered : ∀ z ∈ zs, first z < second z)
    (balance : ∀ z ∈ zs, first z + second z = z)
    (within : ∀ z ∈ zs, first z ∈ pairs ∧ second z ∈ pairs)
    (signsDistinct : (zs.map fun z => (sign z).natAbs).Nodup)
    (signsWithin : ∀ z ∈ zs, (sign z).natAbs ∈ List.range' 1 n)
    (signSum : (zs.map sign).sum = 0)
    (passesRows : passes (zs.map fun z => Triple.mk (first z) (second z) z) (zs.map sign) =
      true) : searchProfile n k = true := by
  have signs := signedOrders_complete (zs.map sign) (List.range' 1 n)
    (by simpa only [List.map_map, Function.comp_def] using signsDistinct) (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
      exact signsWithin z hz)
  rw [signSum, List.length_map, (List.mem_sublistsLen.mp hzs).2] at signs
  apply List.any_eq_true.mpr
  refine ⟨_, ?_, List.any_eq_true.mpr ⟨_, signs, passesRows⟩⟩
  simp only [balancedPackings, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  refine ⟨pairs, ⟨hpairs, hi⟩, zs, ⟨hzs, lo⟩, ?_⟩
  simpa only [sameSum, ite_true] using pairings_complete first second zs pairs
    disjoint ordered balance within

-- A packing stores five triples, with five bits per actual label.
private def decodePacking (code : ℕ) : List Triple :=
  (List.range 5).map fun i =>
    let row := code / 32768 ^ i
    ⟨row % 32, (row / 32) % 32, (row / 1024) % 32⟩

private abbrev RejectedPacking (n : ℕ) :=
  {code : ℕ // searchPacking n (decodePacking code) = false}

private theorem reject_profile (n k : ℕ) (cases : List (RejectedPacking n))
    (coverage : balancedPackings n k = cases.map (fun c => decodePacking c.val)) :
    searchProfile n k = false := by
  rw [searchProfile, coverage]
  apply List.any_eq_false.mpr
  intro t ht
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
  simp [c.property]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
-- Each packing is checked by a separate kernel reduction.
private def packings_6_19 : List (RejectedPacking 6) :=
  [⟨0x65eac411762ecd4d5c7, by decide +kernel⟩, ⟨0x6609c35777a2cc555c7, by decide +kernel⟩,
    ⟨0x6609c395762ecf3d5a8, by decide +kernel⟩, ⟨0x65cbc3d3781ecc555a8, by decide +kernel⟩,
    ⟨0x65cbc41176aacf3d589, by decide +kernel⟩, ⟨0x65eac357781ece45589, by decide +kernel⟩,
    ⟨0x65acc4117726cf3d56a, by decide +kernel⟩, ⟨0x65acc3d3781ece4556a, by decide +kernel⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
-- Compare the decoded rows to the complete generator.
private theorem check_6_19 : searchProfile 6 19 = false :=
  reject_profile 6 19 packings_6_19 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
-- Each packing is checked by a separate kernel reduction.
private def packings_6_20 : List (RejectedPacking 6) :=
  [⟨0x6a0acc5186aeee4d9e7, by decide +kernel⟩, ⟨0x6a29cb978822ed559e7, by decide +kernel⟩,
    ⟨0x6a29cbd586aef03d9c8, by decide +kernel⟩, ⟨0x69ebcc13889eed559c8, by decide +kernel⟩,
    ⟨0x69ebcc51872af03d9a9, by decide +kernel⟩, ⟨0x6a0acb97889eef459a9, by decide +kernel⟩,
    ⟨0x6a48cc13872aec5d9e7, by decide +kernel⟩, ⟨0x6a0acc8f87a6ec5d9c8, by decide +kernel⟩,
    ⟨0x6a48cb9787a6f03d98a, by decide +kernel⟩, ⟨0x69ebcc8f8822ee4d98a, by decide +kernel⟩,
    ⟨0x6a29cbd58822ec5d5c7, by decide +kernel⟩, ⟨0x6a0acc5187a6ec5d5c7, by decide +kernel⟩,
    ⟨0x69ebcc51872af03d589, by decide +kernel⟩, ⟨0x6a0acb97889eef45589, by decide +kernel⟩,
    ⟨0x69cccc5187a6f03d56a, by decide +kernel⟩, ⟨0x69cccc13889eef4556a, by decide +kernel⟩,
    ⟨0x6a48cbd5889eec5d9a9, by decide +kernel⟩, ⟨0x6a29cc8f86aeef4598a, by decide +kernel⟩,
    ⟨0x6a67cbd58822ec5d9a9, by decide +kernel⟩, ⟨0x6a67cc1386aeef4598a, by decide +kernel⟩,
    ⟨0x6a0acc8f87a6ec5d5a8, by decide +kernel⟩, ⟨0x6a48cbd586aef03d589, by decide +kernel⟩,
    ⟨0x6a0acc8f86aeef45589, by decide +kernel⟩, ⟨0x69ebcc8f8822ed55589, by decide +kernel⟩,
    ⟨0x6a48cb5987a6f03d56a, by decide +kernel⟩, ⟨0x69ebcc13889ecc555a8, by decide +kernel⟩,
    ⟨0x6a0acc5186aecf3d589, by decide +kernel⟩, ⟨0x6a29cb598822cf3d56a, by decide +kernel⟩,
    ⟨0x6a29cbd58822ec5d1a7, by decide +kernel⟩, ⟨0x6a0acc5187a6ec5d1a7, by decide +kernel⟩,
    ⟨0x6a29cbd586aef03d188, by decide +kernel⟩, ⟨0x69ebcc13889eed55188, by decide +kernel⟩,
    ⟨0x6a0acb59889eef45169, by decide +kernel⟩, ⟨0x6a67cc51872aec5d9a9, by decide +kernel⟩,
    ⟨0x6a67cc5186aeee4d98a, by decide +kernel⟩, ⟨0x6a29cc8f872aec5d5a8, by decide +kernel⟩,
    ⟨0x6a48cb97889eed55589, by decide +kernel⟩, ⟨0x6a48cb59889eee4d56a, by decide +kernel⟩,
    ⟨0x6a67cc13872aec5d5a8, by decide +kernel⟩, ⟨0x6a67cb978822ed55589, by decide +kernel⟩,
    ⟨0x6a67cb598822ee4d56a, by decide +kernel⟩, ⟨0x6a48cc1386aecc555c7, by decide +kernel⟩,
    ⟨0x6a0acc8f86aece45589, by decide +kernel⟩, ⟨0x69cccc8f8822cd4d56a, by decide +kernel⟩,
    ⟨0x6a48cc13872aec5d1a7, by decide +kernel⟩, ⟨0x6a0acc8f86aeee4d188, by decide +kernel⟩,
    ⟨0x6a48cb59872af03d169, by decide +kernel⟩, ⟨0x69cccc8f8822ed55169, by decide +kernel⟩,
    ⟨0x6a0acc51762ecd4d5c7, by decide +kernel⟩, ⟨0x6a29cb97781ecc555a8, by decide +kernel⟩,
    ⟨0x6a29cb59781ece4556a, by decide +kernel⟩, ⟨0x69cccc51781ecd4d56a, by decide +kernel⟩,
    ⟨0x6a29cb978822cc551a7, by decide +kernel⟩, ⟨0x6a0acb97889ecd4d188, by decide +kernel⟩,
    ⟨0x6a0acb59889ece45169, by decide +kernel⟩, ⟨0x6a0acc5186aeee4cd87, by decide +kernel⟩,
    ⟨0x6a29cb978822ed54d87, by decide +kernel⟩, ⟨0x6a29cb59872af03cd68, by decide +kernel⟩,
    ⟨0x6a0acb59889eee4cd68, by decide +kernel⟩, ⟨0x69cccc13889eed54d68, by decide +kernel⟩,
    ⟨0x69cccc5186aef03cd49, by decide +kernel⟩, ⟨0x6a67cb9787a6cc555a8, by decide +kernel⟩,
    ⟨0x6a67cbd586aece45589, by decide +kernel⟩, ⟨0x6a67cb5987a6ce4556a, by decide +kernel⟩,
    ⟨0x6a67cbd586aeee4d188, by decide +kernel⟩, ⟨0x6a67cb9787a6ed55188, by decide +kernel⟩,
    ⟨0x6a67cb59872aef45169, by decide +kernel⟩, ⟨0x6a48cbd5762ecd4d5c7, by decide +kernel⟩,
    ⟨0x69ebcc8f7726cc555a8, by decide +kernel⟩, ⟨0x6a48cb9776aacf3d589, by decide +kernel⟩,
    ⟨0x69ebcc8f76aace45589, by decide +kernel⟩, ⟨0x6a48cb597726cf3d56a, by decide +kernel⟩,
    ⟨0x69cccc8f77a2cd4d56a, by decide +kernel⟩, ⟨0x6a48cb9787a6cc551a7, by decide +kernel⟩,
    ⟨0x69ebcc8f872acd4d188, by decide +kernel⟩, ⟨0x6a48cb59872acf3d169, by decide +kernel⟩,
    ⟨0x6a48cbd586aeee4cd87, by decide +kernel⟩, ⟨0x6a48cb9787a6ed54d87, by decide +kernel⟩,
    ⟨0x69cccc8f87a6ed54d68, by decide +kernel⟩, ⟨0x69cccc8f86aeef44d49, by decide +kernel⟩,
    ⟨0x6a29c35777a2cc555c7, by decide +kernel⟩, ⟨0x6a29c395762ecf3d5a8, by decide +kernel⟩,
    ⟨0x69ebc44f7726cc555a8, by decide +kernel⟩, ⟨0x69ebc44f76aace45589, by decide +kernel⟩,
    ⟨0x69ccc44f77a2cd4d56a, by decide +kernel⟩, ⟨0x6a29cbd5762ece451a7, by decide +kernel⟩,
    ⟨0x6a29cb9777a2cc551a7, by decide +kernel⟩, ⟨0x69ebcc517726cc551a7, by decide +kernel⟩,
    ⟨0x6a29cb9776aacf3d188, by decide +kernel⟩, ⟨0x69cccc5176aacf3d169, by decide +kernel⟩,
    ⟨0x69ebcc51872aac4d1a7, by decide +kernel⟩, ⟨0x69cccc5187a6ab551a7, by decide +kernel⟩,
    ⟨0x6a29cbd586aeae3d188, by decide +kernel⟩, ⟨0x69cccbd5889ead45169, by decide +kernel⟩,
    ⟨0x6a29cbd586aece44d87, by decide +kernel⟩, ⟨0x69ebcc51872acd4cd87, by decide +kernel⟩,
    ⟨0x6a29cb59872acf3cd68, by decide +kernel⟩, ⟨0x69cccbd5889ecd4cd68, by decide +kernel⟩,
    ⟨0x69cccc5186aecf3cd49, by decide +kernel⟩, ⟨0x69ebcb59889ece44d49, by decide +kernel⟩,
    ⟨0x6a29cb59872aef44967, by decide +kernel⟩, ⟨0x69cccc5187a6ed54967, by decide +kernel⟩,
    ⟨0x69ebcb59889eee4c948, by decide +kernel⟩, ⟨0x65eac411762ecd4d5c7, by decide +kernel⟩,
    ⟨0x6609c35777a2cc555c7, by decide +kernel⟩, ⟨0x6609c395762ecf3d5a8, by decide +kernel⟩,
    ⟨0x65cbc3d3781ecc555a8, by decide +kernel⟩, ⟨0x65cbc41176aacf3d589, by decide +kernel⟩,
    ⟨0x65eac357781ece45589, by decide +kernel⟩, ⟨0x65acc4117726cf3d56a, by decide +kernel⟩,
    ⟨0x65acc3d3781ece4556a, by decide +kernel⟩, ⟨0x6a0ac3d3762ece451a7, by decide +kernel⟩,
    ⟨0x69ebc4117726cc551a7, by decide +kernel⟩, ⟨0x6a0ac3577726cf3d188, by decide +kernel⟩,
    ⟨0x69ebc395781ecd4d188, by decide +kernel⟩, ⟨0x69ccc41176aacf3d169, by decide +kernel⟩,
    ⟨0x6a0acb9777a2ac4d1a7, by decide +kernel⟩, ⟨0x69cccc1377a2ab551a7, by decide +kernel⟩,
    ⟨0x69ebcc1376aaae3d188, by decide +kernel⟩, ⟨0x6a0acb5977a2ae3d169, by decide +kernel⟩,
    ⟨0x69cccbd5781ead45169, by decide +kernel⟩, ⟨0x69ebcc1376aace44d87, by decide +kernel⟩,
    ⟨0x6a0acb9777a2cd4cd87, by decide +kernel⟩, ⟨0x6a0acb597726cf3cd68, by decide +kernel⟩,
    ⟨0x69cccc1376aacf3cd68, by decide +kernel⟩, ⟨0x69cccbd5781ecd4cd68, by decide +kernel⟩,
    ⟨0x69ebcb59781ece44d49, by decide +kernel⟩, ⟨0x6a0acb9787a6ad44d87, by decide +kernel⟩,
    ⟨0x69ebcc13872aad44d87, by decide +kernel⟩, ⟨0x6a0acb5987a6ae3cd68, by decide +kernel⟩,
    ⟨0x69ebcb598822ae3cd49, by decide +kernel⟩, ⟨0x6a0acb5987a6ce44967, by decide +kernel⟩,
    ⟨0x69cccbd58822cd4c967, by decide +kernel⟩, ⟨0x69cccc1386aecf3c948, by decide +kernel⟩,
    ⟨0x69cccc1386aeef44547, by decide +kernel⟩, ⟨0x69ebcb598822ee4c547, by decide +kernel⟩,
    ⟨0x69ebcb59872af03c528, by decide +kernel⟩, ⟨0x69cccbd586aef03c528, by decide +kernel⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
-- Compare the decoded rows to the complete generator.
private theorem check_6_20 : searchProfile 6 20 = false :=
  reject_profile 6 20 packings_6_20 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
-- Each packing is checked by a separate kernel reduction.
private def packings_7_20 : List (RejectedPacking 7) :=
  [⟨0x6e0bd45396b30e55de8, by decide +kernel⟩, ⟨0x6e2ad39998270d5dde8, by decide +kernel⟩,
    ⟨0x6e2ad3d796b31045dc9, by decide +kernel⟩, ⟨0x6decd41598a30d5ddc9, by decide +kernel⟩,
    ⟨0x6decd453972f1045daa, by decide +kernel⟩, ⟨0x6e0bd39998a30f4ddaa, by decide +kernel⟩,
    ⟨0x6dcdd45397ab1045d8b, by decide +kernel⟩, ⟨0x6dcdd41598a30f4dd8b, by decide +kernel⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
-- Compare the decoded rows to the complete generator.
private theorem check_7_20 : searchProfile 7 20 = false :=
  reject_profile 7 20 packings_7_20 (by decide +kernel)

private theorem check_residual_profiles :
    searchProfile 6 19 = false ∧ searchProfile 6 20 = false ∧ searchProfile 7 20 = false :=
  ⟨check_6_19, check_6_20, check_7_20⟩

private theorem sort_mem_choices {A : Finset ℕ} {a b c : ℕ}
    (card : A.card = c) (subset : ∀ x ∈ A, x ∈ List.range' a b) :
    A.sort ∈ (List.range' a b).sublistsLen c := by
  apply List.mem_sublistsLen.mpr
  refine ⟨List.sublist_of_subperm_of_sortedLE
    (List.subperm_of_subset (A.sort_nodup _) (fun x hx => subset x (by simpa using hx)))
    (A.pairwise_sort _).sortedLE (List.sortedLE_range' _ _ _), by simpa using card⟩

private theorem sort_map_sum {M : Type} [AddCommMonoid M] (A : Finset ℕ) (f : ℕ → M) :
    (A.sort.map f).sum = ∑ a ∈ A, f a := by
  rw [← List.sum_toFinset f (A.sort_nodup _), Finset.sort_toFinset]

private theorem sum_lower {A : Finset ℕ} {l d : ℕ} (card : A.card = d)
    (lower : ∀ a ∈ A, l ≤ a) :
    d * l + d * (d - 1) / 2 ≤ ∑ a ∈ A, a := by
  simpa only [card, sum_Ico_offset] using (sum_minimum A l lower).1

private theorem remove_sum_lower {A : Finset ℕ} {l d a : ℕ}
    (card : A.card = d + 1) (lower : ∀ a ∈ A, l ≤ a) (ha : a ∈ A) :
    a + (d * l + d * (d - 1) / 2) ≤ ∑ a ∈ A, a := by
  have cut := sum_lower (A := A.erase a) (d := d) (by simp [card_erase_of_mem ha, card])
    (fun x hx => lower x (mem_of_mem_erase hx))
  rw [← add_sum_erase _ _ ha]
  exact Nat.add_le_add_left cut a

/-- Reflect the singleton labels to apply the same lower sum estimate to both sides. -/
private theorem packing_bounds {A B : Finset ℕ} {n k : ℕ}
    (cardA : A.card = 10) (cardB : B.card = 5)
    (lower : ∀ a ∈ A, n + 1 ≤ a) (upper : ∀ b ∈ B, b ≤ n + k)
    (sameSum : (∑ a ∈ A, a) = ∑ b ∈ B, b) :
    n + 13 ≤ k ∧ 10 * n + 55 ≤ (∑ b ∈ B, b) ∧ (∑ a ∈ A, a) ≤ 5 * (n + k) - 10 ∧
      (∀ a ∈ A, a ∈ pairPool n k) ∧ (∀ b ∈ B, b ∈ singletonPool n k) := by
  let cutoff := n + k + 1
  let reflect (b : ℕ) := cutoff - b
  let R := B.image reflect
  have complement (b : ℕ) (hb : b ∈ B) : reflect b + b = cutoff := by
    have := upper b hb
    dsimp [reflect, cutoff]
    omega
  have injective : Set.InjOn reflect B := fun b hb c hc eq => by
    have := complement b hb
    have := complement c hc
    omega
  have cardR : R.card = 5 := (card_image_of_injOn injective).trans cardB
  have rLower (x : ℕ) (hx : x ∈ R) : 1 ≤ x := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    have := complement b hb
    have := upper b hb
    dsimp [cutoff] at *
    omega
  have rs : (∑ x ∈ R, x) + (∑ b ∈ B, b) = 5 * cutoff := by
    rw [sum_image injective, ← sum_add_distrib]
    simp [sum_congr rfl complement, cardB]
  have loA := sum_lower cardA lower
  have loR := sum_lower cardR rLower
  norm_num [Nat.mul_add, cutoff] at loA loR rs
  have order : n + 13 ≤ k := by omega
  refine ⟨order, by omega, by omega, ?_, ?_⟩
  · intro a ha
    have bound := remove_sum_lower (d := 9) cardA lower ha
    norm_num [Nat.mul_add] at bound
    have := lower a ha
    rw [pairPool, List.mem_range'_1]
    omega
  · intro b hb
    have hR := mem_image_of_mem reflect hb
    have bound := remove_sum_lower (d := 4) cardR rLower hR
    norm_num at bound
    have := complement b hb
    have := upper b hb
    dsimp [cutoff] at *
    rw [singletonPool, List.mem_range'_1]
    omega

private theorem no_five_signed_sites_sum_zero {s : List ℤ}
    (distinct : (s.map Int.natAbs).Nodup) (len : s.length = 5)
    (small : ∀ a ∈ s, a.natAbs ∈ List.range' 1 5) (total : s.sum = 0) : False := by
  have same : (s.map Int.natAbs).Perm (List.range' 1 5) := by
    have sub := List.subperm_of_subset distinct (by
      intro a ha
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
      exact small w hw)
    exact sub.perm_of_length_le (by simp [len])
  have sumAbs : (s.map Int.natAbs).sum = 15 := same.sum_eq
  have even (xs : List ℤ) : (2 : ℤ) ∣ ((xs.map Int.natAbs).sum : ℤ) - xs.sum := by
    induction xs with
    | nil => simp
    | cons x tail ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      rw [show (↑x.natAbs + ↑(tail.map Int.natAbs).sum - (x + tail.sum) : ℤ) =
        (↑x.natAbs - x) + (↑(tail.map Int.natAbs).sum - tail.sum) by ring]
      apply dvd_add _ ih
      obtain h | h := Int.natAbs_eq x
      · rw [← h, sub_self]
        exact dvd_zero _
      · exact ⟨(x.natAbs : ℤ), by omega⟩
  have e := even s
  rw [sumAbs, total] at e
  norm_num at e


section Structure

variable {W : Type} [Fintype W]

private theorem active_successor {H : Digraph W} {h : W → ℤ} {n : ℕ}
    (oriented : Std.Asymm H.Adj) (high : ∀ x, (n : ℤ) < h x)
    (bounded : ∀ x, |weight H h x| ≤ (n : ℤ))
    (budget : edgeCount H ≤ (active (weight H h)).card) :
    let X := ↥(active (weight H h))
    ∃ p : Equiv.Perm X, (∀ x, p x ≠ x) ∧ (∀ x, p (p x) ≠ x) ∧
      ∀ x : X, weight H h x = h (p.symm x) - h (p x) := by
  classical
  obtain ⟨_, unique, ends⟩ := degree_saturation high bounded budget
  let X := ↥(active (weight H h))
  have nextExists (x : X) : ∃ y : X, H.Adj x y := by
    obtain ⟨y, hy, _⟩ := (unique x x.property).1
    exact ⟨⟨y, (ends hy).2⟩, hy⟩
  choose next arc using nextExists
  have injective : Function.Injective next := by
    intro x y eq
    have hy := arc y
    rw [← eq] at hy
    exact Subtype.ext ((unique (next x) (next x).property).2.unique (arc x) hy)
  let p : Equiv.Perm X := Equiv.ofBijective next (Finite.injective_iff_bijective.mp injective)
  have step (x : X) : H.Adj x (p x) := arc x
  refine ⟨p, ?_, ?_, ?_⟩
  · intro x eq
    have loop : H.Adj x x := by simpa only [eq] using step x
    exact oriented.asymm _ _ loop loop
  · intro x eq
    exact oriented.asymm _ _ (step x) (by simpa only [eq] using step (p x))
  · intro x
    have pred : H.Adj (p.symm x) x := by
      simpa only [p.apply_symm_apply] using step (p.symm x)
    have inc : inNeighbors H x = {(p.symm x).val} := by
      ext y
      simpa [inNeighbors] using
        (show H.Adj y x ↔ y = (p.symm x).val from
          ⟨fun hy => (unique x x.property).2.unique hy pred, fun eq => eq.symm ▸ pred⟩)
    have out : outNeighbors H x = {(p x).val} := by
      ext y
      simpa [outNeighbors] using
        (show H.Adj x y ↔ y = (p x).val from
          ⟨fun hy => (unique x x.property).1.unique hy (step x), fun eq => eq.symm ▸ step x⟩)
    rw [weight_eq_neighbor_sums H h, inc, out, sum_singleton, sum_singleton]

private theorem signed_total {w : W → ℤ} {n k : ℕ} {e : W ≃ Fin k}
    (P : TriplePacking n e w ((magnitudes w).erase 0))
    (zero : ∑ x : ↥(active w), w x = 0) :
    ∑ i, TriplePacking.sign P i = 0 := by
  classical
  let T := (magnitudes w).erase 0
  let L := ActualLabel n e
  have group_sum (i : T) : (∑ x ∈ group w i.val, w x) = TriplePacking.sign P i := by
    have cover : group w i.val =
        {TriplePacking.first P i, TriplePacking.second P i, TriplePacking.last P i} := by
      ext x
      simp [TriplePacking.cover P i x]
    have h₁ : L (TriplePacking.first P i) < L (TriplePacking.second P i) :=
      TriplePacking.ordered P i
    have h₂ : L (TriplePacking.second P i) < L (TriplePacking.last P i) := by
      have := (label_bounds (n := n) e (TriplePacking.first P i)).1
      have := TriplePacking.add P i
      dsimp [L] at *
      omega
    have h₁₂ : TriplePacking.first P i ≠ TriplePacking.second P i := fun eq => h₁.ne (congrArg L eq)
    have h₂₃ : TriplePacking.second P i ≠ TriplePacking.last P i := fun eq => h₂.ne (congrArg L eq)
    have h₁₃ : TriplePacking.first P i ≠ TriplePacking.last P i :=
      fun eq => (h₁.trans h₂).ne (congrArg L eq)
    rw [cover, sum_insert (by simp [h₁₂, h₁₃]), sum_insert (by simp [h₂₃]), sum_singleton,
      TriplePacking.first_weight P, TriplePacking.second_weight P, TriplePacking.last_weight P]
    omega
  have group_active (i : T) : (active w).filter (fun x => (w x).natAbs = i.val) =
      group w i.val := by
    ext x
    simp only [mem_filter, mem_active, group, mem_univ, true_and]
    exact ⟨And.right, fun hx => ⟨fun h => (mem_erase.mp i.property).1
      (by simpa [h] using hx.symm), hx⟩⟩
  have regroup := sum_fiberwise_of_maps_to (s := active w) (t := T)
    (g := fun x => (w x).natAbs)
    (fun x hx => mem_erase.mpr ⟨by simpa using (mem_active w x).mp hx,
      mem_image_of_mem _ (mem_univ x)⟩) w
  have sums : (∑ i : T, ∑ x ∈ group w i.val, w x) = 0 := by
    calc
      _ = ∑ a ∈ T, ∑ x ∈ group w a, w x := sum_coe_sort T (fun a => ∑ x ∈ group w a, w x)
      _ = ∑ x ∈ active w, w x := by
        rw [← regroup]
        exact sum_congr rfl fun a ha => congrArg (fun s => ∑ x ∈ s, w x) (group_active ⟨a, ha⟩).symm
      _ = 0 := by simpa only [sum_coe_sort] using zero
  simpa only [group_sum] using sums

set_option maxHeartbeats 600000 in
-- The same three image sets supply the cardinalities, balance sums and search inputs.
private theorem no_small_saturated_packing {w : W → ℤ} {n k : ℕ} {e : W ≃ Fin k}
    (P : TriplePacking n e w ((magnitudes w).erase 0))
    (sites : ((magnitudes w).erase 0).card = 5)
    (fit : ∀ x, (w x).natAbs ≤ n) (small : k ≤ 20)
    (p : Equiv.Perm ↥(active w)) (fixed : ∀ x, p x ≠ x) (digon : ∀ x, p (p x) ≠ x)
    (weight : ∀ x : ↥(active w), w x = (ActualLabel n e (p.symm x) : ℤ) - ActualLabel n e (p x)) :
    False := by
  classical
  let T := (magnitudes w).erase 0
  let L := ActualLabel n e
  have linj : Function.Injective L := label_injective n e
  have sameSite {i j : T} {v : W} (hi : v ∈ group w i.val) (hj : v ∈ group w j.val) : i = j :=
    Subtype.ext ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have mf (i : T) := (TriplePacking.cover P i (TriplePacking.first P i)).mpr (Or.inl rfl)
  have ms (i : T) := (TriplePacking.cover P i (TriplePacking.second P i)).mpr (Or.inr (Or.inl rfl))
  have ml (i : T) := (TriplePacking.cover P i (TriplePacking.last P i)).mpr (Or.inr (Or.inr rfl))
  let pair : T ⊕ T → W := Sum.elim (TriplePacking.first P) (TriplePacking.second P)
  have pinj : Function.Injective (L ∘ pair) := by
    intro i j eq
    have h := linj eq
    rcases i with i | i <;> rcases j with j | j <;> simp only [pair, Sum.elim_inl,
      Sum.elim_inr] at h
    · exact congrArg Sum.inl (sameSite (mf i) (h ▸ mf j))
    · have ij := sameSite (mf i) (h ▸ ms j)
      exact ((TriplePacking.ordered P i).ne
        (congrArg L (h.trans (congrArg (TriplePacking.second P) ij.symm)))).elim
    · have ij := sameSite (ms i) (h ▸ mf j)
      exact ((TriplePacking.ordered P i).ne'
        (congrArg L (h.trans (congrArg (TriplePacking.first P) ij.symm)))).elim
    · exact congrArg Sum.inr (sameSite (ms i) (h ▸ ms j))
  have linjLast : Function.Injective (L ∘ (TriplePacking.last P)) := fun i j eq =>
    sameSite (ml i) (linj eq ▸ ml j)
  let A := univ.image (L ∘ pair)
  let B := univ.image (L ∘ (TriplePacking.last P))
  have cardA : A.card = 10 := by simp [A, T, card_image_of_injective _ pinj, sites]
  have cardB : B.card = 5 := by simp [B, card_image_of_injective _ linjLast, sites]
  have lower : ∀ a ∈ A, n + 1 ≤ a := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact (label_bounds e (pair i)).1
  have upper : ∀ b ∈ B, b ≤ n + k := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    exact (label_bounds e (TriplePacking.last P i)).2
  have sameSum : (∑ a ∈ A, a) = ∑ b ∈ B, b := by
    rw [sum_image pinj.injOn, sum_image linjLast.injOn, Fintype.sum_sum_type]
    change (∑ i : T, L (TriplePacking.first P i)) + (∑ i : T, L (TriplePacking.second P i)) =
      ∑ i : T, L (TriplePacking.last P i)
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => TriplePacking.add P i
  obtain ⟨order, lo, hi, pairBound, lastBound⟩ := packing_bounds cardA cardB lower upper sameSum
  have rangeOfSite (i : T) : i.val ∈ Icc 1 n := by
    apply mem_Icc.mpr
    exact site_bounds fit i.property
  have baseSize : 5 ≤ n := by
    have count := card_le_card (show T ⊆ Icc 1 n from fun i hi => rangeOfSite ⟨i, hi⟩)
    simpa [T, sites, Nat.card_Icc] using count
  have hT : T.Nonempty := card_pos.mp (sites.symm ▸ (by decide : 0 < 5))
  have : Nonempty T := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  let iOf := Function.invFun (L ∘ (TriplePacking.last P))
  have lastOf (b : ℕ) (hb : b ∈ B) : L (TriplePacking.last P (iOf b)) = b := by
    exact Function.invFun_eq (f := L ∘ (TriplePacking.last P)) (by
      simpa only [B, mem_image, mem_univ, true_and] using hb)
  have inv (i : T) : iOf (L (TriplePacking.last P i)) = i := Function.leftInverse_invFun linjLast i
  let first (b : ℕ) := L (TriplePacking.first P (iOf b))
  let second (b : ℕ) := L (TriplePacking.second P (iOf b))
  let sign (b : ℕ) := TriplePacking.sign P (iOf b)
  let zs := B.sort
  have bz {b : ℕ} (hb : b ∈ zs) : b ∈ B := by simpa [zs] using hb
  have signsDistinct : (zs.map fun z => (sign z).natAbs).Nodup := by
    apply List.Nodup.map_on _ (B.sort_nodup _)
    intro a ha b hb eq
    have same : iOf a = iOf b := by
      apply Subtype.ext
      simpa only [sign, (TriplePacking.magnitude P)] using eq
    rw [← lastOf a (bz ha), ← lastOf b (bz hb), same]
  have signsWithin (z : ℕ) (_ : z ∈ zs) : (sign z).natAbs ∈ List.range' 1 n := by
    have hz := mem_Icc.mp (rangeOfSite (iOf z))
    simp only [sign, (TriplePacking.magnitude P), List.mem_range'_1]
    omega
  have currentTotal : (∑ x : ↥(active w), w x) = 0 := by
    simp only [weight, sum_sub_distrib]
    rw [Equiv.sum_comp p.symm (fun x : ↥(active w) => (L x : ℤ)),
      Equiv.sum_comp p (fun x : ↥(active w) => (L x : ℤ)), sub_self]
  have signSum : (zs.map sign).sum = 0 := by
    rw [sort_map_sum, sum_image linjLast.injOn]
    simpa [Function.comp_def, sign, inv] using signed_total P currentTotal
  have baseStrict : 6 ≤ n := by
    by_contra! smallBase
    have eq : n = 5 := by omega
    apply no_five_signed_sites_sum_zero (s := zs.map sign)
    · simpa only [List.map_map, Function.comp_def] using signsDistinct
    · simp [zs, cardB]
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
      simpa only [eq] using signsWithin z hz
    · exact signSum
  have nBound : n ≤ 7 := by omega
  let t (z : ℕ) := Triple.mk (first z) (second z) z
  have passRows : passes (zs.map t) (zs.map sign) = true := by
    let L' (x : ↥(active w)) := L x
    have labels (a : ℕ) : a ∈ (zs.map t).flatMap Triple.labels ↔
        ∃ x : ↥(active w), L' x = a := by
      simp only [List.mem_flatMap, List.mem_map, exists_exists_and_eq_and, t, Triple.labels,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · have groupActive {i : T} {x : W} (hx : x ∈ group w i.val) : x ∈ active w :=
          (mem_active w x).mpr fun h => (mem_erase.mp i.property).1
            (by simpa [h] using (mem_filter.mp hx).2.symm)
        rintro ⟨z, hz, he | he | he⟩
        · exact ⟨⟨TriplePacking.last P (iOf z), groupActive (ml (iOf z))⟩,
            (lastOf z (bz hz)).trans he.symm⟩
        · exact ⟨⟨TriplePacking.first P (iOf z), groupActive (mf (iOf z))⟩, he.symm⟩
        · exact ⟨⟨TriplePacking.second P (iOf z), groupActive (ms (iOf z))⟩, he.symm⟩
      · rintro ⟨x, rfl⟩
        let i : T := ⟨(w x).natAbs, mem_erase.mpr ⟨by simpa using (mem_active w x).mp x.property,
          mem_image_of_mem _ (mem_univ x.val)⟩⟩
        have iz : L (TriplePacking.last P i) ∈ zs := by simp [zs, B]
        refine ⟨L (TriplePacking.last P i), iz, ?_⟩
        have hc := (TriplePacking.cover P i x).mp (mem_filter.mpr ⟨mem_univ _, rfl⟩)
        simp only [first, second, inv]
        exact hc.elim (fun eq => Or.inr (Or.inl (congrArg L eq))) (fun h =>
          h.elim (fun eq => Or.inr (Or.inr (congrArg L eq))) (fun eq => Or.inl (congrArg L eq)))
    apply passes_of_perm p L' (fun x => w x) zs t sign
      (fun _ _ h => Subtype.ext (linj h)) (fun x => by have := fit x.val; omega)
      fixed digon weight labels
    · intro z hz
      have hs := mem_Icc.mp (rangeOfSite (iOf z))
      have abs : (sign z).natAbs = (iOf z).val := TriplePacking.magnitude P _
      have hl : 0 < first z :=
        (Nat.succ_pos n).trans_le (label_bounds (n := n) e (TriplePacking.first P (iOf z))).1
      have hlt : first z < second z := TriplePacking.ordered P _
      have hadd : first z + second z = z := (TriplePacking.add P _).trans (lastOf z (bz hz))
      exact ⟨by omega, by simp [t, Triple.labels, show z ≠ first z by omega,
        show z ≠ second z by omega, hlt.ne]⟩
    · intro x z hz hx
      have lastEq := lastOf z (bz hz)
      dsimp [t, rowWeight]
      simp only [beq_iff_eq, Bool.or_eq_true]
      split
      · rename_i eq
        have hx' : x.val = TriplePacking.last P (iOf z) := linj (eq.trans lastEq.symm)
        change -sign z = w x
        rw [show w x = w (TriplePacking.last P (iOf z)) from congrArg w hx',
          TriplePacking.last_weight P]
      · split
        · rename_i eq
          rcases eq with eq | eq
          · exact ((congrArg w (linj eq)).trans (TriplePacking.first_weight P _)).symm
          · exact ((congrArg w (linj eq)).trans (TriplePacking.second_weight P _)).symm
        · rename_i noLast noPair
          simp only [t, Triple.labels, List.mem_cons, List.not_mem_nil, or_false] at hx
          exact (hx.elim noLast noPair).elim
  have accepted : searchProfile n k = true := by
    apply search_complete first second sign (sort_mem_choices cardA pairBound)
      (sort_mem_choices cardB lastBound) _ _ _ _ _ _ _ signsDistinct signsWithin signSum passRows
    · simpa only [List.map_id] using le_trans lo (sort_map_sum B id).ge
    · simpa only [List.map_id] using le_trans (sort_map_sum A id).le hi
    · simpa only [List.map_id] using
        (sort_map_sum A id).trans (sameSum.trans (sort_map_sum B id).symm)
    · apply List.nodup_flatMap.mpr
      refine ⟨fun z _ => by simpa [first, second] using (TriplePacking.ordered P (iOf z)).ne, ?_⟩
      refine (List.pairwise_iff_getElem.mpr fun i j hi hj ij => ?_)
      let a := zs[i]
      let b := zs[j]
      have ha : a ∈ zs := List.getElem_mem hi
      have hb : b ∈ zs := List.getElem_mem hj
      have hab : a ≠ b := List.pairwise_iff_getElem.mp (B.sort_nodup _) i j hi hj ij
      change List.Disjoint [first a, second a] [first b, second b]
      rw [List.disjoint_left]
      intro v hv hv'
      have iaNe : iOf a ≠ iOf b := fun eq => hab
        ((lastOf a (bz ha)).symm.trans (eq ▸ lastOf b (bz hb)))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hv'
      rcases hv with hv | hv <;> rcases hv' with hv' | hv'
      · exact iaNe (Sum.inl.inj (pinj (hv.symm.trans hv')))
      · have impossible := pinj (a₁ := Sum.inl (iOf a))
          (a₂ := Sum.inr (iOf b)) (hv.symm.trans hv')
        cases impossible
      · have impossible := pinj (a₁ := Sum.inr (iOf a))
          (a₂ := Sum.inl (iOf b)) (hv.symm.trans hv')
        cases impossible
      · exact iaNe (Sum.inr.inj (pinj (hv.symm.trans hv')))
    · exact fun z _ => TriplePacking.ordered P (iOf z)
    · exact fun z hz => (TriplePacking.add P (iOf z)).trans (lastOf z (bz hz))
    · intro z _
      have f : first z ∈ A := mem_image_of_mem (L ∘ pair) (mem_univ (Sum.inl (iOf z)))
      have s : second z ∈ A := mem_image_of_mem (L ∘ pair) (mem_univ (Sum.inr (iOf z)))
      exact ⟨by simpa only [mem_sort] using f, by simpa only [mem_sort] using s⟩
  have profiles : (n = 6 ∧ k = 19) ∨ (n = 6 ∧ k = 20) ∨ (n = 7 ∧ k = 20) := by omega
  obtain ⟨c₁, c₂, c₃⟩ := check_residual_profiles
  rcases profiles with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [c₁] at accepted
    cases accepted
  · rw [c₂] at accepted
    cases accepted
  · rw [c₃] at accepted
    cases accepted

private theorem sixteen_le_of_small_order {V : Type} [Fintype V] {G : Digraph V} {g : V → ℤ}
    {H : Digraph W} {h : W → ℤ} (hg : IsDDMLabeling G g)
    (ha : UnshiftedAttachment 5 G g H h) (small : Fintype.card W ≤ 20) :
    16 ≤ edgeCount H := by
  classical
  by_contra! short
  let n := Fintype.card V
  let w := weight H h
  obtain ⟨labels, _, oriented, admissible, balance, sites⟩ := (unshiftedAttachment_iff hg).mp ha
  obtain ⟨e, he⟩ := highLabelEquiv rfl labels
  obtain ⟨bal, fit⟩ := balances hg admissible balance e he
  have high (x : W) : (n : ℤ) < h x := by
    have := (labels.mapsTo (Set.mem_univ x)).1
    omega
  have bounded (x : W) : |w x| ≤ (n : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast fit x
  have hsites : ((magnitudes w).erase 0).card = 5 := (card_magnitudes w).trans sites
  obtain ⟨many, exactSize⟩ := site_sizes e bal hsites
  have budget : edgeCount H ≤ (active w).card := by
    change 3 * 5 ≤ (active w).card at many
    omega
  obtain ⟨p, fixed, digon, recurrence⟩ := active_successor oriented high bounded budget
  have saturated : (active w).card = edgeCount H := (degree_saturation high bounded budget).1
  have exactActive : (active w).card ≤ 3 * 5 := by omega
  obtain ⟨P⟩ := triple_packing_exists bal subset_rfl (exactSize exactActive)
  apply no_small_saturated_packing P hsites fit small p fixed digon
  intro x
  simpa only [← he] using recurrence x

end Structure


private def baseLabel {n : ℕ} (v : Fin n) : ℤ := (v.val : ℤ) + 1

private def arcWeight {k : ℕ} (n : ℕ) (arcs : Finset (Fin k × Fin k)) (x : Fin k) : ℤ :=
  (∑ y, if (y, x) ∈ arcs then label n y else 0) -
    (∑ y, if (x, y) ∈ arcs then label n y else 0)

private theorem seed_attachment {n k : ℕ} {arcs : Finset (Fin k × Fin k)}
    (oriented : ∀ u v : Fin k, (u, v) ∈ arcs → (v, u) ∈ arcs → False)
    (bounded : ∀ x, arcWeight n arcs x = 0 ∨ ∃ v : Fin n, |arcWeight n arcs x| = baseLabel v)
    (balance : ∀ v : Fin n,
      (∑ x, if arcWeight n arcs x = baseLabel v then label n x else 0) =
        ∑ x, if arcWeight n arcs x = -baseLabel v then label n x else 0)
    (sites : ((univ.image fun x => |arcWeight n arcs x|).erase 0).card = 5) :
    UnshiftedAttachment 5 ⊥ (@baseLabel n) (ofArcs arcs) (label n) := by
  have weight_eq (x : Fin k) : weight (ofArcs arcs) (label n) x = arcWeight n arcs x := by
    unfold weight arcWeight
    simp only [Set.mem_ofPred_eq, ofArcs]
    congr 1 <;> apply sum_congr rfl <;> intro y _ <;> exact ite_cond_congr rfl
  refine (unshiftedAttachment_iff (edgeless_ddm n)).mpr
    ⟨by simpa using label_bijOn n k, asymm_def.mpr (by simp), ⟨oriented⟩, ?_, ?_, ?_⟩
  · simpa only [weight_eq, baseLabel] using bounded
  · intro v
    simp only [weight_eq]
    convert balance v using 1 <;>
      apply sum_congr rfl <;> intro x _ <;> exact ite_cond_congr rfl
  · simpa only [weight_eq] using sites

/-- Actual labels are the indices plus six. -/
private def arcs18 : Finset (Fin 18 × Fin 18) :=
  {(0, 9), (1, 4), (1, 8), (2, 5), (3, 16), (4, 6), (5, 7), (6, 0), (7, 8), (8, 15),
    (9, 2), (13, 14), (14, 17), (15, 3), (16, 1), (17, 13)}

/-- Actual labels are the indices plus seven. -/
private def arcs21 : Finset (Fin 21 × Fin 21) :=
  {(0, 19), (1, 17), (2, 13), (3, 18), (4, 12), (6, 9), (7, 20), (8, 6), (9, 4), (12, 8),
    (13, 1), (17, 7), (18, 0), (19, 2), (20, 3)}

/-- The universal five-site bound is fifteen arcs and improves to sixteen
through ornament order twenty. The bound is sharp at every order from
eighteen onward, with both ranges attained over edgeless bases. -/
theorem five_sites_order_profile :
    (∀ {V W : Type} [Fintype V] [Fintype W] {G : Digraph V} {g : V → ℤ}
      {H : Digraph W} {h : W → ℤ}, IsDDMLabeling G g → UnshiftedAttachment 5 G g H h →
      15 ≤ edgeCount H ∧ (Fintype.card W ≤ 20 → 16 ≤ edgeCount H)) ∧
    (∀ k : ℕ, 18 ≤ k → ∃ n : ℕ, ∃ H : Digraph (Fin k),
      IsDDMLabeling (⊥ : Digraph (Fin n)) (fun v => (v.val : ℤ) + 1) ∧
      UnshiftedAttachment 5 (⊥ : Digraph (Fin n)) (fun v => (v.val : ℤ) + 1)
        H (label n) ∧
      (k ≤ 20 → edgeCount H = 16) ∧ (21 ≤ k → edgeCount H = 15)) := by
  refine ⟨fun hg ha => ⟨DDMOGWeightedThreeSites.Scaled.scaled_site_counts.1 hg ha,
    sixteen_le_of_small_order hg ha⟩, ?_⟩
  intro k hk
  by_cases small : k ≤ 20
  · have seed : UnshiftedAttachment 5 ⊥ (@baseLabel 5) (ofArcs arcs18) (label 5) :=
      seed_attachment (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    obtain ⟨ha, hc⟩ := pad_attachment (edgeless_ddm 5) seed hk
    refine ⟨5, pad (ofArcs arcs18) (Fin.castLEEmb hk), edgeless_ddm 5,
      by simpa [Fintype.card_fin] using ha, fun _ => ?_, fun h => (by omega : False).elim⟩
    rw [hc, edgeCount_ofArcs]
    decide +kernel
  · have h21 : 21 ≤ k := by omega
    have seed : UnshiftedAttachment 5 ⊥ (@baseLabel 6) (ofArcs arcs21) (label 6) :=
      seed_attachment (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    obtain ⟨ha, hc⟩ := pad_attachment (edgeless_ddm 6) seed h21
    refine ⟨6, pad (ofArcs arcs21) (Fin.castLEEmb h21), edgeless_ddm 6,
      by simpa [Fintype.card_fin] using ha, fun h => (small h).elim, fun _ => ?_⟩
    rw [hc, edgeCount_ofArcs]
    decide +kernel

#print axioms five_sites_order_profile

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites
