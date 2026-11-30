/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase27CapacityLift
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-case27-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The receiver and chosen-word exclusions bound the available blue support. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27WordCapacity

/-! The Case 27 capacity bound applied to exact chosen supports of the two colours. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27WordCapacity

open Finset
open BalancedCriticalSpectrum (Q flip)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions exterior_even)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec cubeBitVec_xor_single)
open Q9FourteenPureCandidate (Candidate)
open Q9ThirteenCase27Factors (blueSupport mixed blue_chosen_mask)
open Q9ThirteenCase27LeafProfiles (axialProfile diagonalProfile)
open Q9ThirteenCase43LeafCounts (Pair)
open Q9IsotropicHuang (parity)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9SharedContactCNF (Word)
open Q9FourteenCounterCounts (chosenWords bankWords)
open Q9ChosenBankTransport (chosenSupport lift transverse mem_chosenSupport_iff)
open Q9TransverseEdgeProfile (bank mem_bank)
open private lift_transverse from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private mem_chosenWords from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenCounterCounts
open private parity_filter_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges
open private axes chosenDisplacements mark markFrom testBit_blocked testBit_mark bankWord bankWord_decode
  bankWord_reconstruct no_chosen_contact dist_xor axial_delta from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenRankOneCapacity
open private chosenBits blueMasks mixedMasks from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27WordCapacity
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

private theorem mark_membership (L : List Word) (bits : Nat) (w : Word) :
    (L.foldl mark bits).testBit w.toNat = true ↔
      bits.testBit w.toNat = true ∨ w ∈ L := by
  induction L generalizing bits with
  | nil => simp
  | cons v L ih =>
    simp only [List.foldl_cons, ih, testBit_mark, List.mem_cons]
    tauto

private theorem chosenBits_iff (xs : List Pair) (w : Word) :
    (chosenBits xs).testBit w.toNat = true ↔ w ∈ chosenRed xs := by
  unfold chosenBits
  simpa using mark_membership (chosenRed xs) 0 w

private def axisWord (i : Fin 9) : Word := BitVec.ofNat 9 (2 ^ i.val)

private theorem axes_eq : axes = List.ofFn axisWord := by decide +kernel

private theorem flip_word (v : Word) (i : Fin 9) :
    cubeBitVec 9 (v ^^^ axisWord i) = flip (cubeBitVec 9 v) i := by
  exact cubeBitVec_xor_single v i

open Classical in
private theorem oppositeZero_mem {R B : Finset (Q 9)} (h : Candidate R B) (xs : List Pair)
    (hR : ∀ w : Word, w ∈ chosenRed xs ↔ cubeBitVec 9 w ∈ R ∧ parity (cubeBitVec 9 w) = false)
    {v : Word} (hv : v ∈ oppositeZero xs) : cubeBitVec 9 v ∈ R := by
  have hcount := (List.mem_filter.mp hv).2
  have hodd : (axes.countP fun d => (chosenBits xs).testBit (v ^^^ d).toNat) % 2 = 1 :=
    beq_iff_eq.mp hcount
  have hvpar : parity (cubeBitVec 9 v) = true := by
    by_contra! hh
    have he : parity (cubeBitVec 9 v) = false := Bool.eq_false_of_not_eq_true hh
    have hz : (axes.countP fun d => (chosenBits xs).testBit (v ^^^ d).toNat) = 0 := by
      apply List.countP_eq_zero.mpr
      intro d hd
      rw [axes_eq, List.mem_ofFn] at hd
      obtain ⟨i, rfl⟩ := hd
      intro hm
      have hp := ((hR _).mp ((chosenBits_iff xs _).mp hm)).2
      simp [flip_word, parity_flip, he] at hp
    omega
  have hchosen (i : Fin 9) :
      (chosenBits xs).testBit (v ^^^ axisWord i).toNat = true ↔
        flip (cubeBitVec 9 v) i ∈ R := by
    rw [chosenBits_iff, hR, flip_word, parity_flip, hvpar]
    simp
  have heq : (axes.countP fun d => (chosenBits xs).testBit (v ^^^ d).toNat) =
      (directions R (cubeBitVec 9 v)).card := by
    rw [axes_eq, directions, card_eq_sum_ones, sum_filter]
    simp only [List.ofFn_succ, List.ofFn_zero, List.countP_cons, List.countP_nil,
      Fin.sum_univ_succ, Fin.sum_univ_zero, hchosen]
    ac_rfl
  rw [heq] at hodd
  by_contra hn
  obtain ⟨k, hk⟩ := exterior_even R h.regularR h.balancedR _ hn
  omega

private def forbidden (xs : List Pair) : Nat :=
  (oppositeZero xs).foldl (markFrom (axes.drop 5))
    ((chosenRed xs).foldl (markFrom chosenDisplacements) 0)

open Classical in
private theorem no_forbidden {R B : Finset (Q 9)} (h : Candidate R B) (xs : List Pair)
    (hR : ∀ w : Word, w ∈ chosenRed xs ↔ cubeBitVec 9 w ∈ R ∧ parity (cubeBitVec 9 w) = false)
    {w : Word} (hw : cubeBitVec 9 w ∈ B) :
    (forbidden xs).testBit w.toNat = false := by
  by_contra hn
  have ht := Bool.eq_true_of_not_eq_false hn
  unfold forbidden at ht
  rw [testBit_blocked, testBit_blocked] at ht
  rcases ht with (hz | ⟨v, hv, d, hd, he⟩) | ⟨v, hv, d, hd, he⟩
  · simp at hz
  · obtain ⟨hvR, hvp⟩ := (hR _).mp hv
    exact no_chosen_contact h hvR hd hvp (he ▸ hw)
  · have hs := h.sep _ (oppositeZero_mem h xs hR hv) _ hw
    rw [he, dist_xor, axial_delta d (List.mem_of_mem_drop hd)] at hs
    omega

open Classical in
theorem blue_word_clear_with {R B : Finset (Q 9)} (h : Candidate R B) (xs : List Pair)
    (blue mixed : List Nat)
    (hR : ∀ w : Word, w ∈ chosenRed xs ↔ cubeBitVec 9 w ∈ R ∧ parity (cubeBitVec 9 w) = false)
    (hB : ∀ p : Mask, cubeMask p ∈ chosenSupport B false → blue.contains p.val = true)
    (hsmall : ∀ q ∈ mixed, q < 16)
    (hline : ∀ (p q : Mask), p.val ∈ mixed → q.val ∈ mixed → ∀ u : Q 5,
      lift u (cubeMask p) ∈ bank B transverse false (cubeMask p) →
      lift u (cubeMask q) ∈ bank B transverse false (cubeMask q))
    {w : Word} (hw : cubeBitVec 9 w ∈ B) (hpar : parity (cubeBitVec 9 w) = false) :
    w ∈ availableBlueWith blue mixed xs := by
  let p : Mask := ⟨w.toNat / 32, (bankWord_reconstruct w).2⟩
  let u := BitVec.ofNat 5 w.toNat
  have hword : bankWord p.val u = w := (bankWord_reconstruct w).1
  have hw' : lift (cubeBitVec 5 u) (cubeMask p) ∈ B := by
    rw [← (bankWord_decode p u).1, hword]
    exact hw
  have hp' : parity (lift (cubeBitVec 5 u) (cubeMask p)) = false := by
    rw [← (bankWord_decode p u).1, hword]
    exact hpar
  have hpblue := hB p (mem_chosenSupport_iff.mpr ⟨_, hw', hp'⟩)
  have hclear := no_forbidden h xs hR hw
  have hcommon : (!mixed.contains p.val ||
      mixed.all fun q => !(forbidden xs).testBit (32 * q + w.toNat % 32)) = true := by
    by_cases hm : mixed.contains p.val = true
    · rw [hm, Bool.not_true, Bool.false_or]
      apply List.all_eq_true.mpr
      intro q hq
      let q' : Mask := ⟨q, hsmall q hq⟩
      have hpM : p.val ∈ mixed := List.contains_iff_mem.mp hm
      have hqmem := (mem_bank.mp (hline p q' hpM hq (cubeBitVec 5 u)
        (mem_bank.mpr ⟨hw', hp', lift_transverse _ _⟩))).1
      rw [← (bankWord_decode q' u).1] at hqmem
      have hn := no_forbidden h xs hR hqmem
      have hnat : (bankWord q' u).toNat = 32 * q + w.toNat % 32 := by
        simp [bankWord, q', u, BitVec.toNat_ofNat]
        have := hsmall q hq
        omega
      rw [hnat] at hn
      simp [hn]
    · have hn := Bool.eq_false_of_not_eq_true hm
      simp only [hn, Bool.not_false, Bool.true_or]
  apply List.mem_filter.mpr
  refine ⟨(mem_chosenWords w).mpr hpar, ?_⟩
  change (blue.contains p.val && !(forbidden xs).testBit w.toNat &&
    (!mixed.contains p.val ||
      mixed.all fun q => !(forbidden xs).testBit (32 * q + w.toNat % 32))) = true
  rw [hpblue, hclear, hcommon]
  rfl

open Classical in
/-- The axial case is too small in red, and the diagonal case has too little room
for both colours. -/
theorem excludes_encoded_profiles_with {R B : Finset (Q 9)} (h : Candidate R B) (xs : List Pair)
    (blue mixed : List Nat)
    (hR : ∀ w : Word, w ∈ chosenRed xs ↔ cubeBitVec 9 w ∈ R ∧ parity (cubeBitVec 9 w) = false)
    (hB : ∀ p : Mask, cubeMask p ∈ chosenSupport B false → blue.contains p.val = true)
    (hsmall : ∀ q ∈ mixed, q < 16)
    (hline : ∀ (p q : Mask), p.val ∈ mixed → q.val ∈ mixed → ∀ u : Q 5,
      lift u (cubeMask p) ∈ bank B transverse false (cubeMask p) →
      lift u (cubeMask q) ∈ bank B transverse false (cubeMask q))
    (hcap : (xs : Multiset Pair) = diagonalProfile →
      (chosenRed xs).length + (availableBlueWith blue mixed xs).length ≤ 127)
    (hprofile : (xs : Multiset Pair) = axialProfile ∨ (xs : Multiset Pair) = diagonalProfile) :
    False := by
  let re := R.filter (fun x => parity x = false)
  let be := B.filter (fun x => parity x = false)
  have hr : re ⊆ (chosenRed xs).toFinset.map (cubeBitVec 9).toEmbedding := by
    intro x hx
    obtain ⟨w, rfl⟩ := (cubeBitVec 9).surjective x
    exact mem_map.mpr ⟨w, List.mem_toFinset.mpr ((hR w).mpr (mem_filter.mp hx)), rfl⟩
  have hb : be ⊆ (availableBlueWith blue mixed xs).toFinset.map (cubeBitVec 9).toEmbedding := by
    intro x hx
    obtain ⟨w, rfl⟩ := (cubeBitVec 9).surjective x
    obtain ⟨hw, hp⟩ := mem_filter.mp hx
    exact mem_map.mpr ⟨w, List.mem_toFinset.mpr (blue_word_clear_with h xs blue mixed hR hB hsmall hline hw hp), rfl⟩
  have hrl := card_le_card hr
  have hbl := card_le_card hb
  rw [card_map] at hrl hbl
  have hrl' := hrl.trans (Multiset.toFinset_card_le (chosenRed xs : Multiset Word))
  have hbl' := hbl.trans (Multiset.toFinset_card_le (availableBlueWith blue mixed xs : Multiset Word))
  change re.card ≤ (chosenRed xs).length at hrl'
  change be.card ≤ (availableBlueWith blue mixed xs).length at hbl'
  have hrc : 2 * re.card = R.card := parity_filter_card R false h.regularR
  have hbc : 2 * be.card = B.card := parity_filter_card B false h.regularB
  have htotal := h.total
  rcases hprofile with ha | hd
  · have hsmall := h.largeR
    have hsize := axial_card ha
    omega
  · have hs := hcap hd
    omega

open Classical in
/-- The common blue calculation in the original Case 27 layout. -/
theorem excludes_encoded_profiles {R B : Finset (Q 9)} (h : Candidate R B) (xs : List Pair)
    (hR : ∀ w : Word, w ∈ chosenRed xs ↔ cubeBitVec 9 w ∈ R ∧ parity (cubeBitVec 9 w) = false)
    (hB : chosenSupport B false = blueSupport.map cubeMask.toEmbedding)
    (hprofile : (xs : Multiset Pair) = axialProfile ∨ (xs : Multiset Pair) = diagonalProfile) :
    False := by
  refine excludes_encoded_profiles_with h xs blueMasks mixedMasks hR ?_ (by decide) ?_
    diagonal_capacity hprofile
  · intro p hp
    rw [hB] at hp
    have hp' : p ∈ blueSupport := by simpa using hp
    exact (by decide +kernel : ∀ r : Mask, r ∈ blueSupport → blueMasks.contains r.val = true) p hp'
  · obtain ⟨f, _, hf⟩ := blue_chosen_mask h.regularB h.balancedB hB
    intro p q hp hq u hu
    have hm : ∀ r : Mask, r.val ∈ mixedMasks → r ∈ mixed := by decide +kernel
    exact (hf q (hm q hq) u).mpr ((hf p (hm p hp) u).mp hu)

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27WordCapacity
