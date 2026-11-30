/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9SmallChosenSupport
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Directional edge counts and cubicity require at least five chosen transverse banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9GeometricNumericalBridge

/-! A cubic colour with positive, equal direction counts occupies at least five chosen banks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SmallChosenSupport

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)

/-- The transverse words with a nonempty chosen bank. -/
def chosenSupport (chosen : Mask → ℕ) : Finset Mask :=
  univ.filter (fun p => 0 < chosen p)

private def xorMask (z p : Mask) : Mask := Fin.ofNat 16 (z.val ^^^ p.val)

private theorem xorMask_val (z p : Mask) : (xorMask z p).val = z.val ^^^ p.val :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 4) z.isLt p.isLt)

private theorem flip_val (p : Mask) (i : Fin 4) : (maskFlip p i).val = p.val ^^^ (2 ^ i.val) :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 4) p.isLt (Nat.pow_lt_pow_right (by decide) i.isLt))

private theorem xorMask_twice (z p : Mask) : xorMask z (xorMask z p) = p := by
  apply Fin.ext
  rw [xorMask_val, xorMask_val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private def translateMask (z : Mask) : Mask ≃ Mask :=
  ⟨xorMask z, xorMask z, xorMask_twice z, xorMask_twice z⟩

private theorem translateMask_zero (z : Mask) : translateMask z z = 0 := by
  apply Fin.ext
  change (xorMask z z).val = 0
  rw [xorMask_val, Nat.xor_self]

private theorem translateMask_flip (z p : Mask) (i : Fin 4) :
    translateMask z (maskFlip p i) = maskFlip (translateMask z p) i := by
  apply Fin.ext
  change (xorMask z (maskFlip p i)).val = (maskFlip (xorMask z p) i).val
  rw [xorMask_val, flip_val, flip_val, xorMask_val, Nat.xor_assoc]

private theorem translateSupport (chosen : Mask → ℕ) (z : Mask) :
    chosenSupport (chosen ∘ translateMask z) =
      (chosenSupport chosen).map (translateMask z).toEmbedding := by
  ext p
  simp only [chosenSupport, mem_filter, mem_univ, true_and, Function.comp_apply, mem_map_equiv]
  rfl

private theorem flip_twice (p : Mask) (i : Fin 4) : maskFlip (maskFlip p i) i = p := by
  apply Fin.ext
  rw [flip_val, flip_val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private def incomingAxes (S : Finset Mask) (q : Mask) : Finset (Fin 4) :=
  univ.filter (fun i => maskFlip q i ∈ S)

/-- A positive edge must start in the chosen support. Its target must either be in
the support or have at least three chosen neighbours. -/
private def sources (S : Finset Mask) (i : Fin 4) : List Mask :=
  (List.finRange 16).filter fun p =>
    decide (p ∈ S ∧ (maskFlip p i ∈ S ∨ 3 ≤ (incomingAxes S (maskFlip p i)).card))

private def singletonSources (S : Finset Mask) : Finset Mask :=
  ((List.finRange 4).filterMap fun i =>
    match sources S i with
    | [p] => some p
    | _ => none).toFinset

/-- Two outside targets with three chosen neighbours each, each forced by a direction
with a single possible source. A common incoming direction then receives both weights. -/
private def forcesTwoTargets (S : Finset Mask) (i j : Fin 4) : Bool :=
  match sources S i, sources S j with
  | [p], [r] =>
    let q := maskFlip p i
    let s := maskFlip r j
    decide (q ≠ s ∧ q ∉ S ∧ s ∉ S ∧
      (incomingAxes S q).card = 3 ∧ (incomingAxes S s).card = 3 ∧
      (incomingAxes S q ∩ incomingAxes S s).Nonempty)
  | _, _ => false

private def supportCases (S : Finset Mask) : Prop :=
  (∃ i, sources S i = []) ∨
  (4 ≤ S.card ∧ 3 ≤ (singletonSources S).card) ∨
  ∃ i j, forcesTwoTargets S i j = true

private def checkSupport (S : Finset Mask) : Bool :=
  (List.finRange 4).any (fun i => (sources S i).isEmpty) ||
  decide (4 ≤ S.card ∧ 3 ≤ (singletonSources S).card) ||
  (List.finRange 4).any (fun i => (List.finRange 4).any (forcesTwoTargets S i))

private theorem supportCases_of_check (S : Finset Mask) (h : checkSupport S = true) :
    supportCases S := by
  simpa [checkSupport, supportCases, Bool.or_eq_true, List.any_eq_true,
    List.mem_finRange, List.isEmpty_iff, or_assoc] using h

private def nonzeroMasks : List Mask := (List.finRange 16).filter (· != 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
/-- Translate a chosen vertex to zero and check the at most three other words.
The single-source case covers both the three-spoke support with a pendant edge
and the four-spoke support. The two-target case covers the remaining support. -/
private theorem supportCases_checked (n : Fin 4) :
    (nonzeroMasks.sublistsLen n.val).all (fun l => checkSupport (insert 0 l.toFinset)) = true := by
  fin_cases n <;> decide +kernel

private theorem supportCases_of_small (S : Finset Mask) (h0 : 0 ∈ S) (hS : S.card ≤ 4) :
    supportCases S := by
  let T := S.erase 0
  have hcard : T.card < 4 := by
    dsimp [T]
    rw [card_erase_of_mem h0]
    omega
  have hnonzero : nonzeroMasks.toFinset = (univ : Finset Mask).erase 0 := by
    ext p
    simp [nonzeroMasks]
  have hnodup : nonzeroMasks.Nodup := by decide +kernel
  have hval : (nonzeroMasks : Multiset Mask) = ((univ : Finset Mask).erase 0).val :=
    congrArg Finset.val ((List.toFinset_eq hnodup).trans hnonzero)
  have hmem : T.val ∈ Multiset.powersetCard T.card (nonzeroMasks : Multiset Mask) := by
    rw [hval, Multiset.mem_powersetCard]
    refine ⟨Finset.val_le_iff.mpr ?_, rfl⟩
    intro p hp
    exact mem_erase.mpr ⟨(mem_erase.mp hp).1, mem_univ _⟩
  rw [Multiset.powersetCard_coe, Multiset.mem_coe] at hmem
  obtain ⟨l, hl, he⟩ := List.mem_map.mp hmem
  have hT : l.toFinset = T := by
    change (l : Multiset Mask).toFinset = T
    rw [he, val_toFinset]
  have hchecked := List.all_eq_true.mp (supportCases_checked ⟨T.card, hcard⟩) _ hl
  rw [hT, insert_erase h0] at hchecked
  exact supportCases_of_check S hchecked

private structure Feasible (d : ℕ) (chosen opposite : Mask → ℕ)
    (edge : Mask → Fin 4 → ℕ) : Prop where
  chosen_total : (∑ p, chosen p) = 3 * d
  direction_total : ∀ i, (∑ p, edge p i) = d
  source : ∀ p i, edge p i ≤ chosen p
  target : ∀ p i, edge p i ≤ opposite (maskFlip p i)
  balance : ∀ p, (∑ i, edge p i) + 3 * opposite p =
    (∑ i, edge (maskFlip p i) i) + 3 * chosen p

variable {d : ℕ} {chosen opposite : Mask → ℕ} {edge : Mask → Fin 4 → ℕ}

private theorem Feasible.translate (h : Feasible d chosen opposite edge) (z : Mask) :
    Feasible d (chosen ∘ translateMask z) (opposite ∘ translateMask z)
      (edge ∘ translateMask z) where
  chosen_total := (Equiv.sum_comp (translateMask z) chosen).trans h.chosen_total
  direction_total i := (Equiv.sum_comp (translateMask z) (fun p => edge p i)).trans
    (h.direction_total i)
  source p i := h.source _ i
  target p i := by
    simpa only [Function.comp_apply, translateMask_flip] using h.target (translateMask z p) i
  balance p := by
    simpa only [Function.comp_apply, translateMask_flip] using h.balance (translateMask z p)

private theorem Feasible.outside_incoming (h : Feasible d chosen opposite edge)
    {q : Mask} (hq : q ∉ chosenSupport chosen) :
    (∑ i ∈ incomingAxes (chosenSupport chosen) q, edge (maskFlip q i) i) =
      3 * opposite q := by
  have hzero (p : Mask) (hp : p ∉ chosenSupport chosen) : chosen p = 0 := by
    simpa [chosenSupport, Nat.pos_iff_ne_zero] using hp
  have hout : (∑ i, edge q i) = 0 :=
    sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero ((h.source q i).trans (hzero q hq).le))
  calc
    _ = ∑ i, edge (maskFlip q i) i := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have hp : maskFlip q i ∉ chosenSupport chosen := by simpa [incomingAxes] using hi
      exact Nat.eq_zero_of_le_zero ((h.source _ i).trans (hzero _ hp).le)
    _ = 3 * opposite q := by simpa [hout, hzero q hq, eq_comm] using h.balance q

private theorem Feasible.incoming_le (h : Feasible d chosen opposite edge) (q : Mask)
    (i : Fin 4) : edge (maskFlip q i) i ≤ opposite q := by
  simpa only [flip_twice] using h.target (maskFlip q i) i

private theorem Feasible.mem_sources (h : Feasible d chosen opposite edge) {p : Mask}
    {i : Fin 4} (he : 0 < edge p i) : p ∈ sources (chosenSupport chosen) i := by
  simp only [sources, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  refine ⟨by simpa [chosenSupport] using he.trans_le (h.source p i), ?_⟩
  let q := maskFlip p i
  change q ∈ chosenSupport chosen ∨ 3 ≤ (incomingAxes (chosenSupport chosen) q).card
  by_cases hq : q ∈ chosenSupport chosen
  · exact Or.inl hq
  · refine Or.inr ?_
    have hk : 0 < opposite q := he.trans_le (h.target p i)
    have hsum := h.outside_incoming hq
    have hle : (∑ j ∈ incomingAxes (chosenSupport chosen) q, edge (maskFlip q j) j) ≤
        ∑ _j ∈ incomingAxes (chosenSupport chosen) q, opposite q :=
      sum_le_sum (fun j _ => h.incoming_le q j)
    rw [hsum, sum_const, nsmul_eq_mul] at hle
    by_contra! hcount
    have htwo : (incomingAxes (chosenSupport chosen) q).card * opposite q ≤
        2 * opposite q := Nat.mul_le_mul_right _ (by omega)
    have hbad : 3 * opposite q ≤ 2 * opposite q := hle.trans htwo
    omega

private theorem Feasible.edge_eq_direction (h : Feasible d chosen opposite edge)
    {p : Mask} {i : Fin 4} (hs : sources (chosenSupport chosen) i = [p]) : edge p i = d := by
  rw [← h.direction_total i, sum_eq_single p]
  · intro x _ hx
    by_contra! hne
    have hm := h.mem_sources (Nat.pos_of_ne_zero hne)
    rw [hs, List.mem_singleton] at hm
    exact hx hm
  · simp

private theorem Feasible.saturates (h : Feasible d chosen opposite edge) {q : Mask}
    (hq : q ∉ chosenSupport chosen) (hc : (incomingAxes (chosenSupport chosen) q).card = 3)
    {i : Fin 4} (hi : i ∈ incomingAxes (chosenSupport chosen) q) :
    edge (maskFlip q i) i = opposite q := by
  refine (h.incoming_le q i).antisymm ?_
  by_contra! hlt
  have hsum : (∑ j ∈ incomingAxes (chosenSupport chosen) q, edge (maskFlip q j) j) <
      ∑ _j ∈ incomingAxes (chosenSupport chosen) q, opposite q :=
    sum_lt_sum (fun j _ => h.incoming_le q j) ⟨i, hi, hlt⟩
  rw [h.outside_incoming hq, sum_const, nsmul_eq_mul, hc] at hsum
  exact (Nat.lt_irrefl _) hsum

private theorem Feasible.singleton_contradiction (h : Feasible d chosen opposite edge)
    (hd : 0 < d) (hfour : 4 ≤ (chosenSupport chosen).card)
    (hthree : 3 ≤ (singletonSources (chosenSupport chosen)).card) : False := by
  let S := chosenSupport chosen
  let U := singletonSources S
  change 4 ≤ S.card at hfour
  change 3 ≤ U.card at hthree
  have hbig (p : Mask) (hp : p ∈ U) : d ≤ chosen p := by
    change p ∈ ((List.finRange 4).filterMap _).toFinset at hp
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hp)
    have hs : sources S i = [p] := by
      revert hi
      generalize sources S i = row
      cases row with
      | nil => simp
      | cons x xs => cases xs <;> simp_all
    rw [← h.edge_eq_direction hs]
    exact h.source p i
  have hsub : U ⊆ S := by
    intro p hp
    simpa [S, chosenSupport] using hd.trans_le (hbig p hp)
  have hsum : U.card * d ≤ ∑ p ∈ U, chosen p := by
    calc
      U.card * d = ∑ _p ∈ U, d := by rw [sum_const, nsmul_eq_mul]; rfl
      _ ≤ ∑ p ∈ U, chosen p := sum_le_sum fun p hp => hbig p hp
  have htotal : (∑ p ∈ S, chosen p) ≤ 3 * d :=
    (sum_le_sum_of_subset (subset_univ S)).trans_eq h.chosen_total
  by_cases hcard : 4 ≤ U.card
  · have hlarge := Nat.mul_le_mul_right d hcard
    have hle := (sum_le_sum_of_subset hsub).trans htotal
    omega
  · have heq : U.card = 3 := by omega
    have hlt : U ⊂ S := ssubset_of_subset_of_ne hsub (by
      intro he
      rw [he] at heq
      omega)
    obtain ⟨p, hpS, hpU⟩ := exists_of_ssubset hlt
    have hp : 0 < chosen p := by simpa [S, chosenSupport] using hpS
    have hmore : (∑ p ∈ U, chosen p) < ∑ p ∈ S, chosen p :=
      sum_lt_sum_of_subset hsub hpS hpU hp (fun j _ _ => Nat.zero_le (chosen j))
    rw [heq] at hsum
    omega

private theorem Feasible.two_targets_contradiction (h : Feasible d chosen opposite edge)
    (hd : 0 < d) {i j : Fin 4}
    (hpairs : forcesTwoTargets (chosenSupport chosen) i j = true) : False := by
  let S := chosenSupport chosen
  change forcesTwoTargets S i j = true at hpairs
  unfold forcesTwoTargets at hpairs
  split at hpairs
  next p r hpi hrj =>
    have ⟨hne, hq, hs, hqcard, hscard, hcommon⟩ := of_decide_eq_true hpairs
    obtain ⟨l, hl⟩ := hcommon
    obtain ⟨hlq, hls⟩ := mem_inter.mp hl
    have hqweight : d ≤ opposite (maskFlip p i) :=
      (h.edge_eq_direction hpi).ge.trans (h.target p i)
    have hsweight : d ≤ opposite (maskFlip r j) :=
      (h.edge_eq_direction hrj).ge.trans (h.target r j)
    have hleft := h.saturates hq hqcard hlq
    have hright := h.saturates hs hscard hls
    have hdifferent : maskFlip (maskFlip p i) l ≠ maskFlip (maskFlip r j) l := by
      intro he
      exact hne (by simpa only [flip_twice] using congrArg (fun q => maskFlip q l) he)
    have htotal : edge (maskFlip (maskFlip p i) l) l + edge (maskFlip (maskFlip r j) l) l ≤ d := by
      have hle := sum_le_sum_of_subset (f := fun x => edge x l)
        (subset_univ {maskFlip (maskFlip p i) l, maskFlip (maskFlip r j) l})
      simpa only [sum_pair hdifferent, h.direction_total l] using hle
    omega
  · contradiction

/-- With positive common transverse direction count, the cubic incidence balance
and the exact chosen total force at least five nonempty chosen banks. -/
theorem five_le_chosenSupport_card (hd : 0 < d)
    (hchosen : (∑ p, chosen p) = 3 * d)
    (hdir : ∀ i, (∑ p, edge p i) = d)
    (hsource : ∀ p i, edge p i ≤ chosen p)
    (htarget : ∀ p i, edge p i ≤ opposite (maskFlip p i))
    (hbalance : ∀ p, (∑ i, edge p i) + 3 * opposite p =
      (∑ i, edge (maskFlip p i) i) + 3 * chosen p) :
    5 ≤ (chosenSupport chosen).card := by
  let h : Feasible d chosen opposite edge := ⟨hchosen, hdir, hsource, htarget, hbalance⟩
  have hsource_exists (g : Mask → Fin 4 → ℕ) (hg : ∀ i, (∑ p, g p i) = d) (i : Fin 4) :
      ∃ p, 0 < g p i := by
    by_contra! hzero
    have hsum : (∑ p, g p i) = 0 := sum_eq_zero (fun p _ => Nat.eq_zero_of_le_zero (hzero p))
    exact (Nat.ne_of_gt hd) ((hg i).symm.trans hsum)
  obtain ⟨z, hz⟩ := hsource_exists edge hdir 0
  have hzS : z ∈ chosenSupport chosen := by
    simpa [chosenSupport] using hz.trans_le (hsource z 0)
  let S := chosenSupport (chosen ∘ translateMask z)
  have hz0 : 0 ∈ S := by
    change 0 ∈ chosenSupport (chosen ∘ translateMask z)
    rw [translateSupport]
    exact mem_map.mpr ⟨z, hzS, translateMask_zero z⟩
  have hcard : S.card = (chosenSupport chosen).card := by
    change (chosenSupport (chosen ∘ translateMask z)).card = (chosenSupport chosen).card
    rw [translateSupport, card_map]
  by_contra! hsmall
  have ht := h.translate z
  rcases supportCases_of_small S hz0 (by omega) with ⟨i, hi⟩ | ⟨hfour, hthree⟩ | ⟨i, j, hij⟩
  · obtain ⟨p, hp⟩ := hsource_exists _ ht.direction_total i
    have hm := ht.mem_sources hp
    change p ∈ sources S i at hm
    rw [hi] at hm
    exact List.not_mem_nil hm
  · exact ht.singleton_contradiction hd hfour hthree
  · exact ht.two_targets_contradiction hd hij

open BalancedCriticalSpectrum (Q IsBalanced directionEdges direction_edge_count)
open BalancedCubeComponentBoundary (regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9TransverseEdgeProfile
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private sum_bank_eq_three_direction from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9GeometricNumericalData

open Classical in
/-- A single balanced cubic colour in the nine-cube occupies at least five banks
of either fixed parity for every choice of four transverse coordinates. -/
theorem five_le_chosenSupport_of_geometry (C : Finset (Q 9)) (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hbal : IsBalanced C)
    (hreg : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hne : C.Nonempty) :
    5 ≤ (chosenSupport (fun p => (bank C g b (cubeMask p)).card)).card := by
  have h0 := direction_edge_count (d := 3) C hreg hbal 0
  have hd : 0 < directionEdges C 0 := by
    have hc := card_pos.mpr hne
    omega
  apply five_le_chosenSupport_card
    (opposite := fun p => (bank C g (!b) (cubeMask p)).card)
    (edge := fun p i => transverseEdgeCount C g b (cubeMask p) i) hd
  · exact sum_bank_eq_three_direction C g b hbal hreg
  · intro i
    rw [Equiv.sum_comp cubeMask (fun p => transverseEdgeCount C g b p i),
      sum_transverseEdgeCount_eq_directionEdges]
    have hi := direction_edge_count (d := 3) C hreg hbal (g i)
    omega
  · exact fun p i => transverseEdgeCount_le_source C g b (cubeMask p) i
  · intro p i
    simpa only [decode_flip] using transverseEdgeCount_le_target C g b (cubeMask p) i
  · intro p
    simpa only [decode_flip] using
      cubic_bank_incidence_balance C (fun x hx => regular_directions C hreg (x := x) hx)
        g e hcover b (cubeMask p)

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SmallChosenSupport
