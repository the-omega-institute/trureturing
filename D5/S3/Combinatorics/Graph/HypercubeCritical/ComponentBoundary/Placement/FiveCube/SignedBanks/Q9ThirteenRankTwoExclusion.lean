/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenRankTwoExclusion
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-rank-two-capacity-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two rank-two thirteen-pure layouts contradict the selected-layer population. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenRankTwoFactors

/-! The star capacity applies to the exact chosen supports of both candidate colours. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ThirteenRankTwoCapacity

open Finset
open BalancedCriticalSpectrum (Q IsSwitching)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
  (normalize)
open Q9ChosenBankTransport (chosenSupport lift transverse mem_chosenSupport_iff)
open Q9FourteenPureCandidate (Candidate)
open Q9IsotropicHuang (parity)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ThirteenCase43Factors (chosenField chosenField_ne_zero)
open Q9ThirteenCase43LeafCounts (Pair)
open Q9FiveCubeStarSupport (leaf center freeAction_center freeAction_pair freeAction_zero_off_rows)
open Q9ModThreeTransverseCompression (freeAction freeTwist)
open Q9SharedContactCNF (Word)
open Q9FourteenCounterCounts (chosenWords)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9EvenBankZeroTranslation (candidate_at_even_bank_zero)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private lift_transverse from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private no_off_star_contact from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43Normalization
open private pairs chosen_iff star_twist_support from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43LeafIncidence
open private indices leafWord pairWord from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27WordCapacity
open private leaf_encoding center_encoding pair_encoding mask_encoding from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27ChosenRed
open private pairWord_comm from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FiveCubeStarSupport
open private oddMask redPositions freeWord occupied redFree from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenRankTwoCapacity
open private bankWord inBank bankWord_decode bankWord_reconstruct mem_bankWord no_chosen_contact from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenRankOneCapacity
open private mem_chosenWords from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenCounterCounts
open private parity_filter_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

local notation "𝔽₃" => ZMod 3
local notation "freeZero" => (fun _ : Fin 5 => false)

private theorem redFree_even (p : Mask) (hp : cubeParity (cubeMask p) = false)
    (f : Q 5 → 𝔽₃) (hf : ∀ v, (∀ i, v ≠ leaf i) → f v = 0) (u : BitVec 5) :
    u ∈ redFree p (fun i => f (leaf i)) ↔
      u.cpop.toNat % 2 = 0 ∧ f (cubeBitVec 5 u) ≠ 0 := by
  have hm : oddMask p = false := (mask_encoding p).1.trans hp
  simp only [redFree, redPositions, hm, Bool.false_eq_true, ite_false, List.mem_map,
    List.mem_filter, indices, List.mem_finRange, true_and]
  constructor
  · rintro ⟨q, ⟨⟨i, rfl⟩, hi⟩, rfl⟩
    exact ⟨(leaf_encoding i).2, by simpa only [freeWord, (leaf_encoding i).1, occupied,
      decide_eq_true_eq] using hi⟩
  · rintro ⟨_, hn⟩
    obtain ⟨i, hi⟩ : ∃ i, cubeBitVec 5 u = leaf i := by
      by_contra! he
      exact hn (hf _ he)
    have hu := (cubeBitVec 5).injective (hi.trans (leaf_encoding i).1.symm)
    exact ⟨.leaf i, ⟨⟨i, rfl⟩, by simpa only [occupied, decide_eq_true_eq, ← hi] using hn⟩,
      hu.symm⟩

private theorem redFree_odd (p : Mask) (hp : cubeParity (cubeMask p) = true)
    (f : Q 5 → 𝔽₃) (hf : ∀ v, (∀ i, v ≠ leaf i) → f v = 0) (u : BitVec 5) :
    u ∈ redFree p (fun i => f (leaf i)) ↔
      u.cpop.toNat % 2 = 1 ∧ freeTwist f (cubeBitVec 5 u) ≠ 0 := by
  have hm : oddMask p = true := (mask_encoding p).1.trans hp
  have hsum : (indices.map (fun i => f (leaf i))).sum = ∑ i : Fin 5, f (leaf i) := by
    rw [show indices = List.finRange 5 by rfl, ← List.ofFn_eq_map, List.sum_ofFn]
  have hpair (i j : Fin 5) (hij : i < j) :
      freeAction f (Q9FiveCubeStarSupport.pairWord (i, j)) ≠ 0 ↔ f (leaf i) ≠ f (leaf j) := by
    rw [freeAction_pair hf hij]
    exact not_congr (sub_eq_zero.trans eq_comm)
  rw [star_twist_support hf]
  simp only [redFree, redPositions, hm, ite_true, List.mem_map, List.mem_filter,
    List.mem_cons, List.mem_flatMap, indices, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨rfl | ⟨i, j, hij, rfl⟩, ha⟩, rfl⟩
    · exact ⟨center_encoding.2, by simpa only [freeWord, center_encoding.1,
        freeAction_center, occupied, hsum, decide_eq_true_eq] using ha⟩
    · exact ⟨(pair_encoding i j hij).2, by
        simpa only [freeWord, (pair_encoding i j hij).1, hpair i j hij, occupied,
          decide_eq_true_eq] using ha⟩
  · rintro ⟨_, hn⟩
    by_cases hc : cubeBitVec 5 u = center
    · refine ⟨.center, ⟨Or.inl rfl, ?_⟩, ?_⟩
      · simpa only [hc, freeAction_center, occupied, hsum, decide_eq_true_eq] using hn
      · exact (cubeBitVec 5).injective (center_encoding.1.trans hc.symm)
    · obtain ⟨i, j, hij, hu⟩ :
          ∃ i j : Fin 5, i < j ∧ cubeBitVec 5 u = Q9FiveCubeStarSupport.pairWord (i, j) := by
        by_contra! h
        apply hn (freeAction_zero_off_rows hf hc ?_)
        intro i j hij hq
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact h i j hlt hq
        · exact h j i hgt (hq.trans (pairWord_comm _ _))
      refine ⟨.pair i j, ⟨Or.inr ⟨i, j, hij, rfl⟩, ?_⟩, ?_⟩
      · simpa only [occupied, decide_eq_true_eq, hu, hpair i j hij] using hn
      · exact (cubeBitVec 5).injective ((pair_encoding i j hij).1.trans hu.symm)

private theorem word_selected (C : Finset (Q 9)) (w : Word) :
    cubeBitVec 9 w ∈ C ∧ parity (cubeBitVec 9 w) = false ↔
    let p : Mask := ⟨w.toNat / 32, (bankWord_reconstruct w).2⟩
    lift (cubeBitVec 5 (BitVec.ofNat 5 w.toNat)) (cubeMask p) ∈ bank C transverse false (cubeMask p) := by
  dsimp
  let p : Mask := ⟨w.toNat / 32, (bankWord_reconstruct w).2⟩
  let u := BitVec.ofNat 5 w.toNat
  have hw : bankWord p.val u = w := (bankWord_reconstruct w).1
  have hdecode : cubeBitVec 9 w = lift (cubeBitVec 5 u) (cubeMask p) :=
    (congrArg (cubeBitVec 9) hw.symm).trans (bankWord_decode p u).1
  change _ ↔ lift (cubeBitVec 5 u) (cubeMask p) ∈ bank C transverse false (cubeMask p)
  simp only [hdecode, mem_bank, lift_transverse, and_true]

open Classical in
private theorem redWords_exact (l : Layout) {R : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching R σ)
    (hR : chosenSupport R false = (redSupport l).map cubeMask.toEmbedding)
    (x y : Q 5 → 𝔽₃)
    (hx : ∀ v, (∀ i, v ≠ leaf i) → x v = 0)
    (hy : ∀ v, (∀ i, v ≠ leaf i) → y v = 0)
    (hm : ∀ p : Mask, chosenField R σ (cubeMask p) =
      if cubeParity (cubeMask p) then freeTwist (fun u => signedMode l (x u) (y u) p)
      else fun u => signedMode l (x u) (y u) p)
    (w : Word) :
    w ∈ chosenRed l (pairs x y) ↔
      cubeBitVec 9 w ∈ R ∧ parity (cubeBitVec 9 w) = false := by
  let p : Mask := ⟨w.toNat / 32, (bankWord_reconstruct w).2⟩
  let u := BitVec.ofNat 5 w.toNat
  have hw : bankWord p.val u = w := (bankWord_reconstruct w).1
  have hbank (r : Pair) (hr : (p, r) ∈ redRows l) :
      u ∈ redFree p (fun i => rowValue r (pairs x y i)) ↔
        cubeBitVec 9 w ∈ R ∧ parity (cubeBitVec 9 w) = false := by
    let f : Q 5 → 𝔽₃ := fun v => rowValue r (x v, y v)
    have hf (v : Q 5) (hv : ∀ i, v ≠ leaf i) : f v = 0 := by
      simp [f, rowValue, hx v hv, hy v hv]
    have hsgn : transverseSign p ≠ 0 := by unfold transverseSign; split <;> decide
    have hmode : (fun v => signedMode l (x v) (y v) p) = transverseSign p • f := by
      funext v
      exact signedMode_eq_entry l p r hr (x v) (y v)
    have hpw : parity (cubeBitVec 9 w) = false ↔
        u.cpop.toNat % 2 = (BitVec.ofNat 4 p.val).cpop.toNat % 2 := by
      rw [← hw]
      exact (bankWord_decode p u).2.2.2
    have hc : cubeBitVec 9 w = lift (cubeBitVec 5 u) (cubeMask p) := by
      rw [← hw]
      exact (bankWord_decode p u).1
    have hfield : cubeBitVec 9 w ∈ R ∧ parity (cubeBitVec 9 w) = false ↔
        parity (cubeBitVec 9 w) = false ∧
          chosenField R σ (cubeMask p) (cubeBitVec 5 u) ≠ 0 := by
      constructor
      · rintro ⟨he, hp⟩
        exact ⟨hp, (chosen_iff hs (hc ▸ hp)).mp (hc ▸ he)⟩
      · rintro ⟨hp, hn⟩
        exact ⟨hc.symm ▸ (chosen_iff hs (hc ▸ hp)).mpr hn, hp⟩
    rw [hfield, hpw, (mask_encoding p).2, hm p, hmode]
    cases hp : cubeParity (cubeMask p) with
    | false =>
      simp only [hp, Bool.false_eq_true, ite_false, Pi.smul_apply, smul_eq_mul]
      rw [mul_ne_zero_iff, and_iff_right hsgn]
      exact redFree_even p hp f hf u
    | true =>
      simp only [hp, ite_true, map_smul, Pi.smul_apply, smul_eq_mul]
      rw [mul_ne_zero_iff, and_iff_right hsgn]
      exact redFree_odd p hp f hf u
  constructor
  · intro h
    obtain ⟨⟨q, r⟩, hqr, hmem⟩ := List.mem_flatMap.mp h
    change w ∈ inBank q.val _ at hmem
    rw [← hw, mem_bankWord p q.val q.isLt] at hmem
    have hqp : q = p := Fin.ext hmem.1.symm
    subst q
    exact (hbank r hqr).mp hmem.2
  · intro h
    have hchosen : cubeMask p ∈ chosenSupport R false := by
      rw [← hw, (bankWord_decode p u).1] at h
      exact mem_chosenSupport_iff.mpr ⟨_, h.1, h.2⟩
    have hp : p ∈ redSupport l := by simpa [hR] using hchosen
    obtain ⟨⟨q, r⟩, hqr, hqp⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    change q = p at hqp
    subst q
    apply List.mem_flatMap.mpr
    refine ⟨(p, r), hqr, ?_⟩
    exact List.mem_map.mpr ⟨u, (hbank r hqr).mpr h, hw⟩

open Classical in
/-- The exact support pair of each remaining rank-two star layout is impossible. -/
theorem excludes_rank_two (l : Layout) {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false = (redSupport l).map cubeMask.toEmbedding)
    (hB : chosenSupport B false = (blueSupport l).map cubeMask.toEmbedding) : False := by
  have hz : cubeMask 0 ∈ chosenSupport B false := by
    rw [hB]
    exact mem_map.mpr ⟨0, by cases l <;> decide +kernel, rfl⟩
  obtain ⟨u, hu, hp⟩ := mem_chosenSupport_iff.mp hz
  let o := lift u (cubeMask 0)
  let E := normalize (Equiv.refl (Fin 9)) o
  let R' := R.map E.toEmbedding
  let B' := B.map E.toEmbedding
  have ho : o ∈ bank B transverse false (cubeMask 0) :=
    mem_bank.mpr ⟨hu, hp, lift_transverse _ _⟩
  obtain ⟨hn, hmap, hb0⟩ := candidate_at_even_bank_zero h ho
  change Candidate R' B' at hn
  have hr' := (hmap R).trans hR
  have hb' := (hmap B).trans hB
  change chosenSupport R' false = _ at hr'
  change chosenSupport B' false = _ at hb'
  obtain ⟨ρ, hρ⟩ := hn.balancedR
  obtain ⟨τ, hτ⟩ := hn.balancedB
  have hsync := blue_sync l hn.regularB hτ hb'
  let x := chosenField R' ρ (cubeMask 5)
  let y := fun v => -chosenField R' ρ (cubeMask (secondBank l)) v
  have hvanish (p : Mask) (hp : p ∈ mixedSupport l) (v : Q 5)
      (hoff : ∀ i, v ≠ leaf i) : chosenField R' ρ (cubeMask p) v = 0 := by
    by_contra hn'
    exact no_off_star_contact hn (mixed_even l p hp) ((hsync p hp freeZero).mpr hb0) hoff
      ((chosenField_ne_zero hρ _ _).mp hn')
  have hx (v : Q 5) (hoff : ∀ i, v ≠ leaf i) : x v = 0 := by
    cases l with
    | case33 =>
      have hp0 : (0 : Mask) ∈ mixedSupport .case33 := by decide +kernel
      have hp2 : secondBank .case33 ∈ mixedSupport .case33 := by decide +kernel
      have hy0 : y v = 0 := neg_eq_zero.mpr (hvanish (secondBank .case33) hp2 v hoff)
      have hv := congrFun (red_chosen_fields .case33 hn.regularR hρ hr' 0) v
      change chosenField R' ρ (cubeMask 0) v = signedMode .case33 (x v) (y v) 0 at hv
      have hs : ∀ t : 𝔽₃, signedMode .case33 t 0 0 = -t := by decide +kernel
      rw [hy0, hs, hvanish 0 hp0 v hoff] at hv
      exact neg_eq_zero.mp hv.symm
    | case51 =>
      exact hvanish 5 (by decide +kernel) v hoff
  have hy (v : Q 5) (hoff : ∀ i, v ≠ leaf i) : y v = 0 := by
    cases l with
    | case33 =>
      exact neg_eq_zero.mpr (hvanish 12 (by decide +kernel) v hoff)
    | case51 =>
      have hv := congrFun (red_chosen_fields .case51 hn.regularR hρ hr' 0) v
      change chosenField R' ρ (cubeMask 0) v =
        signedMode .case51 (x v) (y v) 0 at hv
      have hs : ∀ t : 𝔽₃, signedMode .case51 0 t 0 = -t := by decide +kernel
      rw [hx v hoff, hs, hvanish 0 (by decide +kernel) v hoff] at hv
      exact neg_eq_zero.mp hv.symm
  let re := (R'.filter (fun v => parity v = false)).map (cubeBitVec 9).symm.toEmbedding
  let be := (B'.filter (fun v => parity v = false)).map (cubeBitVec 9).symm.toEmbedding
  have mem_selected (C : Finset (Q 9)) (w : Word) :
      w ∈ (C.filter (fun v => parity v = false)).map (cubeBitVec 9).symm.toEmbedding ↔
        cubeBitVec 9 w ∈ C ∧ parity (cubeBitVec 9 w) = false := by
    simp
  have hmem := redWords_exact l hρ hr' x y hx hy (red_chosen_fields l hn.regularR hρ hr')
  suffices hcapacity : re.card + be.card ≤ bound l by
    have hrc : 2 * re.card = R'.card := by
      simpa [re] using parity_filter_card R' false hn.regularR
    have hbc : 2 * be.card = B'.card := by
      simpa [be] using parity_filter_card B' false hn.regularB
    have htotal : R'.card + B'.card = 258 := hn.total
    have hbnd : bound l < 129 := by cases l <;> decide
    omega
  refine capacity_of_supports l (pairs x y) re be
    (fun w => (mem_selected R' w).trans (hmem w).symm) ?_ ?_ ?_ ?_
  · rintro ⟨p, r⟩ hpr
    have hh : cubeMask p ∈ chosenSupport R' false := by
      rw [hr']
      exact mem_map.mpr ⟨p, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hpr, rfl⟩), rfl⟩
    obtain ⟨v, hv, hvp⟩ := mem_chosenSupport_iff.mp hh
    obtain ⟨u, rfl⟩ := (cubeBitVec 5).surjective v
    refine ⟨bankWord p.val u, (mem_selected R' _).mpr ?_, (bankWord_decode p u).2.1⟩
    rw [(bankWord_decode p u).1]
    exact ⟨hv, hvp⟩
  · intro w hw
    obtain ⟨he, heven⟩ := (mem_selected B' w).mp hw
    let p : Mask := ⟨w.toNat / 32, (bankWord_reconstruct w).2⟩
    let u := BitVec.ofNat 5 w.toNat
    have hword : cubeBitVec 9 w = lift (cubeBitVec 5 u) (cubeMask p) := by
      rw [← (bankWord_decode p u).1, (bankWord_reconstruct w).1]
    have hbc : cubeMask p ∈ chosenSupport B' false :=
      mem_chosenSupport_iff.mpr ⟨_, hword ▸ he, hword ▸ heven⟩
    have hm : p ∈ blueSupport l := by simpa [hb'] using hbc
    exact ⟨(mem_chosenWords w).mpr heven, (mem_filter.mp hm).2⟩
  · intro w hw r hr hc
    obtain ⟨hu, hpar⟩ := (mem_selected R' r).mp hr
    have he : r ^^^ (r ^^^ w) = w := by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have hbw := ((mem_selected B' w).mp hw).1
    exact no_chosen_contact hn hu hc hpar (by rwa [he])
  · intro w hw hp q hq
    let p : Mask := ⟨w.toNat / 32, (bankWord_reconstruct w).2⟩
    let u := BitVec.ofNat 5 w.toNat
    let q' : Mask := ⟨q, by cases l <;> simp [mixedMasks] at hq <;> omega⟩
    have hpm : p ∈ mixedSupport l := mem_filter.mpr ⟨mem_univ _, hp⟩
    have hqm : q' ∈ mixedSupport l := mem_filter.mpr ⟨mem_univ _, hq⟩
    have hsame := (hsync q' hqm (cubeBitVec 5 u)).mpr
      ((hsync p hpm (cubeBitVec 5 u)).mp ((word_selected B' w).mp ((mem_selected B' w).mp hw)))
    have hb := mem_bank.mp hsame
    have he : BitVec.ofNat 9 (32 * q + w.toNat % 32) = bankWord q u := by
      rfl
    apply (mem_selected B' _).mpr
    rw [he, (bankWord_decode q' u).1]
    exact ⟨hb.1, hb.2.1⟩

#print axioms excludes_rank_two

end Q9ThirteenRankTwoCapacity
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
