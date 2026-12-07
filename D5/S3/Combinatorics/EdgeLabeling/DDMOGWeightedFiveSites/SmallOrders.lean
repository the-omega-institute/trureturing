/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/SmallOrders
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/SmallOrders
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/SmallOrders.five_sites_small_order_profile; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/SmallOrderSearch.check_small_profiles
   digest: Original five-site ornaments are impossible below order sixteen and need seventeen arcs at orders sixteen and seventeen. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.SmallOrderSearch

/-! The five-site case through order seventeen of Aceska et al.,
[arXiv:2611.10196v1](https://arxiv.org/abs/2611.10196v1), Question 1.11. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites

open Finset AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments (Balanced group magnitudes positive negative card_group
  sign_cards_pos sum_weight_group edgeless_ddm)
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment unshiftedAttachment_iff)
open DDMOGWeightedTwoSites.AttachmentBalance (balances)
open DDMOGWeightedThreeSites.OrderBounds
  (active mem_active active_card_sum card_magnitudes highLabelEquiv)
open DDMOGWeightedThreeSites.Threshold (pad pad_attachment)
open DDMOGWeightedThreeSites.Threshold.CoreData (label)
open private label_injective from D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
open private degree_saturation site_sizes from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcStructure
open private ActualLabel label_bounds site_bounds TriplePacking triple_packing_exists
  TriplePacking.first TriplePacking.second TriplePacking.last TriplePacking.sign
  TriplePacking.magnitude TriplePacking.first_weight TriplePacking.second_weight
  TriplePacking.last_weight TriplePacking.ordered TriplePacking.add TriplePacking.cover
  ofArcs edgeCount_ofArcs from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.OrderProfile
open private sum_lower sort_map_sum active_successor baseLabel seed_attachment Triple.mk from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.OrderProfile
open private sum_upper Packing.mk quartetBalanced entries tripleEntries smallPackings
  passesWalks_of_perm searchSmall
  four_triple_pools smallPackings_complete search_accepts check_small_profiles tripleEntries_map from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.SmallOrderSearch

section Packing

variable {W : Type} [Fintype W]

private def largerSide (w : W → ℤ) (a : ℕ) : Finset W :=
  if (negative w a).card ≤ (positive w a).card then positive w a else negative w a

private def smallerSide (w : W → ℤ) (a : ℕ) : Finset W :=
  if (negative w a).card ≤ (positive w a).card then negative w a else positive w a

private theorem side_data {w : W → ℤ} {n k : ℕ} {e : W ≃ Fin k}
    (bal : Balanced n e w) {a : ℕ} (ha : a ∈ (magnitudes w).erase 0) :
    let A := largerSide w a
    let B := smallerSide w a
    0 < B.card ∧ B.card ≤ A.card ∧ A.card + B.card = (group w a).card ∧
      (∑ v ∈ A, ActualLabel n e v) = ∑ v ∈ B, ActualLabel n e v := by
  have h := mem_erase.mp ha
  have hp := sign_cards_pos e w bal h.2
  have hc := card_group w (Nat.pos_of_ne_zero h.1)
  have hs := bal a h.2
  dsimp only [largerSide, smallerSide]
  split_ifs <;> exact ⟨by omega, by omega, by omega, by first | exact hs | exact hs.symm⟩

private theorem side_subset (w : W → ℤ) (a : ℕ) :
    largerSide w a ⊆ group w a ∧ smallerSide w a ⊆ group w a := by
  have hp : positive w a ⊆ group w a := fun x hx => by
    simp [group, (mem_filter.mp hx).2]
  have hn : negative w a ⊆ group w a := fun x hx => by
    simp [group, (mem_filter.mp hx).2]
  unfold largerSide smallerSide
  split_ifs <;> exact ⟨by assumption, by assumption⟩

private theorem side_union {w : W → ℤ} {n k : ℕ} {e : W ≃ Fin k}
    (bal : Balanced n e w) {T : Finset ℕ} (sub : T ⊆ (magnitudes w).erase 0) :
    ∃ A B : Finset ℕ,
      A.card = (∑ a ∈ T, (largerSide w a).card) ∧
      B.card = (∑ a ∈ T, (smallerSide w a).card) ∧
      (∀ x ∈ A, n + 1 ≤ x) ∧ (∀ x ∈ B, x ≤ n + k) ∧
      (∑ x ∈ A, x) = ∑ x ∈ B, x := by
  classical
  let L := ActualLabel n e
  let A := T.biUnion (largerSide w)
  let B := T.biUnion (smallerSide w)
  have disj {f : ℕ → Finset W} (sf : ∀ a, f a ⊆ group w a) :
      (T : Set ℕ).PairwiseDisjoint f := by
    intro a _ b _ ne
    rw [Function.onFun, Finset.disjoint_left]
    intro x ha hb
    exact ne ((mem_filter.mp (sf a ha)).2.symm.trans (mem_filter.mp (sf b hb)).2)
  have da := disj fun a => (side_subset w a).1
  have db := disj fun a => (side_subset w a).2
  have linj : Function.Injective L := label_injective n e
  refine ⟨A.image L, B.image L, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ linj, card_biUnion da]
  · rw [card_image_of_injective _ linj, card_biUnion db]
  · rintro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact (label_bounds e v).1
  · rintro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact (label_bounds e v).2
  · rw [sum_image linj.injOn, sum_image linj.injOn, sum_biUnion da, sum_biUnion db]
    exact sum_congr rfl fun a ha => (side_data bal (sub ha)).2.2.2

private theorem triple_sizes {w : W → ℤ} {n k : ℕ} {e : W ≃ Fin k}
    (bal : Balanced n e w) {T : Finset ℕ} (sub : T ⊆ (magnitudes w).erase 0)
    (sizes : ∀ a ∈ T, (group w a).card = 3) :
    ∃ A B : Finset ℕ, A.card = 2 * T.card ∧ B.card = T.card ∧
      (∀ x ∈ A, n + 1 ≤ x) ∧ (∀ x ∈ B, x ≤ n + k) ∧
      (∑ x ∈ A, x) = ∑ x ∈ B, x := by
  obtain ⟨A, B, ca, cb, lo, hi, eq⟩ := side_union bal sub
  have cards (a : ℕ) (ha : a ∈ T) :
      (largerSide w a).card = 2 ∧ (smallerSide w a).card = 1 := by
    have ⟨p, le, sum, _⟩ := side_data bal (sub ha)
    have := sizes a ha
    exact ⟨by omega, by omega⟩
  rw [sum_congr rfl (fun a ha => (cards a ha).1)] at ca
  rw [sum_congr rfl (fun a ha => (cards a ha).2)] at cb
  exact ⟨A, B, by simpa [Nat.mul_comm] using ca, by simpa using cb, lo, hi, eq⟩

private theorem four_triples_one_quartet {w : W → ℤ} {n k : ℕ} {e : W ≃ Fin k}
    (bal : Balanced n e w) (sites : ((magnitudes w).erase 0).card = 5)
    (count : (active w).card = 16) :
    ∃ q ∈ (magnitudes w).erase 0, (group w q).card = 4 ∧
      ∀ a ∈ ((magnitudes w).erase 0).erase q, (group w a).card = 3 := by
  classical
  let S := (magnitudes w).erase 0
  have total : (∑ a ∈ S, (group w a).card) = 16 := (active_card_sum w).symm.trans count
  have low (a : ℕ) (ha : a ∈ S) : 3 ≤ (group w a).card :=
    DDMOGThreeNodeOrnaments.group_card_ge_three e w bal (mem_erase.mp ha).2
      (Nat.pos_of_ne_zero (mem_erase.mp ha).1)
  have larger : ∃ q ∈ S, 3 < (group w q).card := by
    by_contra! no
    have eq := sum_congr (g := fun _ => 3) rfl fun a ha => le_antisymm (no a ha) (low a ha)
    rw [total] at eq
    simp [S, sites] at eq
  obtain ⟨q, hq, greater⟩ := larger
  have sumErase := add_sum_erase S (fun a => (group w a).card) hq
  rw [total] at sumErase
  have cardErase : (S.erase q).card = 4 := by simp [card_erase_of_mem hq, S, sites]
  have hlow := sum_le_sum (s := S.erase q) (fun a ha => low a (mem_of_mem_erase ha))
  simp only [sum_const, smul_eq_mul, cardErase] at hlow
  have qsize : (group w q).card = 4 := by omega
  refine ⟨q, hq, qsize, ?_⟩
  have same : (∑ _a ∈ S.erase q, (3 : ℕ)) = ∑ a ∈ S.erase q, (group w a).card := by
    simp only [sum_const, smul_eq_mul, cardErase]
    omega
  exact fun a ha => ((sum_eq_sum_iff_of_le (fun a ha => low a (mem_of_mem_erase ha))).mp
    same a ha).symm

private theorem quartet_sign_cards {w : W → ℤ} {n k : ℕ} {e : W ≃ Fin k}
    (bal : Balanced n e w) (base : 5 ≤ n) (small : k ≤ 17)
    (sites : ((magnitudes w).erase 0).card = 5) {q : ℕ}
    (hq : q ∈ (magnitudes w).erase 0) (qsize : (group w q).card = 4)
    (sizes : ∀ a ∈ ((magnitudes w).erase 0).erase q, (group w a).card = 3) :
    (positive w q).card = 2 ∧ (negative w q).card = 2 := by
  let S := (magnitudes w).erase 0
  have ⟨p, le, cards, _⟩ := side_data bal hq
  have force : (largerSide w q).card = 2 := by
    by_contra! no
    have big : (largerSide w q).card = 3 := by omega
    have little : (smallerSide w q).card = 1 := by omega
    obtain ⟨A, B, ca, cb, lo, hi, eq⟩ := side_union bal (T := S) subset_rfl
    have ca' : A.card = 11 := by
      rw [ca, ← add_sum_erase S _ hq, big, sum_congr rfl (g := fun _ => 2)]
      · simp [card_erase_of_mem hq, S, sites]
      · intro a ha
        have ⟨p, le, cards, _⟩ := side_data bal (mem_of_mem_erase ha)
        have := sizes a ha
        omega
    have cb' : B.card = 5 := by
      rw [cb, ← add_sum_erase S _ hq, little, sum_congr rfl (g := fun _ => 1)]
      · simp [card_erase_of_mem hq, S, sites]
      · intro a ha
        have ⟨p, le, cards, _⟩ := side_data bal (mem_of_mem_erase ha)
        have := sizes a ha
        omega
    have low := sum_lower ca' lo
    have high := sum_upper cb' hi
    norm_num [Nat.mul_add] at low high
    omega
  have force' : (smallerSide w q).card = 2 := by omega
  unfold largerSide at force
  unfold smallerSide at force'
  split_ifs at force force' <;> exact ⟨by assumption, by assumption⟩

private theorem active_gt_fifteen {w : W → ℤ} {n k : ℕ} {e : W ≃ Fin k}
    (bal : Balanced n e w) (base : 5 ≤ n) (small : k ≤ 17)
    (sites : ((magnitudes w).erase 0).card = 5) :
    16 ≤ (active w).card := by
  obtain ⟨_, exactSize⟩ := site_sizes e bal sites
  by_contra! short
  obtain ⟨A, B, ca, cb, lo, hi, eq⟩ :=
    triple_sizes bal subset_rfl (exactSize (by omega))
  rw [sites] at ca cb
  have low := sum_lower ca lo
  have high := sum_upper cb hi
  norm_num [Nat.mul_add] at low high
  omega

end Packing

section Geometry

variable {W : Type} [Fintype W]

omit [Fintype W] in
private theorem ordered_pair [DecidableEq W] {S : Finset W} (L : W → ℕ)
    (linj : Function.Injective L) (h : S.card = 2) :
    ∃ a b, L a < L b ∧ S = {a, b} := by
  classical
  obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne (fun eq => ne (linj eq)) with ab | ba
  · exact ⟨a, b, ab, rfl⟩
  · exact ⟨b, a, ba, by ext x; simp [or_comm]⟩

private structure Quartet (L : W → ℕ) (w : W → ℤ) (q : ℕ) where
  a : W
  b : W
  c : W
  d : W
  sign : ℤ
  magnitude : sign.natAbs = q
  ordered : L a < L b ∧ L b < L c ∧ L c < L d
  balance : L a + L d = L b + L c
  weights : w a = sign ∧ w b = -sign ∧ w c = -sign ∧ w d = sign
  cover : ∀ x, x ∈ group w q ↔ x = a ∨ x = b ∨ x = c ∨ x = d

private theorem quartet_exists {n k : ℕ} {e : W ≃ Fin k} {w : W → ℤ} {q : ℕ}
    (bal : Balanced n e w) (hq : q ∈ (magnitudes w).erase 0)
    (cards : (positive w q).card = 2 ∧ (negative w q).card = 2) :
    Nonempty (Quartet (ActualLabel n e) w q) := by
  classical
  let L := ActualLabel n e
  have linj : Function.Injective L := label_injective n e
  obtain ⟨a, d, ad, p⟩ := ordered_pair L linj cards.1
  obtain ⟨b, c, bc, m⟩ := ordered_pair L linj cards.2
  have hp (x : W) : w x = (q : ℤ) ↔ x = a ∨ x = d := by
    simpa [positive] using (show x ∈ positive w q ↔ x ∈ ({a, d} : Finset W) by rw [p])
  have hn (x : W) : w x = -(q : ℤ) ↔ x = b ∨ x = c := by
    simpa [negative] using (show x ∈ negative w q ↔ x ∈ ({b, c} : Finset W) by rw [m])
  have ha := (hp a).mpr (Or.inl rfl)
  have hd := (hp d).mpr (Or.inr rfl)
  have hb := (hn b).mpr (Or.inl rfl)
  have hc := (hn c).mpr (Or.inr rfl)
  have qpos : q ≠ 0 := (mem_erase.mp hq).1
  have ne : L a ≠ L b := by
    intro eq
    have := congrArg w (linj eq)
    omega
  have sumEq : L a + L d = L b + L c := by
    have h := bal q (mem_erase.mp hq).2
    have nea : a ∉ ({d} : Finset W) := by
      simpa using (fun he : a = d => ad.ne (congrArg L he))
    have neb : b ∉ ({c} : Finset W) := by
      simpa using (fun he : b = c => bc.ne (congrArg L he))
    rw [p, m, sum_insert nea, sum_insert neb,
      sum_singleton, sum_singleton] at h
    exact h
  have coverage (x : W) :
      x ∈ group w q ↔ (x = a ∨ x = d) ∨ (x = b ∨ x = c) := by
    simp only [group, mem_filter, mem_univ, true_and, Int.natAbs_eq_iff, hp, hn]
  rcases lt_or_gt_of_ne ne with ab | ba
  · have cd : L c < L d := by omega
    exact ⟨⟨a, b, c, d, q, by simp, ⟨ab, bc, cd⟩, sumEq,
      ⟨ha, hb, hc, hd⟩, fun x => by rw [coverage]; tauto⟩⟩
  · have dc : L d < L c := by omega
    exact ⟨⟨b, a, d, c, -(q : ℤ), by simp, ⟨ba, ad, dc⟩, sumEq.symm,
      ⟨hb, by simpa using ha, by simpa using hd, hc⟩, fun x => by rw [coverage]; tauto⟩⟩

private theorem group_active {w : W → ℤ} {i : ℕ} (hn : i ≠ 0) {x : W}
    (hx : x ∈ group w i) : x ∈ active w :=
  (mem_active w x).mpr fun h => hn (by simpa [h] using (mem_filter.mp hx).2.symm)

private theorem triple_group_weight {n k : ℕ} {e : W ≃ Fin k} {w : W → ℤ} {T : Finset ℕ}
    (P : TriplePacking n e w T) (i : T) :
    (∑ x ∈ group w i.val, w x) = TriplePacking.sign P i := by
  classical
  let a := TriplePacking.first P i
  let b := TriplePacking.second P i
  let c := TriplePacking.last P i
  let L := ActualLabel n e
  have cover : group w i.val = {a, b, c} := by
    ext x
    simp [TriplePacking.cover P i x, a, b, c]
  have ab : L a < L b := TriplePacking.ordered P i
  have bc : L b < L c := by
    have ha := (label_bounds (n := n) e a).1
    have eq : L a + L b = L c := TriplePacking.add P i
    change n + 1 ≤ L a at ha
    omega
  have ne₁ : a ≠ b := fun eq => ab.ne (congrArg L eq)
  have ne₂ : b ≠ c := fun eq => bc.ne (congrArg L eq)
  have ne₃ : a ≠ c := fun eq => (ab.trans bc).ne (congrArg L eq)
  have ha : w a = TriplePacking.sign P i := TriplePacking.first_weight P i
  have hb : w b = TriplePacking.sign P i := TriplePacking.second_weight P i
  have hc : w c = -TriplePacking.sign P i := TriplePacking.last_weight P i
  rw [cover, sum_insert (by simp [ne₁, ne₃]), sum_insert (by simp [ne₂]), sum_singleton,
    ha, hb, hc]
  omega

private theorem sum_triple_signs {n k : ℕ} {e : W ≃ Fin k} {w : W → ℤ} {q : ℕ}
    (hq : q ∈ (magnitudes w).erase 0) (cards : (positive w q).card = 2 ∧ (negative w q).card = 2)
    (P : TriplePacking n e w ((magnitudes w).erase 0 |>.erase q))
    (total : (∑ x : ↥(active w), w x) = 0) :
    ∑ i, TriplePacking.sign P i = 0 := by
  classical
  let S := (magnitudes w).erase 0
  let T := S.erase q
  have toSite (x : W) (hx : x ∈ active w) : (w x).natAbs ∈ S :=
    mem_erase.mpr ⟨by simpa using (mem_active w x).mp hx,
      mem_image_of_mem _ (mem_univ x)⟩
  have sameFiber (i : ℕ) (hi : i ∈ S) :
      (active w).filter (fun x => (w x).natAbs = i) = group w i := by
    ext x
    simp only [mem_filter, group, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨group_active (mem_erase.mp hi).1 (mem_filter.mpr ⟨mem_univ x, h⟩), h⟩⟩
  have allGroups : (∑ i ∈ S, ∑ x ∈ group w i, w x) = 0 := by
    have sumActive : (∑ x ∈ active w, w x) = 0 :=
      (sum_coe_sort (active w) w).symm.trans total
    rw [← sumActive, ← sum_fiberwise_of_maps_to toSite w]
    exact sum_congr rfl fun i hi => congrArg (fun s => ∑ x ∈ s, w x) (sameFiber i hi).symm
  have quartetZero : (∑ x ∈ group w q, w x) = 0 := by
    rw [sum_weight_group w (Nat.pos_of_ne_zero (mem_erase.mp hq).1), cards.1, cards.2]
    simp
  have remove := add_sum_erase S (fun i => ∑ x ∈ group w i, w x) hq
  change (∑ x ∈ group w q, w x) + (∑ i ∈ T, ∑ x ∈ group w i, w x) = _ at remove
  rw [quartetZero, zero_add, allGroups, ← sum_coe_sort T] at remove
  simpa only [triple_group_weight P] using remove

set_option maxHeartbeats 1200000 in
/-- Every saturated sixteen-vertex solution on labels up through n+17 produces
one of the packings and signed rows subjected to the forced-walk test. -/
private theorem small_packing_of_perm {w : W → ℤ} {n k : ℕ} {e : W ≃ Fin k}
    (bal : Balanced n e w) (sites : ((magnitudes w).erase 0).card = 5)
    (fit : ∀ x, (w x).natAbs ≤ n) (base : 5 ≤ n) (small : k ≤ 17)
    (count : (active w).card = 16)
    (p : Equiv.Perm ↥(active w)) (fixed : ∀ x, p x ≠ x) (digon : ∀ x, p (p x) ≠ x)
    (weight_eq : ∀ x : ↥(active w),
      w x = (ActualLabel n e (p.symm x) : ℤ) - ActualLabel n e (p x)) :
    (n = 5 ∨ n = 6) ∧ searchSmall n = true := by
  classical
  obtain ⟨q, hq, qsize, triplesSize⟩ := four_triples_one_quartet bal sites count
  let T := ((magnitudes w).erase 0).erase q
  let L := ActualLabel n e
  obtain ⟨P⟩ : Nonempty (TriplePacking n e w T) :=
    triple_packing_exists bal (fun _ h => mem_of_mem_erase h) triplesSize
  have qcards := quartet_sign_cards bal base small sites hq qsize triplesSize
  obtain ⟨Q⟩ : Nonempty (Quartet L w q) := quartet_exists bal hq qcards
  have cT : T.card = 4 := by simp [T, card_erase_of_mem hq, sites]
  have linj : Function.Injective L := label_injective n e
  have sameSite {i j : ℕ} {v : W} (hi : v ∈ group w i) (hj : v ∈ group w j) : i = j :=
    (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have mf (i : T) := (TriplePacking.cover P i (TriplePacking.first P i)).mpr (Or.inl rfl)
  have ms (i : T) := (TriplePacking.cover P i (TriplePacking.second P i)).mpr (Or.inr (Or.inl rfl))
  have ml (i : T) := (TriplePacking.cover P i (TriplePacking.last P i)).mpr (Or.inr (Or.inr rfl))
  have firstLess (i : T) : L (TriplePacking.first P i) < L (TriplePacking.last P i) := by
    have h := (label_bounds (n := n) e (TriplePacking.second P i)).1
    have eq : L (TriplePacking.first P i) + L (TriplePacking.second P i) =
      L (TriplePacking.last P i) := TriplePacking.add P i
    change n + 1 ≤ L (TriplePacking.second P i) at h
    omega
  have secondLess (i : T) : L (TriplePacking.second P i) < L (TriplePacking.last P i) := by
    have h := (label_bounds (n := n) e (TriplePacking.first P i)).1
    have eq : L (TriplePacking.first P i) + L (TriplePacking.second P i) =
      L (TriplePacking.last P i) := TriplePacking.add P i
    change n + 1 ≤ L (TriplePacking.first P i) at h
    omega
  let pair : T ⊕ T → W := Sum.elim (TriplePacking.first P) (TriplePacking.second P)
  have pairSite (i : T ⊕ T) : pair i ∈ group w ((Sum.elim Subtype.val Subtype.val) i) := by
    cases i with
    | inl i => exact mf i
    | inr i => exact ms i
  have pairInj : Function.Injective (L ∘ pair) := by
    intro i j eq
    have h := linj eq
    have same := sameSite (pairSite i) (h ▸ pairSite j)
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [pair, Sum.elim_inl, Sum.elim_inr] at h same
    · exact congrArg Sum.inl (Subtype.ext same)
    · have hij : i = j := Subtype.ext same
      subst j
      exact ((TriplePacking.ordered P i).ne (congrArg L h)).elim
    · have hij : i = j := Subtype.ext same
      subst j
      exact ((TriplePacking.ordered P i).ne' (congrArg L h)).elim
    · exact congrArg Sum.inr (Subtype.ext same)
  have lastInj : Function.Injective (L ∘ TriplePacking.last P) := fun i j eq =>
    Subtype.ext (sameSite (ml i) (linj eq ▸ ml j))
  let A := univ.image (L ∘ pair)
  let B := univ.image (L ∘ TriplePacking.last P)
  have ca : A.card = 8 := by simp [A, card_image_of_injective _ pairInj, cT]
  have cb : B.card = 4 := by simp [B, card_image_of_injective _ lastInj, cT]
  have lo : ∀ a ∈ A, n + 1 ≤ a := by
    rintro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact (label_bounds e (pair i)).1
  have hi : ∀ b ∈ B, b ≤ n + k := by
    rintro b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    exact (label_bounds e (TriplePacking.last P i)).2
  have sameSum : (∑ a ∈ A, a) = ∑ b ∈ B, b := by
    rw [sum_image pairInj.injOn, sum_image lastInj.injOn, Fintype.sum_sum_type]
    change (∑ i : T, L (TriplePacking.first P i)) + (∑ i : T, L (TriplePacking.second P i)) =
      ∑ i : T, L (TriplePacking.last P i)
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => TriplePacking.add P i
  obtain ⟨profiles, low, high, pairBound, lastBound⟩ :=
    four_triple_pools ca cb base small lo hi sameSum
  have separate : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro x ha hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, eq⟩ := mem_image.mp hb
    have h := linj eq
    have same := sameSite (pairSite i) (h ▸ ml j)
    rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] at same
    · have he : i = j := Subtype.ext same
      subst j
      exact (firstLess i).ne eq.symm
    · have he : i = j := Subtype.ext same
      subst j
      exact (secondLess i).ne eq.symm
  have qOutside (x : W) (hx : x ∈ group w q) : L x ∉ A ∧ L x ∉ B := by
    constructor
    · intro ha
      obtain ⟨i, _, eq⟩ := mem_image.mp ha
      have h := linj eq
      have same := sameSite (pairSite i) (h.symm ▸ hx)
      rcases i with i | i
      · exact (mem_erase.mp i.property).1 same
      · exact (mem_erase.mp i.property).1 same
    · intro hb
      obtain ⟨i, _, eq⟩ := mem_image.mp hb
      exact (mem_erase.mp i.property).1 (sameSite (ml i) (linj eq |>.symm ▸ hx))
  have hT : T.Nonempty := card_pos.mp (by omega)
  have : Nonempty T := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  let siteOf := Function.invFun (L ∘ TriplePacking.last P)
  have lastOf (b : ℕ) (hb : b ∈ B) : L (TriplePacking.last P (siteOf b)) = b :=
    Function.invFun_eq (f := L ∘ TriplePacking.last P) (by
      simpa only [B, mem_image, mem_univ, true_and] using hb)
  have inv (i : T) : siteOf (L (TriplePacking.last P i)) = i :=
    Function.leftInverse_invFun lastInj i
  let first (b : ℕ) := L (TriplePacking.first P (siteOf b))
  let second (b : ℕ) := L (TriplePacking.second P (siteOf b))
  let sign (b : ℕ) := TriplePacking.sign P (siteOf b)
  let zs := B.sort
  have bz {b : ℕ} : b ∈ zs ↔ b ∈ B := Finset.mem_sort _
  have within (z : ℕ) (_ : z ∈ B) : first z ∈ A ∧ second z ∈ A :=
    ⟨mem_image_of_mem (L ∘ pair) (mem_univ (Sum.inl (siteOf z))),
      mem_image_of_mem (L ∘ pair) (mem_univ (Sum.inr (siteOf z)))⟩
  have order (z : ℕ) (_ : z ∈ B) : first z < second z := TriplePacking.ordered P _
  have balance (z : ℕ) (hz : z ∈ B) : first z + second z = z :=
    (TriplePacking.add P _).trans (lastOf z hz)
  have distinct : (zs.flatMap fun z => [first z, second z]).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun z hz => by simpa using (order z (bz.mp hz)).ne, ?_⟩
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    let a := zs[i]
    let b := zs[j]
    have ha : a ∈ zs := List.getElem_mem hi
    have hb : b ∈ zs := List.getElem_mem hj
    have ab : a ≠ b := List.pairwise_iff_getElem.mp (B.sort_nodup _) i j hi hj hij
    have ab' : siteOf a ≠ siteOf b := fun he => ab
      ((lastOf a (bz.mp ha)).symm.trans (he ▸ lastOf b (bz.mp hb)))
    change List.Disjoint [first a, second a] [first b, second b]
    rw [List.disjoint_left]
    intro z hz hz'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
    have ne₁ {i j : T} : (Sum.inl i : T ⊕ T) ≠ Sum.inr j := by simp
    rcases hz with h | h <;> rcases hz' with hh | hh
    · exact ab' (Sum.inl.inj (pairInj (h.symm.trans hh)))
    · exact ne₁ (pairInj (h.symm.trans hh))
    · exact ne₁ (pairInj (hh.symm.trans h))
    · exact ab' (Sum.inr.inj (pairInj (h.symm.trans hh)))
  let quartet := [L Q.a, L Q.b, L Q.c, L Q.d]
  have hsorted : quartet.Pairwise (· < ·) := by
    have ⟨ab, bc, cd⟩ := Q.ordered
    simp [quartet, ab, bc, cd, ab.trans bc, bc.trans cd, ab.trans (bc.trans cd)]
  have quartetBalanced' : quartetBalanced quartet = true := by
    simpa [quartet, quartetBalanced] using Q.balance
  have quartetRange (a : ℕ) (ha : a ∈ quartet) :
      a ∈ List.range' (n + 1) 17 ∧ a ∉ A ∧ a ∉ B := by
    have h : ∃ x, x ∈ group w q ∧ L x = a := by
      simp only [quartet, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨Q.a, (Q.cover _).mpr (Or.inl rfl), rfl⟩
      · exact ⟨Q.b, (Q.cover _).mpr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨Q.c, (Q.cover _).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · exact ⟨Q.d, (Q.cover _).mpr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
    obtain ⟨x, hx, rfl⟩ := h
    refine ⟨?_, qOutside x hx⟩
    rw [List.mem_range'_1]
    obtain ⟨h₁, h₂⟩ := label_bounds (n := n) e x
    change n + 1 ≤ L x at h₁
    change L x ≤ n + k at h₂
    omega
  let packing := Packing.mk (zs.map fun z => Triple.mk (first z) (second z) z) quartet
  have covers : packing ∈ smallPackings n := smallPackings_complete ca cb pairBound lastBound
    low high sameSum separate first second distinct order balance within quartet
    (List.sortedLE_iff_pairwise.mpr (hsorted.imp Nat.le_of_lt))
    (hsorted.imp Nat.ne_of_lt) rfl quartetBalanced' quartetRange
  have rangeSite {a : ℕ} (ha : a ∈ (magnitudes w).erase 0) : a ∈ List.range' 1 n := by
    have := site_bounds fit ha
    rw [List.mem_range'_1]
    omega
  have signMag (z : ℕ) : (sign z).natAbs = (siteOf z).val := TriplePacking.magnitude P _
  have distinctSigns : ((zs.map sign).map Int.natAbs).Nodup := by
    rw [List.map_map]
    apply List.Nodup.map_on _ (B.sort_nodup _)
    intro a ha b hb eq
    have same : siteOf a = siteOf b := Subtype.ext (by simpa only [Function.comp_apply, signMag] using eq)
    rw [← lastOf a (bz.mp ha), ← lastOf b (bz.mp hb), same]
  have qIn : Q.sign.natAbs ∈ List.range' 1 n := by rw [Q.magnitude]; exact rangeSite hq
  have available (s : ℤ) (hs : s ∈ zs.map sign) :
      s.natAbs ∈ (List.range' 1 n).erase Q.sign.natAbs := by
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hs
    have ht := (siteOf z).property
    rw [signMag, Q.magnitude]
    exact (List.mem_erase_of_ne (mem_erase.mp ht).1).mpr (rangeSite (mem_of_mem_erase ht))
  have total : (∑ x : ↥(active w), w x) = 0 := by
    simp only [weight_eq, sum_sub_distrib]
    rw [Equiv.sum_comp p.symm (fun x : ↥(active w) => (L x : ℤ)),
      Equiv.sum_comp p (fun x : ↥(active w) => (L x : ℤ)), sub_self]
  have signsZero : (zs.map sign).sum = 0 := by
    rw [sort_map_sum, sum_image lastInj.injOn]
    simpa [Function.comp_def, sign, inv] using sum_triple_signs hq qcards P total
  refine ⟨profiles, search_accepts covers (zs.map sign) Q.sign
    (by simp [zs, cb]) signsZero distinctSigns qIn available ?_⟩
  let L' (x : ↥(active w)) := L x
  have groupActive (i : T) {x : W} (hx : x ∈ group w i.val) : x ∈ active w :=
    group_active (mem_erase.mp (mem_of_mem_erase i.property)).1 hx
  have quartetActive {x : W} (hx : x ∈ group w q) : x ∈ active w :=
    group_active (mem_erase.mp hq).1 hx
  let : Nonempty ↥(active w) := ⟨⟨Q.a, quartetActive ((Q.cover _).mpr (Or.inl rfl))⟩⟩
  have rows_exact (a : ℕ) (s : ℤ) :
      (a, s) ∈ entries packing (zs.map sign) Q.sign ↔
        ∃ x : ↥(active w), L' x = a ∧ w x = s := by
    change (a, s) ∈ (tripleEntries (zs.map fun z => Triple.mk (first z) (second z) z)
      (zs.map sign) ++ quartet.zip [Q.sign, -Q.sign, -Q.sign, Q.sign]) ↔ _
    rw [tripleEntries_map, List.mem_append, List.mem_flatMap]
    have tripleRow (z : ℕ) (hz : z ∈ zs) :
        (a, s) ∈ [(first z, sign z), (second z, sign z), (z, -sign z)] ↔
          ∃ x, x ∈ group w (siteOf z).val ∧ L x = a ∧ w x = s := by
      have lastPair : (z, -sign z) = (L (TriplePacking.last P (siteOf z)), -sign z) :=
        Prod.ext (lastOf z (bz.mp hz)).symm rfl
      rw [lastPair]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        TriplePacking.cover P (siteOf z)]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨TriplePacking.first P (siteOf z), Or.inl rfl, rfl, TriplePacking.first_weight P _⟩
        · exact ⟨TriplePacking.second P (siteOf z), Or.inr (Or.inl rfl), rfl, TriplePacking.second_weight P _⟩
        · exact ⟨TriplePacking.last P (siteOf z), Or.inr (Or.inr rfl), rfl, TriplePacking.last_weight P _⟩
      · rintro ⟨x, rfl | rfl | rfl, rfl, rfl⟩
        · exact Or.inl ⟨rfl, TriplePacking.first_weight P _⟩
        · exact Or.inr (Or.inl ⟨rfl, TriplePacking.second_weight P _⟩)
        · exact Or.inr (Or.inr ⟨rfl, TriplePacking.last_weight P _⟩)
    have quartetRow :
        (a, s) ∈ quartet.zip [Q.sign, -Q.sign, -Q.sign, Q.sign] ↔
          ∃ x, x ∈ group w q ∧ L x = a ∧ w x = s := by
      obtain ⟨wa, wb, wc, wd⟩ := Q.weights
      simp only [quartet, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, Q.cover]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Q.a, Or.inl rfl, rfl, wa⟩
        · exact ⟨Q.b, Or.inr (Or.inl rfl), rfl, wb⟩
        · exact ⟨Q.c, Or.inr (Or.inr (Or.inl rfl)), rfl, wc⟩
        · exact ⟨Q.d, Or.inr (Or.inr (Or.inr rfl)), rfl, wd⟩
      · rintro ⟨x, rfl | rfl | rfl | rfl, rfl, rfl⟩
        · exact Or.inl ⟨rfl, wa⟩
        · exact Or.inr (Or.inl ⟨rfl, wb⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, wc⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, wd⟩))
    rw [quartetRow]
    constructor
    · rintro (⟨z, hz, hr⟩ | ⟨x, hx, eq, hw⟩)
      · obtain ⟨x, hx, eq, hw⟩ := (tripleRow z hz).mp hr
        exact ⟨⟨x, groupActive _ hx⟩, eq, hw⟩
      · exact ⟨⟨x, quartetActive hx⟩, eq, hw⟩
    · rintro ⟨x, rfl, rfl⟩
      have hsite : (w x).natAbs ∈ (magnitudes w).erase 0 :=
        mem_erase.mpr ⟨by simpa using (mem_active w x).mp x.property,
          mem_image_of_mem _ (mem_univ x.val)⟩
      by_cases he : (w x).natAbs = q
      · exact Or.inr ⟨x, mem_filter.mpr ⟨mem_univ _, he⟩, rfl, rfl⟩
      · let i : T := ⟨(w x).natAbs, mem_erase.mpr ⟨he, hsite⟩⟩
        let z := L (TriplePacking.last P i)
        have hz : z ∈ zs := bz.mpr (mem_image_of_mem _ (mem_univ i))
        refine Or.inl ⟨z, hz, (tripleRow z hz).mpr ⟨x, ?_, rfl, rfl⟩⟩
        rw [inv i]
        exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  apply passesWalks_of_perm p L' (fun x => w x)
    (entries packing (zs.map sign) Q.sign) (fun _ _ h => Subtype.ext (linj h)) fixed digon
  · intro x
    have h := fit x.val
    omega
  · exact weight_eq
  · exact rows_exact

end Geometry

private def arcs16 : Finset (Fin 16 × Fin 16) :=
  {(0, 3), (1, 4), (1, 5), (2, 3), (3, 13), (4, 0), (5, 6), (6, 7), (7, 2), (8, 12),
    (9, 8), (10, 15), (11, 9), (12, 11), (13, 1), (14, 10), (15, 14)}

private theorem small_attainment (k : ℕ) (hk : 16 ≤ k) :
    ∃ H : Digraph (Fin k),
      IsDDMLabeling (⊥ : Digraph (Fin 5)) (fun v => (v.val : ℤ) + 1) ∧
      UnshiftedAttachment 5 (⊥ : Digraph (Fin 5)) (fun v => (v.val : ℤ) + 1)
        H (label 5) ∧ edgeCount H = 17 := by
  have seed : UnshiftedAttachment 5 ⊥ (@baseLabel 5) (ofArcs arcs16) (label 5) :=
    seed_attachment (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨ha, hc⟩ := pad_attachment (edgeless_ddm 5) seed hk
  refine ⟨pad (ofArcs arcs16) (Fin.castLEEmb hk), edgeless_ddm 5,
    by simpa [Fintype.card_fin] using ha, ?_⟩
  rw [hc, edgeCount_ofArcs]
  decide +kernel

private theorem small_bounds_of_checks
    (checked : searchSmall 5 = false ∧ searchSmall 6 = false)
    {V W : Type} [Fintype V] [Fintype W] {G : Digraph V} {g : V → ℤ} {H : Digraph W}
    {h : W → ℤ} (hg : IsDDMLabeling G g) (ha : UnshiftedAttachment 5 G g H h)
    (small : Fintype.card W ≤ 17) : 16 ≤ Fintype.card W ∧ 17 ≤ edgeCount H := by
  classical
  let n := Fintype.card V
  let w := weight H h
  obtain ⟨labels, _, oriented, admissible, balance, sites⟩ := (unshiftedAttachment_iff hg).mp ha
  obtain ⟨e, he⟩ := highLabelEquiv rfl labels
  obtain ⟨bal, fit⟩ := balances hg admissible balance e he
  have hsites : ((magnitudes w).erase 0).card = 5 := (card_magnitudes w).trans sites
  have base : 5 ≤ n := by
    have h := card_le_card (show (magnitudes w).erase 0 ⊆ Icc 1 n from
      fun _ hx => mem_Icc.mpr (site_bounds fit hx))
    simpa [hsites, Nat.card_Icc] using h
  have activeCount : 16 ≤ (active w).card := active_gt_fifteen bal base small hsites
  refine ⟨activeCount.trans (card_le_univ _), ?_⟩
  by_contra! few
  have high (x : W) : (n : ℤ) < h x := by
    have := (labels.mapsTo (Set.mem_univ x)).1
    omega
  have bounded (x : W) : |w x| ≤ (n : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast fit x
  have budget : edgeCount H ≤ (active w).card := by omega
  have saturated : (active w).card = edgeCount H := (degree_saturation high bounded budget).1
  have count : (active w).card = 16 := by omega
  obtain ⟨p, fixed, digon, step⟩ := active_successor oriented high bounded budget
  have weight_eq (x : ↥(active w)) :
      w x = (ActualLabel n e (p.symm x) : ℤ) - ActualLabel n e (p x) := by
    change ∀ x, h x = (ActualLabel n e x : ℤ) at he
    simpa only [← he] using step x
  obtain ⟨profile, accepted⟩ := small_packing_of_perm bal hsites fit base small count p fixed
    digon weight_eq
  rcases profile with eq | eq
  · exact Bool.noConfusion ((checked.1.symm).trans (eq ▸ accepted))
  · exact Bool.noConfusion ((checked.2.symm).trans (eq ▸ accepted))

/-- Through order seventeen, an original unshifted five-site ornament can exist
only at orders sixteen and seventeen, where the minimum is seventeen arcs.
Both orders are attained on the consecutively labeled edgeless five-vertex base. -/
theorem five_sites_small_order_profile :
    (∀ {V W : Type} [Fintype V] [Fintype W] {G : Digraph V} {g : V → ℤ}
      {H : Digraph W} {h : W → ℤ}, IsDDMLabeling G g → UnshiftedAttachment 5 G g H h →
      Fintype.card W ≤ 17 → 16 ≤ Fintype.card W ∧ 17 ≤ edgeCount H) ∧
    (∀ k : ℕ, 16 ≤ k → k ≤ 17 → ∃ H : Digraph (Fin k),
      IsDDMLabeling (⊥ : Digraph (Fin 5)) (fun v => (v.val : ℤ) + 1) ∧
      UnshiftedAttachment 5 (⊥ : Digraph (Fin 5)) (fun v => (v.val : ℤ) + 1)
        H (label 5) ∧ edgeCount H = 17) :=
  ⟨fun hg ha hk => small_bounds_of_checks check_small_profiles hg ha hk,
    fun k hk _ => small_attainment k hk⟩

#print axioms five_sites_small_order_profile

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites
