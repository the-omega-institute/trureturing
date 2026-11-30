/- GID: D5/S3/Combinatorics/Graph/Reliability/TwoEdgeCuts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Reliability/TwoEdgeCuts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Excluding compatible two-edge cuts sharpens deletion and spanning-tree bounds. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.Reliability.CycleOverlap

/-! Cut-sensitive bounds for connected spanning deletions and labelled spanning trees. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Reliability.TwoEdgeCuts

open Finset Polynomial
open private deletable_iff_connected card_simple_edgeSet_le exists_edgeEnds_of_mem_simpleGraph
  from D5.S3.Combinatorics.Graph.Reliability.Cographic
open private binaryCycleBasis_card
  from D5.S3.Combinatorics.Graph.Reliability.Hilbert
open private mem_allBlockIndices coeff_mul_le
  from D5.S3.Combinatorics.Graph.Reliability.CycleOverlap

noncomputable section

variable {V E I : Type*} {G : Graph V E}
variable [DecidableEq I] [DecidableEq (Edges G)]

private def compatible {α : Type*} [DecidableEq α] (A B : Finset α) : Finset (Finset α) :=
  ((A ×ˢ B).filter (fun p => p.1 ≠ p.2)).image (fun p => {p.1, p.2})

private theorem mem_compatible {α : Type*} [DecidableEq α] {A B S : Finset α} :
    S ∈ compatible A B ↔ ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ ({a,b} : Finset α) = S := by
  simp only [compatible, mem_image, mem_filter, mem_product, Prod.exists]
  aesop

private def singleChoices {α : Type*} [DecidableEq α] (A : Finset α) : Finset (Finset α) :=
  insert ∅ (A.image fun a => {a})

private def allowedPairs (A B : Finset (Edges G)) : Finset (Finset (Edges G)) :=
  letI : ∀ S : Finset (Edges G), Decidable (¬ DisconnectedAfter G S) :=
    fun _ => Classical.propDecidable _
  (compatible A B).filter (fun S => ¬ DisconnectedAfter G S)

private def blockChoices (C : I → Finset (Edges G)) : (I ⊕ (I × I)) → Finset (Finset (Edges G))
  | .inl j => singleChoices (C j)
  | .inr (j,k) => singleChoices (C j ∪ C k) ∪ allowedPairs (C j) (C k)

omit [DecidableEq (Edges G)] in
private theorem disconnected_mono {S T : Finset (Edges G)} (h : S ⊆ T) :
    DisconnectedAfter G S → DisconnectedAfter G T := by
  rintro ⟨U, hU, hUc, hcut⟩
  exact ⟨U, hU, hUc, fun x hx y hy e he => h (hcut x hx y hy e he)⟩

private def part (S : Finset (Edges G)) (f : S ↪ I) (B : I ⊕ (I × I)) : Finset (Edges G) :=
  @Finset.filter _ (fun e => ∃ he : e ∈ S, f ⟨e,he⟩ ∈ blockIndices B)
    (fun _ => Classical.propDecidable _) S

omit [DecidableEq (Edges G)] in
private theorem mem_part {S : Finset (Edges G)} {f : S ↪ I} {B : (I ⊕ (I × I))} {e : Edges G} :
    e ∈ part S f B ↔ ∃ he : e ∈ S, f ⟨e,he⟩ ∈ blockIndices B := by
  simp only [part, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.choose, h⟩⟩

omit [DecidableEq (Edges G)] in
private theorem part_card_le (S : Finset (Edges G)) (f : S ↪ I) (B : I ⊕ (I × I)) :
    (part S f B).card ≤ (blockIndices B).card := by
  let g (e : part S f B) : blockIndices B :=
    ⟨f ⟨e.1, (mem_part.mp e.2).choose⟩, (mem_part.mp e.2).choose_spec⟩
  apply card_le_card_of_injective (f := g)
  intro a b h
  apply Subtype.ext
  exact congrArg (fun e : S => e.1) (f.injective (congrArg Subtype.val h))

private theorem part_allowed {C : I → Finset (Edges G)} {S : Finset (Edges G)} (f : S ↪ I)
    (hf : ∀ e : S, e.1 ∈ C (f e)) (hS : ¬ DisconnectedAfter G S) (B : I ⊕ (I × I)) :
    part S f B ∈ blockChoices C B := by
  classical
  have hm {e} (he : e ∈ part S f B) :
      ∃ hs : e ∈ S, f ⟨e,hs⟩ ∈ blockIndices B ∧ e ∈ C (f ⟨e,hs⟩) := by
    obtain ⟨hs, hi⟩ := mem_part.mp he
    exact ⟨hs, hi, hf ⟨e,hs⟩⟩
  have hb := part_card_le S f B
  by_cases h0 : (part S f B).card = 0
  · rw [card_eq_zero.mp h0]
    cases B <;> simp [blockChoices, singleChoices]
  by_cases h1 : (part S f B).card = 1
  · obtain ⟨e, he⟩ := card_eq_one.mp h1
    obtain ⟨hs, hi, hc⟩ := hm (he.symm ▸ mem_singleton_self e)
    rw [he]
    rcases B with j | ⟨j,k⟩
    · simp [blockIndices] at hi
      exact mem_insert_of_mem (mem_image_of_mem _ (hi ▸ hc))
    · simp [blockIndices] at hi
      apply mem_union_left
      rcases hi with hi | hi
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_union_left _ (hi ▸ hc)))
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_union_right _ (hi ▸ hc)))
  rcases B with j | ⟨j,k⟩
  · simp [blockIndices] at hb
    omega
  · have hle : (part S f (.inr (j,k))).card ≤ 2 :=
      hb.trans (by rcases card_pair_eq_one_or_two (a := j) (b := k) with h | h <;> simp [blockIndices, h])
    have h2 : (part S f (.inr (j,k))).card = 2 := by omega
    obtain ⟨a,b,hab,hpair⟩ := card_eq_two.mp h2
    have ha : a ∈ part S f (.inr (j,k)) := hpair.symm ▸ by simp
    have hb' : b ∈ part S f (.inr (j,k)) := hpair.symm ▸ by simp
    obtain ⟨has, hai, hac⟩ := hm ha
    obtain ⟨hbs, hbi, hbc⟩ := hm hb'
    have hne : f ⟨a,has⟩ ≠ f ⟨b,hbs⟩ :=
      fun h => hab (congrArg Subtype.val (f.injective h))
    simp [blockIndices] at hai hbi
    apply mem_union_right
    simp only [allowedPairs, mem_filter]
    refine ⟨mem_compatible.mpr ?_, fun h => hS (disconnected_mono
      (fun _ hx => (mem_part.mp hx).choose) h)⟩
    rcases hai with hai | hai <;> rcases hbi with hbi | hbi
    · exact (hne (hai.trans hbi.symm)).elim
    · exact ⟨a, hai ▸ hac, b, hbi ▸ hbc, hab, hpair.symm⟩
    · exact ⟨b, hbi ▸ hbc, a, hai ▸ hac, hab.symm, by simpa [pair_comm] using hpair.symm⟩
    · exact (hne (hai.trans hbi.symm)).elim

private def profiles {α : Type*} [DecidableEq α] : List (Finset α) → Finset (List α)
  | [] => {[]}
  | A :: L => (A ×ˢ profiles L).map
      ⟨fun p => p.1 :: p.2, fun _ _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

private def weight {α : Type*} (w : α → ℕ) (P : List α) : ℕ := (P.map w).sum

private def countingPolynomial {α : Type*} (w : α → ℕ) (A : Finset α) : Polynomial ℕ :=
  ∑ a ∈ A, monomial (w a) (1 : ℕ)

private theorem coeff_countingPolynomial {α : Type*} (w : α → ℕ) (A : Finset α) (n : ℕ) :
    (countingPolynomial w A).coeff n = (A.filter (fun a => w a = n)).card := by
  classical
  simp only [countingPolynomial, finsetSum_coeff, coeff_monomial]
  rw [← sum_filter]
  simp

private theorem profiles_polynomial {α : Type*} [DecidableEq α] (w : α → ℕ)
    (L : List (Finset α)) :
    countingPolynomial (weight w) (profiles L) = (L.map (countingPolynomial w)).prod := by
  induction L with
  | nil => simp [countingPolynomial, profiles, weight, monomial_zero_left]
  | cons A L ih =>
    simp only [List.map_cons, List.prod_cons, ← ih]
    simp only [profiles, countingPolynomial, sum_map]
    rw [Finset.sum_mul, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    change monomial (weight w (a :: b)) 1 = _
    simp [weight, monomial_mul_monomial]

private def recover (P : List (Finset (Edges G))) : Finset (Edges G) :=
  P.foldr (· ∪ ·) ∅

private theorem mem_recover {P : List (Finset (Edges G))} {e : Edges G} :
    e ∈ recover P ↔ ∃ p ∈ P, e ∈ p := by
  induction P with
  | nil => simp [recover]
  | cons a P ih =>
      change e ∈ a ∪ recover P ↔ _
      simp [ih, or_and_right, exists_or, eq_comm]

private theorem profile_weight (S : Finset (Edges G)) (f : S ↪ I) (L : List (I ⊕ (I × I)))
    (hL : L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B))) :
    weight Finset.card (L.map (part S f)) = (recover (L.map (part S f))).card := by
  induction L with
  | nil => simp [recover, weight]
  | cons B L ih =>
    rw [List.pairwise_cons] at hL
    change (part S f B).card + weight Finset.card (L.map (part S f)) =
      (part S f B ∪ recover (L.map (part S f))).card
    rw [ih hL.2, card_union_of_disjoint]
    apply disjoint_left.mpr
    intro e he hrec
    obtain ⟨p, hp, hep⟩ := mem_recover.mp hrec
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, hb⟩ := mem_part.mp he
    obtain ⟨_, hd⟩ := mem_part.mp hep
    exact disjoint_left.mp (hL.1 D hD) hb hd

private theorem profile_recovers (S : Finset (Edges G)) (f : S ↪ I) [Fintype I]
    (L : List (I ⊕ (I × I))) (hCover : allBlockIndices L = univ) :
    recover (L.map (part S f)) = S := by
  ext e
  rw [mem_recover]
  constructor
  · rintro ⟨p, hp, hep⟩
    obtain ⟨D, _, rfl⟩ := List.mem_map.mp hp
    exact (mem_part.mp hep).choose
  · intro he
    have h : f ⟨e,he⟩ ∈ allBlockIndices L := by rw [hCover]; simp
    obtain ⟨B, hB, hfB⟩ := mem_allBlockIndices.mp h
    exact ⟨_, List.mem_map_of_mem hB, mem_part.mpr ⟨he,hfB⟩⟩

private theorem profile_admissible {C : I → Finset (Edges G)} {S : Finset (Edges G)} (f : S ↪ I)
    (hf : ∀ e : S, e.1 ∈ C (f e)) (hS : ¬ DisconnectedAfter G S) (L : List (I ⊕ (I × I))) :
    L.map (part S f) ∈ profiles (L.map (blockChoices C)) := by
  induction L with
  | nil => simp [profiles]
  | cons B L ih =>
    apply mem_map.mpr
    exact ⟨(part S f B, L.map (part S f)), mem_product.mpr ⟨part_allowed f hf hS B, ih⟩, rfl⟩

/-- Sets of exactly `n` edge labels whose deletion preserves spanning connectivity. -/
def connectedDeletions (G : Graph V E) [Fintype (Edges G)] (n : ℕ) :
    Finset (Finset (Edges G)) :=
  letI : ∀ S : Finset (Edges G), Decidable (spanningDeletion G S).toSimpleGraph.Connected :=
    fun _ => Classical.propDecidable _
  ((univ : Finset (Edges G)).powersetCard n).filter
    (fun S => (spanningDeletion G S).toSimpleGraph.Connected)

private theorem direct_deletion_bound [Fintype (Edges G)] [Fintype I]
    {C : I → Finset (Edges G)} (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected)
    (L : List (I ⊕ (I × I)))
    (hDisj : L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B)))
    (hCover : allBlockIndices L = univ) (n : ℕ) :
    (connectedDeletions G n).card ≤
      ((L.map (fun B => countingPolynomial Finset.card (blockChoices C B))).prod).coeff n := by
  classical
  let : Nonempty (Vertices G) := hG.nonempty
  have memD {S : Finset (Edges G)} (hS : S ∈ connectedDeletions G n) :
      S.card = n ∧ (spanningDeletion G S).toSimpleGraph.Connected := by
    simpa [connectedDeletions] using hS
  have getMatch (S : Finset (Edges G)) (hS : S ∈ connectedDeletions G n) :
      ∃ f : S ↪ I, ∀ e : S, e.1 ∈ C (f e) :=
    hC.matching hG S ((deletable_iff_connected S).mpr (memD hS).2)
  change (connectedDeletions G n).card ≤
    ((L.map (countingPolynomial Finset.card ∘ blockChoices C)).prod).coeff n
  rw [← List.map_map, ← profiles_polynomial, coeff_countingPolynomial]
  let g (S : connectedDeletions G n) :
      {P // P ∈ (profiles (L.map (blockChoices C))).filter (fun P => weight Finset.card P = n)} :=
    ⟨L.map (part S.1 (getMatch S.1 S.2).choose), by
      have hconn := (deletable_iff_connected S.1).mpr (memD S.2).2
      exact mem_filter.mpr ⟨profile_admissible _ (getMatch S.1 S.2).choose_spec hconn L,
        (profile_weight S.1 _ L hDisj).trans (by rw [profile_recovers S.1 _ L hCover, (memD S.2).1])⟩⟩
  apply card_le_card_of_injective (f := g)
  intro S T heq
  apply Subtype.ext
  have h := congrArg (fun P => recover P.1) heq
  change recover (L.map (part S.1 (getMatch S.1 S.2).choose)) =
    recover (L.map (part T.1 (getMatch T.1 T.2).choose)) at h
  simpa only [profile_recovers _ _ L hCover] using h

section PairCounts

variable {α : Type*} [DecidableEq α]

private theorem pair_eq_pair_cases {a b x y : α} (hab : a ≠ b)
    (h : ({x,y} : Finset α) = {a,b}) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hx : x = a ∨ x = b := by simpa only [mem_insert, mem_singleton] using
    (show x ∈ ({a,b} : Finset α) by rw [← h]; exact mem_insert_self _ _)
  have hy : y = a ∨ y = b := by simpa only [mem_insert, mem_singleton] using
    (show y ∈ ({a,b} : Finset α) by rw [← h]; exact mem_insert_of_mem (mem_singleton_self _))
  have hxy : x ≠ y := card_pair_eq_two_iff.mp (by rw [h, card_pair hab])
  aesop

private theorem compatible_card (A B : Finset α) :
    (compatible A B).card = A.card * B.card - (A ∩ B).card - (A ∩ B).card.choose 2 := by
  classical
  let P := (A ×ˢ B).filter (fun p => p.1 ≠ p.2)
  let f : α × α → Finset α := fun p => {p.1,p.2}
  let T := A ∩ B
  have hdiag : ((A ×ˢ B).filter fun p => p.1 = p.2).card = T.card := by
    apply card_nbij Prod.fst
    · rintro ⟨a,b⟩ h
      simp only [mem_coe, mem_filter, mem_product] at h
      exact mem_inter.mpr ⟨h.1.1, h.2 ▸ h.1.2⟩
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd hac
      simp only [mem_coe, mem_filter, mem_product] at hab hcd
      exact Prod.ext hac (hab.2.symm.trans (hac.trans hcd.2))
    · intro a ha
      obtain ⟨haA,haB⟩ := mem_inter.mp ha
      exact ⟨(a,a), mem_filter.mpr ⟨mem_product.mpr ⟨haA,haB⟩, rfl⟩, rfl⟩
  have hp : P.card + T.card = A.card * B.card := by
    have h := card_filter_add_card_filter_not (s := A ×ˢ B) (fun p => p.1 = p.2)
    rw [hdiag, card_product, add_comm] at h
    exact h
  have hfib (S : Finset α) (hS : S ∈ compatible A B) :
      (P.filter fun p => f p = S).card = 1 + if S ⊆ T then 1 else 0 := by
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_compatible.mp hS
    have eqF : (P.filter fun p => f p = {a,b}) =
        insert (a,b) (({(b,a)} : Finset (α × α)).filter fun _ => b ∈ A ∧ a ∈ B) := by
      ext ⟨x,y⟩
      simp only [P, f, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hm,hne⟩,heq⟩
        rcases pair_eq_pair_cases hab heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inl ⟨rfl,rfl⟩
        · exact Or.inr ⟨⟨rfl,rfl⟩,hm⟩
      · rintro (⟨rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,hm⟩)
        · exact ⟨⟨⟨ha,hb⟩,hab⟩,rfl⟩
        · exact ⟨⟨hm,hab.symm⟩,pair_comm _ _⟩
    have hsub : ({a,b} : Finset α) ⊆ T ↔ b ∈ A ∧ a ∈ B := by
      simp only [insert_subset_iff, singleton_subset_iff, T, mem_inter, ha, hb, true_and, and_true]
      exact and_comm
    rw [eqF]
    by_cases h : b ∈ A ∧ a ∈ B
    · simp [h, hsub.mpr h, hab]
    · simp [h, mt hsub.mp h]
  have hextra : ((compatible A B).filter fun S => S ⊆ T) = T.powersetCard 2 := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨hS,hst⟩
      obtain ⟨a,_,b,_,hab,rfl⟩ := mem_compatible.mp hS
      exact ⟨hst,card_pair hab⟩
    · rintro ⟨hst,hcard⟩
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
      exact ⟨mem_compatible.mpr ⟨a, (mem_inter.mp (hst (by simp))).1,
        b, (mem_inter.mp (hst (by simp))).2, hab, rfl⟩,hst⟩
  have hcount : P.card = (compatible A B).card + T.card.choose 2 := by
    calc
      P.card = ∑ S ∈ compatible A B, (P.filter fun p => f p = S).card :=
        card_eq_sum_card_fiberwise (f := f) (fun _ hp => mem_image_of_mem f hp)
      _ = ∑ S ∈ compatible A B, (1 + if S ⊆ T then 1 else 0) :=
        sum_congr rfl hfib
      _ = (compatible A B).card + T.card.choose 2 := by
        rw [sum_add_distrib, ← sum_filter, hextra]
        simp
  change (compatible A B).card = A.card * B.card - T.card - T.card.choose 2
  omega

private theorem compatible_card_two {A B S : Finset α} (h : S ∈ compatible A B) : S.card = 2 := by
  obtain ⟨a,_,b,_,hab,rfl⟩ := mem_compatible.mp h
  exact card_pair hab

private theorem singleChoices_polynomial (A : Finset α) :
    countingPolynomial Finset.card (singleChoices A) = 1 + monomial 1 A.card := by
  classical
  have hz : (∅ : Finset α) ∉ A.image (fun a => {a}) := by simp
  rw [countingPolynomial, singleChoices, sum_insert hz, sum_image]
  · simp only [card_empty, card_singleton, sum_const, ← map_nsmul]
    simp
  · intro a ha b hb h
    simpa using h

end PairCounts

private def excludedPairs (A B : Finset (Edges G)) : Finset (Finset (Edges G)) :=
  @Finset.filter _ (DisconnectedAfter G) (fun _ => Classical.propDecidable _) (compatible A B)

private theorem allowedPairs_card (A B : Finset (Edges G)) :
    (allowedPairs A B).card =
      A.card * B.card - (A ∩ B).card - (A ∩ B).card.choose 2 - (excludedPairs A B).card := by
  classical
  have h := card_filter_add_card_filter_not (s := compatible A B) (DisconnectedAfter G)
  have h' : (excludedPairs A B).card + (allowedPairs A B).card = (compatible A B).card := by
    have he : excludedPairs A B = (compatible A B).filter (DisconnectedAfter G) := by
      ext S
      simp only [excludedPairs, mem_filter]
    have ha : allowedPairs A B = ((compatible A B).filter fun S => ¬ DisconnectedAfter G S) := by
      ext S
      simp only [allowedPairs, mem_filter]
    rwa [he, ha]
  rw [compatible_card] at h'
  omega

/-- Counts choices of zero, one or two labels in a block. When `corrected` is true,
compatible pairs whose deletion disconnects the graph are excluded. -/
def cutFactor (C : I → Finset (Edges G)) (corrected : Bool) : (I ⊕ (I × I)) → Polynomial ℕ
  | .inl j => 1 + monomial 1 (C j).card
  | .inr (j,k) =>
    let A := C j
    let B := C k
    let t := (A ∩ B).card
    let cuts := if corrected then (excludedPairs A B).card else 0
    1 + monomial 1 (A.card + B.card - t) +
      monomial 2 (A.card * B.card - t - t.choose 2 - cuts)

omit [DecidableEq I] in
private theorem corrected_factor_exact (C : I → Finset (Edges G)) (B : I ⊕ (I × I)) :
    countingPolynomial Finset.card (blockChoices C B) = cutFactor C true B := by
  classical
  rcases B with j | ⟨j,k⟩
  · exact singleChoices_polynomial _
  · have hdisj : Disjoint (singleChoices (C j ∪ C k)) (allowedPairs (C j) (C k)) := by
      apply disjoint_left.mpr
      intro S hS hP
      simp only [allowedPairs, mem_filter] at hP
      have h2 := compatible_card_two hP.1
      obtain rfl | hs := mem_insert.mp hS
      · simp at h2
      · obtain ⟨e,_,rfl⟩ := mem_image.mp hs
        simp at h2
    have hsum : countingPolynomial Finset.card (allowedPairs (C j) (C k)) =
        monomial 2 (allowedPairs (C j) (C k)).card := by
      unfold countingPolynomial
      rw [sum_congr rfl (fun S hS => by
        simp only [allowedPairs, mem_filter] at hS
        rw [compatible_card_two hS.1]), sum_const, ← map_nsmul]
      simp
    have hunion := card_inter_add_card_union (C j) (C k)
    simp only [blockChoices, cutFactor, ite_true]
    change countingPolynomial Finset.card
      (singleChoices (C j ∪ C k) ∪ allowedPairs (C j) (C k)) = _
    rw [show countingPolynomial Finset.card
        (singleChoices (C j ∪ C k) ∪ allowedPairs (C j) (C k)) =
        countingPolynomial Finset.card (singleChoices (C j ∪ C k)) +
          countingPolynomial Finset.card (allowedPairs (C j) (C k)) from sum_union hdisj]
    rw [singleChoices_polynomial, hsum, allowedPairs_card]
    have h : (C j ∪ C k).card = (C j).card + (C k).card - (C j ∩ C k).card := by omega
    rw [h]

private theorem exact_connected_deletion_bound [Fintype (Edges G)] [Fintype I]
    {C : I → Finset (Edges G)} (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected)
    (L : List (I ⊕ (I × I)))
    (hDisj : L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B)))
    (hCover : allBlockIndices L = univ) (n : ℕ) :
    (connectedDeletions G n).card ≤ ((L.map (cutFactor C true)).prod).coeff n := by
  simpa only [corrected_factor_exact] using direct_deletion_bound hC hG L hDisj hCover n

/-- The number of unordered compatible two-label cuts in a paired block, and zero in a singleton. -/
def blockCuts (C : I → Finset (Edges G)) : (I ⊕ (I × I)) → ℕ
  | .inl _ => 0
  | .inr (j,k) => (excludedPairs (C j) (C k)).card

omit [DecidableEq I] in
private theorem cutFactor_add (C : I → Finset (Edges G)) (B : I ⊕ (I × I)) :
    cutFactor C false B = cutFactor C true B + monomial 2 (blockCuts C B) := by
  classical
  rcases B with j | ⟨j,k⟩
  · simp [cutFactor, blockCuts]
  · let K := (excludedPairs (C j) (C k)).card
    let q := (C j).card * (C k).card - (C j ∩ C k).card - (C j ∩ C k).card.choose 2
    have hle : K ≤ q := by
      dsimp only [q]
      rw [← compatible_card]
      unfold K excludedPairs
      exact card_filter_le _ _
    change 1 + monomial 1 _ + monomial 2 (q - 0) =
      1 + monomial 1 _ + monomial 2 (q - K) + monomial 2 K
    rw [Nat.sub_zero, add_assoc (1 + monomial 1 _), ← map_add, Nat.sub_add_cancel hle]

/-- The product of the single-block factors for a list of basis-index blocks. -/
def cutProduct (C : I → Finset (Edges G)) (corrected : Bool) (L : List (I ⊕ (I × I))) :
    Polynomial ℕ := (L.map (cutFactor C corrected)).prod

omit [DecidableEq I] in
private theorem cutProduct_le (C : I → Finset (Edges G)) (L : List (I ⊕ (I × I))) (n : ℕ) :
    (cutProduct C true L).coeff n ≤ (cutProduct C false L).coeff n := by
  induction L generalizing n with
  | nil => rfl
  | cons B L ih =>
    change (cutFactor C true B * cutProduct C true L).coeff n ≤
      (cutFactor C false B * cutProduct C false L).coeff n
    apply coeff_mul_le
    · intro k
      rw [cutFactor_add, coeff_add]
      exact Nat.le_add_right _ _
    · exact ih

omit [DecidableEq I] in
private theorem cutProduct_const (C : I → Finset (Edges G)) (h : Bool) (L : List (I ⊕ (I × I))) :
    (cutProduct C h L).coeff 0 = 1 := by
  induction L with
  | nil => simp [cutProduct]
  | cons B L ih =>
    change (cutFactor C h B * cutProduct C h L).coeff 0 = 1
    rw [mul_coeff_zero, ih, mul_one]
    rcases B with j | ⟨j,k⟩ <;> simp [cutFactor, coeff_add, coeff_monomial]

omit [DecidableEq I] in
private theorem cutProduct_strict_at_two (C : I → Finset (Edges G)) (L : List (I ⊕ (I × I)))
    (hex : ∃ B ∈ L, 0 < blockCuts C B) :
    (cutProduct C true L).coeff 2 < (cutProduct C false L).coeff 2 := by
  induction L with
  | nil => simp at hex
  | cons B L ih =>
    change (cutFactor C true B * cutProduct C true L).coeff 2 <
      (cutFactor C false B * cutProduct C false L).coeff 2
    have hc : (cutFactor C true B).coeff 0 = 1 := by
      rcases B with j | ⟨j,k⟩ <;> simp [cutFactor, coeff_add, coeff_monomial]
    rw [cutFactor_add, add_mul, coeff_add]
    by_cases hk : 0 < blockCuts C B
    · have hmon : (monomial 2 (blockCuts C B) * cutProduct C false L).coeff 2 =
          blockCuts C B := by
        rw [mul_comm]
        exact (coeff_mul_monomial (cutProduct C false L) 2 0 (blockCuts C B)).trans
          (by rw [cutProduct_const, one_mul])
      have hle := coeff_mul_le (cutFactor C true B) (cutProduct C true L)
        (cutFactor C true B) (cutProduct C false L) (fun _ => le_rfl) (cutProduct_le C L) 2
      omega
    · have ht : ∃ B ∈ L, 0 < blockCuts C B := by
        obtain ⟨D,hD,hd⟩ := hex
        rcases List.mem_cons.mp hD with rfl | hD
        · contradiction
        · exact ⟨D,hD,hd⟩
      apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
      rw [coeff_mul, coeff_mul]
      apply Finset.sum_lt_sum
      · intro p hp
        exact Nat.mul_le_mul_left _ (cutProduct_le C L p.2)
      · refine ⟨(0,2), by simp, ?_⟩
        simpa [hc] using ih ht

private def capacity : (I ⊕ (I × I)) → ℕ
  | .inl _ => 1
  | .inr _ => 2

private theorem capacity_sum (L : List (I ⊕ (I × I)))
    (hL : ∀ j k, Sum.inr (j,k) ∈ L → j ≠ k)
    (hDisj : L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B))) :
    (L.map capacity).sum = (allBlockIndices L).card := by
  induction L with
  | nil => simp [allBlockIndices]
  | cons B L ih =>
    obtain ⟨hb,hd⟩ := List.pairwise_cons.mp hDisj
    have hdis : Disjoint (blockIndices B) (allBlockIndices L) := by
      apply disjoint_left.mpr
      intro j hj hm
      obtain ⟨D,hD,hjD⟩ := mem_allBlockIndices.mp hm
      exact disjoint_left.mp (hb D hD) hj hjD
    have hcap : capacity B = (blockIndices B).card := by
      rcases B with j | ⟨j,k⟩
      · simp [capacity, blockIndices]
      · exact (card_pair (hL j k List.mem_cons_self)).symm
    simp only [List.map_cons, List.sum_cons, allBlockIndices]
    rw [card_union_of_disjoint hdis, hcap, ih (fun j k hm => hL j k (List.mem_cons_of_mem _ hm)) hd]

omit [DecidableEq I] in
private theorem cutFactor_degree_le (C : I → Finset (Edges G)) (h : Bool) (B : I ⊕ (I × I)) :
    (cutFactor C h B).natDegree ≤ capacity B := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rcases B with j | ⟨j,k⟩ <;>
    simp only [capacity] at hn <;>
    simp [cutFactor, coeff_add, coeff_monomial, coeff_one, show n ≠ 0 by omega,
      show 1 ≠ n by omega]
  split <;> omega

omit [DecidableEq I] in
private theorem cutProduct_top (C : I → Finset (Edges G)) (h : Bool) (L : List (I ⊕ (I × I))) :
    (cutProduct C h L).natDegree ≤ (L.map capacity).sum ∧
    (cutProduct C h L).coeff (L.map capacity).sum =
      (L.map fun B => (cutFactor C h B).coeff (capacity B)).prod := by
  induction L with
  | nil => simp [cutProduct]
  | cons B L ih =>
    change (cutFactor C h B * cutProduct C h L).natDegree ≤ capacity B + (L.map capacity).sum ∧
      (cutFactor C h B * cutProduct C h L).coeff (capacity B + (L.map capacity).sum) =
      (cutFactor C h B).coeff (capacity B) *
        (L.map fun B => (cutFactor C h B).coeff (capacity B)).prod
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add (cutFactor_degree_le C h B) ih.1),
      (coeff_mul_add_eq_of_natDegree_le (cutFactor_degree_le C h B) ih.1).trans
        (by rw [ih.2])⟩

private theorem product_strict_of_positive {α : Type*} (L : List α) (p q : α → ℕ)
    (hle : ∀ a ∈ L, p a ≤ q a) (hpos : ∀ a ∈ L, 0 < q a)
    (hlt : ∃ a ∈ L, p a < q a) : (L.map p).prod < (L.map q).prod := by
  induction L with
  | nil => simp at hlt
  | cons a L ih =>
    change p a * (L.map p).prod < q a * (L.map q).prod
    obtain ⟨b,hb,hbp⟩ := hlt
    have htail : ∀ b ∈ L, 0 < q b := fun b hb => hpos b (List.mem_cons_of_mem _ hb)
    rcases List.mem_cons.mp hb with rfl | hb
    · have hp : 0 < (L.map q).prod := by
        apply List.prod_pos
        intro n hn
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
        exact htail b hb
      exact lt_of_le_of_lt
        (Nat.mul_le_mul_left _ (List.prod_le_prod (fun b hb => hle b (List.mem_cons_of_mem _ hb))))
        (Nat.mul_lt_mul_of_pos_right hbp hp)
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (hle a List.mem_cons_self))
        (Nat.mul_lt_mul_of_pos_left
          (ih (fun b hb => hle b (List.mem_cons_of_mem _ hb)) htail ⟨b,hb,hbp⟩)
          (hpos a List.mem_cons_self))

private theorem cutProduct_strict_at_rank [Fintype (Edges G)] [Fintype (Vertices G)] [Fintype I]
    {C : I → Finset (Edges G)} (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected)
    (L : List (I ⊕ (I × I)))
    (hL : ∀ j k, Sum.inr (j,k) ∈ L → j ≠ k)
    (hDisj : L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B)))
    (hCover : allBlockIndices L = univ) (hex : ∃ B ∈ L, 0 < blockCuts C B) :
    (cutProduct C true L).coeff (Fintype.card (Edges G) + 1 - Fintype.card (Vertices G)) <
      (cutProduct C false L).coeff (Fintype.card (Edges G) + 1 - Fintype.card (Vertices G)) := by
  classical
  let : Nonempty (Vertices G) := hG.nonempty
  let r := Fintype.card (Edges G) + 1 - Fintype.card (Vertices G)
  change (cutProduct C true L).coeff r < (cutProduct C false L).coeff r
  have hr : (L.map capacity).sum = r := by
    rw [capacity_sum L hL hDisj, hCover, card_univ, binaryCycleBasis_card hC hG]
  obtain ⟨S,hS,hsize⟩ := exists_deletable_of_rank_size hG
  have hS' : S ∈ connectedDeletions G r := by
    simp [connectedDeletions, hsize, r, (deletable_iff_connected S).mp hS]
  have hp := (card_pos.mpr ⟨S,hS'⟩).trans_le (exact_connected_deletion_bound hC hG L hDisj hCover r)
  change 0 < (cutProduct C true L).coeff r at hp
  have hq := hp.trans_le (cutProduct_le C L r)
  rw [← hr, (cutProduct_top C false L).2] at hq
  rw [← hr, (cutProduct_top C true L).2, (cutProduct_top C false L).2]
  apply product_strict_of_positive
  · intro B hB
    rw [cutFactor_add, coeff_add]
    exact Nat.le_add_right _ _
  · intro B hB
    by_contra! h
    have hz : 0 ∈ (L.map fun B => (cutFactor C false B).coeff (capacity B)) :=
      List.mem_map.mpr ⟨B,hB,Nat.eq_zero_of_le_zero h⟩
    exact (Nat.ne_of_gt hq) (List.prod_eq_zero hz)
  · obtain ⟨B,hB,hpos⟩ := hex
    refine ⟨B,hB,?_⟩
    rcases B with j | ⟨j,k⟩
    · simp [blockCuts] at hpos
    · rw [cutFactor_add, coeff_add]
      simpa [capacity, coeff_monomial] using hpos

/-- The underlying simple graph is a tree, and each tree edge has exactly one
surviving label. The endpoint-preserving bijection excludes loops and parallel duplicates. -/
def IsLabelledTree (H : Graph V E) : Prop :=
  H.toSimpleGraph.IsTree ∧ ∃ f : Edges H ≃ H.toSimpleGraph.edgeSet,
    ∀ e, (f e).1 = edgeEnds e

private theorem spanningDeletion_tree_iff [Fintype (Edges G)] [Fintype (Vertices G)]
    (hG : G.toSimpleGraph.Connected) (S : Finset (Edges G)) :
    IsLabelledTree (spanningDeletion G S) ↔
      (spanningDeletion G S).toSimpleGraph.Connected ∧
        S.card = Fintype.card (Edges G) + 1 - Fintype.card (Vertices G) := by
  classical
  let H := spanningDeletion G S
  let : Fintype (Vertices H) := ‹Fintype (Vertices G)›
  change IsLabelledTree H ↔ H.toSimpleGraph.Connected ∧ _
  let surviving : Edges H ≃ {e : Edges G // e ∉ S} :=
    { toFun := fun e => ⟨⟨e.1, e.2.1⟩, fun he => e.2.2 ⟨⟨e.1, e.2.1⟩, he, rfl⟩⟩
      invFun := fun e => ⟨e.1.1, e.1.2, by simpa [H, spanningDeletion] using e.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Finite (Edges H) := Finite.of_equiv _ surviving.symm
  have hsurv : Nat.card (Edges H) = Fintype.card (Edges G) - S.card := by
    rw [Nat.card_congr surviving, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_coe]
  have hS := card_le_univ S
  have hV : 0 < Fintype.card (Vertices G) := Fintype.card_pos_iff.mpr hG.nonempty
  have hnv : Nat.card (Vertices H) = Fintype.card (Vertices G) := Nat.card_eq_fintype_card
  constructor
  · rintro ⟨ht,e,_⟩
    obtain ⟨hconn,hcount⟩ := SimpleGraph.isTree_iff_connected_and_card.mp ht
    rw [← Nat.card_congr e, hsurv, hnv] at hcount
    exact ⟨hconn, by omega⟩
  · rintro ⟨hconn,hsize⟩
    let lift (a : H.toSimpleGraph.edgeSet) : Edges H :=
      (exists_edgeEnds_of_mem_simpleGraph le_rfl a).choose
    have hEnds (a : H.toSimpleGraph.edgeSet) : edgeEnds (lift a) = a.1 :=
      (exists_edgeEnds_of_mem_simpleGraph le_rfl a).choose_spec
    have hinj : Function.Injective lift := by
      intro a b hab
      exact Subtype.ext ((hEnds a).symm.trans ((congrArg edgeEnds hab).trans (hEnds b)))
    let : Finite H.toSimpleGraph.edgeSet := Finite.of_injective lift hinj
    let : Fintype H.toSimpleGraph.edgeSet := Fintype.ofFinite _
    let : Fintype (Edges H) := Fintype.ofFinite _
    have hlower := hconn.card_vert_le_card_edgeSet_add_one
    have hupper := card_simple_edgeSet_le H
    change Nat.card (Vertices H) ≤ Nat.card H.toSimpleGraph.edgeSet + 1 at hlower
    rw [hnv] at hlower
    have heq : Nat.card H.toSimpleGraph.edgeSet = Nat.card (Edges H) := by omega
    have hbij := (Fintype.bijective_iff_injective_and_card lift).mpr
      ⟨hinj, by simpa only [Nat.card_eq_fintype_card] using heq⟩
    let equiv := Equiv.ofBijective lift hbij
    refine ⟨SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩,
      equiv.symm, fun e => ?_⟩
    · rw [heq, hsurv, hnv]
      omega
    · exact (hEnds (equiv.symm e)).symm.trans (congrArg edgeEnds (equiv.apply_symm_apply e))

/-- Surviving label sets that form spanning trees on the original vertices. -/
def spanningTrees (G : Graph V E) [Fintype (Edges G)] [DecidableEq (Edges G)] :
    Finset (Finset (Edges G)) :=
  @Finset.filter _ (fun K => IsLabelledTree (spanningDeletion G Kᶜ))
    (fun _ => Classical.propDecidable _) (univ.powerset)

private theorem spanningTrees_card [Fintype (Edges G)] [Fintype (Vertices G)]
    (hG : G.toSimpleGraph.Connected) :
    (spanningTrees G).card =
      (connectedDeletions G (Fintype.card (Edges G) + 1 - Fintype.card (Vertices G))).card := by
  classical
  apply card_nbij' (fun K => Kᶜ) (fun S => Sᶜ)
  · intro K hK
    simp only [mem_coe, spanningTrees, mem_filter] at hK
    obtain ⟨hc, hs⟩ := (spanningDeletion_tree_iff hG Kᶜ).mp hK.2
    simp [connectedDeletions, hc, hs]
  · intro S hS
    simp only [mem_coe, connectedDeletions, mem_filter, mem_powersetCard] at hS
    simp only [mem_coe, spanningTrees, mem_filter, mem_powerset, subset_univ, true_and]
    rw [compl_compl]
    exact (spanningDeletion_tree_iff hG S).mpr ⟨hS.2, hS.1.2⟩
  · intro _ _
    simp
  · intro _ _
    simp

/-- The cut-corrected product bounds all connected spanning deletion counts.
At cycle rank the deletion count equals the labelled spanning-tree count.
A compatible two-edge cut makes the coefficient bound strict in degree two and at cycle rank. -/
theorem connected_deletions_and_spanning_trees_le_cut_product [Fintype (Edges G)] [Fintype (Vertices G)] [Fintype I]
    {C : I → Finset (Edges G)} (hC : IsBinaryCycleBasis C) (hG : G.toSimpleGraph.Connected)
    (L : List (I ⊕ (I × I)))
    (hPairs : ∀ j k, Sum.inr (j,k) ∈ L → j ≠ k)
    (hDisj : L.Pairwise (fun A B => Disjoint (blockIndices A) (blockIndices B)))
    (hCover : allBlockIndices L = univ) :
    let r := Fintype.card (Edges G) + 1 - Fintype.card (Vertices G)
    (∀ n, (connectedDeletions G n).card ≤ (cutProduct C true L).coeff n) ∧
    (spanningTrees G).card = (connectedDeletions G r).card ∧
    (spanningTrees G).card ≤ (cutProduct C true L).coeff r ∧
    (∀ n, (cutProduct C true L).coeff n ≤ (cutProduct C false L).coeff n) ∧
    ((∃ B ∈ L, 0 < blockCuts C B) →
      (cutProduct C true L).coeff 2 < (cutProduct C false L).coeff 2 ∧
      (cutProduct C true L).coeff r < (cutProduct C false L).coeff r) := by
  dsimp only
  refine ⟨exact_connected_deletion_bound hC hG L hDisj hCover, spanningTrees_card hG,
    ?_, cutProduct_le C L, fun hex =>
      ⟨cutProduct_strict_at_two C L hex, cutProduct_strict_at_rank hC hG L hPairs hDisj hCover hex⟩⟩
  rw [spanningTrees_card hG]
  exact exact_connected_deletion_bound hC hG L hDisj hCover _

end

end D5.S3.Combinatorics.Graph.Reliability.TwoEdgeCuts
