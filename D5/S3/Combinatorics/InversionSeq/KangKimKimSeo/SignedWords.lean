/- GID: D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SignedWords
   generality: G
   mirror-B: D5/B/S3/Combinatorics/InversionSeq/KangKimKimSeo/SignedWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/kang2026avoiding]
   utility: none
   digest: Grouping and the inclusion-exclusion involution compare words with tagged signed labels. -/

import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.ExclusionAllocations
import Mathlib.Logic.Equiv.Fin.Basic

/-! Grouping and the inclusion-exclusion involution compare words with tagged signed labels. -/

open Finset BigOperators
namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

variable (r U L : ℕ)

def selectionSets : Finset (Finset (Fin r)) :=
  (univ : Finset (Fin r)).powerset.filter (fun T => T.card ≤ L)

def starSets (T : Finset (Fin r)) : Finset (Finset (Fin U ⊕ Fin r)) :=
  ((univ : Finset (Fin U)).disjSum (univ \ T)).powersetCard (L-T.card)

def signedPairs : Finset (Σ _ : Finset (Fin r), Finset (Fin U ⊕ Fin r)) :=
  (selectionSets r L).sigma (starSets r U L)

def groupedPairs : Finset (Σ _ : Finset (Fin r), Finset (Fin r) × Finset (Fin U)) :=
  (selectionSets r L).sigma (fun J => J.powerset ×ˢ (univ : Finset (Fin U)).powersetCard (L-J.card))

def groupPair (a : Σ _ : Finset (Fin r), Finset (Fin U ⊕ Fin r)) :
    Σ _ : Finset (Fin r), Finset (Fin r) × Finset (Fin U) :=
  ⟨a.1 ∪ a.2.toRight, a.1, a.2.toLeft⟩

def ungroupPair (a : Σ _ : Finset (Fin r), Finset (Fin r) × Finset (Fin U)) :
    Σ _ : Finset (Fin r), Finset (Fin U ⊕ Fin r) :=
  ⟨a.2.1, a.2.2.disjSum (a.1 \ a.2.1)⟩

theorem mem_selectionSets (T : Finset (Fin r)) :
    T ∈ selectionSets r L ↔ T.card ≤ L := by simp [selectionSets]

private theorem group_mem (a : Σ _ : Finset (Fin r), Finset (Fin U ⊕ Fin r))
    (ha : a ∈ signedPairs r U L) :
    groupPair r U a ∈ groupedPairs r U L := by
  rcases a with ⟨T,B⟩
  simp only [signedPairs, mem_sigma, mem_selectionSets, starSets, mem_powersetCard,
    subset_disjSum] at ha
  have hdis : Disjoint T B.toRight := by
    apply disjoint_left.mpr
    intro x ht hb
    exact (mem_sdiff.mp (ha.2.1.2 hb)).2 ht
  have hu := card_union_of_disjoint hdis
  have hc := card_toLeft_add_card_toRight (u := B)
  simp only [groupPair, groupedPairs, mem_sigma, mem_selectionSets, mem_product,
    mem_powerset, mem_powersetCard]
  refine ⟨by omega, subset_union_left, subset_univ _, by omega⟩

private theorem ungroup_mem (a : Σ _ : Finset (Fin r), Finset (Fin r) × Finset (Fin U))
    (ha : a ∈ groupedPairs r U L) :
    ungroupPair r U a ∈ signedPairs r U L := by
  rcases a with ⟨J,T,A⟩
  simp only [groupedPairs, mem_sigma, mem_selectionSets, mem_product, mem_powerset,
    mem_powersetCard] at ha
  obtain ⟨hJ,hT,_,hA⟩ := ha
  have ht := card_le_card hT
  have hd := card_sdiff_of_subset hT
  simp only [ungroupPair, signedPairs, mem_sigma, mem_selectionSets, starSets,
    mem_powersetCard, disjSum_subset, toLeft_disjSum, toRight_disjSum, card_disjSum]
  refine ⟨by omega, ⟨subset_univ _, ?_⟩, by omega⟩
  intro x hx
  exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩

private theorem ungroup_group (a : Σ _ : Finset (Fin r), Finset (Fin U ⊕ Fin r))
    (ha : a ∈ signedPairs r U L) :
    ungroupPair r U (groupPair r U a) = a := by
  rcases a with ⟨T,B⟩
  simp only [signedPairs, mem_sigma, mem_selectionSets, starSets, mem_powersetCard,
    subset_disjSum] at ha
  have he : (T ∪ B.toRight) \ T = B.toRight := by
    ext x
    have hb : x ∈ B.toRight → x ∉ T := fun h => (mem_sdiff.mp (ha.2.1.2 h)).2
    simp only [mem_sdiff, mem_union]
    tauto
  simp [ungroupPair, groupPair, he, toLeft_disjSum_toRight]

private theorem group_ungroup (a : Σ _ : Finset (Fin r), Finset (Fin r) × Finset (Fin U))
    (ha : a ∈ groupedPairs r U L) :
    groupPair r U (ungroupPair r U a) = a := by
  rcases a with ⟨J,T,A⟩
  simp only [groupedPairs, mem_sigma, mem_selectionSets, mem_product, mem_powerset,
    mem_powersetCard] at ha
  have he : T ∪ (J \ T) = J := by
    ext x
    have ht : x ∈ T → x ∈ J := fun h => ha.2.1 h
    simp only [mem_union, mem_sdiff]
    tauto
  simp [groupPair, ungroupPair, he]

/-- Move the chosen reserved star labels into the union J; the selected
set T and ordinary stars are preserved. -/
def groupingEquiv : signedPairs r U L ≃ groupedPairs r U L where
  toFun a := ⟨groupPair r U a.val, group_mem r U L a.val a.property⟩
  invFun a := ⟨ungroupPair r U a.val, ungroup_mem r U L a.val a.property⟩
  left_inv a := Subtype.ext (ungroup_group r U L a.val a.property)
  right_inv a := Subtype.ext (group_ungroup r U L a.val a.property)

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

open Finset BigOperators
namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

open Finset BigOperators
namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

/-- Enumerate the actual good starting positions in increasing order. -/
noncomputable def startsMarkEquiv {N K j L : ℕ} [NeZero N]
    (b : Word N K j L) (h : ℕ) (hh : 0 < h) (hb : (h : ℤ) = K-2*j-L) :
    Starts b ≃ Fin h := by
  classical
  let S := (univ : Finset (Fin N)).filter (fun s => Positive (rotate b s))
  have e : Starts b ≃ S := Equiv.subtypeEquiv (Equiv.refl _) (by simp [S])
  have hc : S.card = h := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e]
    exact starts_card b h hh hb
  exact e.trans (S.orderIsoOfFin hc).symm.toEquiv

/-- The marked positive word is first decremented, then unrotated.
Its good-start index becomes an ordinary mark or a selected-coordinate mark. -/
noncomputable def selectedMarkedEquiv {N K j L : ℕ} [NeZero N]
    (T : Finset Bool) (h : ℕ) (hh : 0 < h) (hb : (h : ℤ) = K-2*j-L)
    (ht : T.card ≤ L) :
    SelectedPositive N K j L T × Fin N ≃ Word N K j (L-T.card) × (Fin h ⊕ T) := by
  have hp : 0 < h+T.card := by omega
  have he : (↑(h+T.card) : ℤ) = K-2*j-(L-T.card : ℕ) := by omega
  let mark : Fin (h+T.card) ≃ Fin h ⊕ T :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) T.equivFin.symm)
  exact (Equiv.prodCongr (decrementEquiv T ht (by omega)) (Equiv.refl _)).trans
    (rotationEquiv.symm.trans
      ((Equiv.sigmaCongrRight (fun b => (startsMarkEquiv b (h+T.card) hp he).trans mark)).trans
        (Equiv.sigmaEquivProd _ _)))

/-- Map a chosen-size subset along a specified embedding of its entire alphabet. -/
noncomputable def subsetMapEquiv {α β : Type} (e : α ↪ β) (S : Finset α) (k : ℕ) :
    S.powersetCard k ≃ (S.map e).powersetCard k :=
  Equiv.ofBijective (fun T => ⟨T.val.map e, by
      rw [powersetCard_map]
      exact mem_map.mpr ⟨T.val,T.property,rfl⟩⟩) (by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact Finset.map_injective e (congrArg Subtype.val hab)
    · intro b
      have hb : b.val ∈ (S.powersetCard k).map (Finset.mapEmbedding e).toEmbedding := by
        simpa only [powersetCard_map] using b.property
      obtain ⟨a,ha,he⟩ := mem_map.mp hb
      exact ⟨⟨a,ha⟩, Subtype.ext he⟩)

/-- Enumerate the star alphabet by its permitted labels. -/
noncomputable def starsForTagEquiv {N K j L r U : ℕ}
    (t : Tags N K j) (T : Finset (Fin r))
    (ht : T.card ≤ L) (hr : r+1 ≤ 2*N+j+L)
    (hu : U = 2*N+j+L-r-1) :
    Allocation (Coordinates t) (L-T.card) ≃ starSets r U L T := by
  classical
  let S : Finset (Fin U ⊕ Fin r) := (univ : Finset (Fin U)).disjSum (univ \ T)
  have hc : Fintype.card (Coordinates t) = 2*N+j := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe, (mem_powersetCard.mp t.2.property).2]
    omega
  have hS : S.card = 2*N+j+(L-T.card)-1 := by
    have htr := card_le_univ T
    simp only [Fintype.card_fin] at htr
    rw [show S = (univ : Finset (Fin U)).disjSum (univ \ T) by rfl,
      card_disjSum, card_sdiff_of_subset (subset_univ T), card_univ, card_univ]
    simp only [Fintype.card_fin]
    omega
  let e : Fin (2*N+j+(L-T.card)-1) ↪ Fin U ⊕ Fin r :=
    ((finCongr hS.symm).toEmbedding.trans S.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  have he : univ.map e = S := by
    ext a
    constructor
    · intro ha
      obtain ⟨x,_,hx⟩ := mem_map.mp ha
      rw [← hx]
      exact (S.equivFin.symm (finCongr hS.symm x)).property
    · intro ha
      refine mem_map.mpr ⟨(finCongr hS.symm).symm (S.equivFin ⟨a,ha⟩), mem_univ _, ?_⟩
      simp [e]
  let ce : Coordinates t ≃ Fin (2*N+j) := (Fintype.equivFin _).trans (finCongr hc)
  let se := (allocationEquiv (L-T.card)).trans (Sym.equivCongr ce)
  exact se.trans (starsBars.trans ((subsetMapEquiv e univ (L-T.card)).trans
    (Equiv.cast (congrArg (fun s : Finset (Fin U ⊕ Fin r) =>
      ↥(s.powersetCard (L-T.card))) he))))

/-- The regrouping preserves each specific mark, not just its count. -/
noncomputable def markedGroupingEquiv (h r U L : ℕ) :
    (Σ a : signedPairs r U L, Fin h ⊕ a.val.1) ≃
      (Σ a : groupedPairs r U L, Fin h ⊕ a.val.2.1) :=
  Equiv.sigmaCongr (groupingEquiv r U L) (fun _ => Equiv.refl _)

/-- The full selected-coordinate fiber, including the vertical tag choices
and both kinds of marks, before regrouping by the union of restricted labels. -/
noncomputable def selectedLabelEquiv {N K j L r U : ℕ} [NeZero N]
    (T : Finset Bool) (T' : Finset (Fin r)) (e : T ≃ T')
    (h : ℕ) (hh : 0 < h) (hb : (h : ℤ) = K-2*j-L)
    (ht : T.card ≤ L) (hr : r+1 ≤ 2*N+j+L)
    (hu : U = 2*N+j+L-r-1) :
    SelectedPositive N K j L T × Fin N ≃
      (Σ _t : Tags N K j, starSets r U L T' × (Fin h ⊕ T')) := by
  have he : T.card = T'.card := by simpa using Fintype.card_congr e
  have ht' : T'.card ≤ L := by omega
  -- Rebuild the word budget with equal selected-set cardinalities.
  let ew : Word N K j (L-T.card) ≃ Word N K j (L-T'.card) :=
    Equiv.cast (congrArg (Word N K j) (congrArg (L-·) he))
  exact (selectedMarkedEquiv T h hh hb ht).trans
    ((Equiv.prodCongr (ew.trans wordAllocationEquiv) (Equiv.sumCongr (Equiv.refl _) e)).trans
      ((Equiv.sigmaProdDistrib _ _).trans
        (Equiv.sigmaCongrRight (fun t =>
          Equiv.prodCongr (starsForTagEquiv t T' ht' hr hu) (Equiv.refl _)))))

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

/-- The selected subsets are numbered by the increasing enumeration of R. -/
def reservedEmbedding (R : Finset Bool) : Fin R.card ↪ Bool :=
  (R.orderEmbOfFin rfl).toEmbedding

private theorem reservedEmbedding_range (R : Finset Bool) :
    univ.map (reservedEmbedding R) = R := R.map_orderEmbOfFin_univ rfl

private theorem reservedSelection_complete (R : Finset Bool) (L : ℕ) :
    (selectionSets R.card L).map (Finset.mapEmbedding (reservedEmbedding R)).toEmbedding =
      R.powerset.filter (fun T => T.card ≤ L) := by
  classical
  ext S
  constructor
  · intro hs
    obtain ⟨T,hT,rfl⟩ := mem_map.mp hs
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr ?_, ?_⟩
    · exact (map_subset_map.mpr (subset_univ T)).trans (le_of_eq (reservedEmbedding_range R))
    · change (T.map (reservedEmbedding R)).card ≤ L
      rw [card_map]
      exact (mem_selectionSets R.card L T).mp hT
  · intro hs
    have hm : S ∈ powersetCard S.card (univ.map (reservedEmbedding R)) :=
      mem_powersetCard.mpr ⟨(mem_powerset.mp (mem_filter.mp hs).1).trans
        (le_of_eq (reservedEmbedding_range R).symm), rfl⟩
    rw [powersetCard_map] at hm
    obtain ⟨T,hT,hmap⟩ := mem_map.mp hm
    exact mem_map.mpr ⟨T,(mem_selectionSets R.card L T).mpr
      ((mem_powersetCard.mp hT).2 ▸ (mem_filter.mp hs).2),hmap⟩

abbrev MarkedSelectedFamily (N K j L : ℕ) [NeZero N] (R : Finset Bool) :=
  Σ T : selectionSets R.card L, SelectedPositive N K j L (T.val.map (reservedEmbedding R)) × Fin N

abbrev MarkedStarFamily (h r U L : ℕ) :=
  Σ T : selectionSets r L, starSets r U L T.val × (Fin h ⊕ T.val)

def packMarkedStars (h r U L : ℕ) :
    MarkedStarFamily h r U L ≃ (Σ a : signedPairs r U L, Fin h ⊕ a.val.1) where
  toFun a := ⟨⟨⟨a.1.val,a.2.1.val⟩, mem_sigma.mpr ⟨a.1.property,a.2.1.property⟩⟩, a.2.2⟩
  invFun a := ⟨⟨a.1.val.1,(mem_sigma.mp a.1.property).1⟩,
    ⟨a.1.val.2,(mem_sigma.mp a.1.property).2⟩, a.2⟩
  left_inv a := by rcases a with ⟨⟨T,hT⟩,⟨B,hB⟩,m⟩; rfl
  right_inv a := by rcases a with ⟨⟨⟨T,B⟩,h⟩,m⟩; rfl

/-- The vertical-position tag is independent of the selected-coordinate set. -/
def pullTagOut {α β : Type} (γ : α → Type) :
    (Σ a : α, Σ _b : β, γ a) ≃ β × (Σ a : α, γ a) where
  toFun a := (a.2.1, ⟨a.1,a.2.2⟩)
  invFun a := ⟨a.2.1,a.1,a.2.2⟩
  left_inv a := by rcases a with ⟨a,b,c⟩; rfl
  right_inv a := by rcases a with ⟨b,a,c⟩; rfl

/-- The signed positive-word family is equivalent to vertical tags and the
grouped labels of labelledCount. The sign is the cardinality parity of T. -/
noncomputable def signedWordGroupingEquiv {N K j L : ℕ} [NeZero N]
    (R : Finset Bool) (h : ℕ) (hh : 0 < h) (hb : (h : ℤ) = K-2*j-L)
    (hr : R.card+1 ≤ 2*N+j+L) :
    MarkedSelectedFamily N K j L R ≃
      Tags N K j × (Σ a : groupedPairs R.card (2*N+j+L-R.card-1) L,
        Fin h ⊕ a.val.2.1) := by
  let U := 2*N+j+L-R.card-1
  let fibres : MarkedSelectedFamily N K j L R ≃
      (Σ T : selectionSets R.card L, Σ _t : Tags N K j,
        starSets R.card U L T.val × (Fin h ⊕ T.val)) :=
    Equiv.sigmaCongrRight (fun T =>
      selectedLabelEquiv (T.val.map (reservedEmbedding R)) T.val
        (T.val.equivMap (reservedEmbedding R)).symm h hh hb
        (by rw [card_map]; exact (mem_selectionSets R.card L T.val).mp T.property) hr rfl)
  exact fibres.trans ((pullTagOut _).trans
    (Equiv.prodCongr (Equiv.refl _) ((packMarkedStars h R.card U L).trans
      (markedGroupingEquiv h R.card U L))))

private theorem signedWordGrouping_sign {N K j L : ℕ} [NeZero N]
    (R : Finset Bool) (h : ℕ) (hh : 0 < h) (hb : (h : ℤ) = K-2*j-L)
    (hr : R.card+1 ≤ 2*N+j+L) (a : MarkedSelectedFamily N K j L R) :
    sign ((signedWordGroupingEquiv R h hh hb hr a).2.1.val.2.1) =
      sign (a.1.val.map (reservedEmbedding R)) := by
  change sign a.1.val = sign (a.1.val.map (reservedEmbedding R))
  simp [sign]

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
open Finset

variable {N K j L : ℕ} [NeZero N]

abbrev ChoiceFamily (N K j L : ℕ) [NeZero N] (R : Finset Bool) :=
  Σ b : PositiveWord N K j L × Fin N, ↥(available b.1.val R).powerset

private theorem subset_available_iff (b : Word N K j L) (R T : Finset Bool) :
    T ⊆ available b R ↔ T ⊆ R ∧ ∀ c ∈ T, 0 < coordinate (b.val (lastIndex N)) c := by
  simp only [available, subset_iff, mem_filter]
  aesop

private def selectionToChoice (R : Finset Bool) (a : MarkedSelectedFamily N K j L R) :
    ChoiceFamily N K j L R := by
  refine ⟨(a.2.1.val,a.2.2), a.1.val.map (reservedEmbedding R), mem_powerset.mpr ?_⟩
  exact (subset_available_iff _ _ _).mpr
    ⟨(map_subset_map.mpr (subset_univ _)).trans (le_of_eq (reservedEmbedding_range R)),a.2.1.property⟩

/-- Reindex the signed family by the word and its cyclic mark, then by a
subset of the reserved coordinates that are positive in that word. -/
noncomputable def choiceEquiv (R : Finset Bool) :
    MarkedSelectedFamily N K j L R ≃ ChoiceFamily N K j L R := by
  classical
  refine Equiv.ofBijective (selectionToChoice R) ⟨?_, ?_⟩
  · intro a b h
    have hp := congrArg Sigma.fst h
    have hs := congrArg (fun x : ChoiceFamily N K j L R => x.2.val) h
    have he : a.1 = b.1 := Subtype.ext (Finset.map_injective _ hs)
    apply Sigma.ext he
    rcases a with ⟨T,a,s⟩
    rcases b with ⟨U,b,t⟩
    dsimp at he
    subst U
    apply heq_of_eq
    have ha : a.val = b.val := congrArg Prod.fst hp
    have hs : s = t := congrArg Prod.snd hp
    exact Prod.ext (Subtype.ext ha) hs
  · rintro ⟨⟨b,s⟩,T,hT⟩
    obtain ⟨hR,hpos⟩ := (subset_available_iff b.val R T).mp (mem_powerset.mp hT)
    have hL : T.card ≤ L := by
      have h := lowerWord_loss b.val T hpos
      omega
    have hmem : T ∈ (selectionSets R.card L).map
        (Finset.mapEmbedding (reservedEmbedding R)).toEmbedding := by
      rw [reservedSelection_complete]
      exact mem_filter.mpr ⟨mem_powerset.mpr hR,hL⟩
    obtain ⟨U,hU,he⟩ := mem_map.mp hmem
    refine ⟨⟨⟨U,hU⟩,⟨b,?_⟩,s⟩, Sigma.ext rfl ?_⟩
    · change ∀ c ∈ U.map (reservedEmbedding R), _
      simpa only [show U.map (reservedEmbedding R) = T from he] using hpos
    · apply heq_of_eq
      exact Subtype.ext he

private theorem choiceEquiv_sign (R : Finset Bool) (a : MarkedSelectedFamily N K j L R) :
    sign (choiceEquiv R a).2.val = sign (a.1.val.map (reservedEmbedding R)) := rfl

/-- Toggle the least available reserved coordinate. An empty available set
leaves the record fixed. The word and cyclic mark stay the same. -/
noncomputable def cancelChoice (R : Finset Bool) (a : ChoiceFamily N K j L R) :
    ChoiceFamily N K j L R :=
  ⟨a.1, if h : (available a.1.1.val R).Nonempty then
    ⟨toggle ((available a.1.1.val R).min' h) a.2.val,
      mem_powerset.mpr (toggle_subset (min'_mem _ h) (mem_powerset.mp a.2.property))⟩
    else a.2⟩

theorem cancelChoice_involutive (R : Finset Bool) :
    Function.Involutive (@cancelChoice N K j L _ R) := by
  rintro ⟨b,T⟩
  have hfix (U : ↥(available b.1.val R).powerset)
      (hU : U.val = T.val) : (⟨b,U⟩ : ChoiceFamily N K j L R) = ⟨b,T⟩ :=
    congrArg (Sigma.mk b) (Subtype.ext hU)
  apply hfix
  by_cases h : (available b.1.val R).Nonempty
  · simp [cancelChoice, h, toggle_twice]
  · simp [cancelChoice, h]

theorem cancelChoice_sign (R : Finset Bool) (a : ChoiceFamily N K j L R)
    (h : (available a.1.1.val R).Nonempty) :
    sign a.2.val + sign (cancelChoice R a).2.val = 0 := by
  simpa [cancelChoice, h] using toggle_sign ((available a.1.1.val R).min' h) a.2.val

/-- Exactly the records with no available reserved coordinate survive the
cancellation. Their selected set is empty and their mark is unrestricted. -/
def survivorsEquiv (R : Finset Bool) :
    RestrictedWord N K j L R × Fin N ≃
      {a : ChoiceFamily N K j L R // available a.1.1.val R = ∅} where
  toFun a := ⟨⟨(a.1.val,a.2),∅,by simp⟩,(available_empty_iff _ _).mpr a.1.property⟩
  invFun a := (⟨a.val.1.1,(available_empty_iff _ _).mp a.property⟩,a.val.1.2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨b,T⟩,h⟩
    apply Subtype.ext
    have hs := mem_powerset.mp T.property
    change available b.1.val R = ∅ at h
    have hT := subset_empty.mp (hs.trans (le_of_eq h))
    exact congrArg (Sigma.mk b) (Subtype.ext hT.symm)

/-- Conjugate the word-side cancellation through the actual stars-and-bars
and marked grouping maps. -/
noncomputable def choiceGroupingEquiv (R : Finset Bool) (h : ℕ) (hh : 0 < h)
    (hb : (h : ℤ) = K-2*j-L) (hr : R.card+1 ≤ 2*N+j+L) :
    ChoiceFamily N K j L R ≃
      Tags N K j × (Σ a : groupedPairs R.card (2*N+j+L-R.card-1) L,
        Fin h ⊕ a.val.2.1) :=
  (choiceEquiv R).symm.trans (signedWordGroupingEquiv R h hh hb hr)

theorem choiceGrouping_sign (R : Finset Bool) (h : ℕ) (hh : 0 < h)
    (hb : (h : ℤ) = K-2*j-L) (hr : R.card+1 ≤ 2*N+j+L) (a : ChoiceFamily N K j L R) :
    sign ((choiceGroupingEquiv R h hh hb hr a).2.1.val.2.1) = sign a.2.val := by
  let b := (choiceEquiv R).symm a
  calc
    _ = sign (b.1.val.map (reservedEmbedding R)) :=
      signedWordGrouping_sign R h hh hb hr b
    _ = sign (choiceEquiv R b).2.val := (choiceEquiv_sign R b).symm
    _ = _ := congrArg (fun x : ChoiceFamily N K j L R => sign x.2.val)
      ((choiceEquiv R).apply_symm_apply a)

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
