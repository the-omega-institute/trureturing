/- GID: D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/UnsignedFibres
   generality: G
   mirror-B: D5/B/S3/Combinatorics/InversionSeq/KangKimKimSeo/UnsignedFibres
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/kang2026avoiding]
   utility: none
   digest: The unsigned equivalence restricts to fixed south-step fibres and retains vertical and south position tags. -/

import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.BallotLabels
import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.SequencePathStatistics

/-! The unsigned equivalence restricts to fixed south-step fibres and retains vertical and south position tags. -/

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
open Finset

/-- A grouped label with a fixed ordinary star set and a mark. The protected
restricted mark belongs to the selected labels. The remaining selected labels
are a subset of the unprotected part of the union. -/
private def markSet {h r : ℕ} : Fin h ⊕ Fin r → Finset (Fin r)
  | .inl _ => ∅
  | .inr a => {a}

private structure LabelRecord (h r U L : ℕ) where
  union : Finset (Fin r)
  stars : Finset (Fin U)
  mark : Fin h ⊕ Fin r
  chosen : Finset (Fin r)
  union_le : union.card ≤ L
  stars_card : stars.card = L-union.card
  mark_chosen : markSet mark ⊆ chosen
  chosen_union : chosen ⊆ union

private def LabelRecord.free {h r U L : ℕ} (a : LabelRecord h r U L) : Finset (Fin r) :=
  a.union \ markSet a.mark

private def LabelRecord.weight {h r U L : ℕ} (a : LabelRecord h r U L) : ℤ :=
  sign a.chosen

private theorem record_ext {h r U L : ℕ} {a b : LabelRecord h r U L}
    (hu : a.union = b.union) (hs : a.stars = b.stars)
    (hm : a.mark = b.mark) (hc : a.chosen = b.chosen) : a = b := by
  cases a
  cases b
  cases hu
  cases hs
  cases hm
  cases hc
  rfl

private def packRecord {h r U L : ℕ} :
    (Σ a : groupedPairs r U L, Fin h ⊕ a.val.2.1) → LabelRecord h r U L := by
  rintro ⟨⟨⟨J,T,A⟩,hJTA⟩,m⟩
  simp only [groupedPairs, mem_sigma, mem_selectionSets, mem_product,
    mem_powerset, mem_powersetCard] at hJTA
  refine ⟨J,A, m.map id Subtype.val,T,hJTA.1,hJTA.2.2.2,?_,hJTA.2.1⟩
  rcases m with k | a
  · exact empty_subset _
  · exact singleton_subset_iff.mpr a.property

private def unpackRecord {h r U L : ℕ} (a : LabelRecord h r U L) :
    Σ z : groupedPairs r U L, Fin h ⊕ z.val.2.1 := by
  refine ⟨⟨⟨a.union,a.chosen,a.stars⟩,?_⟩,?_⟩
  · simp only [groupedPairs, mem_sigma, mem_selectionSets, mem_product,
      mem_powerset, mem_powersetCard]
    exact ⟨a.union_le,a.chosen_union,subset_univ _,a.stars_card⟩
  · rcases he : a.mark with k | k
    · exact .inl k
    · refine .inr ⟨k,?_⟩
      have hp := a.mark_chosen
      rw [he] at hp
      exact singleton_subset_iff.mp hp

private def recordEquiv (h r U L : ℕ) :
    (Σ a : groupedPairs r U L, Fin h ⊕ a.val.2.1) ≃ LabelRecord h r U L where
  toFun := packRecord
  invFun := unpackRecord
  left_inv := by
    rintro ⟨⟨⟨J,T,A⟩,h⟩,k | k⟩ <;> rfl
  right_inv := by
    rintro ⟨J,A,k | k,T,hJ,hA,hk,hT⟩ <;> rfl

private def LabelRecord.cancel {h r U L : ℕ} (a : LabelRecord h r U L) :
    LabelRecord h r U L :=
  if hn : a.free.Nonempty then
    let i := a.free.min' hn
    have hi : i ∈ a.union ∧ i ∉ markSet a.mark := mem_sdiff.mp (min'_mem _ hn)
    { a with
      chosen := toggle i a.chosen
      mark_chosen := by
        intro k hk
        have hki : k ≠ i := fun he => hi.2 (he ▸ hk)
        have hmem := a.mark_chosen hk
        by_cases ht : i ∈ a.chosen
        · simp [toggle, ht, hki, hmem]
        · simp [toggle, ht, hmem]
      chosen_union := toggle_subset hi.1 a.chosen_union }
  else a

private theorem cancel_free {h r U L : ℕ} (a : LabelRecord h r U L) :
    a.cancel.free = a.free := by
  by_cases hn : a.free.Nonempty
  · rw [LabelRecord.cancel, dite_eq_left hn]
    rfl
  · rw [LabelRecord.cancel, dite_eq_right hn]

private theorem cancel_record_twice {h r U L : ℕ} :
    Function.Involutive (@LabelRecord.cancel h r U L) := by
  intro a
  by_cases hn : a.free.Nonempty
  · have hn' : a.cancel.free.Nonempty := by rwa [cancel_free]
    have hmin : a.cancel.free.min' hn' = a.free.min' hn := by
      apply le_antisymm
      · apply min'_le
        rw [cancel_free]
        exact min'_mem _ _
      · apply min'_le
        rw [← cancel_free a]
        exact min'_mem _ _
    change a.cancel.cancel = a
    have hchosen : a.cancel.chosen = toggle (a.free.min' hn) a.chosen := by
      rw [LabelRecord.cancel, dite_eq_left hn]
    have hfields : a.cancel.union = a.union ∧ a.cancel.stars = a.stars ∧ a.cancel.mark = a.mark := by
      rw [LabelRecord.cancel, dite_eq_left hn]
      exact ⟨rfl,rfl,rfl⟩
    conv_lhs => rw [LabelRecord.cancel, dite_eq_left hn']
    refine record_ext ?_ ?_ ?_ ?_
    · exact hfields.1
    · exact hfields.2.1
    · exact hfields.2.2
    · change toggle (a.cancel.free.min' hn') a.cancel.chosen = a.chosen
      rw [hmin,hchosen,toggle_twice]
  · have he : a.cancel = a := by rw [LabelRecord.cancel, dite_eq_right hn]
    change a.cancel.cancel = a
    rw [he,he]

private theorem cancel_weight {h r U L : ℕ} (a : LabelRecord h r U L) (ha : a.free ≠ ∅) :
    a.weight + a.cancel.weight = 0 := by
  have hn := nonempty_iff_ne_empty.mpr ha
  simpa [LabelRecord.cancel, LabelRecord.weight, hn] using toggle_sign (a.free.min' hn) a.chosen

private theorem fixed_record {h r U L : ℕ} (a : LabelRecord h r U L) (ha : a.free = ∅) :
    a.union = markSet a.mark ∧ a.chosen = markSet a.mark := by
  have he : a.union ⊆ markSet a.mark := sdiff_eq_empty_iff_subset.mp ha
  exact ⟨Subset.antisymm he (a.mark_chosen.trans a.chosen_union),
    Subset.antisymm (a.chosen_union.trans he) a.mark_chosen⟩

private def fixedPositive (h r U L : ℕ) :
    PositiveLabels h U L ≃
      {a : LabelRecord h r U L // a.weight = 1 ∧ a.free = ∅} where
  toFun p :=
    ⟨⟨∅,p.2.val,.inl p.1,∅,by simp,by simpa using (mem_powersetCard.mp p.2.property).2,
      empty_subset _,empty_subset _⟩,by simp [LabelRecord.weight, LabelRecord.free, markSet, sign]⟩
  invFun a := by
    obtain ⟨hu,hc⟩ := fixed_record a.val a.property.2
    rcases he : a.val.mark with k | k
    · have hempty : a.val.union = ∅ := by simpa [he,markSet] using hu
      exact (k,⟨a.val.stars,mem_powersetCard.mpr ⟨subset_univ _,
        by simpa [hempty] using a.val.stars_card⟩⟩)
    · have hz : a.val.weight = -1 := by
        simp [LabelRecord.weight, hc, he, markSet, sign]
      exact False.elim (by have := a.property.1; omega)
  left_inv p := rfl
  right_inv := by
    rintro ⟨⟨J,A,k | k,T,hJ,hA,hk,hT⟩,hw,hf⟩
    · obtain ⟨hu,hc⟩ := fixed_record _ hf
      exact Subtype.ext (record_ext hu.symm rfl rfl hc.symm)
    · obtain ⟨_,hc⟩ := fixed_record _ hf
      change T = {k} at hc
      simp [LabelRecord.weight,hc,sign] at hw

private def fixedNegative (h r U L : ℕ) :
    NegativeLabels r U L ≃
      {a : LabelRecord h r U L // a.weight = -1 ∧ a.free = ∅} where
  toFun p :=
    ⟨⟨{p.val.1},p.val.2.val,.inr p.val.1,{p.val.1},by simpa using Nat.succ_le_of_lt p.property,
      by simpa using (mem_powersetCard.mp p.val.2.property).2,by simp [markSet],by simp⟩,
      by simp [LabelRecord.weight, LabelRecord.free, markSet, sign]⟩
  invFun a := by
    obtain ⟨hu,hc⟩ := fixed_record a.val a.property.2
    rcases he : a.val.mark with k | k
    · have hz : a.val.weight = 1 := by simp [LabelRecord.weight, hc, he, markSet, sign]
      exact False.elim (by have := a.property.1; omega)
    · have hone : a.val.union = {k} := by simpa [he,markSet] using hu
      exact ⟨(k,⟨a.val.stars,mem_powersetCard.mpr ⟨subset_univ _,
        by simpa [hone] using a.val.stars_card⟩⟩), by
          have hj := a.val.union_le
          simp only [hone,card_singleton] at hj
          omega⟩
  left_inv p := rfl
  right_inv := by
    rintro ⟨⟨J,A,k | k,T,hJ,hA,hk,hT⟩,hw,hf⟩
    · obtain ⟨_,hc⟩ := fixed_record _ hf
      change T = ∅ at hc
      simp [LabelRecord.weight,hc,sign] at hw
    · obtain ⟨hu,hc⟩ := fixed_record _ hf
      exact Subtype.ext (record_ext hu.symm rfl rfl hc.symm)

private noncomputable def recordMatched {h r U L : ℕ} (hh : 0 < h)
    (hbound : (r+1)*L ≤ U+1) :
    SurvivingLabels h r U L ⊕ NegPart (@LabelRecord.weight h r U L) ≃
      PosPart (@LabelRecord.weight h r U L) :=
  matchedParts _ (fun a => a.free = ∅) LabelRecord.cancel cancel_record_twice
    (fun a => by rw [cancel_free]) cancel_weight
    ((Equiv.sumCongr (Equiv.refl _) (fixedNegative h r U L).symm).trans
      ((ballotLabelsEquiv hh hbound).trans (fixedPositive h r U L)))

/-- The forward and inverse maps between marked restricted words and the
surviving binomial labels. At each cancellation, the maps bypass a common
label using the two actual pairings. -/
noncomputable def restrictedLabelsEquiv {N K j L : ℕ} [NeZero N]
    (R : Finset Bool) (h : ℕ) (hh : 0 < h) (hb : (h : ℤ) = K-2*j-L)
    (hr : R.card+1 ≤ 2*N+j+L)
    (hbound : (R.card+1)*L ≤ (2*N+j+L-R.card-1)+1) :
    RestrictedWord N K j L R × Fin N ≃
      Tags N K j × SurvivingLabels h R.card (2*N+j+L-R.card-1) L := by
  classical
  let U := 2*N+j+L-R.card-1
  let e := (choiceGroupingEquiv R h hh hb hr).trans
    (Equiv.prodCongr (Equiv.refl _) (recordEquiv h R.card U L))
  let s := fun a : ChoiceFamily N K j L R => sign a.2.val
  let t := fun a : Tags N K j × LabelRecord h R.card U L => a.2.weight
  have he : ∀ a, t (e a) = s a := choiceGrouping_sign R h hh hb hr
  let positive : PosPart t ≃ Tags N K j × PosPart (@LabelRecord.weight h R.card U L) :=
    { toFun := fun a => (a.val.1,⟨a.val.2,a.property⟩)
      invFun := fun a => ⟨(a.1,a.2.val),a.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let negative : NegPart t ≃ Tags N K j × NegPart (@LabelRecord.weight h R.card U L) :=
    { toFun := fun a => (a.val.1,⟨a.val.2,a.property⟩)
      invFun := fun a => ⟨(a.1,a.2.val),a.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let en := (negTransport e he).trans negative
  let ep := (posTransport e he).trans positive
  let fromLabels := (Equiv.prodSumDistrib _ _ _).symm.trans
    (Equiv.prodCongr (Equiv.refl (Tags N K j)) (recordMatched hh hbound))
  letI : Fintype (ChoiceFamily N K j L R) := Fintype.ofFinite _
  exact sumRemove (((choiceMatched R).trans ep).trans
    (fromLabels.symm.trans (Equiv.sumCongr (Equiv.refl _) en.symm)))

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
open Finset PathBlock

abbrev LabelFibres (m K : ℕ) (rank : Option ℕ) :=
  Σ j : NegativeCounts K (targetHeight rank),
    Tags (m+1) K j.val × SurvivingLabels (targetHeight rank) (reserved rank).card
      (2*(m+1)+j.val+(K-targetHeight rank-2*j.val)-(reserved rank).card-1)
      (K-targetHeight rank-2*j.val)

/-- Keep the south-step index unchanged while applying the unsigned map to
each fixed-height and fixed-vertical-count fiber. -/
noncomputable def indexedLabelsEquiv (m K : ℕ) (rank : Option ℕ)
    (hm : 0 < m) (hK : K ≤ m+1) (ht : targetHeight rank ≤ K) :
    IndexedWords m K rank × Fin (m+1) ≃ LabelFibres m K rank := by
  let h := targetHeight rank
  let R := reserved rank
  have hr : R.card+1 ≤ 2*(m+1) := by
    cases rank with
    | none => simp [R,reserved]
    | some t => simp [R,reserved]; omega
  refine (Equiv.prodCongr (indexedFibresEquiv m K rank ht) (Equiv.refl _)).trans
    ((Equiv.sigmaProdDistrib _ _).trans (Equiv.sigmaCongrRight (fun j => ?_)))
  let L := K-h-2*j.val
  have hj := j.isLt
  change j.val < (K-h)/2+1 at hj
  have hp := targetHeight_pos rank
  change 0 < h at hp
  change h ≤ K at ht
  refine restrictedLabelsEquiv R h hp (L := L) (by omega) (by omega) ?_
  cases rank <;> (simp [R,reserved]; omega)

noncomputable def rankedPathLabels (n m t : ℕ) (hm : 0 < m)
    (hmn : m ≤ n) (h2 : n ≤ 2*m) (ht : t ≤ n-m) :
    Paths (m-1) (n-m) (some t) × Fin (m+1) ≃ LabelFibres m (n-m+1) (some t) :=
  (Equiv.prodCongr (PathBlock.ranked n m t hm hmn) (Equiv.refl _)).trans
    (indexedLabelsEquiv _ _ _ hm (by omega) (by simpa [targetHeight] using ht))

noncomputable def unrankedPathLabels (n m : ℕ) (hm : 0 < m)
    (hmn : m ≤ n) (h2 : n ≤ 2*m) :
    Paths (m-1) (n-m) none × Fin (m+1) ≃ LabelFibres m (n-m+1) none :=
  (Equiv.prodCongr (PathBlock.unranked n m hm hmn) (Equiv.refl _)).trans
    (indexedLabelsEquiv _ _ _ hm (by omega) (by simp [targetHeight]))

instance (h r U L : ℕ) : Finite (SurvivingLabels h r U L) :=
  inferInstanceAs (Finite {p : PositiveLabels h U L // p.1.val ≠ 0 ∨ Ballot r p.2.val})

noncomputable instance (h r U L : ℕ) : Fintype (SurvivingLabels h r U L) :=
  Fintype.ofFinite _

noncomputable instance (r U L : ℕ) : Fintype (NegativeLabels r U L) :=
  Fintype.ofFinite _

/-- The count of the explicit subset of surviving positive labels. -/
theorem survivingLabels_card (h r U L : ℕ) (hh : 0 < h) (hb : (r+1)*L ≤ U+1) :
    (Fintype.card (SurvivingLabels h r U L) : ℤ) = labelledCount h r U L := by
  classical
  have ep := Fintype.card_congr (ballotLabelsEquiv hh hb)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    card_powersetCard, card_univ] at ep
  have en : Fintype.card (NegativeLabels r U L) =
      r * (if L = 0 then 0 else U.choose (L-1)) := by
    by_cases hz : L = 0
    · subst L
      have : IsEmpty (NegativeLabels r U 0) := ⟨fun a => Nat.lt_irrefl _ a.property⟩
      simp
    · let e : NegativeLabels r U L ≃ Fin r × Stars U (L-1) :=
        { toFun := Subtype.val
          invFun := fun p => ⟨p,by omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e]
      simp [hz, Stars]
  rw [en] at ep
  rw [labelledCount_eq]
  have ec : (Fintype.card (SurvivingLabels h r U L) : ℤ) +
      (r : ℤ) * ((if L = 0 then 0 else U.choose (L-1) : ℕ) : ℤ) =
      (h : ℤ) * (U.choose L : ℤ) := by exact_mod_cast ep
  by_cases hz : L = 0 <;> simp [hz] at ec ⊢ <;> omega

private theorem emptyLabel_unique (a : SurvivingLabels 1 r 0 0) :
    a.val = (⟨0,by decide⟩,⟨∅,by simp [Stars]⟩) := by
  apply Prod.ext (Subsingleton.elim _ _) (Subtype.ext _)
  exact card_eq_zero.mp (mem_powersetCard.mp a.val.2.property).2

/-- The zero-length convention gives one mark and the empty set of stars. -/
def emptyLabelEquiv (r : ℕ) : Unit ≃ SurvivingLabels 1 r 0 0 where
  toFun _ := ⟨(⟨0,by decide⟩,⟨∅,by simp [Stars]⟩),
    Or.inr (fun k hk => by
      have he : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      simp [labelHeight])⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv a := Subtype.ext (emptyLabel_unique a).symm

noncomputable def emptySequenceLabels (r : Option ℕ) (hr : r = none ∨ r = some 0) :
    Inversion.Sequences 0 0 r ≃ SurvivingLabels 1 (reserved r).card 0 0 :=
  (Inversion.emptySequenceEquiv r hr).symm.trans (emptyLabelEquiv _)

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
