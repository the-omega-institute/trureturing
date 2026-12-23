/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/SaganSundaramEL/BottomAtoms
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sorting within the target blocks gives the unique minimum-inversion divisible atom. -/
import D5.S3.Combinatorics.Partitions.SaganSundaramEL.DivisibleCuts
import D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals

namespace Rossi.SaganDivisible

open Finset CutLocality D5.S3.Combinatorics.Graph.PrefixHamming
open scoped Classical
noncomputable section

variable {d n m : ℕ}

/-- The increasing listing of the target blocks, in their given order. -/
private abbrev sortedListing (q : DivisiblePartition d n) : Equiv.Perm (Fin n) :=
  BottomIntervals.sortedAtom q.val

/-- Retain exactly the prefixes at chunk boundaries of the sorted listing. -/
private def sortedChain (q : DivisiblePartition d n) : DivisibleChain d n :=
  ⟨divisibleFlag d (sortedListing q), (divisiblePartitionsEquiv q).property.1,
    divisibleFlag_divisible (divisiblePartitionsEquiv q).property.2.1 _⟩

def sortedPartition (q : DivisiblePartition d n) : DivisiblePartition d n :=
  divisiblePartitionsEquiv.symm (sortedChain q)

@[simp] theorem sortedPartition_chain (q : DivisiblePartition d n) :
    divisiblePartitionsEquiv (sortedPartition q) = sortedChain q :=
  Equiv.apply_symm_apply _ _

private theorem sortedChain_isAtom (q : DivisiblePartition d n) :
    IsAtom (sortedChain q : DivisibleFace d n) :=
  (isAtom_iff_fullRanks _).mpr (divisibleFlag_fullRanks _)

private theorem sortedChain_le (q : DivisiblePartition d n) :
    sortedChain q ≤ divisiblePartitionsEquiv q := by
  have h : flag (sortedListing q) ≤ q.val.toCuts :=
    WithBot.coe_le_coe.mp ((BottomIntervals.sortedAtom_unique_minimum q.val).2.1)
  intro c hc
  exact mem_filter.mpr ⟨h hc, (divisiblePartitionsEquiv q).property.2.2 c hc⟩

private theorem sortedChain_mem_cuts (q : DivisiblePartition d n) (c : Finset (Fin n)) :
    c ∈ (sortedChain q).val.cuts ↔
      ∃ k : ℕ, 0 < k ∧ k < n ∧ d ∣ k ∧ c = prefixSet (sortedListing q) k := by
  change c ∈ (flag (sortedListing q)).cuts.filter (fun c => d ∣ c.card) ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨hc, hdiv⟩
    obtain ⟨r, _, hr⟩ := mem_image.mp hc
    change prefixSet (sortedListing q) r.val.val = c at hr
    rw [← hr, prefix_card _ r.val.isLt] at hdiv
    exact ⟨_, r.property, r.val.isLt, hdiv, hr.symm⟩
  · rintro ⟨k, hk, hkn, hdiv, rfl⟩
    exact ⟨prefix_mem_flag _ ⟨⟨k, hkn⟩, hk⟩, by rwa [prefix_card _ hkn]⟩

private theorem mem_partition_cut (p : OrderedPartition n) (i : Fin p.separators)
    (a : Fin n) : a ∈ p.cut i ↔ (p.blockOf a).val ≤ i.val := by
  simp [OrderedPartition.cut]

/-- A separator is available precisely when both of its blocks map to one target block. -/
private theorem available_iff_same_target {p q : DivisiblePartition d n}
    {f : Fin (p.val.separators + 1) → Fin (q.val.separators + 1)}
    (hm : Monotone f) (hf : ∀ a, f (p.val.blockOf a) = q.val.blockOf a)
    (h : divisiblePartitionsEquiv p ≤ divisiblePartitionsEquiv q)
    (i : Fin p.val.separators) :
    cutRank p.val i ∈ GreedyIntervals.available p.val q.val ↔
      f i.castSucc = f i.succ := by
  rw [GreedyIntervals.available, availableRank_iff ((order_iff_mergesAdjacent p q).mp h), ←
    availableIndex_iff ((order_iff_mergesAdjacent p q).mp h)]
  constructor
  · intro ha
    apply le_antisymm (hm Fin.castSucc_lt_succ.le)
    by_contra! hlt
    let j : Fin q.val.separators := ⟨(f i.castSucc).val, by
      have h' : (f i.castSucc).val < (f i.succ).val := hlt
      have := (f i.succ).isLt
      omega⟩
    apply ha
    refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
    ext a
    rw [mem_partition_cut, mem_partition_cut, ← hf]
    constructor
    · intro hqa
      by_contra! hp
      have hle := hm (show i.succ ≤ p.val.blockOf a from hp)
      exact hlt.not_ge (hle.trans (show f (p.val.blockOf a) ≤ f i.castSucc from hqa))
    · intro hp
      exact hm (show p.val.blockOf a ≤ i.castSucc from hp)
  · intro he hc
    obtain ⟨j, _, hj⟩ := mem_image.mp hc
    obtain ⟨a, ha⟩ := p.val.onto i.castSucc
    obtain ⟨b, hb⟩ := p.val.onto i.succ
    have ha' : a ∈ p.val.cut i := (mem_partition_cut _ _ _).mpr (by simp [ha])
    have hqa := (mem_partition_cut _ j a).mp (hj ▸ ha')
    have hqb : (q.val.blockOf b).val ≤ j.val := by
      rw [← hf b, hb, ← he, ← ha, hf]
      exact hqa
    have hpb := (mem_partition_cut _ i b).mp (hj ▸ (mem_partition_cut _ j b).mpr hqb)
    simp [hb] at hpb

private theorem flag_le_iff_monotone (p : OrderedPartition n) (σ : Equiv.Perm (Fin n)) :
    flag σ ≤ p.toCuts ↔ Monotone (p.blockOf ∘ σ) := by
  classical
  constructor
  · intro h a b hab
    change p.blockOf (σ a) ≤ p.blockOf (σ b)
    by_contra! hba
    let i : Fin p.separators := ⟨(p.blockOf (σ b)).val, by
      have ha := (p.blockOf (σ a)).isLt
      exact Nat.lt_of_lt_of_le hba (Nat.le_of_lt_succ ha)⟩
    have hc : p.cut i ∈ p.toCuts.cuts := mem_image_of_mem _ (mem_univ i)
    obtain ⟨r, _, hr⟩ := mem_image.mp (h hc)
    have hm (j : Fin n) : σ j ∈ p.cut i ↔ j.val < r.val.val := by
      rw [← hr, mem_prefix, σ.symm_apply_apply]
    have hb : σ b ∈ p.cut i := (mem_partition_cut _ _ _).2 le_rfl
    have ha := (mem_partition_cut p i (σ a)).1 ((hm a).2 (hab.trans_lt ((hm b).1 hb)))
    exact hba.not_ge ha
  · intro h c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    let inside := univ.filter fun k : Fin n => σ k ∈ p.cut i
    have hs : inside.Nonempty := by
      obtain ⟨a, ha⟩ := p.onto i.castSucc
      refine ⟨σ.symm a, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      rw [σ.apply_symm_apply, mem_partition_cut, ha]
      exact le_rfl
    let k := inside.max' hs
    have hmem : k ∈ inside := max'_mem inside hs
    have hk : (p.blockOf (σ k)).val ≤ i.val := (mem_partition_cut _ _ _).1
      (mem_filter.mp hmem).2
    obtain ⟨b, hb⟩ := p.onto i.succ
    have hb' : k < σ.symm b := by
      by_contra! hle
      have hblock := h hle
      change p.blockOf (σ (σ.symm b)) ≤ p.blockOf (σ k) at hblock
      rw [σ.apply_symm_apply, hb] at hblock
      have : i.val + 1 ≤ (p.blockOf (σ k)).val := hblock
      omega
    let r : Rank n := ⟨⟨k.val + 1, (Nat.succ_le_of_lt hb').trans_lt (σ.symm b).isLt⟩, Nat.zero_lt_succ _⟩
    refine mem_image.mpr ⟨r, mem_univ _, ?_⟩
    ext a
    rw [mem_prefix, mem_partition_cut]
    change (σ.symm a).val < k.val + 1 ↔ _
    constructor
    · intro ha
      have hh := h (show σ.symm a ≤ k from Nat.le_of_lt_succ ha)
      change p.blockOf (σ (σ.symm a)) ≤ p.blockOf (σ k) at hh
      rw [σ.apply_symm_apply] at hh
      exact Nat.le_trans hh hk
    · intro ha
      have ha' : σ.symm a ∈ inside := mem_filter.mpr ⟨mem_univ _, by
        rw [σ.apply_symm_apply, mem_partition_cut]
        exact ha⟩
      exact Nat.lt_succ_of_le (le_max' _ _ ha')

private theorem sortedListing_increasing (p : DivisiblePartition d n) {i j : Fin n}
    (h : i < j) (hblock : p.val.blockOf (sortedListing p i) = p.val.blockOf (sortedListing p j)) :
    sortedListing p i < sortedListing p j :=
  (Tuple.eq_sort_iff.mp (rfl : sortedListing p = Tuple.sort p.val.blockOf)).2 i j h hblock

private theorem atom_eq_divisibleFlag {p : DivisiblePartition d n}
    (hp : IsAtom (divisiblePartitionsEquiv p : DivisibleFace d n))
    (σ : Equiv.Perm (Fin n)) (hm : Monotone (p.val.blockOf ∘ σ)) :
    (divisiblePartitionsEquiv p).val = divisibleFlag d σ := by
  let x : DivisibleChain d n := ⟨divisibleFlag d σ, (divisiblePartitionsEquiv p).property.1,
    divisibleFlag_divisible (divisiblePartitionsEquiv p).property.2.1 σ⟩
  have h : flag σ ≤ p.val.toCuts :=
    (flag_le_iff_monotone p.val σ).mpr hm
  have hle : (x : DivisibleFace d n) ≤ (divisiblePartitionsEquiv p : DivisibleFace d n) :=
    WithBot.coe_le_coe.mpr (fun c hc => mem_filter.mpr
      ⟨h hc, (divisiblePartitionsEquiv p).property.2.2 c hc⟩)
  have he := (hp.le_iff.mp hle).resolve_left WithBot.coe_ne_bot
  exact congrArg Subtype.val (WithBot.coe_injective he).symm

private theorem blockOf_lt_implies_position_lt (p : OrderedPartition n)
    (σ : Equiv.Perm (Fin n)) (hm : Monotone (p.blockOf ∘ σ))
    {a b : Fin n} (h : p.blockOf a < p.blockOf b) : σ.symm a < σ.symm b := by
  by_contra! hpos
  exact h.not_ge (by simpa [Function.comp_apply] using hm hpos)

private theorem sortedPartition_monotone (q : DivisiblePartition d n) :
    Monotone ((sortedPartition q).val.blockOf ∘ sortedListing q) := by
  apply (flag_le_iff_monotone _ _).mp
  have hval : (sortedPartition q).val.toCuts = (sortedChain q).val :=
    congrArg Subtype.val (sortedPartition_chain q)
  rw [hval]
  exact filter_subset _ _

private theorem sortedPartition_good_of_available (q : DivisiblePartition d n)
    (i : Fin (sortedPartition q).val.separators)
    (hi : cutRank (sortedPartition q).val i ∈
      GreedyIntervals.available (sortedPartition q).val q.val) :
    Good (sortedPartition q).val i := by
  let p := sortedPartition q
  have hpq : divisiblePartitionsEquiv p ≤ divisiblePartitionsEquiv q := by
    simpa only [p, sortedPartition_chain] using sortedChain_le q
  obtain ⟨f, hm, _, hf⟩ := (order_iff_mergesAdjacent p q).mp hpq
  have he := (available_iff_same_target hm hf hpq i).mp hi
  rintro ⟨a, b, ha, hb, hba⟩
  have ha' : p.val.blockOf a = i.castSucc := Fin.ext ha
  have hb' : p.val.blockOf b = i.succ := Fin.ext hb
  have hab : p.val.blockOf a < p.val.blockOf b := by
    rw [ha', hb']
    exact Fin.castSucc_lt_succ
  have ht : q.val.blockOf a = q.val.blockOf b := by
    rw [← hf a, ← hf b, ha', hb', he]
  let σ := sortedListing q
  have hpos := blockOf_lt_implies_position_lt p.val σ (sortedPartition_monotone q) hab
  have hlt := sortedListing_increasing q hpos (by simpa [σ] using ht)
  exact hba.not_gt (by simpa [σ] using hlt)

private theorem adjacent_values {k l : ℕ} {f : Fin (k + 1) → Fin (l + 1)}
    (hm : Monotone f) (hs : Function.Surjective f) (i : Fin k) :
    (f i.succ).val ≤ (f i.castSucc).val + 1 := by
  by_contra! h
  let t : Fin (l + 1) := ⟨(f i.castSucc).val + 1, h.trans (f i.succ).isLt⟩
  obtain ⟨j, hj⟩ := hs t
  by_cases hji : j ≤ i.castSucc
  · have he : t ≤ f i.castSucc := hj ▸ hm hji
    change (f i.castSucc).val + 1 ≤ (f i.castSucc).val at he
    omega
  · have hij : i.succ ≤ j := Nat.succ_le_of_lt (lt_of_not_ge hji)
    have he : f i.succ ≤ t := hj ▸ hm hij
    exact (Nat.not_le_of_lt h) he

private theorem strictMono_of_adjacent {k : ℕ} {α : Type*} [Preorder α] {f : Fin k → α}
    (h : ∀ a b : Fin k, b.val = a.val + 1 → f a < f b) : StrictMono f := by
  cases k with
  | zero => exact fun a => a.elim0
  | succ k => exact Fin.strictMono_iff_lt_succ.mpr (fun i => h i.castSucc i.succ rfl)

private theorem exists_available_bad_of_ne_sorted {p q : DivisiblePartition d n}
    (hp : IsAtom (divisiblePartitionsEquiv p : DivisibleFace d n))
    (hpq : divisiblePartitionsEquiv p ≤ divisiblePartitionsEquiv q)
    (hne : p ≠ sortedPartition q) :
    ∃ i : Fin p.val.separators,
      cutRank p.val i ∈ GreedyIntervals.available p.val q.val ∧ Bad p.val i := by
  by_contra! hn
  obtain ⟨f, hm, _, hf⟩ := (order_iff_mergesAdjacent p q).mp hpq
  let σ := BottomIntervals.sortedAtom p.val
  have hpσ : Monotone (p.val.blockOf ∘ σ) := Tuple.monotone_sort _
  have hqσ : Monotone (q.val.blockOf ∘ σ) := by
    intro a b hab
    change q.val.blockOf (σ a) ≤ q.val.blockOf (σ b)
    rw [← hf, ← hf]
    exact hm (hpσ hab)
  let key (a : Fin n) : Fin (q.val.separators + 1) ×ₗ Fin n :=
    toLex (q.val.blockOf (σ a), σ a)
  have hkey : StrictMono key := by
    apply strictMono_of_adjacent
    intro a b hab
    have hlt : a < b := by change a.val < b.val; omega
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases (hqσ hlt.le).eq_or_lt with he | he
    · refine Or.inr ⟨he, ?_⟩
      change q.val.blockOf (σ a) = q.val.blockOf (σ b) at he
      rcases (hpσ hlt.le).eq_or_lt with hh | hh
      · exact sortedListing_increasing p hlt hh
      · have hpos : (p.val.blockOf (σ a)).val < (p.val.blockOf (σ b)).val := hh
        have hnext : (p.val.blockOf (σ b)).val = (p.val.blockOf (σ a)).val + 1 := by
          cases n with
          | zero => exact a.elim0
          | succ k =>
            let j : Fin k := ⟨a.val, by have := b.isLt; omega⟩
            have ha : j.castSucc = a := Fin.ext rfl
            have hb : j.succ = b := Fin.ext hab.symm
            have hle := adjacent_values hpσ (p.val.onto.comp σ.surjective) j
            rw [ha, hb] at hle
            change (p.val.blockOf (σ b)).val ≤ (p.val.blockOf (σ a)).val + 1 at hle
            omega
        let i : Fin p.val.separators := ⟨(p.val.blockOf (σ a)).val, by
          have := (p.val.blockOf (σ b)).isLt
          omega⟩
        have ha : p.val.blockOf (σ a) = i.castSucc := Fin.ext rfl
        have hb : p.val.blockOf (σ b) = i.succ := Fin.ext hnext
        have hsame : f i.castSucc = f i.succ := by rw [← ha, ← hb, hf, hf, he]
        have hgood := hn i ((available_iff_same_target hm hf hpq i).mpr hsame)
        apply lt_of_le_of_ne
        · exact le_of_not_gt (fun h => hgood ⟨σ a, σ b, rfl, hnext, h⟩)
        · exact fun h => hlt.ne (σ.injective h)
    · exact Or.inl he
  have hσ : σ = sortedListing q := Tuple.eq_sort_iff.mpr
    ⟨hqσ, fun a b hab he => ((Prod.Lex.toLex_lt_toLex.mp (hkey hab)).resolve_left he.not_lt).2⟩
  apply hne
  apply divisiblePartitionsEquiv.injective
  apply Subtype.ext
  rw [sortedPartition_chain, atom_eq_divisibleFlag hp σ hpσ, hσ]
  rfl

/-- Count each pair with the larger value first and its block strictly earlier. -/
private def blockInversionPairs (p : OrderedPartition n) : Finset (Fin n × Fin n) :=
  univ.filter fun ab => ab.2 < ab.1 ∧ p.blockOf ab.1 < p.blockOf ab.2

def blockInversionCount (p : OrderedPartition n) : ℕ :=
  (blockInversionPairs p).card

theorem blockInversionPairs_eq_listing_inversions (p : OrderedPartition n) :
    blockInversionPairs p = BottomIntervals.inversionPairs (BottomIntervals.sortedAtom p) :=
  by
    classical
    let σ := BottomIntervals.sortedAtom p
    have hs := Tuple.eq_sort_iff.mp (rfl : σ = Tuple.sort p.blockOf)
    ext ab
    rcases ab with ⟨a, b⟩
    simp only [blockInversionPairs, BottomIntervals.inversionPairs, mem_filter, mem_univ, true_and]
    refine and_congr_right fun hba => ⟨?_, ?_⟩
    · intro hab
      by_contra! h
      have hm := hs.1 h
      apply hab.not_ge
      simpa [σ, Function.comp_def] using hm
    · intro hab
      have hm := hs.1 hab.le
      have hm' : p.blockOf a ≤ p.blockOf b := by simpa [σ, Function.comp_def] using hm
      refine lt_of_le_of_ne hm' fun he => hba.not_gt ?_
      have hr := hs.2 _ _ hab (by simpa [σ] using he)
      simpa [σ] using hr

private theorem blockInversionPairs_of_sorted (q : DivisiblePartition d n) :
    blockInversionPairs (sortedPartition q).val = blockInversionPairs q.val := by
  let p := sortedPartition q
  have hpq : divisiblePartitionsEquiv p ≤ divisiblePartitionsEquiv q := by
    simpa only [p, sortedPartition_chain] using sortedChain_le q
  obtain ⟨f, hm, _, hf⟩ := (order_iff_mergesAdjacent p q).mp hpq
  ext ab
  simp only [blockInversionPairs, mem_filter, mem_univ, true_and]
  refine and_congr_right fun hba => ?_
  constructor
  · intro hp
    have hq : q.val.blockOf ab.1 ≤ q.val.blockOf ab.2 := by
      rw [← hf, ← hf]
      exact hm hp.le
    refine lt_of_le_of_ne hq fun he => ?_
    let σ := sortedListing q
    have hpos := blockOf_lt_implies_position_lt p.val σ (sortedPartition_monotone q) hp
    have hlt := sortedListing_increasing q hpos (by simpa [σ] using he)
    exact hba.not_gt (by simpa [σ] using hlt)
  · intro hq
    by_contra! hp
    rw [← hf, ← hf] at hq
    exact hq.not_ge (hm hp)

private theorem blockInversionPairs_decomposition {p q : DivisiblePartition d n}
    (h : divisiblePartitionsEquiv p ≤ divisiblePartitionsEquiv q) :
    blockInversionPairs p.val = blockInversionPairs q.val ∪
      (blockInversionPairs p.val).filter (fun ab => q.val.blockOf ab.1 = q.val.blockOf ab.2) := by
  obtain ⟨f, hm, _, hf⟩ := (order_iff_mergesAdjacent p q).mp h
  ext ab
  simp only [mem_union, blockInversionPairs, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hba, hp⟩
    have he : q.val.blockOf ab.1 ≤ q.val.blockOf ab.2 := by
      rw [← hf, ← hf]
      exact hm hp.le
    exact he.eq_or_lt.elim (fun h => Or.inr ⟨⟨hba, hp⟩, h⟩)
      (fun h => Or.inl ⟨hba, h⟩)
  · rintro (⟨hba, hq⟩ | ⟨hi, _⟩)
    · refine ⟨hba, ?_⟩
      by_contra! hp
      rw [← hf, ← hf] at hq
      exact hq.not_ge (hm hp)
    · exact hi

private theorem sortedPartition_inversions_lt {p q : DivisiblePartition d n}
    (hp : IsAtom (divisiblePartitionsEquiv p : DivisibleFace d n))
    (hpq : divisiblePartitionsEquiv p ≤ divisiblePartitionsEquiv q)
    (hne : p ≠ sortedPartition q) :
    blockInversionCount (sortedPartition q).val < blockInversionCount p.val := by
  obtain ⟨i, havail, a, b, ha, hb, hba⟩ := exists_available_bad_of_ne_sorted hp hpq hne
  obtain ⟨f, hm, _, hf⟩ := (order_iff_mergesAdjacent p q).mp hpq
  have he := (available_iff_same_target hm hf hpq i).mp havail
  have ha' : p.val.blockOf a = i.castSucc := Fin.ext ha
  have hb' : p.val.blockOf b = i.succ := Fin.ext hb
  have hsame : q.val.blockOf a = q.val.blockOf b := by
    rw [← hf, ← hf, ha', hb', he]
  have hab : p.val.blockOf a < p.val.blockOf b := by
    rw [ha', hb']
    exact Fin.castSucc_lt_succ
  unfold blockInversionCount
  rw [blockInversionPairs_of_sorted]
  apply card_lt_card
  have hsub : blockInversionPairs q.val ⊆ blockInversionPairs p.val := by
    rw [blockInversionPairs_decomposition hpq]
    exact subset_union_left
  exact (ssubset_iff_of_subset hsub).mpr
    ⟨(a, b), by simp [blockInversionPairs, hba, hab], by simp [blockInversionPairs, hsame]⟩

private def valuePairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun ab => ab.2 < ab.1

private theorem valuePairs_card (n : ℕ) : (valuePairs n).card = n.choose 2 := by
  let σ := Equiv.refl (Fin n)
  have h := BottomIntervals.inversionCount_add_noninversionCount σ
  change (univ.filter fun ab : Fin n × Fin n => ab.2 < ab.1 ∧ ab.1 < ab.2).card +
    (univ.filter fun ab : Fin n × Fin n => ab.2 < ab.1 ∧ ab.2 < ab.1).card = n.choose 2 at h
  have empty : (univ.filter fun ab : Fin n × Fin n => ab.2 < ab.1 ∧ ab.1 < ab.2) = ∅ := by
    ext ab
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    exact fun hab => hab.1.not_gt hab.2
  simpa [empty, valuePairs] using h

private theorem card_le_of_rank_witness (p : OrderedPartition n) (offset : ℕ)
    (s : Finset (Rank n)) (t : Finset (Fin n × Fin n))
    (h : ∀ e ∈ s, ∃ ab ∈ t, ∃ i : Fin p.separators,
      cutRank p i = e ∧ (p.blockOf ab.1).val = i.val + offset) :
    s.card ≤ t.card := by
  let pick (e : s) := (h e.val e.property).choose
  have hmem (e : s) := (h e.val e.property).choose_spec
  let lift (e : s) : t := ⟨pick e, (hmem e).1⟩
  apply card_le_card_of_injective (f := lift)
  intro e g he
  have heq : pick e = pick g := congrArg Subtype.val he
  obtain ⟨i, hi, hpi⟩ := (hmem e).2
  obtain ⟨j, hj, hpj⟩ := (hmem g).2
  change (p.blockOf (pick e).1).val = i.val + offset at hpi
  change (p.blockOf (pick g).1).val = j.val + offset at hpj
  rw [heq, hpj] at hpi
  have heq' : i = j := Fin.ext (by omega)
  exact Subtype.ext (hi.symm.trans (heq' ▸ hj))

private theorem badRight_add_one_le_blockInversions (p : OrderedPartition n)
    (i : Fin p.separators) (h : Bad p i) :
    (GreedyIntervals.badRight p (cutRank p i)).card + 1 ≤ blockInversionCount p := by
  let s := GreedyIntervals.badRight p (cutRank p i)
  have hnot : cutRank p i ∉ s := by simp [s]
  change s.card + 1 ≤ _
  rw [← card_insert_of_notMem hnot]
  apply card_le_of_rank_witness p 0
  intro e he
  have he' : BadAtRank p e := by
    rcases mem_insert.mp he with rfl | he
    · exact (badAtRank_cutRank p i).mpr h
    · exact (GreedyIntervals.mem_badRight.mp he).2.2
  obtain ⟨j, hj, a, b, ha, hb, hba⟩ := he'
  have hab : p.blockOf a < p.blockOf b := by
    change (p.blockOf a).val < (p.blockOf b).val
    omega
  exact ⟨(a, b), by simp [blockInversionPairs, hba, hab], j, hj, by simpa using ha⟩

private theorem goodRight_add_one_le_blockNoninversions (p : OrderedPartition n)
    (i : Fin p.separators) (h : Good p i) :
    (GreedyIntervals.goodRight p (cutRank p i)).card + 1 ≤
      n.choose 2 - blockInversionCount p := by
  let s := GreedyIntervals.goodRight p (cutRank p i)
  have hnot : cutRank p i ∉ s := by simp [s]
  change s.card + 1 ≤ _
  have hsub : blockInversionPairs p ⊆ valuePairs n :=
    fun ab hab => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hab).2.1⟩
  rw [← card_insert_of_notMem hnot, blockInversionCount, ← valuePairs_card, ← card_sdiff_of_subset hsub]
  apply card_le_of_rank_witness p 1
  intro e he
  have hex : ∃ j, cutRank p j = e ∧ Good p j := by
    rcases mem_insert.mp he with rfl | he
    · exact ⟨i, rfl, h⟩
    · obtain ⟨hp, _, hg⟩ := GreedyIntervals.mem_goodRight.mp he
      obtain ⟨j, rfl⟩ := mem_occupied_iff_cutRank.mp hp
      exact ⟨j, rfl, fun hb => hg ((badAtRank_cutRank p j).mpr hb)⟩
  obtain ⟨j, hj, hgood⟩ := hex
  obtain ⟨a, ha⟩ := p.onto j.castSucc
  obtain ⟨b, hb⟩ := p.onto j.succ
  have hab : a < b := by
    apply lt_of_le_of_ne
    · exact le_of_not_gt (fun hba => hgood ⟨a, b, congrArg Fin.val ha, congrArg Fin.val hb, hba⟩)
    · exact fun he => Fin.castSucc_lt_succ.ne (ha.symm.trans ((congrArg p.blockOf he).trans hb))
  refine ⟨(b, a), mem_sdiff.mpr ⟨by simp [valuePairs, hab], ?_⟩, j, hj, congrArg Fin.val hb⟩
  intro hInv
  have hlt := (mem_filter.mp hInv).2.2
  change p.blockOf b < p.blockOf a at hlt
  rw [ha, hb] at hlt
  exact Fin.castSucc_lt_succ.not_gt hlt

private theorem atom_blocks_mul {p : DivisiblePartition d n} (hd : 0 < d)
    (hp : IsAtom (divisiblePartitionsEquiv p : DivisibleFace d n)) :
    n = d * (p.val.separators + 1) := by
  have h := (isAtom_iff_blockCard_eq hd p).mp hp
  have hsum := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n))
    (univ : Finset (Fin (p.val.separators + 1))) p.val.blockOf
  simpa [h, Nat.mul_comm] using hsum.symm

private theorem atom_cut_card {p : DivisiblePartition d n} (hd : 0 < d)
    (hp : IsAtom (divisiblePartitionsEquiv p : DivisibleFace d n)) (i : Fin p.val.separators) :
    (p.val.cut i).card = d * (i.val + 1) := by
  have h := (isAtom_iff_blockCard_eq hd p).mp hp
  have hsum := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n))
    (Iic i.castSucc) p.val.blockOf
  simpa [h, OrderedPartition.cut, Fin.card_Iic, Fin.le_def, Nat.mul_comm] using hsum.symm

/-- Shift the paper's rank down by one on the nonbottom part. -/
def mergeSourceRank (p : DivisiblePartition d n) : ℕ :=
  n / d - (p.val.separators + 1)

def strictFirstLabel (p : DivisiblePartition d n) (i : Fin p.val.separators) : ℕ :=
  if Bad p.val i then
    mergeSourceRank p + (GreedyIntervals.badRight p.val (cutRank p.val i)).card
  else n.choose 2 - (GreedyIntervals.goodRight p.val (cutRank p.val i)).card

def weakFirstLabel (p : DivisiblePartition d n) (i : Fin p.val.separators) : ℕ :=
  strictFirstLabel p i - mergeSourceRank p

private theorem mergeSourceRank_atom {p : DivisiblePartition d n} (hd : 0 < d)
    (hp : IsAtom (divisiblePartitionsEquiv p : DivisibleFace d n)) :
    mergeSourceRank p = 0 := by
  have he : n / d = p.val.separators + 1 := calc
    n / d = (d * (p.val.separators + 1)) / d := congrArg (· / d) (atom_blocks_mul hd hp)
    _ = p.val.separators + 1 := by rw [Nat.mul_comm d, Nat.mul_div_cancel _ hd]
  simp [mergeSourceRank, he]

/-- The exact first-edge formulas and both strict inequalities on every atom. -/
theorem atom_first_edge_comparisons (hd : 0 < d) (hn : n = d * m)
    {p : DivisiblePartition d n} (hp : IsAtom (divisiblePartitionsEquiv p : DivisibleFace d n))
    (i : Fin p.val.separators) :
    weakFirstLabel p i = strictFirstLabel p i ∧
    (Bad p.val i →
      strictFirstLabel p i = (GreedyIntervals.badRight p.val (cutRank p.val i)).card ∧
      strictFirstLabel p i < blockInversionCount p.val ∧
      weakFirstLabel p i < blockInversionCount p.val) ∧
    (Good p.val i →
      strictFirstLabel p i = (d * m).choose 2 -
        (GreedyIntervals.goodRight p.val (cutRank p.val i)).card ∧
      blockInversionCount p.val < strictFirstLabel p i ∧
      blockInversionCount p.val < weakFirstLabel p i) := by
  have hzero := mergeSourceRank_atom hd hp
  have hweak : weakFirstLabel p i = strictFirstLabel p i := by
    simp [weakFirstLabel, hzero]
  refine ⟨hweak, ?_, ?_⟩
  · intro hbad
    have he : strictFirstLabel p i =
        (GreedyIntervals.badRight p.val (cutRank p.val i)).card := by
      simp [strictFirstLabel, hbad, hzero]
    have hle := badRight_add_one_le_blockInversions p.val i hbad
    have hlt : strictFirstLabel p i < blockInversionCount p.val := by omega
    exact ⟨he, hlt, hweak.symm ▸ hlt⟩
  · intro hgood
    have he : strictFirstLabel p i = n.choose 2 -
        (GreedyIntervals.goodRight p.val (cutRank p.val i)).card := by
      simp [strictFirstLabel, show ¬ Bad p.val i from hgood]
    have hle := goodRight_add_one_le_blockNoninversions p.val i hgood
    have hlt : blockInversionCount p.val < strictFirstLabel p i := by omega
    exact ⟨by simpa only [← hn] using he, hlt, hweak.symm ▸ hlt⟩

abbrev partitionOf (x : DivisibleChain d n) : DivisiblePartition d n :=
  divisiblePartitionsEquiv.symm x

@[simp] theorem chain_partitionOf (x : DivisibleChain d n) :
    divisiblePartitionsEquiv (partitionOf x) = x :=
  Equiv.apply_symm_apply _ _

/-- The label of a bottom cover with nonbottom endpoint x. -/
def bottomEdgeLabel (x : DivisibleChain d n) : ℕ :=
  blockInversionCount (partitionOf x).val

@[simp] theorem bottomEdgeLabel_equiv (p : DivisiblePartition d n) :
    bottomEdgeLabel (divisiblePartitionsEquiv p) = blockInversionCount p.val := by
  unfold bottomEdgeLabel partitionOf
  rw [Equiv.symm_apply_apply]

def sortedAtomBelow (y : DivisibleChain d n) : DivisibleChain d n :=
  sortedChain (partitionOf y)

theorem sortedAtomBelow_cover (y : DivisibleChain d n) :
    (⊥ : DivisibleFace d n) ⋖ (sortedAtomBelow y : DivisibleFace d n) :=
  bot_covBy_iff.mpr (sortedChain_isAtom (partitionOf y))

theorem sortedAtomBelow_le (y : DivisibleChain d n) :
    sortedAtomBelow y ≤ y := by
  simpa only [sortedAtomBelow, chain_partitionOf] using sortedChain_le (partitionOf y)

/-- The sorted atom has the unique minimum bottom-edge label below the target. -/
theorem sortedAtomBelow_unique_minimum (y : DivisibleChain d n) :
    (⊥ : DivisibleFace d n) ⋖ (sortedAtomBelow y : DivisibleFace d n) ∧ sortedAtomBelow y ≤ y ∧
    ∀ a : DivisibleChain d n, (⊥ : DivisibleFace d n) ⋖ (a : DivisibleFace d n) → a ≤ y →
      a ≠ sortedAtomBelow y → bottomEdgeLabel (sortedAtomBelow y) < bottomEdgeLabel a := by
  refine ⟨sortedAtomBelow_cover y, sortedAtomBelow_le y, ?_⟩
  intro a ha hay hne
  let p := partitionOf a
  let q := partitionOf y
  have he : divisiblePartitionsEquiv p = a := chain_partitionOf a
  have heq : divisiblePartitionsEquiv q = y := chain_partitionOf y
  have hs : divisiblePartitionsEquiv (sortedPartition q) = sortedAtomBelow y :=
    sortedPartition_chain q
  have hA : IsAtom (divisiblePartitionsEquiv p : DivisibleFace d n) := by
    rw [he]
    exact bot_covBy_iff.mp ha
  have hle : divisiblePartitionsEquiv p ≤ divisiblePartitionsEquiv q := by rwa [he, heq]
  have hn : p ≠ sortedPartition q := fun h => hne (he.symm.trans (congrArg _ h) |>.trans hs)
  rw [← hs, ← he, bottomEdgeLabel_equiv, bottomEdgeLabel_equiv]
  exact sortedPartition_inversions_lt hA hle hn

/-- Each actual first cover of the sorted atom under the target is good and
both labels for it strictly exceed the bottom label. -/
theorem sortedAtomBelow_first_cover_increases (hd : 0 < d) (hn : n = d * m)
    {y z : DivisibleChain d n}
    (hcover : (sortedAtomBelow y : DivisibleFace d n) ⋖ (z : DivisibleFace d n))
    (hzy : z ≤ y) :
    ∃! i : Fin (sortedPartition (partitionOf y)).val.separators,
      z = divisiblePartitionsEquiv (merge (sortedPartition (partitionOf y)) i) ∧
      Good (sortedPartition (partitionOf y)).val i ∧
      strictFirstLabel (sortedPartition (partitionOf y)) i = (d * m).choose 2 -
        (GreedyIntervals.goodRight (sortedPartition (partitionOf y)).val
          (cutRank (sortedPartition (partitionOf y)).val i)).card ∧
      bottomEdgeLabel (sortedAtomBelow y) < strictFirstLabel (sortedPartition (partitionOf y)) i ∧
      bottomEdgeLabel (sortedAtomBelow y) < weakFirstLabel (sortedPartition (partitionOf y)) i := by
  let q := partitionOf y
  let p := sortedPartition q
  let w := partitionOf z
  have hs : divisiblePartitionsEquiv p = sortedAtomBelow y := sortedPartition_chain q
  have hw : divisiblePartitionsEquiv w = z := chain_partitionOf z
  have hle : divisiblePartitionsEquiv p ≤ divisiblePartitionsEquiv q := by
    rw [hs, show divisiblePartitionsEquiv q = y from chain_partitionOf y]
    exact sortedAtomBelow_le y
  have hcov : (divisiblePartitionsEquiv p : DivisibleFace d n) ⋖
      (divisiblePartitionsEquiv w : DivisibleFace d n) := by rwa [hs, hw]
  obtain ⟨i, hi, hui⟩ := (restricted_cover_iff_merge p w).mp hcov
  have hz : z = divisiblePartitionsEquiv (merge p i) := hw.symm.trans (congrArg _ hi)
  have havail := (availableRank_iff_restricted p q hle i).mpr (by
    rw [← hz, hs, show divisiblePartitionsEquiv q = y from chain_partitionOf y]
    exact ⟨hcover, hzy⟩)
  have hgood := sortedPartition_good_of_available q i havail
  have ha : IsAtom (divisiblePartitionsEquiv p : DivisibleFace d n) :=
    hs ▸ bot_covBy_iff.mp (sortedAtomBelow_cover y)
  obtain ⟨hlabel, hstrict, hweak⟩ := (atom_first_edge_comparisons hd hn ha i).2.2 hgood
  refine ⟨i, ⟨hz, hgood, hlabel, ?_⟩, ?_⟩
  · rw [← hs, bottomEdgeLabel_equiv]
    exact ⟨hstrict, hweak⟩
  · intro j hj
    exact hui j (divisiblePartitionsEquiv.injective (hw.trans hj.1))

/-- A different atom under the target has an actual bad first cover whose
two labels are strictly below its bottom-edge label. -/
theorem other_atom_has_bad_first_cover (hd : 0 < d) (hn : n = d * m)
    {a y : DivisibleChain d n} (ha : (⊥ : DivisibleFace d n) ⋖ (a : DivisibleFace d n))
    (hay : a ≤ y) (hne : a ≠ sortedAtomBelow y) :
    ∃ i : Fin (partitionOf a).val.separators,
      (a : DivisibleFace d n) ⋖ (divisiblePartitionsEquiv (merge (partitionOf a) i) : DivisibleFace d n) ∧
      divisiblePartitionsEquiv (merge (partitionOf a) i) ≤ y ∧ Bad (partitionOf a).val i ∧
      strictFirstLabel (partitionOf a) i =
        (GreedyIntervals.badRight (partitionOf a).val (cutRank (partitionOf a).val i)).card ∧
      strictFirstLabel (partitionOf a) i < bottomEdgeLabel a ∧
      weakFirstLabel (partitionOf a) i < bottomEdgeLabel a := by
  let p := partitionOf a
  let q := partitionOf y
  have he : divisiblePartitionsEquiv p = a := chain_partitionOf a
  have heq : divisiblePartitionsEquiv q = y := chain_partitionOf y
  have hs : divisiblePartitionsEquiv (sortedPartition q) = sortedAtomBelow y :=
    sortedPartition_chain q
  have hA : IsAtom (divisiblePartitionsEquiv p : DivisibleFace d n) := by
    rw [he]
    exact bot_covBy_iff.mp ha
  have hle : divisiblePartitionsEquiv p ≤ divisiblePartitionsEquiv q := by rwa [he, heq]
  have hne' : p ≠ sortedPartition q := fun h => hne (he.symm.trans (congrArg _ h) |>.trans hs)
  obtain ⟨i, hi, hbad⟩ := exists_available_bad_of_ne_sorted hA hle hne'
  have hstep := (availableRank_iff_restricted p q hle i).mp hi
  obtain ⟨hl, hstrict, hweak⟩ := (atom_first_edge_comparisons hd hn hA i).2.1 hbad
  have hcov : (a : DivisibleFace d n) ⋖ (divisiblePartitionsEquiv (merge p i) : DivisibleFace d n) :=
    (congrArg (fun x : DivisibleChain d n =>
      (x : DivisibleFace d n) ⋖ (divisiblePartitionsEquiv (merge p i) : DivisibleFace d n)) he).mp
      hstep.1
  have htop : divisiblePartitionsEquiv (merge p i) ≤ y := hstep.2.trans heq.le
  exact ⟨i, hcov, htop, hbad, hl, hstrict, hweak⟩

end
end Rossi.SaganDivisible
