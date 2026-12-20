/- GID: D5/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Adjacent merges delete one cut and control the status of every surviving cut. -/
import D5.S3.Combinatorics.Geometry.Permutohedra.OrderedPartitions

/-! Cover deletion and cut status in the native Rossi face lattice. -/

namespace Rossi.CutLocality

open Finset D5.S3.Combinatorics.Graph.PrefixHamming

/-- Delete a cumulative cut. Surviving cuts are the same subsets of the ground set. -/
def deleteCut {n : ℕ} (x : CutChain n) (c : Finset (Fin n)) : CutChain n where
  cuts := x.cuts.erase c
  proper d hd := x.proper d (mem_erase.mp hd).2
  comparable d hd e he := x.comparable d (mem_erase.mp hd).2 e (mem_erase.mp he).2

private theorem face_lt_iff {n : ℕ} {x y : CutChain n} :
    (x : Face n) < (y : Face n) ↔ y.cuts ⊂ x.cuts := by
  rw [lt_iff_le_not_ge, WithBot.coe_le_coe, WithBot.coe_le_coe]
  exact Iff.rfl

theorem cover_deleteCut {n : ℕ} (x : CutChain n) {c : Finset (Fin n)} (hc : c ∈ x.cuts) :
    (x : Face n) ⋖ (deleteCut x c : Face n) := by
  apply covBy_of_eq_or_eq (face_lt_iff.mpr (erase_ssubset hc))
  intro z hxz hzy
  cases z using WithBot.recBotCoe
  · exact (WithBot.coe_ne_bot (le_bot_iff.mp hxz)).elim
  rename_i z
  have hz : x ≤ z := WithBot.coe_le_coe.mp hxz
  have he : z ≤ deleteCut x c := WithBot.coe_le_coe.mp hzy
  change z.cuts ⊆ x.cuts at hz
  change x.cuts.erase c ⊆ z.cuts at he
  by_cases hcz : c ∈ z.cuts
  · left
    congr 1
    apply CutChain.ext_cuts (Subset.antisymm hz ?_)
    intro d hd
    by_cases hdc : d = c
    · exact hdc.symm ▸ hcz
    · exact he (mem_erase.mpr ⟨hdc, hd⟩)
  · right
    congr 1
    exact CutChain.ext_cuts (Subset.antisymm (subset_erase.mpr ⟨hz, hcz⟩) he)

theorem cover_iff_existsUnique_deleteCut {n : ℕ} {x y : CutChain n} :
    (x : Face n) ⋖ (y : Face n) ↔ ∃! c, c ∈ x.cuts ∧ y = deleteCut x c := by
  constructor
  · intro h
    obtain ⟨c, hc, hsub⟩ := ssubset_iff_exists_subset_erase.mp (face_lt_iff.mp h.lt)
    have hcy : (deleteCut x c : Face n) ≤ (y : Face n) := WithBot.coe_le_coe.mpr hsub
    have he := (covBy_iff_lt_and_eq_or_eq.mp h).2 _ (cover_deleteCut x hc).lt.le hcy
    have hy : y = deleteCut x c :=
      WithBot.coe_injective ((he.resolve_left (cover_deleteCut x hc).lt.ne.symm).symm)
    refine ⟨c, ⟨hc, hy⟩, ?_⟩
    rintro d ⟨hd, hdel⟩
    by_contra hdc
    have hmem : d ∈ (deleteCut x c).cuts := mem_erase.mpr ⟨hdc, hd⟩
    rw [← hy, hdel] at hmem
    exact (notMem_erase _ _) hmem
  · rintro ⟨c, ⟨hc, rfl⟩, _⟩
    exact cover_deleteCut x hc

theorem availableCut_iff {n : ℕ} {x y : CutChain n} (hxy : x ≤ y)
    {c : Finset (Fin n)} :
    c ∈ x.cuts \ y.cuts ↔ (x : Face n) ⋖ (deleteCut x c : Face n) ∧ deleteCut x c ≤ y := by
  constructor
  · intro h
    obtain ⟨hc, hcy⟩ := mem_sdiff.mp h
    exact ⟨cover_deleteCut x hc, subset_erase.mpr ⟨hxy, hcy⟩⟩
  · rintro ⟨hcover, hle⟩
    have hcy := (subset_erase.mp hle).2
    refine mem_sdiff.mpr ⟨?_, hcy⟩
    by_contra hc
    have he : deleteCut x c = x := CutChain.ext_cuts (erase_eq_of_notMem hc)
    exact hcover.lt.ne (congrArg (fun z : CutChain n => (z : Face n)) he.symm)

theorem bottom_cover_iff_flag {n : ℕ} (a : Face n) :
    (⊥ : Face n) ⋖ a ↔ ∃ p : Equiv.Perm (Fin n), a = atom p :=
  bot_covBy_iff.trans (isAtom_iff_flag a)

private theorem in_cut {n : ℕ} (p : OrderedPartition n) (i : Fin p.separators)
    (a : Fin n) : a ∈ p.cut i ↔ (p.blockOf a).val ≤ i.val := by
  simp [OrderedPartition.cut]

private theorem cut_mem {n : ℕ} (p : OrderedPartition n) (i : Fin p.separators) :
    p.cut i ∈ p.toCuts.cuts :=
  mem_image_of_mem _ (mem_univ _)

private theorem cut_ssubset {n : ℕ} (p : OrderedPartition n) {i j : Fin p.separators}
    (h : i < j) : p.cut i ⊂ p.cut j := by
  have hij : i.val < j.val := h
  have hsub : p.cut i ⊆ p.cut j :=
    fun a ha => (in_cut p j a).2 (((in_cut p i a).1 ha).trans hij.le)
  obtain ⟨a, ha⟩ := p.onto ⟨j.val, by omega⟩
  apply (ssubset_iff_of_subset hsub).2
  refine ⟨a, (in_cut p j a).2 ?_, fun hm => hij.not_ge ?_⟩
  · simp [ha]
  · simpa only [ha] using (in_cut p i a).1 hm

private theorem cut_injective {n : ℕ} (p : OrderedPartition n) :
    Function.Injective p.cut :=
  (show StrictMono p.cut from fun _ _ h => cut_ssubset p h).injective

/-- Map old blocks to new blocks when the separator after block `i` is removed. -/
private def mergedBlock {m : ℕ} (i : Fin m) (b : Fin (m + 1)) : Fin ((m - 1) + 1) :=
  ⟨if b.val ≤ i.val then b.val else b.val - 1, by
    have := i.isLt
    have := b.isLt
    split <;> omega⟩

private theorem mergedBlock_surjective {m : ℕ} (i : Fin m) :
    Function.Surjective (mergedBlock i) := by
  intro b
  have hi := i.isLt
  have hb := b.isLt
  by_cases h : b.val < i.val
  · refine ⟨⟨b.val, by omega⟩, Fin.ext ?_⟩
    simp [mergedBlock, Nat.le_of_lt h]
  · refine ⟨⟨b.val + 1, by omega⟩, Fin.ext ?_⟩
    have h' : ¬ b.val + 1 ≤ i.val := by omega
    simp [mergedBlock, h']

/-- Merge exactly the two adjacent blocks separated by cut `i`. -/
def mergeAt {n : ℕ} (p : OrderedPartition n) (i : Fin p.separators) : OrderedPartition n where
  separators := p.separators - 1
  blockOf := mergedBlock i ∘ p.blockOf
  onto := (mergedBlock_surjective i).comp p.onto

/-- The old index of a surviving separator, in the order before deletion. -/
private def survivingIndex {m : ℕ} (i : Fin m) (j : Fin (m - 1)) : Fin m :=
  ⟨if j.val < i.val then j.val else j.val + 1, by
    have := j.isLt
    split <;> omega⟩

private theorem survivingIndex_ne {m : ℕ} (i : Fin m) (j : Fin (m - 1)) :
    survivingIndex i j ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  simp only [survivingIndex] at hv
  split at hv <;> omega

private theorem exists_survivingIndex {m : ℕ} {i k : Fin m} (hk : k ≠ i) :
    ∃ j : Fin (m - 1), survivingIndex i j = k := by
  have hi := i.isLt
  have hm := k.isLt
  rcases lt_or_gt_of_ne (fun he => hk (Fin.ext he)) with h | h
  · refine ⟨⟨k.val, by omega⟩, Fin.ext ?_⟩
    simp [survivingIndex, h]
  · refine ⟨⟨k.val - 1, by omega⟩, Fin.ext ?_⟩
    have hh : ¬ k.val - 1 < i.val := by omega
    simp only [survivingIndex, hh, ite_false]
    omega

private theorem cut_mergeAt {n : ℕ} (p : OrderedPartition n) (i : Fin p.separators)
    (j : Fin (mergeAt p i).separators) :
    (mergeAt p i).cut j = p.cut (survivingIndex i j) := by
  ext a
  rw [in_cut (mergeAt p i) j a, in_cut p (survivingIndex i j) a]
  change (if (p.blockOf a).val ≤ i.val then (p.blockOf a).val
    else (p.blockOf a).val - 1) ≤ j.val ↔
    (p.blockOf a).val ≤ if j.val < i.val then j.val else j.val + 1
  split_ifs <;> omega

theorem mergeAt_toCuts {n : ℕ} (p : OrderedPartition n) (i : Fin p.separators) :
    (mergeAt p i).toCuts = deleteCut p.toCuts (p.cut i) := by
  apply CutChain.ext_cuts
  ext c
  change c ∈ univ.image (mergeAt p i).cut ↔ c ∈ (univ.image p.cut).erase (p.cut i)
  simp only [mem_image, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    rw [cut_mergeAt]
    exact ⟨fun he => survivingIndex_ne i j (cut_injective p he), ⟨_, rfl⟩⟩
  · rintro ⟨hc, k, rfl⟩
    obtain ⟨j, hj⟩ := exists_survivingIndex (fun he => hc (congrArg p.cut he))
    exact ⟨j, (cut_mergeAt p i j).trans (congrArg p.cut hj)⟩

theorem cover_iff_existsUnique_mergeAt {n : ℕ} {p : OrderedPartition n} {y : CutChain n} :
    (p.toCuts : Face n) ⋖ (y : Face n) ↔ ∃! i, y = (mergeAt p i).toCuts := by
  rw [cover_iff_existsUnique_deleteCut]
  constructor
  · rintro ⟨c, ⟨hc, hy⟩, hu⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    refine ⟨i, hy.trans (mergeAt_toCuts p i).symm, fun j hj => cut_injective p ?_⟩
    exact hu _ ⟨cut_mem p j, hj.trans (mergeAt_toCuts p j)⟩
  · rintro ⟨i, hi, hu⟩
    refine ⟨p.cut i, ⟨cut_mem p i, hi.trans (mergeAt_toCuts p i)⟩, ?_⟩
    rintro c ⟨hc, hy⟩
    obtain ⟨j, _, rfl⟩ := mem_image.mp hc
    exact congrArg p.cut (hu j (hy.trans (mergeAt_toCuts p j).symm))

theorem availableIndex_iff {n : ℕ} {p q : OrderedPartition n} (hpq : MergesAdjacent p q)
    (i : Fin p.separators) :
    p.cut i ∉ q.toCuts.cuts ↔ MergesAdjacent (mergeAt p i) q := by
  have h := availableCut_iff ((mergesAdjacent_iff p q).mp hpq) (c := p.cut i)
  rw [mem_sdiff, and_iff_right (cut_mem p i), and_iff_right (cover_deleteCut p.toCuts (cut_mem p i)),
    ← mergeAt_toCuts, ← mergesAdjacent_iff] at h
  exact h

/-- An inversion with its first element in block `left` and second in block `right`. -/
private def InvertedBlocks {n : ℕ} (p : OrderedPartition n) (left right : ℕ) : Prop :=
  ∃ a b : Fin n, (p.blockOf a).val = left ∧ (p.blockOf b).val = right ∧ b < a

/-- The left block's maximum exceeds the right block's minimum. -/
def Bad {n : ℕ} (p : OrderedPartition n) (i : Fin p.separators) : Prop :=
  InvertedBlocks p i.val (i.val + 1)

def Good {n : ℕ} (p : OrderedPartition n) (i : Fin p.separators) : Prop :=
  ¬ Bad p i

private theorem mergedBlock_val_eq_iff {m : ℕ} (i : Fin m)
    (b : Fin (m + 1)) (k : ℕ) :
    (mergedBlock i b).val = k ↔
      (k < i.val ∧ b.val = k) ∨
      (k = i.val ∧ (b.val = i.val ∨ b.val = i.val + 1)) ∨
      (i.val < k ∧ b.val = k + 1) := by
  change (if b.val ≤ i.val then b.val else b.val - 1) = k ↔ _
  split_ifs <;> omega

/-- Besides old inversions, only the newly adjacent block pairs can make a cut bad. -/
private theorem bad_mergeAt_iff {n : ℕ} (p : OrderedPartition n) (i : Fin p.separators)
    (j : Fin (mergeAt p i).separators) :
    Bad (mergeAt p i) j ↔ Bad p (survivingIndex i j) ∨
      (j.val + 1 = i.val ∧ InvertedBlocks p j.val (i.val + 1)) ∨
      (j.val = i.val ∧ InvertedBlocks p i.val (j.val + 2)) := by
  change (∃ a b : Fin n, (mergedBlock i (p.blockOf a)).val = j.val ∧
    (mergedBlock i (p.blockOf b)).val = j.val + 1 ∧ b < a) ↔ _
  simp only [mergedBlock_val_eq_iff]
  by_cases hj : j.val < i.val
  · have hindex : (survivingIndex i j).val = j.val := by simp [survivingIndex, hj]
    simp only [Bad, InvertedBlocks, hindex]
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      by_cases hb' : (p.blockOf b).val = j.val + 1
      · exact Or.inl ⟨a, b, by omega, hb', hab⟩
      · exact Or.inr (Or.inl ⟨by omega, a, b, by omega, by omega, hab⟩)
    · rintro (⟨a, b, ha, hb, hab⟩ | ⟨he, a, b, ha, hb, hab⟩ | ⟨he, _⟩)
      · exact ⟨a, b, by omega, by omega, hab⟩
      · exact ⟨a, b, by omega, by omega, hab⟩
      · omega
  · have hindex : (survivingIndex i j).val = j.val + 1 := by simp [survivingIndex, hj]
    simp only [Bad, InvertedBlocks, hindex]
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      by_cases ha' : (p.blockOf a).val = j.val + 1
      · exact Or.inl ⟨a, b, ha', by omega, hab⟩
      · exact Or.inr (Or.inr ⟨by omega, a, b, by omega, by omega, hab⟩)
    · rintro (⟨a, b, ha, hb, hab⟩ | ⟨he, _⟩ | ⟨he, a, b, ha, hb, hab⟩)
      · exact ⟨a, b, by omega, by omega, hab⟩
      · omega
      · exact ⟨a, b, by omega, by omega, hab⟩

private theorem bad_persists {n : ℕ} {p : OrderedPartition n} (i : Fin p.separators)
    (j : Fin (mergeAt p i).separators) :
    Bad p (survivingIndex i j) → Bad (mergeAt p i) j :=
  fun h => (bad_mergeAt_iff p i j).mpr (Or.inl h)

/-- Outside the source predecessor and successor of the deleted cut, status is unchanged. -/
private theorem bad_iff_of_not_neighbor {n : ℕ} {p : OrderedPartition n}
    (i : Fin p.separators) (j : Fin (mergeAt p i).separators)
    (hleft : (survivingIndex i j).val + 1 ≠ i.val)
    (hright : i.val + 1 ≠ (survivingIndex i j).val) :
    Bad (mergeAt p i) j ↔ Bad p (survivingIndex i j) := by
  rw [bad_mergeAt_iff]
  have h₁ : j.val + 1 ≠ i.val := by
    intro h
    have hj : j.val < i.val := by omega
    exact hleft (by simpa [survivingIndex, hj] using h)
  have h₂ : j.val ≠ i.val := by
    intro h
    exact hright (by simp [survivingIndex, h])
  simp [h₁, h₂]

/-- On deleting a good cut, every surviving cut has exactly its old status. -/
private theorem bad_iff_of_good_merge {n : ℕ} {p : OrderedPartition n}
    {i : Fin p.separators} (hi : Good p i) (j : Fin (mergeAt p i).separators) :
    Bad (mergeAt p i) j ↔ Bad p (survivingIndex i j) := by
  refine ⟨fun h => ?_, bad_persists i j⟩
  rcases (bad_mergeAt_iff p i j).mp h with h | ⟨hj, a, b, ha, hb, hab⟩ |
      ⟨hj, a, b, ha, hb, hab⟩
  · exact h
  · have hj' : j.val < i.val := by omega
    have he : (survivingIndex i j).val = j.val := by simp [survivingIndex, hj']
    obtain ⟨b', hb'⟩ := p.onto ⟨i.val, by have := i.isLt; omega⟩
    have hb' : (p.blockOf b').val = i.val := congrArg Fin.val hb'
    have hbb' : b' ≤ b := le_of_not_gt (fun hlt => hi ⟨b', b, hb', hb, hlt⟩)
    exact ⟨a, b', he.symm ▸ ha, by omega, hbb'.trans_lt hab⟩
  · have hj' : ¬ j.val < i.val := by omega
    have he : (survivingIndex i j).val = j.val + 1 := by simp [survivingIndex, hj']
    obtain ⟨a', ha'⟩ := p.onto ⟨i.val + 1, by have := i.isLt; omega⟩
    have ha' : (p.blockOf a').val = i.val + 1 := congrArg Fin.val ha'
    have haa' : a ≤ a' := le_of_not_gt (fun hlt => hi ⟨a, a', ha, ha', hlt⟩)
    exact ⟨a', b, by omega, by omega, hab.trans_le haa'⟩

/-- The elements of a block in the ground-set order. -/
def block {n : ℕ} (p : OrderedPartition n) (k : ℕ) : Finset (Fin n) :=
  univ.filter fun a => (p.blockOf a).val = k

private theorem in_block {n : ℕ} {p : OrderedPartition n} {k : ℕ} {a : Fin n} :
    a ∈ block p k ↔ (p.blockOf a).val = k := by
  simp [block]

private theorem block_nonempty {n : ℕ} (p : OrderedPartition n) {k : ℕ} (hk : k ≤ p.separators) :
    (block p k).Nonempty := by
  obtain ⟨a, ha⟩ := p.onto ⟨k, by omega⟩
  exact ⟨a, in_block.mpr (congrArg Fin.val ha)⟩

theorem bad_iff_min_lt_max {n : ℕ} (p : OrderedPartition n) (i : Fin p.separators) :
    Bad p i ↔
      (block p (i.val + 1)).min' (block_nonempty p i.isLt) <
        (block p i.val).max' (block_nonempty p i.isLt.le) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    exact ((min'_le _ b (in_block.mpr hb)).trans_lt hab).trans_le
      (le_max' _ a (in_block.mpr ha))
  · intro h
    exact ⟨_, _, in_block.mp (max'_mem _ _), in_block.mp (min'_mem _ _), h⟩

/-- Use the cardinality of the cumulative cut as its stable identifier. -/
def cutRank {n : ℕ} (p : OrderedPartition n) (i : Fin p.separators) : Rank n :=
  ⟨⟨(p.cut i).card, (p.toCuts.proper _ (cut_mem p i)).2⟩,
    (p.toCuts.proper _ (cut_mem p i)).1⟩

theorem cutRank_strictMono {n : ℕ} (p : OrderedPartition n) : StrictMono (cutRank p) := by
  intro i j h
  exact card_lt_card (cut_ssubset p h)

private theorem mem_occupied_iff_exists_card {n : ℕ} {x : CutChain n} {d : Rank n} :
    d ∈ occupied x ↔ ∃ c ∈ x.cuts, c.card = d.val.val := by
  unfold occupied
  rw [mem_image]
  constructor
  · rintro ⟨c, _, hc⟩
    exact ⟨c.val, c.property, congrArg (fun r : Rank n => r.val.val) hc⟩
  · rintro ⟨c, hc, he⟩
    exact ⟨⟨c, hc⟩, mem_attach _ _, Subtype.ext (Fin.ext he)⟩

theorem mem_occupied_iff_cutRank {n : ℕ} {p : OrderedPartition n} {d : Rank n} :
    d ∈ occupied p.toCuts ↔ ∃ i, cutRank p i = d := by
  rw [mem_occupied_iff_exists_card]
  constructor
  · rintro ⟨c, hc, he⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact ⟨i, Subtype.ext (Fin.ext he)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨p.cut i, cut_mem p i, rfl⟩

private theorem cutRank_mergeAt {n : ℕ} (p : OrderedPartition n) (i : Fin p.separators)
    (j : Fin (mergeAt p i).separators) :
    cutRank (mergeAt p i) j = cutRank p (survivingIndex i j) :=
  Subtype.ext (Fin.ext (congrArg Finset.card (cut_mergeAt p i j)))

theorem occupied_mergeAt {n : ℕ} (p : OrderedPartition n) (i : Fin p.separators) :
    occupied (mergeAt p i).toCuts = (occupied p.toCuts).erase (cutRank p i) := by
  ext d
  rw [mem_erase, mem_occupied_iff_cutRank, mem_occupied_iff_cutRank]
  constructor
  · rintro ⟨j, rfl⟩
    rw [cutRank_mergeAt]
    exact ⟨fun he => survivingIndex_ne i j ((cutRank_strictMono p).injective he), ⟨_, rfl⟩⟩
  · rintro ⟨hne, j, rfl⟩
    obtain ⟨k, hk⟩ := exists_survivingIndex (fun h => hne (congrArg (cutRank p) h))
    exact ⟨k, (cutRank_mergeAt p i k).trans (congrArg (cutRank p) hk)⟩

theorem availableRank_iff {n : ℕ} {p q : OrderedPartition n} (hpq : MergesAdjacent p q)
    (i : Fin p.separators) :
    cutRank p i ∈ occupied p.toCuts \ occupied q.toCuts ↔
      MergesAdjacent (mergeAt p i) q := by
  rw [mem_sdiff, and_iff_right (mem_occupied_iff_cutRank.mpr ⟨i, rfl⟩),
    ← availableIndex_iff hpq i]
  apply not_congr
  rw [mem_occupied_iff_exists_card]
  constructor
  · rintro ⟨c, hc, he⟩
    have hsub : q.toCuts.cuts ⊆ p.toCuts.cuts := (mergesAdjacent_iff p q).mp hpq
    have hcut := p.toCuts.eq_of_card_eq (hsub hc) (cut_mem p i) he
    exact hcut ▸ hc
  · intro h
    exact ⟨p.cut i, h, rfl⟩

/-- Status at a stable cut rank, with a witness that the cut is present. -/
def BadAtRank {n : ℕ} (p : OrderedPartition n) (d : Rank n) : Prop :=
  ∃ i, cutRank p i = d ∧ Bad p i

theorem badAtRank_cutRank {n : ℕ} (p : OrderedPartition n) (i : Fin p.separators) :
    BadAtRank p (cutRank p i) ↔ Bad p i := by
  constructor
  · rintro ⟨j, hj, hbad⟩
    exact (cutRank_strictMono p).injective hj ▸ hbad
  · exact fun h => ⟨i, rfl, h⟩

theorem badAtRank_persists {n : ℕ} {p : OrderedPartition n} (i : Fin p.separators)
    {d : Rank n} (hd : d ∈ occupied (mergeAt p i).toCuts) :
    BadAtRank p d → BadAtRank (mergeAt p i) d := by
  obtain ⟨j, rfl⟩ := mem_occupied_iff_cutRank.mp hd
  conv_lhs => rw [cutRank_mergeAt, badAtRank_cutRank]
  exact (badAtRank_cutRank _ _).mpr ∘ bad_persists i j

theorem badAtRank_iff_of_good_merge {n : ℕ} {p : OrderedPartition n}
    {i : Fin p.separators} (hi : Good p i) {d : Rank n}
    (hd : d ∈ occupied (mergeAt p i).toCuts) :
    BadAtRank (mergeAt p i) d ↔ BadAtRank p d := by
  obtain ⟨j, rfl⟩ := mem_occupied_iff_cutRank.mp hd
  conv_lhs => rw [badAtRank_cutRank]
  rw [cutRank_mergeAt, badAtRank_cutRank]
  exact bad_iff_of_good_merge hi j

/-- A surviving cut can change status only when no source cut lies strictly between
it and the deleted cut. -/
theorem badAtRank_iff_of_between {n : ℕ} {p : OrderedPartition n}
    (i : Fin p.separators) {d : Rank n} (hd : d ∈ occupied (mergeAt p i).toCuts)
    {e : Rank n} (he : e ∈ occupied p.toCuts)
    (hbetween : (d < e ∧ e < cutRank p i) ∨ (cutRank p i < e ∧ e < d)) :
    BadAtRank (mergeAt p i) d ↔ BadAtRank p d := by
  obtain ⟨j, rfl⟩ := mem_occupied_iff_cutRank.mp hd
  obtain ⟨k, rfl⟩ := mem_occupied_iff_cutRank.mp he
  rw [cutRank_mergeAt] at hbetween
  simp only [(cutRank_strictMono p).lt_iff_lt] at hbetween
  conv_lhs => rw [badAtRank_cutRank]
  rw [cutRank_mergeAt, badAtRank_cutRank]
  apply bad_iff_of_not_neighbor
  all_goals
    rcases hbetween with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    all_goals
      change _ < (_ : ℕ) at h₁ h₂
      omega

end Rossi.CutLocality
