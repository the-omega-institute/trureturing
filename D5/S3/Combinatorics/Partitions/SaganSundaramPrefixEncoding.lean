/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramPrefixEncoding
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Consecutive chain differences encode ordered blocks with a marked last block. -/

import D5.S3.Combinatorics.Partitions.SaganSundaramPrefixOrders
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-! The marked block is last, so each proper prefix avoids the marked label. -/

open Finset
open scoped BigOperators

namespace SaganMobius.CutChain

variable {α : Type*} [DecidableEq α] {d n : ℕ} {p : Finset α} {a : α}

/-- The carrier divisibility required by the encoding follows from either partition data
or the actual left-carrier condition in the split. -/
private structure IndexedBlocks (d : ℕ) (p : Finset α) (a : α) (n : ℕ) where
  block : Fin (n + 1) → Finset α
  nonempty : ∀ i, (block i).Nonempty
  disjoint : Pairwise (fun i j => Disjoint (block i) (block j))
  cover : univ.biUnion block = p
  divisible : ∀ i, d ∣ (block i).card
  marked : a ∈ block (Fin.last n)

namespace IndexedBlocks

variable (B : IndexedBlocks d p a n)

private theorem subset (i : Fin (n + 1)) : B.block i ⊆ p := by
  exact (subset_biUnion_of_mem B.block (mem_univ i)).trans B.cover.le

private theorem injective : Function.Injective B.block := by
  intro i j h
  by_contra hne
  have hd := B.disjoint hne
  change Disjoint (B.block i) (B.block j) at hd
  rw [← h, disjoint_self] at hd
  exact (B.nonempty i).ne_empty hd

private def cumulative (k : ℕ) : Finset α :=
  (univ.filter fun i : Fin (n + 1) => i.val < k).biUnion B.block

private theorem mem_prefix {k : ℕ} {b : α} :
    b ∈ B.cumulative k ↔ ∃ i : Fin (n + 1), i.val < k ∧ b ∈ B.block i := by
  simp [cumulative]

private theorem prefix_mono : Monotone B.cumulative := by
  intro j k hjk b hb
  obtain ⟨i, hi, hb⟩ := B.mem_prefix.mp hb
  exact B.mem_prefix.mpr ⟨i, hi.trans_le hjk, hb⟩

private theorem prefix_zero : B.cumulative 0 = ∅ := by
  ext b
  simp [B.mem_prefix]

private theorem prefix_full : B.cumulative (n + 1) = p := by
  have hf : (univ.filter fun i : Fin (n + 1) => i.val < n + 1) = univ :=
    filter_true_of_mem fun i _ => i.isLt
  exact (congrArg (fun f => f.biUnion B.block) hf).trans B.cover

private theorem prefix_dvd (k : ℕ) : d ∣ (B.cumulative k).card := by
  unfold cumulative
  rw [card_biUnion (fun _ _ _ _ hij => B.disjoint hij)]
  exact Finset.dvd_sum fun i _ => B.divisible i

private theorem disjoint_prefix_block (i : Fin (n + 1)) :
    Disjoint (B.cumulative i.val) (B.block i) := by
  apply Finset.disjoint_left.mpr
  intro b hb hi
  obtain ⟨j, hj, hb⟩ := B.mem_prefix.mp hb
  have hne : j ≠ i := fun h => (lt_irrefl _ (h ▸ hj))
  exact Finset.disjoint_left.mp (B.disjoint hne) hb hi

private theorem prefix_succ (i : Fin (n + 1)) :
    B.cumulative (i.val + 1) = B.cumulative i.val ∪ B.block i := by
  ext b
  rw [mem_union, B.mem_prefix, B.mem_prefix]
  constructor
  · rintro ⟨j, hj, hb⟩
    rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hj | hj
    · exact Or.inl ⟨j, hj, hb⟩
    · exact Or.inr (Fin.ext hj ▸ hb)
  · rintro (⟨j, hj, hb⟩ | hb)
    · exact ⟨j, hj.trans (Nat.lt_succ_self _), hb⟩
    · exact ⟨i, Nat.lt_succ_self _, hb⟩

private theorem gap (i : Fin (n + 1)) :
    B.cumulative (i.val + 1) \ B.cumulative i.val = B.block i := by
  rw [B.prefix_succ, union_sdiff_cancel_left (B.disjoint_prefix_block i)]

private theorem prefix_step (i : Fin (n + 1)) :
    B.cumulative i.val ⊂ B.cumulative (i.val + 1) := by
  obtain ⟨b, hb⟩ := B.nonempty i
  have hs := B.prefix_mono (Nat.le_succ i.val)
  exact (ssubset_iff_of_subset hs).mpr
    ⟨b, B.mem_prefix.mpr ⟨i, Nat.lt_succ_self _, hb⟩,
      fun h => disjoint_left.mp (B.disjoint_prefix_block i) h hb⟩

private def cut (i : Fin n) : Finset α := B.cumulative (i.val + 1)

private theorem cut_strictMono : StrictMono B.cut := by
  intro i j hij
  have hij' : i.val + 1 ≤ j.val := hij
  exact (B.prefix_mono hij').trans_lt (B.prefix_step j.castSucc)

private def toChain : LastBlock d p a := by
  refine ⟨⟨OrderDual.toDual (univ.image B.cut), ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    refine ⟨?_, ?_, B.prefix_dvd _⟩
    · obtain ⟨b, hb⟩ := B.nonempty (0 : Fin (n + 1))
      exact ⟨b, B.mem_prefix.mpr ⟨0, Nat.zero_lt_succ _, hb⟩⟩
    · have hi : i.val + 1 ≤ n := i.isLt
      exact ((B.prefix_mono hi).trans_lt (B.prefix_step (Fin.last n))).trans_le
        B.prefix_full.le
  · intro c hc e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    obtain ⟨j, _, rfl⟩ := mem_image.mp he
    exact (le_total i j).imp (fun h => B.cut_strictMono.monotone h)
      (fun h => B.cut_strictMono.monotone h)
  · intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    intro h
    have hi : i.val + 1 ≤ n := i.isLt
    exact disjoint_left.mp (B.disjoint_prefix_block (Fin.last n))
      (B.prefix_mono hi h) B.marked

private theorem card_cuts : (cuts B.toChain.val).card = n := by
  change (univ.image B.cut).card = n
  rw [card_image_of_injective _ B.cut_strictMono.injective, card_univ, Fintype.card_fin]

end IndexedBlocks

private theorem cut_card_injective (x : LastBlock d p a) :
    Function.Injective (fun c : cuts x.val => c.val.card) := by
  intro c e h
  apply Subtype.ext
  rcases x.val.property.2 c.val c.property e.val e.property with hce | hec
  · exact eq_of_subset_of_card_le hce h.ge
  · exact (eq_of_subset_of_card_le hec h.le).symm

private noncomputable def sortedCutEquiv (x : LastBlock d p a) :
    Fin (cuts x.val).card ≃ cuts x.val :=
  letI : LinearOrder (cuts x.val) := LinearOrder.lift' (fun c => c.val.card)
    (cut_card_injective x)
  (Fintype.orderIsoFinOfCardEq _ (Fintype.card_coe _)).toEquiv

private theorem sortedCut_card_strictMono (x : LastBlock d p a) :
    StrictMono (fun i => ((sortedCutEquiv x) i).val.card) := by
  let ord : LinearOrder (cuts x.val) := LinearOrder.lift' (fun c => c.val.card)
    (cut_card_injective x)
  let e := @Fintype.orderIsoFinOfCardEq (cuts x.val) ord _ _ (Fintype.card_coe _)
  exact @OrderIso.strictMono _ _ (inferInstance : Preorder (Fin (cuts x.val).card))
    ord.toPreorder e

private theorem sortedCut_strictMono (x : LastBlock d p a) :
    StrictMono (fun i => ((sortedCutEquiv x) i).val) := by
  intro i j hij
  have hcard := sortedCut_card_strictMono x hij
  rcases x.val.property.2 _ ((sortedCutEquiv x) i).property
      _ ((sortedCutEquiv x) j).property with h | h
  · exact lt_of_le_of_ne h (fun he => hcard.ne (congrArg Finset.card he))
  · exact (hcard.not_ge (card_le_card h)).elim

/-- List the nonempty proper cuts in increasing order, with the empty and full endpoints. -/
private noncomputable def chainEndpoint (x : LastBlock d p a) : ℕ → Finset α
  | 0 => ∅
  | k + 1 => if h : k < (cuts x.val).card then ((sortedCutEquiv x) ⟨k, h⟩).val else p

private theorem chainEndpoint_cut (x : LastBlock d p a) (i : Fin (cuts x.val).card) :
    chainEndpoint x (i.val + 1) = ((sortedCutEquiv x) i).val := by
  simp [chainEndpoint, i.isLt]

private theorem chainEndpoint_full (x : LastBlock d p a) {k : ℕ}
    (hk : (cuts x.val).card ≤ k) : chainEndpoint x (k + 1) = p := by
  simp [chainEndpoint, not_lt.mpr hk]

private theorem chainEndpoint_step (ha : a ∈ p) (x : LastBlock d p a) {k : ℕ}
    (hk : k ≤ (cuts x.val).card) : chainEndpoint x k ⊂ chainEndpoint x (k + 1) := by
  cases k with
  | zero =>
    by_cases hn : 0 < (cuts x.val).card
    · rw [show chainEndpoint x 0 = ∅ from rfl, chainEndpoint_cut x ⟨0, hn⟩]
      exact (x.val.property.1 _ ((sortedCutEquiv x) ⟨0, hn⟩).property).1.empty_ssubset
    · rw [show chainEndpoint x 0 = ∅ from rfl, chainEndpoint_full x (by omega)]
      exact (show p.Nonempty from ⟨a, ha⟩).empty_ssubset
  | succ k =>
    have hi : k < (cuts x.val).card := hk
    rw [chainEndpoint_cut x ⟨k, hi⟩]
    by_cases hj : k + 1 < (cuts x.val).card
    · rw [chainEndpoint_cut x ⟨k + 1, hj⟩]
      exact sortedCut_strictMono x (show (⟨k, hi⟩ : Fin (cuts x.val).card) < ⟨k + 1, hj⟩
        from Nat.lt_succ_self k)
    · rw [chainEndpoint_full x (Nat.le_of_not_lt hj)]
      exact (x.val.property.1 _ ((sortedCutEquiv x) ⟨k, hi⟩).property).2.1

private theorem chainEndpoint_mono (ha : a ∈ p) (x : LastBlock d p a) :
    Monotone (chainEndpoint x) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hk : k ≤ (cuts x.val).card
  · exact (chainEndpoint_step ha x hk).le
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [chainEndpoint_full x (by omega : (cuts x.val).card ≤ j),
      chainEndpoint_full x (by omega : (cuts x.val).card ≤ j + 1)]

private theorem chainEndpoint_dvd (hd : d ∣ p.card) (x : LastBlock d p a) (k : ℕ) :
    d ∣ (chainEndpoint x k).card := by
  cases k with
  | zero => simp [chainEndpoint]
  | succ k =>
    by_cases hk : k < (cuts x.val).card
    · rw [chainEndpoint_cut x ⟨k, hk⟩]
      exact (x.val.property.1 _ ((sortedCutEquiv x) ⟨k, hk⟩).property).2.2
    · rwa [chainEndpoint_full x (Nat.le_of_not_lt hk)]

private theorem chainEndpoint_gap_cover (ha : a ∈ p) (x : LastBlock d p a) (k : ℕ)
    (hk : k ≤ (cuts x.val).card + 1) :
    ((univ : Finset (Fin ((cuts x.val).card + 1))).filter (fun i => i.val < k)).biUnion
      (fun i => chainEndpoint x (i.val + 1) \ chainEndpoint x i.val) = chainEndpoint x k := by
  induction k with
  | zero => simp [chainEndpoint]
  | succ k ih =>
    have hi : k < (cuts x.val).card + 1 := hk
    let i : Fin ((cuts x.val).card + 1) := ⟨k, hi⟩
    have hf : (univ.filter fun j : Fin ((cuts x.val).card + 1) => j.val < k + 1) =
        insert i (univ.filter fun j => j.val < k) := by
      ext j
      have he : j = i ↔ j.val = k := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, he]
      omega
    rw [hf, biUnion_insert, ih (by omega)]
    exact sdiff_union_of_subset (chainEndpoint_mono ha x (Nat.le_succ k))

private noncomputable def chainBlocks (ha : a ∈ p) (hd : d ∣ p.card) (x : LastBlock d p a) :
    IndexedBlocks d p a (cuts x.val).card where
  block i := chainEndpoint x (i.val + 1) \ chainEndpoint x i.val
  nonempty i := by
    obtain ⟨b, hb, hn⟩ := (ssubset_iff_of_subset
      (chainEndpoint_mono ha x (Nat.le_succ i.val))).mp (chainEndpoint_step ha x (Nat.le_of_lt_succ i.isLt))
    exact ⟨b, mem_sdiff.mpr ⟨hb, hn⟩⟩
  disjoint := by
    have aux (i j : Fin ((cuts x.val).card + 1)) (hij : i < j) :
        Disjoint (chainEndpoint x (i.val + 1) \ chainEndpoint x i.val)
          (chainEndpoint x (j.val + 1) \ chainEndpoint x j.val) := by
      apply disjoint_left.mpr
      intro b hb hj
      exact (mem_sdiff.mp hj).2 (chainEndpoint_mono ha x hij (mem_sdiff.mp hb).1)
    intro i j hne
    exact (lt_or_gt_of_ne hne).elim (aux i j) (fun h => (aux j i h).symm)
  cover := by
    have h := chainEndpoint_gap_cover ha x ((cuts x.val).card + 1) le_rfl
    rw [filter_true_of_mem (fun i _ => i.isLt), chainEndpoint_full x le_rfl] at h
    exact h
  divisible i := by
    rw [card_sdiff_of_subset (chainEndpoint_mono ha x (Nat.le_succ i.val))]
    exact Nat.dvd_sub (chainEndpoint_dvd hd x _) (chainEndpoint_dvd hd x _)
  marked := by
    rw [Fin.val_last, chainEndpoint_full x le_rfl, mem_sdiff]
    refine ⟨ha, ?_⟩
    generalize he : (cuts x.val).card = k
    cases k with
    | zero => simp [chainEndpoint]
    | succ k =>
      have hi : k < (cuts x.val).card := by omega
      rw [chainEndpoint_cut x ⟨k, hi⟩]
      exact x.property _ ((sortedCutEquiv x) ⟨k, hi⟩).property

private theorem chainBlocks_toChain (ha : a ∈ p) (hd : d ∣ p.card) (x : LastBlock d p a) :
    (chainBlocks ha hd x).toChain = x := by
  apply Subtype.ext
  apply Subtype.ext
  change univ.image (chainBlocks ha hd x).cut = cuts x.val
  have hc (i : Fin (cuts x.val).card) :
      (chainBlocks ha hd x).cut i = ((sortedCutEquiv x) i).val :=
    (chainEndpoint_gap_cover ha x _ (by have := i.isLt; omega)).trans (chainEndpoint_cut x i)
  ext c
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    rw [hc]
    exact ((sortedCutEquiv x) i).property
  · intro h
    obtain ⟨i, hi⟩ := (sortedCutEquiv x).surjective ⟨c, h⟩
    exact mem_image.mpr ⟨i, mem_univ _, (hc i).trans (congrArg Subtype.val hi)⟩

private theorem IndexedBlocks.sigma_ext {m : ℕ}
    {B : IndexedBlocks d p a n} {C : IndexedBlocks d p a m} (h : n = m)
    (hb : ∀ i, B.block i = C.block (Fin.cast (congrArg (· + 1) h) i)) :
    (⟨n, B⟩ : Σ n, IndexedBlocks d p a n) = ⟨m, C⟩ := by
  subst m
  have hb' : B.block = C.block := funext hb
  cases B
  cases C
  cases hb'
  rfl

private theorem indexedToChain_injective :
    Function.Injective (fun z : Σ n, IndexedBlocks d p a n => z.2.toChain) := by
  rintro ⟨n, B⟩ ⟨m, C⟩ (h : B.toChain = C.toChain)
  have hc := congrArg (fun x : LastBlock d p a => (cuts x.val).card) h
  rw [B.card_cuts, C.card_cuts] at hc
  subst m
  have hrange : Set.range B.cut = Set.range C.cut := by
    have h' := congrArg (fun x : LastBlock d p a => cuts x.val) h
    change univ.image B.cut = univ.image C.cut at h'
    simpa only [coe_image, coe_univ, Set.image_univ] using
      congrArg (fun s : Finset (Finset α) => (s : Set (Finset α))) h'
  have hc := (B.cut_strictMono.range_inj_of_wellFoundedLT C.cut_strictMono).mp hrange
  have hprefix (k : ℕ) (hk : k ≤ n + 1) : B.cumulative k = C.cumulative k := by
    cases k with
    | zero => rw [B.prefix_zero, C.prefix_zero]
    | succ k =>
      by_cases hi : k < n
      · exact congrFun hc ⟨k, hi⟩
      · have he : k = n := by omega
        subst k
        rw [B.prefix_full, C.prefix_full]
  apply IndexedBlocks.sigma_ext rfl
  intro i
  change B.block i = C.block i
  rw [← B.gap, ← C.gap, hprefix _ i.isLt, hprefix _ i.isLt.le]

private noncomputable def indexedChainEquiv (ha : a ∈ p) (hd : d ∣ p.card) :
    (Σ n, IndexedBlocks d p a n) ≃ LastBlock d p a :=
  Equiv.ofBijective (fun z => z.2.toChain)
    ⟨indexedToChain_injective, fun x => ⟨⟨_, chainBlocks ha hd x⟩, chainBlocks_toChain ha hd x⟩⟩

/-- Append the marked block to the given order of the other blocks. -/
private def fullBlockOrder (ha : a ∈ p) {q : Divisible d p} (order : Orders q ha) :
    Fin ((q.val.parts.card - 1) + 1) ≃ q.val.parts :=
  finSuccEquivLast.trans ((Equiv.optionCongr order).trans (Equiv.optionSubtypeNe (markedPart q ha)))

private theorem fullBlockOrder_last (ha : a ∈ p) {q : Divisible d p} (order : Orders q ha) :
    fullBlockOrder ha order (Fin.last _) = markedPart q ha := by
  simp only [fullBlockOrder, Equiv.trans_apply, finSuccEquivLast_last]
  rfl

private theorem fullBlockOrder_castSucc (ha : a ∈ p) {q : Divisible d p}
    (order : Orders q ha) (i : Fin (q.val.parts.card - 1)) :
    fullBlockOrder ha order i.castSucc = (Equiv.toFun order i).val := by
  simp only [fullBlockOrder, Equiv.trans_apply, finSuccEquivLast_castSucc]
  rfl

private def ordersBlocks (ha : a ∈ p) (q : Divisible d p) (order : Orders q ha) :
    IndexedBlocks d p a (q.val.parts.card - 1) where
  block i := (fullBlockOrder ha order i).val
  nonempty i := q.val.nonempty_of_mem_parts (fullBlockOrder ha order i).property
  disjoint := by
    intro i j hne
    exact q.val.disjoint (fullBlockOrder ha order i).property (fullBlockOrder ha order j).property
      (fun h => hne ((fullBlockOrder ha order).injective (Subtype.ext h)))
  cover := by
    refine Eq.trans ?_ q.val.biUnion_parts
    ext b
    simp only [mem_biUnion, mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨i, hb⟩
      exact ⟨_, (fullBlockOrder ha order i).property, hb⟩
    · rintro ⟨c, hc, hb⟩
      obtain ⟨i, hi⟩ := (fullBlockOrder ha order).surjective ⟨c, hc⟩
      exact ⟨i, hi.symm ▸ hb⟩
  divisible i := q.property _ (fullBlockOrder ha order i).property
  marked := by
    rw [fullBlockOrder_last]
    exact q.val.mem_part_self.mpr ha

private theorem ordersBlocks_parts (ha : a ∈ p) (q : Divisible d p) (order : Orders q ha) :
    univ.image (ordersBlocks ha q order).block = q.val.parts := by
  ext c
  constructor
  · intro hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact (fullBlockOrder ha order i).property
  · intro hc
    obtain ⟨i, hi⟩ := (fullBlockOrder ha order).surjective ⟨c, hc⟩
    exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩

private def ordersToIndexed (ha : a ∈ p) (z : Σ q : Divisible d p, Orders q ha) :
    Σ n, IndexedBlocks d p a n :=
  ⟨z.1.val.parts.card - 1, ordersBlocks ha z.1 z.2⟩

private theorem ordersToIndexed_injective (ha : a ∈ p) :
    Function.Injective (ordersToIndexed (d := d) ha) := by
  rintro ⟨q, o⟩ ⟨r, t⟩ h
  have hp := congrArg (fun z : Σ n, IndexedBlocks d p a n => univ.image z.2.block) h
  change univ.image (ordersBlocks ha q o).block = univ.image (ordersBlocks ha r t).block at hp
  rw [ordersBlocks_parts, ordersBlocks_parts] at hp
  have he : q = r := Subtype.ext (Finpartition.ext hp)
  subst r
  have hb : (ordersBlocks ha q o).block = (ordersBlocks ha q t).block := by
    exact congrArg IndexedBlocks.block (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have ho : o = t := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    apply Subtype.ext
    have h' := congrFun hb i.castSucc
    change (fullBlockOrder ha o i.castSucc).val = (fullBlockOrder ha t i.castSucc).val at h'
    rwa [fullBlockOrder_castSucc, fullBlockOrder_castSucc] at h'
  subst t
  rfl

private def IndexedBlocks.partition (B : IndexedBlocks d p a n) : Divisible d p :=
  ⟨{ parts := univ.image B.block
     supIndep := by
       apply Set.PairwiseDisjoint.supIndep
       intro b hb c hc hne
       obtain ⟨i, _, rfl⟩ := mem_image.mp hb
       obtain ⟨j, _, rfl⟩ := mem_image.mp hc
       exact B.disjoint (fun he => hne (congrArg B.block he))
     sup_parts := by
       rw [sup_eq_biUnion]
       ext b
       simp only [mem_biUnion, mem_image, mem_univ, true_and, id_eq]
       constructor
       · rintro ⟨c, ⟨i, rfl⟩, hb⟩
         exact B.subset i hb
       · intro hb
         have hb' : b ∈ univ.biUnion B.block := B.cover.symm ▸ hb
         obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb'
         exact ⟨_, ⟨i, rfl⟩, hi⟩
     bot_notMem := by
       intro h
       obtain ⟨i, _, hi⟩ := mem_image.mp h
       exact (B.nonempty i).ne_empty hi },
    by
      intro c hc
      obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      exact B.divisible i⟩

private theorem IndexedBlocks.partition_card (B : IndexedBlocks d p a n) :
    B.partition.val.parts.card - 1 = n := by
  change (univ.image B.block).card - 1 = n
  rw [card_image_of_injective _ B.injective, card_univ, Fintype.card_fin, Nat.add_sub_cancel]

private def IndexedBlocks.partAt (B : IndexedBlocks d p a n) (i : Fin (n + 1)) :
    B.partition.val.parts :=
  ⟨B.block i, mem_image_of_mem _ (mem_univ _)⟩

private theorem IndexedBlocks.partAt_marked (B : IndexedBlocks d p a n) (ha : a ∈ p) :
    B.partAt (Fin.last n) = markedPart B.partition ha := by
  apply Subtype.ext
  exact (B.partition.val.part_eq_of_mem (B.partAt (Fin.last n)).property B.marked).symm

private noncomputable def IndexedBlocks.toOrder (B : IndexedBlocks d p a n) (ha : a ∈ p) :
    Orders B.partition ha := by
  let f (i : Fin (B.partition.val.parts.card - 1)) :
      {b : B.partition.val.parts // b ≠ markedPart B.partition ha} :=
    ⟨B.partAt (Fin.cast B.partition_card i).castSucc, by
      intro h
      rw [← B.partAt_marked ha] at h
      have he := B.injective (congrArg Subtype.val h)
      exact Fin.castSucc_ne_last _ he⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    have he : (Fin.cast B.partition_card i).castSucc = (Fin.cast B.partition_card j).castSucc :=
      B.injective (congrArg (fun b : {b : B.partition.val.parts // b ≠ markedPart B.partition ha} =>
        b.val.val) h)
    exact Fin.ext (congrArg (fun i : Fin (n + 1) => i.val) he)
  · rintro ⟨⟨c, hc⟩, hne⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp hc
    have hin : (i : ℕ) < n := by
      by_contra h
      have he : B.partAt i = (⟨c, hc⟩ : B.partition.val.parts) := Subtype.ext hi
      rw [Fin.eq_last_of_not_lt h, B.partAt_marked ha] at he
      exact hne he.symm
    let j : Fin n := ⟨i.val, hin⟩
    refine ⟨Fin.cast B.partition_card.symm j, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change B.block (Fin.cast B.partition_card (Fin.cast B.partition_card.symm j)).castSucc = c
    exact (congrArg B.block (show _ = i from Fin.ext rfl)).trans hi

private theorem ordersToIndexed_surjective (ha : a ∈ p) :
    Function.Surjective (ordersToIndexed (d := d) ha) := by
  rintro ⟨n, B⟩
  refine ⟨⟨B.partition, B.toOrder ha⟩, IndexedBlocks.sigma_ext B.partition_card ?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have he : Fin.cast (congrArg (· + 1) B.partition_card)
        (Fin.last (B.partition.val.parts.card - 1)) = Fin.last n := Fin.ext B.partition_card
    rw [he]
    change (fullBlockOrder ha (B.toOrder ha) (Fin.last _)).val = B.block (Fin.last n)
    rw [fullBlockOrder_last, ← B.partAt_marked ha]
    rfl
  · have he : Fin.cast (congrArg (· + 1) B.partition_card) j.castSucc =
        (Fin.cast B.partition_card j).castSucc := Fin.ext rfl
    rw [he]
    change (fullBlockOrder ha (B.toOrder ha) j.castSucc).val =
      B.block (Fin.cast B.partition_card j).castSucc
    rw [fullBlockOrder_castSucc]
    rfl

private noncomputable def ordersChainEquiv (ha : a ∈ p) (hd : d ∣ p.card) :
    (Σ q : Divisible d p, Orders q ha) ≃ LastBlock d p a :=
  (Equiv.ofBijective (ordersToIndexed ha)
    ⟨ordersToIndexed_injective ha, ordersToIndexed_surjective ha⟩).trans
    (indexedChainEquiv ha hd)

/-- The proper cuts and the unordered partition with its marked-last block order
are mutually recoverable. There is one cut for each unmarked block. -/
noncomputable def prefixEncoding (ha : a ∈ p) (hd : d ∣ p.card) : PrefixEncoding d ha := by
  let e := ordersChainEquiv ha hd
  refine ⟨e.symm, ?_⟩
  intro x
  have h := (ordersToIndexed ha (e.symm x)).2.card_cuts
  change (cuts (e (e.symm x)).val).card = (e.symm x).1.val.parts.card - 1 at h
  rwa [e.apply_symm_apply] at h

/-- The encoding on every actual left carrier in the distinguished-label split. -/
noncomputable def prefixEncodingForLeftCarrier (t : LeftCarrier d p a) :
    PrefixEncoding d t.property.1 :=
  prefixEncoding t.property.1 t.property.2.2

end SaganMobius.CutChain
