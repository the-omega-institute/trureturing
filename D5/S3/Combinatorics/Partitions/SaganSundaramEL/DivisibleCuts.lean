/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramEL/DivisibleCuts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/SaganSundaramEL/DivisibleCuts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Divisibility selects exactly the cumulative cuts of divisible ordered partitions. -/
import D5.S3.Combinatorics.Geometry.Permutohedra.RossiGreedyIntervals
import D5.S3.Combinatorics.Partitions.SaganSundaramUpperIntervals

/-! Sagan–Sundaram's divisible ordered partitions as rank-selected Rossi cut chains. -/
namespace Rossi.SaganDivisible

open Finset CutLocality D5.S3.Combinatorics.Graph.PrefixHamming

variable {n d : ℕ}

/-- A proper cut chain is divisible when the ground size and each cut size
are divisible by the chosen block divisor. -/
def CutDivisible (d : ℕ) (x : CutChain n) : Prop :=
  d ∣ n ∧ ∀ c ∈ x.cuts, d ∣ c.card

/-- The paper's block-size predicate on Rossi's surjective block maps. -/
def BlockDivisible (d : ℕ) (p : OrderedPartition n) : Prop :=
  ∀ i : Fin (p.separators + 1), d ∣ (univ.filter fun a => p.blockOf a = i).card

private def cumulative (p : OrderedPartition n) (k : ℕ) : Finset (Fin n) :=
  univ.filter fun a => (p.blockOf a).val < k

private theorem prefix_zero (p : OrderedPartition n) : cumulative p 0 = ∅ := by
  ext a
  simp [cumulative]

private theorem prefix_end (p : OrderedPartition n) : cumulative p (p.separators + 1) = univ := by
  ext a
  have h := (p.blockOf a).isLt
  simp [cumulative]
  omega

private theorem prefix_cut (p : OrderedPartition n) (i : Fin p.separators) :
    cumulative p (i.val + 1) = p.cut i := by
  ext a
  simp [cumulative, OrderedPartition.cut]

private theorem prefix_succ_card (p : OrderedPartition n)
    (i : Fin (p.separators + 1)) :
    (cumulative p (i.val + 1)).card =
      (cumulative p i.val).card + (univ.filter fun a => p.blockOf a = i).card := by
  have he : cumulative p (i.val + 1) =
      cumulative p i.val ∪ (univ.filter fun a => p.blockOf a = i) := by
    ext a
    simp only [cumulative, mem_filter, mem_univ, true_and, mem_union]
    rw [← Fin.val_inj]
    omega
  rw [he, card_union_of_disjoint]
  refine disjoint_left.mpr ?_
  intro a ha hb
  simp only [cumulative, mem_filter, mem_univ, true_and] at ha hb
  rw [hb] at ha
  exact (Nat.lt_irrefl _) ha

private theorem prefix_dvd_of_blocks (p : OrderedPartition n) (h : BlockDivisible d p)
    (k : ℕ) (hk : k ≤ p.separators + 1) : d ∣ (cumulative p k).card := by
  induction k with
  | zero => simp [prefix_zero]
  | succ k ih =>
    let i : Fin (p.separators + 1) := ⟨k, by omega⟩
    have he := prefix_succ_card p i
    change (cumulative p (k + 1)).card =
      (cumulative p k).card + (univ.filter fun a => p.blockOf a = i).card at he
    rw [he]
    exact dvd_add (ih (by omega)) (h i)

private theorem prefix_dvd_of_cuts (p : OrderedPartition n) (h : CutDivisible d p.toCuts)
    (k : ℕ) (hk : k ≤ p.separators + 1) : d ∣ (cumulative p k).card := by
  by_cases h0 : k = 0
  · simp [h0, prefix_zero]
  by_cases he : k = p.separators + 1
  · simpa [he, prefix_end] using h.1
  let i : Fin p.separators := ⟨k - 1, by omega⟩
  have hi : i.val + 1 = k := by dsimp [i]; omega
  rw [← hi, prefix_cut]
  exact h.2 (p.cut i) (mem_image_of_mem _ (mem_univ i))

theorem blockDivisible_iff_cutDivisible (p : OrderedPartition n) :
    BlockDivisible d p ↔ CutDivisible d p.toCuts := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [prefix_end] using prefix_dvd_of_blocks p h (p.separators + 1) le_rfl
    · intro c hc
      obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      rw [← prefix_cut]
      exact prefix_dvd_of_blocks p h _ (by have := i.isLt; omega)
  · intro h i
    have h1 := prefix_dvd_of_cuts p h i.val (by have := i.isLt; omega)
    have h2 := prefix_dvd_of_cuts p h (i.val + 1) (by have := i.isLt; omega)
    rw [prefix_succ_card] at h2
    simpa using Nat.dvd_sub h2 h1

/-- The positive ground-size predicate implements the paper's empty-ground
convention, in which only the adjoined bottom remains. -/
abbrev DivisibleChain (d n : ℕ) := {x : CutChain n // 0 < n ∧ CutDivisible d x}

abbrev DivisibleFace (d n : ℕ) := WithBot (DivisibleChain d n)

abbrev DivisiblePartition (d n : ℕ) := {p : OrderedPartition n // BlockDivisible d p}

private theorem partition_ground_pos (p : OrderedPartition n) : 0 < n := by
  obtain ⟨a, _⟩ := p.onto 0
  exact Nat.zero_lt_of_lt a.isLt

noncomputable def divisiblePartitionsEquiv : DivisiblePartition d n ≃ DivisibleChain d n where
  toFun p := ⟨p.val.toCuts, partition_ground_pos p.val,
    (blockDivisible_iff_cutDivisible p.val).mp p.property⟩
  invFun x := ⟨(orderedPartitionsEquiv x.property.1).symm x.val,
    (blockDivisible_iff_cutDivisible _).mpr (by
      change CutDivisible d ((orderedPartitionsEquiv x.property.1)
        ((orderedPartitionsEquiv x.property.1).symm x.val))
      rw [Equiv.apply_symm_apply]
      exact x.property.2)⟩
  left_inv p := by
    apply Subtype.ext
    exact (orderedPartitionsEquiv (partition_ground_pos p.val)).symm_apply_apply p.val
  right_inv x := by
    apply Subtype.ext
    exact (orderedPartitionsEquiv x.property.1).apply_symm_apply x.val

theorem order_iff_mergesAdjacent (p q : DivisiblePartition d n) :
    divisiblePartitionsEquiv p ≤ divisiblePartitionsEquiv q ↔
      MergesAdjacent p.val q.val := (mergesAdjacent_iff _ _).symm

def forget : DivisibleFace d n → Face n
  | none => ⊥
  | some x => ↑x.val

@[simp] private theorem forget_bot : forget (⊥ : DivisibleFace d n) = ⊥ := rfl

@[simp] private theorem forget_coe (x : DivisibleChain d n) :
    forget (x : DivisibleFace d n) = (x.val : Face n) := rfl

theorem forget_le_iff {x y : DivisibleFace d n} : forget x ≤ forget y ↔ x ≤ y := by
  cases x using WithBot.recBotCoe <;> cases y using WithBot.recBotCoe <;>
    simp [WithBot.coe_le_coe]

private theorem forget_injective : Function.Injective (forget (d := d) (n := n)) :=
  fun _ _ h => le_antisymm (forget_le_iff.mp h.le) (forget_le_iff.mp h.ge)

private theorem forget_lt_iff {x y : DivisibleFace d n} : forget x < forget y ↔ x < y := by
  simp [lt_iff_le_not_ge, forget_le_iff]

theorem cutDivisible_of_le {x y : CutChain n} (h : x ≤ y) (hx : CutDivisible d x) :
    CutDivisible d y :=
  ⟨hx.1, fun c hc => hx.2 c (h hc)⟩

/-- Every original face above a nonbottom retained face is itself retained. -/
private theorem above_nonbottom_retained (x : DivisibleChain d n) {y : Face n}
    (h : (x.val : Face n) ≤ y) : ∃ z : DivisibleChain d n, (z.val : Face n) = y := by
  cases y using WithBot.recBotCoe
  · exact (WithBot.coe_ne_bot (le_bot_iff.mp h)).elim
  rename_i y
  exact ⟨⟨y, x.property.1, cutDivisible_of_le (WithBot.coe_le_coe.mp h) x.property.2⟩, rfl⟩

theorem cover_iff_native (x y : DivisibleChain d n) :
    (x : DivisibleFace d n) ⋖ (y : DivisibleFace d n) ↔
      (x.val : Face n) ⋖ (y.val : Face n) := by
  rw [covBy_iff_lt_and_eq_or_eq, covBy_iff_lt_and_eq_or_eq]
  constructor
  · rintro ⟨hlt, h⟩
    refine ⟨forget_lt_iff.mpr hlt, ?_⟩
    intro z hxz hzy
    obtain ⟨w, rfl⟩ := above_nonbottom_retained x hxz
    exact (h (w : DivisibleFace d n) (forget_le_iff.mp hxz) (forget_le_iff.mp hzy)).imp
      (congrArg forget) (congrArg forget)
  · rintro ⟨hlt, h⟩
    refine ⟨forget_lt_iff.mp hlt, ?_⟩
    intro z hxz hzy
    exact (h (forget z) (forget_le_iff.mpr hxz) (forget_le_iff.mpr hzy)).imp
      (fun he => forget_injective he) (fun he => forget_injective he)

/-- Deletion preserves the rank restriction. -/
private def delete (x : DivisibleChain d n) (c : Finset (Fin n)) : DivisibleChain d n :=
  ⟨deleteCut x.val c, x.property.1, x.property.2.1,
    fun a ha => x.property.2.2 a (mem_erase.mp ha).2⟩

/-- Restrict a permutation flag to cuts of divisible size. -/
def divisibleFlag (d : ℕ) (p : Equiv.Perm (Fin n)) : CutChain n where
  cuts := (flag p).cuts.filter fun c => d ∣ c.card
  proper c hc := (flag p).proper c (mem_filter.mp hc).1
  comparable c hc e he := (flag p).comparable c (mem_filter.mp hc).1 e (mem_filter.mp he).1

theorem divisibleFlag_divisible (hn : d ∣ n) (p : Equiv.Perm (Fin n)) :
    CutDivisible d (divisibleFlag d p) :=
  ⟨hn, fun _ hc => (mem_filter.mp hc).2⟩

/-- All admissible proper ranks occur. Comparability makes the cut at each
rank unique. -/
private def FullRanks (d : ℕ) (x : CutChain n) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → d ∣ k → ∃ c ∈ x.cuts, c.card = k

theorem divisibleFlag_fullRanks (p : Equiv.Perm (Fin n)) :
    FullRanks d (divisibleFlag d p) := by
  intro k hk hkn hdiv
  let r : Rank n := ⟨⟨k, hkn⟩, hk⟩
  refine ⟨prefixSet p k, mem_filter.mpr ⟨prefix_mem_flag p r, ?_⟩, prefix_card p hkn⟩
  rwa [prefix_card p hkn]

private theorem exists_divisibleFlag_extension (x : DivisibleChain d n) :
    ∃ p : Equiv.Perm (Fin n), x.val.cuts ⊆ (divisibleFlag d p).cuts := by
  obtain ⟨p, hp⟩ := exists_flag_extension x.val
  exact ⟨p, fun c hc => mem_filter.mpr ⟨hp hc, x.property.2.2 c hc⟩⟩

theorem isAtom_iff_fullRanks (x : DivisibleChain d n) :
    IsAtom (x : DivisibleFace d n) ↔ FullRanks d x.val := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_divisibleFlag_extension x
    let y : DivisibleChain d n := ⟨divisibleFlag d p, x.property.1,
      divisibleFlag_divisible x.property.2.1 p⟩
    have hy : (y : DivisibleFace d n) ≤ (x : DivisibleFace d n) :=
      WithBot.coe_le_coe.mpr hp
    have he : (y : DivisibleFace d n) = (x : DivisibleFace d n) :=
      (h.le_iff.mp hy).resolve_left WithBot.coe_ne_bot
    have hxy : y.val = x.val := congrArg Subtype.val (WithBot.coe_injective he)
    exact hxy ▸ divisibleFlag_fullRanks p
  · intro h
    refine ⟨WithBot.coe_ne_bot, ?_⟩
    intro y hy
    cases y using WithBot.recBotCoe
    · rfl
    rename_i y
    have hle : y ≤ x := WithBot.coe_le_coe.mp hy.le
    have hsub : x.val.cuts ⊆ y.val.cuts := hle
    have hrev : y.val.cuts ⊆ x.val.cuts := by
      intro c hc
      obtain ⟨k, hk, he⟩ := h c.card (y.val.proper c hc).1 (y.val.proper c hc).2
        (y.property.2.2 c hc)
      have hck := y.val.eq_of_card_eq (hsub hk) hc he
      exact hck ▸ hk
    have hxy : x = y := Subtype.ext (CutChain.ext_cuts (Subset.antisymm hsub hrev))
    exact (hy.ne (congrArg (fun z : DivisibleChain d n => (z : DivisibleFace d n))
      hxy.symm)).elim

/-- Divisible adjacent merges are inherited unchanged from Rossi. -/
def merge (p : DivisiblePartition d n) (i : Fin p.val.separators) :
    DivisiblePartition d n :=
  ⟨mergeAt p.val i, (blockDivisible_iff_cutDivisible _).mpr (by
    rw [mergeAt_toCuts]
    exact (delete (divisiblePartitionsEquiv p) (p.val.cut i)).property.2)⟩

theorem restricted_cover_iff_merge (p q : DivisiblePartition d n) :
    (divisiblePartitionsEquiv p : DivisibleFace d n) ⋖
      (divisiblePartitionsEquiv q : DivisibleFace d n) ↔
      ∃! i : Fin p.val.separators, q = merge p i := by
  rw [cover_iff_native]
  change (p.val.toCuts : Face n) ⋖ (q.val.toCuts : Face n) ↔ _
  rw [cover_iff_existsUnique_mergeAt]
  exact existsUnique_congr (fun i =>
    ⟨fun h => divisiblePartitionsEquiv.injective (Subtype.ext h),
      fun h => congrArg (fun t : DivisiblePartition d n => t.val.toCuts) h⟩)

theorem availableRank_iff_restricted (p q : DivisiblePartition d n)
    (h : divisiblePartitionsEquiv p ≤ divisiblePartitionsEquiv q)
    (i : Fin p.val.separators) :
    cutRank p.val i ∈ GreedyIntervals.available p.val q.val ↔
      (divisiblePartitionsEquiv p : DivisibleFace d n) ⋖
        (divisiblePartitionsEquiv (merge p i) : DivisibleFace d n) ∧
      divisiblePartitionsEquiv (merge p i) ≤ divisiblePartitionsEquiv q := by
  have hpq := (order_iff_mergesAdjacent p q).mp h
  rw [cover_iff_native, order_iff_mergesAdjacent]
  exact (availableRank_iff hpq i).trans
    ⟨fun h => ⟨by
      change (p.val.toCuts : Face n) ⋖ ((mergeAt p.val i).toCuts : Face n)
      rw [mergeAt_toCuts]
      exact cover_deleteCut _ (mem_image_of_mem _ (mem_univ i)), h⟩, And.right⟩


private theorem cumulative_mono (p : OrderedPartition n) :
    Monotone (cumulative p) := by
  intro a b hab c hc
  simp only [cumulative, mem_filter, mem_univ, true_and] at hc ⊢
  exact hc.trans_le hab

private theorem block_card_pos (p : OrderedPartition n) (i : Fin (p.separators + 1)) :
    0 < (univ.filter fun a => p.blockOf a = i).card := by
  obtain ⟨a, ha⟩ := p.onto i
  exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩

/-- Exact atomic block-size criterion from Lemma 2.1(b). -/
private theorem fullRanks_iff_blockCard_eq (hd : 0 < d) (p : DivisiblePartition d n) :
    FullRanks d p.val.toCuts ↔
      ∀ i : Fin (p.val.separators + 1),
        (univ.filter fun a => p.val.blockOf a = i).card = d := by
  constructor
  · intro h i
    let B := univ.filter fun a => p.val.blockOf a = i
    change B.card = d
    have hp := block_card_pos p.val i
    have hdiv : d ∣ B.card := p.property i
    obtain ⟨q, hq⟩ := hdiv
    have hqpos : 0 < q := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at hq
      exact (Nat.ne_of_gt hp) hq
    by_contra hne
    have hqgt : 1 < q := by
      by_contra! hle
      have he : q = 1 := by omega
      exact hne (by simpa [he] using hq)
    have hgt : d < B.card := by
      rw [hq]
      simpa using (Nat.mul_lt_mul_of_pos_left hqgt hd)
    let k := (cumulative p.val i.val).card + d
    have hl : (cumulative p.val i.val).card < k := by dsimp [k]; omega
    have hr : k < (cumulative p.val (i.val + 1)).card := by
      rw [prefix_succ_card]
      exact Nat.add_lt_add_left hgt _
    have hn : (cumulative p.val (i.val + 1)).card ≤ n := by
      simpa using (cumulative p.val (i.val + 1)).card_le_univ
    have hdivk : d ∣ k := dvd_add
      (prefix_dvd_of_blocks p.val p.property i.val (by have := i.isLt; omega)) (dvd_refl d)
    obtain ⟨c, hc, he⟩ := h k (by omega) (by omega) hdivk
    obtain ⟨j, _, rfl⟩ := mem_image.mp hc
    rw [← prefix_cut] at he
    by_cases hj : j.val + 1 ≤ i.val
    · have hle := card_le_card (cumulative_mono p.val hj)
      omega
    · have hle := card_le_card (cumulative_mono p.val (show i.val + 1 ≤ j.val + 1 by omega))
      omega
  · intro h
    have hformula (k : ℕ) (hk : k ≤ p.val.separators + 1) :
        (cumulative p.val k).card = d * k := by
      induction k with
      | zero => simp [prefix_zero]
      | succ k ih =>
        let i : Fin (p.val.separators + 1) := ⟨k, by omega⟩
        have he := prefix_succ_card p.val i
        rw [h i] at he
        change (cumulative p.val (k + 1)).card = (cumulative p.val k).card + d at he
        rw [he, ih (by omega), Nat.mul_succ]
    have hn : n = d * (p.val.separators + 1) := by
      simpa [prefix_end] using hformula _ le_rfl
    intro k hk hkn hdiv
    obtain ⟨j, rfl⟩ := hdiv
    have hj : 0 < j := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hk
    have hjlt : j < p.val.separators + 1 := Nat.lt_of_mul_lt_mul_left (hn ▸ hkn)
    let i : Fin p.val.separators := ⟨j - 1, by omega⟩
    refine ⟨p.val.cut i, mem_image_of_mem _ (mem_univ i), ?_⟩
    rw [← prefix_cut, hformula _ (by have := i.isLt; omega)]
    congr 1
    dsimp [i]
    omega

theorem isAtom_iff_blockCard_eq (hd : 0 < d) (p : DivisiblePartition d n) :
    IsAtom (divisiblePartitionsEquiv p : DivisibleFace d n) ↔
      ∀ i : Fin (p.val.separators + 1),
        (univ.filter fun a => p.val.blockOf a = i).card = d :=
  (isAtom_iff_fullRanks (divisiblePartitionsEquiv p)).trans (fullRanks_iff_blockCard_eq hd p)

theorem empty_ground_only_bottom (x : DivisibleFace d 0) : x = ⊥ := by
  cases x using WithBot.recBotCoe
  · rfl
  rename_i x
  exact (Nat.not_lt_zero _ x.property.1).elim

theorem forget_range_iff (y : Face n) :
    (∃ x : DivisibleFace d n, forget x = y) ↔
      y = ⊥ ∨ ∃ z : CutChain n, y = (z : Face n) ∧ 0 < n ∧ CutDivisible d z := by
  constructor
  · rintro ⟨x, rfl⟩
    cases x using WithBot.recBotCoe
    · exact Or.inl rfl
    rename_i x
    exact Or.inr ⟨x.val, rfl, x.property⟩
  · rintro (rfl | ⟨z, rfl, hz⟩)
    · exact ⟨⊥, rfl⟩
    · exact ⟨(⟨z, hz⟩ : DivisibleChain d n), rfl⟩

/-- The positive-size face model uses the existing Möbius cut order with a fresh bottom. -/
def mobiusOrderIso (hdn : d ∣ n) (hn : 0 < n) :
    DivisibleFace d n ≃o WithBot (SaganMobius.CutChain d (univ : Finset (Fin n))) := by
  let e : DivisibleChain d n ≃o SaganMobius.CutChain d (univ : Finset (Fin n)) :=
    { toFun := fun x => ⟨OrderDual.toDual x.val.cuts,
        fun c hc => ⟨card_pos.mp (x.val.proper c hc).1,
          Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun eq => by
            have h := (x.val.proper c hc).2
            simp [eq] at h⟩, x.property.2.2 c hc⟩,
        x.val.comparable⟩
      invFun := fun x => ⟨
        { cuts := OrderDual.ofDual x.val
          proper := fun c hc => ⟨card_pos.mpr (x.property.1 c hc).1, by
            simpa using card_lt_card (x.property.1 c hc).2.1⟩
          comparable := x.property.2 }, hn, hdn, fun c hc => (x.property.1 c hc).2.2⟩
      left_inv := fun x => Subtype.ext (CutChain.ext_cuts rfl)
      right_inv := fun x => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  exact e.withBotCongr

end Rossi.SaganDivisible
