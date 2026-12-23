/- GID: D5/S3/Combinatorics/Partitions/OddBlocks/FiberBijection
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/OddBlocks/FiberBijection
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Two-label deletion gives the bit-decorated odd-block bijection. -/

import D5.S3.Combinatorics.Partitions.OddBlocks.LastTwoDeletion

/-! # Two-label deletion gives the bit-decorated odd-block bijection

Ehrenborg, Happ, Hedmark and Hettle, *Box polynomials and the excedance
matrix*, Questions 9.4 and 9.5, https://arxiv.org/abs/1708.09804v1.
Labels start at zero in Lean. Adding one recovers the paper's labels.
-/

namespace D5.S3.Combinatorics.Partitions.OddBlocks.Fibers

open Finset
open scoped BigOperators

private def fiberEquiv {A T : Type} {m : ℕ} (e : A ≃ T × (Fin m → Bool)) (P : T) :
    {Q : A // (e Q).1 = P} ≃ (Fin m → Bool) where
  toFun Q := (e Q.val).2
  invFun b := ⟨e.symm (P, b), by simp⟩
  left_inv Q := by
    apply Subtype.ext
    have h : (P, (e Q.val).2) = e Q.val := Prod.ext Q.property.symm rfl
    exact (congrArg e.symm h).trans (e.symm_apply_apply Q.val)
  right_inv b := by simp


private def minimaEmbedding {s : Finset ℕ} (P : Blocks s) : P.parts ↪ ℕ :=
  ⟨fun A => A.val.min' (P.nonempty_of_mem_parts A.property),
    fun A B h => Subtype.ext (min_injective P A.property B.property h)⟩

def minima {s : Finset ℕ} (P : Blocks s) : Finset ℕ :=
  P.parts.attach.map (minimaEmbedding P)

private theorem mem_minima {s : Finset ℕ} (P : Blocks s) (a : ℕ) :
    a ∈ minima P ↔ ∃ A : P.parts, minimaEmbedding P A = a := by
  simp [minima]

private theorem minima_card {s : Finset ℕ} (P : Blocks s) : (minima P).card = P.parts.card := by
  simp [minima]

private theorem minima_index {s : Finset ℕ} (P : Blocks s) (a : ℕ) :
    ((minima P).filter (· < a)).card = blockIndex P a := by
  let f : (P.parts.filter fun B => (B.filter (· < a)).Nonempty) ↪ ℕ :=
    ⟨fun B => minimaEmbedding P ⟨B, (mem_filter.mp B.property).1⟩,
      fun B C h => Subtype.ext
        (congrArg (fun A : P.parts => A.val) ((minimaEmbedding P).injective h))⟩
  have he : ((P.parts.filter fun B => (B.filter (· < a)).Nonempty).attach.map f) =
      (minima P).filter (· < a) := by
    ext x
    constructor
    · intro h
      obtain ⟨B, _, rfl⟩ := mem_map.mp h
      have hB := mem_filter.mp B.property
      exact mem_filter.mpr ⟨(mem_minima P _).mpr ⟨⟨B, hB.1⟩, rfl⟩,
        (beforeMin_iff (P.nonempty_of_mem_parts hB.1) a).mp hB.2⟩
    · intro h
      obtain ⟨hx, hxa⟩ := mem_filter.mp h
      obtain ⟨B, rfl⟩ := (mem_minima P _).mp hx
      have hB : B.val ∈ P.parts.filter (fun B => (B.filter (· < a)).Nonempty) :=
        mem_filter.mpr ⟨B.property, (beforeMin_iff
          (P.nonempty_of_mem_parts B.property) a).mpr hxa⟩
      exact mem_map.mpr ⟨⟨B.val, hB⟩, mem_attach _ _, rfl⟩
  rw [← he]
  simp [blockIndex]

private def RecordParity (R : Finset ℕ) : Prop :=
  ∀ a ∈ R, a % 2 = (R.filter (· < a)).card % 2

private def RecordTail (n : ℕ) (R : Finset ℕ) : Prop :=
  ∀ a ∈ R, (∀ b ∈ R, b ≤ a) → (n - 1 - a) % 2 = 0

private theorem recordParity_iff {s : Finset ℕ} (P : Blocks s) :
    RecordParity (minima P) ↔ MinimumParity P := by
  constructor
  · intro h A hA
    have hm : minimaEmbedding P ⟨A, hA⟩ ∈ minima P := (mem_minima P _).mpr ⟨_, rfl⟩
    have hp := h _ hm
    rw [minima_index] at hp
    exact hp
  · intro h a ha
    obtain ⟨A, rfl⟩ := (mem_minima P _).mp ha
    rw [minima_index]
    exact h A.val A.property

private theorem recordTail_iff {n : ℕ} (P : Blocks (range n)) :
    RecordTail n (minima P) ↔ EvenTail P := by
  constructor
  · intro h A hA hmax
    refine h _ ((mem_minima P _).mpr ⟨⟨A, hA⟩, rfl⟩) ?_
    intro b hb
    obtain ⟨B, rfl⟩ := (mem_minima P _).mp hb
    exact hmax B.val B.property
  · intro h a ha hmax
    obtain ⟨A, rfl⟩ := (mem_minima P _).mp ha
    exact h A.val A.property (fun B hB => hmax _ ((mem_minima P _).mpr ⟨⟨B, hB⟩, rfl⟩))

/-- A word whose letters are the labels of their first occurrence. Each
position points to a record at or before that position. -/
structure RecordWord (n r : ℕ) where
  records : Finset ℕ
  bounded : records ⊆ range n
  count : records.card = r
  owner : Fin n → ℕ
  owner_record : ∀ i, owner i ∈ records
  owner_le : ∀ i, owner i ≤ i.val
  record_self : ∀ i, i.val ∈ records → owner i = i.val
  parity : RecordParity records
  tail : RecordTail n records

private theorem word_ext {n r : ℕ} {X Y : RecordWord n r}
    (hR : X.records = Y.records) (hf : X.owner = Y.owner) : X = Y := by
  cases X
  cases Y
  cases hR
  cases hf
  rfl

private def wordOfTarget {m r : ℕ} (P : Target m r) : RecordWord (m + r) r where
  records := minima P.val.val
  bounded a ha := by
    obtain ⟨A, rfl⟩ := (mem_minima P.val.val _).mp ha
    exact P.val.val.subset A.property
      (min'_mem A.val (P.val.val.nonempty_of_mem_parts A.property))
  count := (minima_card _).trans P.val.property.1
  owner i :=
    let A := P.val.val.part i.val
    A.min' (P.val.val.part_nonempty.mpr (mem_range.mpr i.isLt))
  owner_record i := by
    let h := P.val.val.part_mem.mpr (mem_range.mpr i.isLt)
    exact (mem_minima P.val.val _).mpr ⟨⟨_, h⟩, rfl⟩
  owner_le i := min'_le _ _ (P.val.val.mem_part (mem_range.mpr i.isLt))
  record_self i hi := by
    obtain ⟨A, ha⟩ := (mem_minima P.val.val _).mp hi
    have he : P.val.val.part i.val = A.val := by
      apply P.val.val.part_eq_of_mem A.property
      rw [← ha]
      exact min'_mem A.val (P.val.val.nonempty_of_mem_parts A.property)
    exact (congrArg (fun t : P.val.val.parts => minimaEmbedding P.val.val t)
      (Subtype.ext he : (⟨P.val.val.part i.val,
        P.val.val.part_mem.mpr (mem_range.mpr i.isLt)⟩ : P.val.val.parts) = A)).trans ha
  parity := (recordParity_iff _).mpr P.val.property.2
  tail := (recordTail_iff _).mpr P.property

private def wordBlock {n r : ℕ} (W : RecordWord n r) (a : ℕ) : Finset ℕ :=
  (range n).filter fun i => if hi : i < n then W.owner ⟨i, hi⟩ = a else False

private theorem mem_wordBlock {n r : ℕ} (W : RecordWord n r) (a i : ℕ) :
    i ∈ wordBlock W a ↔ ∃ hi : i < n, W.owner ⟨i, hi⟩ = a := by
  by_cases hi : i < n <;> simp [wordBlock, hi]

private theorem wordBlock_self {n r : ℕ} (W : RecordWord n r) {a : ℕ} (ha : a ∈ W.records) :
    a ∈ wordBlock W a :=
  (mem_wordBlock W a a).mpr ⟨mem_range.mp (W.bounded ha), W.record_self _ ha⟩

private theorem wordBlock_min {n r : ℕ} (W : RecordWord n r) {a : ℕ} (ha : a ∈ W.records) :
    (wordBlock W a).min' ⟨a, wordBlock_self W ha⟩ = a := by
  apply le_antisymm (min'_le _ _ (wordBlock_self W ha))
  apply le_min'
  intro i hi
  obtain ⟨hi, he⟩ := (mem_wordBlock W a i).mp hi
  exact he ▸ W.owner_le ⟨i, hi⟩

private def blocksOfWord {n r : ℕ} (W : RecordWord n r) : Blocks (range n) :=
  Finpartition.ofExistsUnique (W.records.image (wordBlock W))
    (by
      rintro A hA a ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
      exact mem_range.mpr ((mem_wordBlock W x a).mp ha).choose)
    (by
      intro i hi
      let j : Fin n := ⟨i, mem_range.mp hi⟩
      refine ⟨wordBlock W (W.owner j), ⟨mem_image.mpr ⟨W.owner j, W.owner_record j, rfl⟩,
        (mem_wordBlock W _ i).mpr ⟨j.isLt, rfl⟩⟩, ?_⟩
      rintro A ⟨hA, hiA⟩
      obtain ⟨a, _, rfl⟩ := mem_image.mp hA
      obtain ⟨hi', he⟩ := (mem_wordBlock W a i).mp hiA
      exact congrArg (wordBlock W) he.symm)
    (by
      intro h
      obtain ⟨a, ha, he⟩ := mem_image.mp h
      have hm := wordBlock_self W ha
      rw [he] at hm
      exact notMem_empty a hm)

private theorem blocksOfWord_count {n r : ℕ} (W : RecordWord n r) :
    (blocksOfWord W).parts.card = r := by
  change (W.records.image (wordBlock W)).card = r
  rw [card_image_of_injOn, W.count]
  intro a ha b hb e
  have ha' : a ∈ wordBlock W b := e ▸ wordBlock_self W ha
  have hb' : b ∈ wordBlock W a := e.symm ▸ wordBlock_self W hb
  obtain ⟨hta, hfa⟩ := (mem_wordBlock W b a).mp ha'
  obtain ⟨htb, hfb⟩ := (mem_wordBlock W a b).mp hb'
  exact (W.record_self ⟨a, hta⟩ ha).symm.trans hfa

private theorem minima_blocksOfWord {n r : ℕ} (W : RecordWord n r) :
    minima (blocksOfWord W) = W.records := by
  ext a
  constructor
  · intro h
    obtain ⟨A, he⟩ := (mem_minima (blocksOfWord W) a).mp h
    obtain ⟨b, hb, hB⟩ := mem_image.mp A.property
    have hmin : minimaEmbedding (blocksOfWord W) ⟨wordBlock W b,
      mem_image.mpr ⟨b, hb, rfl⟩⟩ = b := wordBlock_min W hb
    have hA : (⟨wordBlock W b, mem_image.mpr ⟨b, hb, rfl⟩⟩ :
        (blocksOfWord W).parts) = A := Subtype.ext hB
    rwa [← he, ← hA, hmin]
  · intro ha
    exact (mem_minima (blocksOfWord W) a).mpr
      ⟨⟨wordBlock W a, mem_image.mpr ⟨a, ha, rfl⟩⟩, wordBlock_min W ha⟩

private def targetOfWord {m r : ℕ} (W : RecordWord (m + r) r) : Target m r :=
  ⟨⟨blocksOfWord W, blocksOfWord_count W, (recordParity_iff _).mp
    (by rw [minima_blocksOfWord]; exact W.parity)⟩,
    (recordTail_iff _).mp (by rw [minima_blocksOfWord]; exact W.tail)⟩

/-- An actual even-tail partition is exactly a word pointing to its first
occurrences. The inverse groups labels by their owner. -/
private def targetRecordEquiv (m r : ℕ) : Target m r ≃ RecordWord (m + r) r where
  toFun := wordOfTarget
  invFun := targetOfWord
  left_inv := by
    intro P
    apply Subtype.ext
    apply Subtype.ext
    apply Finpartition.ext
    have block_eq (A : P.val.val.parts) :
        wordBlock (wordOfTarget P) (minimaEmbedding P.val.val A) = A.val := by
      ext i
      rw [mem_wordBlock]
      constructor
      · rintro ⟨hi, h⟩
        have hm : minimaEmbedding P.val.val ⟨P.val.val.part i,
            P.val.val.part_mem.mpr (mem_range.mpr hi)⟩ = minimaEmbedding P.val.val A := h
        have he := congrArg Subtype.val ((minimaEmbedding P.val.val).injective hm)
        exact he ▸ P.val.val.mem_part (mem_range.mpr hi)
      · intro hi
        have hseen := mem_range.mp (P.val.val.subset A.property hi)
        have he := P.val.val.part_eq_of_mem A.property hi
        refine ⟨hseen, ?_⟩
        have hv : (⟨P.val.val.part i, P.val.val.part_mem.mpr (mem_range.mpr hseen)⟩ :
            P.val.val.parts) = A := Subtype.ext he
        exact congrArg (minimaEmbedding P.val.val) hv
    ext A
    change A ∈ (minima P.val.val).image (wordBlock (wordOfTarget P)) ↔ A ∈ P.val.val.parts
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      obtain ⟨B, rfl⟩ := (mem_minima P.val.val a).mp ha
      rw [block_eq B]
      exact B.property
    · intro h
      exact mem_image.mpr ⟨_, (mem_minima P.val.val _).mpr ⟨⟨A, h⟩, rfl⟩, block_eq ⟨A, h⟩⟩
  right_inv := by
    intro W
    apply word_ext (minima_blocksOfWord W)
    funext i
    let A := wordBlock W (W.owner i)
    have ha : A ∈ (blocksOfWord W).parts :=
      mem_image.mpr ⟨_, W.owner_record i, rfl⟩
    have hi : i.val ∈ A := (mem_wordBlock W _ _).mpr ⟨i.isLt, rfl⟩
    have he := (blocksOfWord W).part_eq_of_mem ha hi
    change minimaEmbedding (blocksOfWord W)
      ⟨(blocksOfWord W).part i.val,
        (blocksOfWord W).part_mem.mpr (mem_range.mpr i.isLt)⟩ = W.owner i
    have hv : (⟨(blocksOfWord W).part i.val,
        (blocksOfWord W).part_mem.mpr (mem_range.mpr i.isLt)⟩ : (blocksOfWord W).parts) = ⟨A, ha⟩ :=
      Subtype.ext he
    exact (congrArg (minimaEmbedding (blocksOfWord W)) hv).trans (wordBlock_min W (W.owner_record i))


private theorem tail_of_even_difference {n r : ℕ} {R : Finset ℕ} (hR : R ⊆ range n)
    (hc : R.card = r) (hp : RecordParity R) (he : n % 2 = r % 2) :
    RecordTail n R := by
  intro a ha hmax
  have hf : R.filter (· < a) = R.erase a := by
    ext b
    simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨hb, hl⟩ => ⟨ne_of_lt hl, hb⟩,
      fun ⟨hn, hb⟩ => ⟨hb, lt_of_le_of_ne (hmax b hb) hn⟩⟩
  have h := hp a ha
  rw [hf, card_erase_of_mem ha, hc] at h
  have hna := mem_range.mp (hR ha)
  have hr : 0 < r := hc ▸ card_pos.mpr ⟨a, ha⟩
  omega

private theorem oldRecordFilter {R : Finset ℕ} {a n : ℕ} (ha : a < n) :
    (insert n R).filter (· < a) = R.filter (· < a) := by
  ext b
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hb, hlt⟩
    · omega
    · exact ⟨hb, hlt⟩
  · rintro ⟨hb, hl⟩
    exact ⟨Or.inr hb, hl⟩

private def appendRecord {n r : ℕ} (he : n % 2 = r % 2) (W : RecordWord n r) :
    {V : RecordWord (n + 1) (r + 1) // n ∈ V.records} := by
  let f (i : Fin (n + 1)) := if hi : i.val < n then W.owner ⟨i.val, hi⟩ else n
  have hn : n ∉ W.records := fun h => (Nat.lt_irrefl _ (mem_range.mp (W.bounded h)))
  refine ⟨⟨insert n W.records, ?_, ?_, f, ?_, ?_, ?_, ?_, ?_⟩, mem_insert_self _ _⟩
  · intro a ha
    rw [mem_range]
    rcases mem_insert.mp ha with rfl | ha
    · omega
    · have h := mem_range.mp (W.bounded ha)
      omega
  · rw [card_insert_of_notMem hn, W.count]
  · intro i
    by_cases hi : i.val < n
    · exact mem_insert_of_mem (by simpa [f, hi] using W.owner_record ⟨i.val, hi⟩)
    · simp [f, hi]
  · intro i
    by_cases hi : i.val < n
    · simpa [f, hi] using W.owner_le ⟨i.val, hi⟩
    · simpa [f, hi] using Nat.le_of_not_gt hi
  · intro i hi
    by_cases hj : i.val < n
    · have hr : i.val ∈ W.records :=
        (mem_insert.mp hi).resolve_left (ne_of_lt hj)
      simpa [f, hj] using W.record_self ⟨i.val, hj⟩ hr
    · have hj' := i.isLt
      have hh : i.val = n := by omega
      simp [f, hh]
  · intro a ha
    rcases mem_insert.mp ha with heq | ha
    · subst a
      have hf : (insert n W.records).filter (· < n) = W.records := by
        ext b
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | h, hb⟩
          · exact (Nat.lt_irrefl _ hb).elim
          · exact h
        · intro h
          exact ⟨Or.inr h, mem_range.mp (W.bounded h)⟩
      rw [hf, W.count]
      exact he
    · rw [oldRecordFilter (mem_range.mp (W.bounded ha))]
      exact W.parity _ ha
  · intro a ha hmax
    have h₁ := hmax n (mem_insert_self _ _)
    have h₂ : a ≤ n := by
      rcases mem_insert.mp ha with rfl | h
      · exact le_rfl
      · exact Nat.le_of_lt (mem_range.mp (W.bounded h))
    have hh : a = n := le_antisymm h₂ h₁
    subst a
    omega

private def dropRecord {n r : ℕ} (he : n % 2 = r % 2)
    (M : {V : RecordWord (n + 1) (r + 1) // n ∈ V.records}) : RecordWord n r := by
  let W := M.val
  let R := W.records.erase n
  have hb : R ⊆ range n := by
    intro a ha
    have hh := mem_erase.mp ha
    have hl := mem_range.mp (W.bounded hh.2)
    exact mem_range.mpr (by omega)
  have hc : R.card = r := by
    rw [card_erase_of_mem M.property, W.count]
    omega
  have hp : RecordParity R := by
    intro a ha
    have h := W.parity a (mem_of_mem_erase ha)
    have hl := mem_range.mp (hb ha)
    have hf := oldRecordFilter (R := R) hl
    change (insert n (W.records.erase n)).filter (· < a) = _ at hf
    rw [insert_erase M.property] at hf
    rwa [hf] at h
  refine ⟨R, hb, hc, fun i => W.owner (Fin.castSucc i), ?_, ?_, ?_, hp,
    tail_of_even_difference hb hc hp he⟩
  · intro i
    refine mem_erase.mpr ⟨?_, W.owner_record (Fin.castSucc i)⟩
    have h : W.owner (Fin.castSucc i) ≤ i.val := W.owner_le _
    exact ne_of_lt (lt_of_le_of_lt h i.isLt)
  · exact fun i => W.owner_le (Fin.castSucc i)
  · exact fun i hi => W.record_self (Fin.castSucc i) (mem_of_mem_erase hi)

private def appendRecordEquiv {n r : ℕ} (he : n % 2 = r % 2) :
    RecordWord n r ≃ {V : RecordWord (n + 1) (r + 1) // n ∈ V.records} where
  toFun := appendRecord he
  invFun := dropRecord he
  left_inv W := by
    apply word_ext
    · change (insert n W.records).erase n = W.records
      exact erase_insert (fun h => (Nat.lt_irrefl _ (mem_range.mp (W.bounded h))))
    · funext i
      change (if hi : i.val < n then W.owner ⟨i.val, hi⟩ else n) = W.owner i
      simp [i.isLt]
  right_inv M := by
    apply Subtype.ext
    apply word_ext
    · exact insert_erase M.property
    · funext i
      change (if hi : i.val < n then M.val.owner (Fin.castSucc ⟨i.val, hi⟩) else n) =
        M.val.owner i
      by_cases hi : i.val < n
      · rw [dite_eq_left hi]
        congr
      · have h : i.val = n := by have := i.isLt; omega
        rw [dite_eq_right hi]
        exact h.symm.trans (M.val.record_self i (h.symm ▸ M.property)).symm


private abbrev OrdinaryEnd (n r : ℕ) :=
  {W : RecordWord (n + 2) r // n + 1 ∉ W.records}

private theorem penultimate_not_record {n r : ℕ} (M : OrdinaryEnd n r) :
    n ∉ M.val.records := by
  intro hn
  have hm : ∀ a ∈ M.val.records, a ≤ n := by
    intro a ha
    have hlt := mem_range.mp (M.val.bounded ha)
    have hne : a ≠ n + 1 := fun h => M.property (h ▸ ha)
    omega
  have h := M.val.tail n hn hm
  omega

private theorem ordinary_bound {n r : ℕ} (M : OrdinaryEnd n r) :
    M.val.records ⊆ range n := by
  intro a ha
  have hlt := mem_range.mp (M.val.bounded ha)
  have hne : a ≠ n + 1 := fun h => M.property (h ▸ ha)
  have hn : a ≠ n := fun h => penultimate_not_record M (h ▸ ha)
  exact mem_range.mpr (by omega)

private def dropOrdinary {n r : ℕ} (M : OrdinaryEnd n r) :
    Σ W : RecordWord n r, W.records × W.records := by
  let W := M.val
  let i : Fin (n + 2) := ⟨n, by omega⟩
  let j : Fin (n + 2) := ⟨n + 1, by omega⟩
  let emb (a : Fin n) : Fin (n + 2) := ⟨a.val, by have := a.isLt; omega⟩
  refine ⟨⟨W.records, ordinary_bound M, W.count, fun a => W.owner (emb a),
    fun a => W.owner_record (emb a), fun a => W.owner_le (emb a),
    fun a h => W.record_self (emb a) h, W.parity, ?_⟩,
    ⟨W.owner i, W.owner_record i⟩, ⟨W.owner j, W.owner_record j⟩⟩
  intro a ha hmax
  have h := W.tail a ha hmax
  have hlt := mem_range.mp (ordinary_bound M ha)
  omega

private def appendOrdinary {n r : ℕ} (M : Σ W : RecordWord n r, W.records × W.records) :
    OrdinaryEnd n r := by
  rcases M with ⟨W, a, b⟩
  let f (i : Fin (n + 2)) :=
    if hi : i.val < n then W.owner ⟨i.val, hi⟩ else if i.val = n then a.val else b.val
  refine ⟨⟨W.records, ?_, W.count, f, ?_, ?_, ?_, W.parity, ?_⟩, ?_⟩
  · intro c hc
    have h := mem_range.mp (W.bounded hc)
    exact mem_range.mpr (by omega)
  · intro i
    by_cases h : i.val < n
    · simpa [f, h] using W.owner_record ⟨i.val, h⟩
    · by_cases he : i.val = n
      · simp [f, he]
      · simp [f, h, he]
  · intro i
    by_cases h : i.val < n
    · simpa [f, h] using W.owner_le ⟨i.val, h⟩
    · have ha := mem_range.mp (W.bounded a.property)
      have hb := mem_range.mp (W.bounded b.property)
      by_cases he : i.val = n <;> simp [f, h, he] <;> omega
  · intro i hi
    have h := mem_range.mp (W.bounded hi)
    simpa [f, h] using W.record_self ⟨i.val, h⟩ hi
  · intro c hc hmax
    have h := W.tail c hc hmax
    have hlt := mem_range.mp (W.bounded hc)
    omega
  · intro h
    have hl := mem_range.mp (W.bounded h)
    omega

private theorem wordMarks_ext {n r : ℕ}
    {M N : Σ W : RecordWord n r, W.records × W.records}
    (hR : M.1.records = N.1.records) (hf : M.1.owner = N.1.owner)
    (ha : M.2.1.val = N.2.1.val) (hb : M.2.2.val = N.2.2.val) : M = N := by
  rcases M with ⟨W, a, b⟩
  rcases N with ⟨V, c, d⟩
  have he : W = V := word_ext hR hf
  subst V
  exact congrArg (Sigma.mk W) (Prod.ext (Subtype.ext ha) (Subtype.ext hb))

private def ordinaryEquiv (n r : ℕ) :
    OrdinaryEnd n r ≃ (Σ W : RecordWord n r, W.records × W.records) where
  toFun := dropOrdinary
  invFun := appendOrdinary
  left_inv M := by
    apply Subtype.ext
    refine word_ext (by rfl) ?_
    funext i
    change (if h : i.val < n then M.val.owner ⟨i.val, _⟩ else if i.val = n
      then M.val.owner ⟨n, _⟩ else M.val.owner ⟨n + 1, _⟩) = M.val.owner i
    by_cases h : i.val < n
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      by_cases he : i.val = n
      · rw [ite_eq_left he]
        exact congrArg M.val.owner (Fin.ext he.symm)
      · rw [ite_eq_right he]
        have hh : n + 1 = i.val := by have := i.isLt; omega
        exact congrArg M.val.owner (Fin.ext hh)
  right_inv := by
    rintro ⟨W, a, b⟩
    apply wordMarks_ext
    · rfl
    · funext i
      change (if hi : i.val < n then W.owner ⟨i.val, hi⟩ else
        if i.val = n then a.val else b.val) = W.owner i
      simp [i.isLt]
    · change (if h : n < n then W.owner ⟨n, h⟩ else if n = n then a.val else b.val) = a.val
      simp
    · change (if h : n + 1 < n then W.owner ⟨n + 1, h⟩ else
        if n + 1 = n then a.val else b.val) = b.val
      simp

private def wordMarkLetters (n r : ℕ) :
    (Σ W : RecordWord n r, W.records × W.records) ≃ RecordWord n r × (Fin r × Fin r) where
  toFun M := let e := (M.1.records.orderIsoOfFin M.1.count).symm
    (M.1, e M.2.1, e M.2.2)
  invFun M := let e := M.1.records.orderIsoOfFin M.1.count
    ⟨M.1, e M.2.1, e M.2.2⟩
  left_inv := by rintro ⟨W, a, b⟩; simp
  right_inv := by rintro ⟨W, a, b⟩; simp

private def recordWordStep {n r : ℕ} (he : (n + 1) % 2 = r % 2) :
    RecordWord (n + 2) (r + 1) ≃
      RecordWord (n + 1) r ⊕ (RecordWord n (r + 1) × (Fin (r + 1) × Fin (r + 1))) :=
  (Equiv.sumCompl (fun W : RecordWord (n + 2) (r + 1) => n + 1 ∈ W.records)).symm.trans
    ((appendRecordEquiv he).symm.sumCongr
      ((ordinaryEquiv n (r + 1)).trans (wordMarkLetters n (r + 1))))

private def wordCongr {n n' r r' : ℕ} (hn : n = n') (hr : r = r') :
    RecordWord n r ≃ RecordWord n' r' := by
  subst n'
  subst r'
  exact Equiv.refl _

/-- On the actual target, either remove the final singleton record or
remove the two final ordinary letters and remember their blocks. -/
private def targetStep (m r : ℕ) (hm : m % 2 = 0) :
    Target (m + 2) (r + 1) ≃
      Target (m + 2) r ⊕ (Target m (r + 1) × (Fin (r + 1) × Fin (r + 1))) := by
  let n := m + (r + 1)
  have he : (n + 1) % 2 = r % 2 := by dsimp [n]; omega
  have h₀ : (m + 2) + (r + 1) = n + 2 := by dsimp [n]; omega
  have h₁ : n + 1 = (m + 2) + r := by dsimp [n]; omega
  exact (targetRecordEquiv (m + 2) (r + 1)).trans ((wordCongr h₀ rfl).trans
    ((recordWordStep he).trans
      (((wordCongr h₁ rfl).trans (targetRecordEquiv (m + 2) r).symm).sumCongr
        ((targetRecordEquiv m (r + 1)).symm.prodCongr (Equiv.refl _)))))


private def appendBits (m : ℕ) :
    (Fin m → Bool) × (Bool × Bool) ≃ (Fin (m + 2) → Bool) :=
  ((Equiv.refl _).prodCongr (finTwoArrowEquiv Bool).symm).trans (Fin.appendEquiv m 2)

private def groupLettersAndBits (A L : Type) (m : ℕ) :
    (A × (Fin m → Bool)) × ((L × Bool) × (L × Bool)) ≃
      (A × (L × L)) × (Fin (m + 2) → Bool) where
  toFun p := ((p.1.1, p.2.1.1, p.2.2.1), appendBits m (p.1.2, p.2.1.2, p.2.2.2))
  invFun p :=
    let b := (appendBits m).symm p.2
    ((p.1.1, b.1), (p.1.2.1, b.2.1), (p.1.2.2, b.2.2))
  left_inv := by
    rintro ⟨⟨a, s⟩, ⟨x, b⟩, ⟨y, c⟩⟩
    change ((a, ((appendBits m).symm (appendBits m (s, b, c))).1),
      (x, ((appendBits m).symm (appendBits m (s, b, c))).2.1),
      (y, ((appendBits m).symm (appendBits m (s, b, c))).2.2)) = _
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨a, x, y⟩, s⟩
    change ((a, x, y), appendBits m ((appendBits m).symm s)) = _
    rw [Equiv.apply_symm_apply]

private def collectBits (A B C : Type) : (A × C ⊕ B × C) ≃ (A ⊕ B) × C where
  toFun
    | .inl (a, c) => (.inl a, c)
    | .inr (b, c) => (.inr b, c)
  invFun
    | (.inl a, c) => .inl (a, c)
    | (.inr b, c) => .inr (b, c)
  left_inv := by rintro (⟨a, c⟩ | ⟨b, c⟩) <;> rfl
  right_inv := by rintro ⟨a | b, c⟩ <;> rfl

private def combineSteps (m r : ℕ) (hm : m % 2 = 0)
    (e₁ : Source (m + 2) r ≃ Target (m + 2) r × (Fin (m + 2) → Bool))
    (e₂ : Source m (r + 1) ≃ Target m (r + 1) × (Fin m → Bool)) :
    Source (m + 2) (r + 1) ≃ Target (m + 2) (r + 1) × (Fin (m + 2) → Bool) :=
  (sourceStep m r).trans
    ((e₁.sumCongr ((e₂.prodCongr (Equiv.refl _)).trans (groupLettersAndBits _ _ m))).trans
      ((collectBits _ _ _).trans ((targetStep m r hm).symm.prodCongr (Equiv.refl _))))

/-- Corrected Q9.4 for all nonnegative parameters. The map retains the
target partition and records every ordinary letter's bit. -/
def q94Equiv (m r : ℕ) : Source m r ≃ Target m r × (Fin m → Bool) :=
  match m, r with
  | 0, r => zeroExcessEquiv r
  | m, 0 => zeroBlocksEquiv m
  | 1, r + 1 => oddExcessEquiv 1 (r + 1) (by decide)
  | m + 2, r + 1 =>
    if hm : m % 2 = 0 then
      combineSteps m r hm (q94Equiv (m + 2) r) (q94Equiv m (r + 1))
    else oddExcessEquiv (m + 2) (r + 1) (by omega)
termination_by m + r
decreasing_by all_goals omega

/-- The corrected map has a fiber of size 2^m over each actual target. -/
theorem q94_even_tail (m r : ℕ) :
    ∃ f : Source m r → Target m r,
      ∀ P : Target m r, Nat.card {Q : Source m r // f Q = P} = 2 ^ m := by
  refine ⟨fun Q => (q94Equiv m r Q).1, fun P => ?_⟩
  rw [Nat.card_congr (fiberEquiv (q94Equiv m r) P), Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

/-- The paper's literal target is valid for every even excess. -/
private def q94LiteralEvenEquiv (m r : ℕ) (hm : m % 2 = 0) :
    Source m r ≃ LiteralTarget m r × (Fin m → Bool) :=
  (q94Equiv m r).trans ((evenTailEquivLiteral m r hm).prodCongr (Equiv.refl _))


/-- The literal fiber count holds in the even-excess range. -/
theorem q94_literal_even (m r : ℕ) (hm : m % 2 = 0) :
    ∃ f : Source m r → LiteralTarget m r,
      ∀ P : LiteralTarget m r, Nat.card {Q : Source m r // f Q = P} = 2 ^ m := by
  let e := q94LiteralEvenEquiv m r hm
  refine ⟨fun Q => (e Q).1, fun P => ?_⟩
  rw [Nat.card_congr (fiberEquiv e P), Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

end D5.S3.Combinatorics.Partitions.OddBlocks.Fibers
