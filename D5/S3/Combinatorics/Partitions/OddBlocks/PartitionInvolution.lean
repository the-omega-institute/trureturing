/- GID: D5/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/OddBlocks/PartitionInvolution
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Transport of the first paired cut gives an involution on actual partition pairs. -/

import D5.S3.Combinatorics.Partitions.OddBlocks.SegmentCuts

/-! # Transport of the first paired cut gives an involution on actual partition pairs

Ehrenborg, Happ, Hedmark and Hettle, *Box polynomials and the excedance
matrix*, Questions 9.4 and 9.5, https://arxiv.org/abs/1708.09804v1.
Labels start at zero in Lean. Adding one recovers the paper's labels.
-/

namespace D5.S3.Combinatorics.Partitions.OddBlocks.Cuts

open Finset
open scoped BigOperators

variable {r m : ℕ}

def segmentSize (w : Word r m) (i : Fin r) : ℕ := (w.val i).length + 1

private theorem sum_segmentSize (w : Word r m) : (∑ i, segmentSize w i) = m + r := by
  simp only [segmentSize, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact congrArg (· + r) w.property

def positionEquiv (w : Word r m) :
    (Σ i : Fin r, Fin (segmentSize w i)) ≃ Fin (m + r) :=
  finSigmaFinEquiv.trans (finCongr (sum_segmentSize w))

def position (w : Word r m) (i : Fin r) (j : Fin (segmentSize w i)) : Fin (m + r) :=
  positionEquiv w ⟨i, j⟩

def record (w : Word r m) (i : Fin r) : Fin (m + r) :=
  position w i ⟨0, Nat.zero_lt_succ _⟩

private def prefixSize (w : Word r m) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if h : j < r then segmentSize w ⟨j, h⟩ else 0

private theorem position_val (w : Word r m) (i : Fin r) (j : Fin (segmentSize w i)) :
    (position w i j).val = prefixSize w i.val + j.val := by
  unfold position positionEquiv prefixSize
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  have h : k.val < r := k.isLt.trans i.isLt
  rw [dite_eq_left h]
  rfl

private theorem record_val (w : Word r m) (i : Fin r) :
    (record w i).val = prefixSize w i.val := by
  simp [record, position_val]

private theorem prefixSize_mono (w : Word r m) : Monotone (prefixSize w) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ => Nat.zero_le _)

private theorem prefixSize_succ (w : Word r m) (i : Fin r) :
    prefixSize w (i.val + 1) = prefixSize w i.val + (w.val i).length + 1 := by
  unfold prefixSize
  rw [Finset.sum_range_succ, dite_eq_left i.isLt]
  simp only [segmentSize, Nat.add_assoc]

private theorem record_strictMono (w : Word r m) : StrictMono (record w) := by
  intro i j h
  change (record w i).val < (record w j).val
  rw [record_val, record_val]
  have h' := prefixSize_mono w (show i.val + 1 ≤ j.val from h)
  rw [prefixSize_succ w i] at h'
  omega

private def symbol (w : Word r m) (i : Fin r) (j : Fin (segmentSize w i)) : Fin r :=
  if h : j.val = 0 then i else
    have hj : j.val - 1 < (w.val i).length := by
      have hj := j.isLt
      change j.val < (w.val i).length + 1 at hj
      omega
    let a := (w.val i)[j.val - 1]
    ⟨a.val, a.isLt.trans_le (Nat.succ_le_of_lt i.isLt)⟩

def label (w : Word r m) (a : Fin (m + r)) : Fin r :=
  let p := (positionEquiv w).symm a
  symbol w p.1 p.2

@[simp] theorem label_position (w : Word r m) (i : Fin r) (j : Fin (segmentSize w i)) :
    label w (position w i j) = symbol w i j := by
  unfold label position
  rw [Equiv.symm_apply_apply]

@[simp] theorem label_record (w : Word r m) (i : Fin r) : label w (record w i) = i := by
  simp [record, symbol]

private theorem symbol_le (w : Word r m) (i : Fin r) (j : Fin (segmentSize w i)) :
    symbol w i j ≤ i := by
  unfold symbol
  split
  · exact le_rfl
  · rename_i h
    have hj := j.isLt
    change j.val < (w.val i).length + 1 at hj
    have hidx : j.val - 1 < (w.val i).length := by omega
    exact Nat.le_of_lt_succ ((w.val i)[j.val - 1]'hidx).isLt

private theorem record_le_of_label (w : Word r m) (a : Fin (m + r)) :
    record w (label w a) ≤ a := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (positionEquiv w).surjective a
  change record w (label w (position w i j)) ≤ position w i j
  rw [label_position]
  calc
    _ ≤ record w i := (record_strictMono w).monotone (symbol_le w i j)
    _ ≤ position w i j := by
      change (record w i).val ≤ (position w i j).val
      rw [record_val, position_val]
      omega

private def labelSetoid (w : Word r m) : Setoid (Fin (m + r)) where
  r a b := label w a = label w b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

private instance (w : Word r m) : DecidableRel (labelSetoid w).r :=
  fun a b => inferInstanceAs (Decidable (label w a = label w b))

/-- The set partition encoded by the word, with ground set [m+r] shifted by one. -/
private def toPartition (w : Word r m) : Finpartition (Finset.univ : Finset (Fin (m + r))) :=
  Finpartition.ofSetoid (labelSetoid w)

private theorem mem_partition_part_iff (w : Word r m) (a b : Fin (m + r)) :
    b ∈ (toPartition w).part a ↔ label w a = label w b :=
  Finpartition.mem_part_ofSetoid_iff_rel

private theorem record_is_block_minimum (w : Word r m) (i : Fin r) :
    IsLeast (↑((toPartition w).part (record w i)) : Set (Fin (m + r))) (record w i) := by
  constructor
  · exact (mem_partition_part_iff _ _ _).mpr rfl
  · intro a ha
    have h := (mem_partition_part_iff w _ _).mp ha
    rw [label_record] at h
    simpa only [← h] using record_le_of_label w a

private theorem card_partition_parts (w : Word r m) : (toPartition w).parts.card = r := by
  let block (i : Fin r) := (toPartition w).part (record w i)
  have hb (i : Fin r) : block i ∈ (toPartition w).parts := by
    exact (toPartition w).part_mem.mpr (Finset.mem_univ _)
  have hinj : Function.Injective block := by
    intro i j h
    have hm : record w j ∈ block i := by
      rw [h]
      exact (mem_partition_part_iff w _ _).mpr rfl
    simpa [block, mem_partition_part_iff] using hm
  have he : (toPartition w).parts = Finset.univ.image block := by
    ext t
    constructor
    · intro ht
      obtain ⟨a, ha⟩ := (toPartition w).nonempty_of_mem_parts ht
      have hpart := (toPartition w).part_eq_of_mem ht ha
      refine Finset.mem_image.mpr ⟨label w a, Finset.mem_univ _, ?_⟩
      rw [← hpart]
      apply (toPartition w).part_eq_of_mem ((toPartition w).part_mem.mpr (Finset.mem_univ _))
      simp [mem_partition_part_iff]
    · intro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact hb i
  rw [he, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem prefixSize_end (w : Word r m) : prefixSize w r = m + r := by
  rw [← sum_segmentSize w, prefixSize, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

private theorem prefixSize_parity (w : Word r m) (hw : ∀ i, (w.val i).length % 2 = 0)
    (n : ℕ) (hn : n ≤ r) : prefixSize w n % 2 = n % 2 := by
  induction n with
  | zero => simp [prefixSize]
  | succ n ih =>
    let i : Fin r := ⟨n, by omega⟩
    have e := prefixSize_succ w i
    have hp := hw i
    change prefixSize w (n + 1) = prefixSize w n + (w.val i).length + 1 at e
    have hi := ih (by omega)
    omega

/-- Same parity of each one-based minimum and its one-based block number,
together with the even tail condition. The guard includes the empty case. -/
private theorem even_segments_iff_minima_and_total (w : Word r m) :
    (∀ i, (w.val i).length % 2 = 0) ↔
      (∀ i, ((record w i).val + 1) % 2 = (i.val + 1) % 2) ∧ m % 2 = 0 := by
  constructor
  · intro hw
    constructor
    · intro i
      rw [record_val]
      have h := prefixSize_parity w hw i.val i.isLt.le
      omega
    · have h := prefixSize_parity w hw r le_rfl
      rw [prefixSize_end] at h
      omega
  · rintro ⟨hrec, hm⟩ i
    have hi := hrec i
    rw [record_val] at hi
    have hs := prefixSize_succ w i
    by_cases h : i.val + 1 < r
    · have hj := hrec ⟨i.val + 1, h⟩
      rw [record_val] at hj
      change (prefixSize w (i.val + 1) + 1) % 2 = (i.val + 1 + 1) % 2 at hj
      omega
    · have he : i.val + 1 = r := by have := i.isLt; omega
      have hend := (congrArg (prefixSize w) he).trans (prefixSize_end w)
      rw [hend] at hs
      omega


private theorem isLeast_part_iff (w : Word r m) (a : Fin (m + r)) :
    IsLeast (↑((toPartition w).part a) : Set (Fin (m + r))) a ↔ a ∈ Set.range (record w) := by
  constructor
  · intro h
    have hb : record w (label w a) ∈ (toPartition w).part a :=
      (mem_partition_part_iff _ _ _).mpr (label_record w _).symm
    exact ⟨label w a, le_antisymm (record_le_of_label w a) (h.2 hb)⟩
  · rintro ⟨i, rfl⟩
    exact record_is_block_minimum w i

private theorem toPartition_injective (r m : ℕ) : Function.Injective (@toPartition r m) := by
  intro u v h
  have hrecs : record u = record v := by
    apply (record_strictMono u).eq_of_range_eq (record_strictMono v)
    ext a
    rw [← isLeast_part_iff, ← isLeast_part_iff, h]
  have hpref (n : ℕ) (hn : n ≤ r) : prefixSize u n = prefixSize v n := by
    by_cases hlt : n < r
    · have e := congrFun hrecs ⟨n, hlt⟩
      simpa only [record_val] using congrArg Fin.val e
    · have e : n = r := by omega
      rw [e, prefixSize_end, prefixSize_end]
  have hlen (i : Fin r) : (u.val i).length = (v.val i).length := by
    have e := hpref (i.val + 1) i.isLt
    rw [prefixSize_succ, prefixSize_succ, hpref i.val i.isLt.le] at e
    omega
  have hlab (a : Fin (m + r)) : label u a = label v a := by
    have hm : a ∈ (toPartition u).part (record u (label u a)) :=
      (mem_partition_part_iff _ _ _).mpr (label_record u _)
    rw [h, hrecs] at hm
    simpa [mem_partition_part_iff] using hm
  apply Subtype.ext
  funext i
  apply List.ext_getElem (hlen i)
  intro k hku hkv
  let ju : Fin (segmentSize u i) := ⟨k + 1, by exact Nat.succ_lt_succ hku⟩
  let jv : Fin (segmentSize v i) := ⟨k + 1, by exact Nat.succ_lt_succ hkv⟩
  have e : position u i ju = position v i jv := by
    apply Fin.ext
    simp only [position_val, hpref i.val i.isLt.le]
    rfl
  have el := hlab (position u i ju)
  rw [label_position, e, label_position] at el
  apply Fin.ext
  simpa [symbol, ju, jv] using congrArg Fin.val el


private def boundary (rec : Fin r → Fin (m + r)) (n : ℕ) : ℕ :=
  if h : n < r then (rec ⟨n, h⟩).val else m + r

private theorem boundary_eq (rec : Fin r → Fin (m + r)) (i : Fin r) :
    boundary rec i.val = (rec i).val := by simp [boundary, i.isLt]

private theorem boundary_next_gt (rec : Fin r → Fin (m + r)) (hrec : StrictMono rec)
    (i : Fin r) : (rec i).val < boundary rec (i.val + 1) := by
  unfold boundary
  split
  · exact hrec (show i < (⟨i.val + 1, by assumption⟩ : Fin r) from Nat.lt_succ_self _)
  · exact (rec i).isLt

private theorem boundary_next_le (rec : Fin r → Fin (m + r)) (i : Fin r) :
    boundary rec (i.val + 1) ≤ m + r := by
  unfold boundary
  split
  · exact (rec _).isLt.le
  · exact le_rfl

private theorem boundary_sum (rec : Fin r → Fin (m + r)) (hrec : StrictMono rec)
    (k : ℕ) (hk : k ≤ r) :
    (∑ j ∈ Finset.range k, (boundary rec (j + 1) - (boundary rec j + 1))) +
      k + boundary rec 0 = boundary rec k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let i : Fin r := ⟨k, by omega⟩
    have h := boundary_next_gt rec hrec i
    rw [← boundary_eq rec i] at h
    change boundary rec k < boundary rec (k + 1) at h
    rw [Finset.sum_range_succ]
    have hi := ih (by omega)
    omega

/-- Decode a labeling in increasing order of its first occurrences by taking
the letters strictly between consecutive records, including the final tail. -/
private def decodeWord (lab : Fin (m + r) → Fin r) (rec : Fin r → Fin (m + r))
    (hrec : StrictMono rec)
    (hmin : ∀ a, rec (lab a) ≤ a) : Word r m := by
  let size (i : Fin r) := boundary rec (i.val + 1) - ((rec i).val + 1)
  have hletter (i : Fin r) (j : Fin (size i)) : (rec i).val + 1 + j.val < m + r := by
    have hj := j.isLt
    change j.val < boundary rec (i.val + 1) - ((rec i).val + 1) at hj
    have hb := boundary_next_le rec i
    omega
  let letters (i : Fin r) (j : Fin (size i)) : Fin (i.val + 1) :=
    let a : Fin (m + r) := ⟨(rec i).val + 1 + j.val, hletter i j⟩
    ⟨(lab a).val, by
      by_contra! h
      have he : i.val + 1 < r := by have := (lab a).isLt; omega
      have hle : rec ⟨i.val + 1, he⟩ ≤ rec (lab a) := hrec.monotone h
      have hbound : boundary rec (i.val + 1) ≤ a.val := by
        unfold boundary
        rw [dite_eq_left he]
        exact hle.trans (hmin a)
      have hj := j.isLt
      change j.val < boundary rec (i.val + 1) - ((rec i).val + 1) at hj
      change (rec i).val + 1 + j.val ≥ boundary rec (i.val + 1) at hbound
      omega⟩
  have hzero : boundary rec 0 = 0 := by
    by_cases h : 0 < m + r
    · let a : Fin (m + r) := ⟨0, h⟩
      have hlt : 0 < r := Nat.zero_lt_of_lt (lab a).isLt
      rw [boundary, dite_eq_left hlt]
      exact Nat.eq_zero_of_le_zero (le_trans (hrec.monotone (Nat.zero_le _)) (hmin a))
    · have hz : m + r = 0 := by omega
      unfold boundary
      split <;> omega
  refine ⟨fun i => List.ofFn (letters i), ?_⟩
  have hs := boundary_sum rec hrec r le_rfl
  have hend : boundary rec r = m + r := by simp [boundary]
  rw [hzero, hend] at hs
  change (∑ i, (List.ofFn (letters i)).length) = _
  simp only [List.length_ofFn]
  have e : (∑ i : Fin r, size i) =
      ∑ j ∈ Finset.range r, (boundary rec (j + 1) - (boundary rec j + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [boundary_eq rec i]
  omega

private theorem label_decodeWord (lab : Fin (m + r) → Fin r) (rec : Fin r → Fin (m + r))
    (hrec : StrictMono rec) (hr : ∀ i, lab (rec i) = i) (hmin : ∀ a, rec (lab a) ≤ a) :
    label (decodeWord lab rec hrec hmin) = lab := by
  let w := decodeWord lab rec hrec hmin
  have hs (i : Fin r) :
      (w.val i).length = boundary rec (i.val + 1) - ((rec i).val + 1) := by
    simp [w, decodeWord]
  have hz : boundary rec 0 = 0 ∨ r = 0 := by
    by_cases h : 0 < r
    · left
      have hmr : 0 < m + r := by omega
      let a : Fin (m + r) := ⟨0, hmr⟩
      rw [boundary, dite_eq_left h]
      exact Nat.eq_zero_of_le_zero (le_trans (hrec.monotone (Nat.zero_le _)) (hmin a))
    · right
      omega
  have hp (i : Fin r) : prefixSize w i.val = (rec i).val := by
    have e : prefixSize w i.val =
        (∑ j ∈ Finset.range i.val, (boundary rec (j + 1) - (boundary rec j + 1))) + i.val := by
      unfold prefixSize
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      let f (j : Fin i.val) := boundary rec (j.val + 1) - (boundary rec j.val + 1)
      have hc : (∑ _j : Fin i.val, (1 : ℕ)) = i.val := by simp
      change (∑ j : Fin i.val, _) = (∑ j : Fin i.val, f j) + i.val
      refine Eq.trans ?_ (congrArg (fun k => (∑ j : Fin i.val, f j) + k) hc)
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      let k : Fin r := ⟨j.val, j.isLt.trans i.isLt⟩
      rw [dite_eq_left k.isLt]
      change (w.val k).length + 1 =
        boundary rec (k.val + 1) - (boundary rec k.val + 1) + 1
      rw [hs k, boundary_eq rec k]
    have he := boundary_sum rec hrec i.val i.isLt.le
    rw [boundary_eq rec i] at he
    rcases hz with h | h
    · omega
    · exact False.elim (by have := i.isLt; omega)
  funext a
  obtain ⟨⟨i, j⟩, rfl⟩ := (positionEquiv w).surjective a
  change label w (position w i j) = lab (position w i j)
  rw [label_position]
  by_cases hj : j.val = 0
  · have e : position w i j = rec i := by
      apply Fin.ext
      rw [position_val, hp, hj, Nat.add_zero]
    rw [e, hr]
    simp [symbol, hj]
  · have hidx : j.val - 1 < (w.val i).length := by
      have h := j.isLt
      change j.val < (w.val i).length + 1 at h
      omega
    have hb : (rec i).val + 1 + (j.val - 1) < m + r := by
      have h := (position w i j).isLt
      rw [position_val, hp] at h
      omega
    have e : position w i j = ⟨(rec i).val + 1 + (j.val - 1), hb⟩ := by
      apply Fin.ext
      rw [position_val, hp]
      change (rec i).val + j.val = (rec i).val + 1 + (j.val - 1)
      omega
    apply Fin.ext
    simp only [symbol, dite_eq_right hj, Fin.val_mk]
    simp only [w, decodeWord, List.getElem_ofFn]
    exact congrArg (fun x => (lab x).val) e.symm


private abbrev GroundPartition (r m : ℕ) := Finpartition (Finset.univ : Finset (Fin (m + r)))
def Partition (r m : ℕ) := {p : GroundPartition r m // p.parts.card = r}

private def minOfBlock {r m : ℕ} (p : GroundPartition r m) (b : p.parts) : Fin (m + r) :=
  b.val.min' (p.nonempty_of_mem_parts b.property)

private theorem minOfBlock_injective {r m : ℕ} (p : GroundPartition r m) :
    Function.Injective (minOfBlock p) := by
  intro a b e
  apply Subtype.ext
  apply p.eq_of_mem_parts a.property b.property (a := minOfBlock p a)
  · exact Finset.min'_mem _ _
  · rw [e]
    exact Finset.min'_mem _ _

noncomputable def minima {r m : ℕ} (p : Partition r m) : Fin r ↪o Fin (m + r) :=
  (p.val.parts.attach.image (minOfBlock p.val)).orderEmbOfFin (by
    rw [Finset.card_image_of_injective _ (minOfBlock_injective p.val), Finset.card_attach]
    exact p.property)

private theorem minima_range {r m : ℕ} (p : Partition r m) :
    Set.range (minima p) = Set.range (minOfBlock p.val) := by
  rw [minima, Finset.range_orderEmbOfFin]
  ext a
  simp

private theorem minPart_in_range {r m : ℕ} (p : Partition r m) (a : Fin (m + r)) :
    minOfBlock p.val ⟨p.val.part a, p.val.part_mem.mpr (Finset.mem_univ _)⟩ ∈
      Set.range (minima p) := by
  rw [minima_range]
  exact Set.mem_range_self _

private noncomputable def partitionLabel {r m : ℕ} (p : Partition r m) (a : Fin (m + r)) :
    Fin r := Classical.choose (minPart_in_range p a)

private theorem partitionLabel_spec {r m : ℕ} (p : Partition r m) (a : Fin (m + r)) :
    minima p (partitionLabel p a) = minOfBlock p.val
      ⟨p.val.part a, p.val.part_mem.mpr (Finset.mem_univ _)⟩ :=
  Classical.choose_spec (minPart_in_range p a)

private theorem partitionLabel_iff {r m : ℕ} (p : Partition r m) (a b : Fin (m + r)) :
    partitionLabel p a = partitionLabel p b ↔ p.val.part a = p.val.part b := by
  rw [← (minima p).injective.eq_iff, partitionLabel_spec, partitionLabel_spec,
    (minOfBlock_injective p.val).eq_iff, Subtype.ext_iff]

private theorem partitionLabel_minima {r m : ℕ} (p : Partition r m) (i : Fin r) :
    partitionLabel p (minima p i) = i := by
  have h : minima p i ∈ Set.range (minOfBlock p.val) :=
    (minima_range p) ▸ Set.mem_range_self i
  obtain ⟨b, hb⟩ := h
  apply (minima p).injective
  rw [partitionLabel_spec, ← hb]
  have hm : p.val.part (minOfBlock p.val b) = b.val :=
    p.val.part_eq_of_mem b.property (Finset.min'_mem _ _)
  exact congrArg (minOfBlock p.val) (Subtype.ext hm)

private theorem minima_label_le {r m : ℕ} (p : Partition r m) (a : Fin (m + r)) :
    minima p (partitionLabel p a) ≤ a := by
  rw [partitionLabel_spec]
  exact Finset.min'_le _ _ (p.val.mem_part (Finset.mem_univ _))

private noncomputable def fromPartition {r m : ℕ} (p : Partition r m) : Word r m :=
  decodeWord (partitionLabel p) (minima p) (minima p).strictMono
    (minima_label_le p)

private theorem toPartition_fromPartition {r m : ℕ} (p : Partition r m) :
    toPartition (fromPartition p) = p.val := by
  have hl : label (fromPartition p) = partitionLabel p := label_decodeWord _ _ _ (partitionLabel_minima p) _
  have he (a : Fin (m + r)) : (toPartition (fromPartition p)).part a = p.val.part a := by
    ext b
    rw [mem_partition_part_iff, hl, partitionLabel_iff]
    exact ((p.val.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ a)).trans
      eq_comm).symm
  apply Finpartition.ext
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha⟩ := (toPartition (fromPartition p)).nonempty_of_mem_parts ht
    rw [← (toPartition (fromPartition p)).part_eq_of_mem ht ha, he]
    exact p.val.part_mem.mpr (Finset.mem_univ _)
  · intro ht
    obtain ⟨a, ha⟩ := p.val.nonempty_of_mem_parts ht
    rw [← p.val.part_eq_of_mem ht ha, ← he]
    exact (toPartition (fromPartition p)).part_mem.mpr (Finset.mem_univ _)

/-- Actual set partitions into r blocks, in bijection with the r-record words. -/
noncomputable def partitionEquiv (r m : ℕ) : Word r m ≃ Partition r m where
  toFun w := ⟨toPartition w, card_partition_parts w⟩
  invFun := fromPartition
  left_inv _ := toPartition_injective r m (toPartition_fromPartition _)
  right_inv p := Subtype.ext (toPartition_fromPartition p)


theorem minima_equiv_word (w : Word r m) : ⇑(minima (partitionEquiv r m w)) = record w := by
  apply (minima (partitionEquiv r m w)).strictMono.eq_of_range_eq (record_strictMono w)
  rw [minima_range]
  ext a
  rw [← isLeast_part_iff]
  constructor
  · rintro ⟨b, rfl⟩
    have hm : (toPartition w).part (minOfBlock (toPartition w) b) = b.val :=
      (toPartition w).part_eq_of_mem b.property (Finset.min'_mem _ _)
    change IsLeast (↑((toPartition w).part (minOfBlock (toPartition w) b)) :
      Set (Fin (m + r))) (minOfBlock (toPartition w) b)
    rw [hm]
    exact ⟨Finset.min'_mem _ _, fun _ ha => Finset.min'_le _ _ ha⟩
  · intro h
    refine ⟨⟨(toPartition w).part a, (toPartition w).part_mem.mpr (Finset.mem_univ _)⟩, ?_⟩
    exact le_antisymm (Finset.min'_le _ _ h.1) (h.2 (Finset.min'_mem _ _))

def MinimumParity (p : Partition r m) : Prop :=
  ∀ i, (((minima p) i).val + 1) % 2 = (i.val + 1) % 2

def EvenMinimumPartition (r m : ℕ) := {p : Partition r m // MinimumParity p ∧ m % 2 = 0}

private theorem even_iff_partition_parity (w : Word r m) :
    (∀ i, (w.val i).length % 2 = 0) ↔ MinimumParity (partitionEquiv r m w) ∧ m % 2 = 0 := by
  unfold MinimumParity
  rw [minima_equiv_word]
  exact even_segments_iff_minima_and_total w

private noncomputable def evenPartitionEquiv (r m : ℕ) : EvenWord r m ≃ EvenMinimumPartition r m :=
  (partitionEquiv r m).subtypeEquiv (fun w => even_iff_partition_parity w)

noncomputable instance : Fintype (Partition r m) :=
  Fintype.ofEquiv (Word r m) (partitionEquiv r m)
noncomputable instance : Fintype (EvenMinimumPartition r m) :=
  Fintype.ofEquiv (EvenWord r m) (evenPartitionEquiv r m)

abbrev PartitionPairs (r m : ℕ) :=
  Σ k : Fin (m + 1), Partition r k.val × Partition r (m - k.val)

private noncomputable def cutPartitionPairsEquiv (r m : ℕ) : CutPair r m ≃ PartitionPairs r m :=
  (cutPairEquiv r m).trans (Equiv.sigmaCongrRight fun k =>
    Equiv.prodCongr (partitionEquiv r k.val) (partitionEquiv r (m - k.val)))

noncomputable def partitionInvolute (p : PartitionPairs r m) : PartitionPairs r m :=
  let e := cutPartitionPairsEquiv r m
  e (involute (e.symm p))

theorem partitionInvolute_involutive (r m : ℕ) :
    Function.Involutive (@partitionInvolute r m) := by
  intro p
  simp [partitionInvolute, involute_involutive r m _]

theorem partitionInvolute_sign_flip (p : PartitionPairs r m) (hp : partitionInvolute p ≠ p) :
    (-1 : ℤ) ^ (partitionInvolute p).1.val = -((-1 : ℤ) ^ p.1.val) := by
  let e := cutPartitionPairsEquiv r m
  have hs (q : CutPair r m) : (-1 : ℤ) ^ (e q).1.val = sign q := rfl
  have hq : involute (e.symm p) ≠ e.symm p := by
    intro h
    apply hp
    show e (involute (e.symm p)) = p
    rw [h, Equiv.apply_symm_apply]
  have hh := sign_involute_of_ne _ hq
  rw [← hs, ← hs, Equiv.apply_symm_apply] at hh
  exact hh

theorem partitionInvolute_fixed_sign (p : PartitionPairs r m) (hp : partitionInvolute p = p) :
    (-1 : ℤ) ^ p.1.val = 1 := by
  let e := cutPartitionPairsEquiv r m
  have hq : involute (e.symm p) = e.symm p := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact hp
  have hs : (-1 : ℤ) ^ (e (e.symm p)).1.val = sign (e.symm p) := rfl
  rw [Equiv.apply_symm_apply] at hs
  exact hs.trans (fixed_sign _ hq)

noncomputable def partitionFixedEquiv (r m : ℕ) :
    {p : PartitionPairs r m // partitionInvolute p = p} ≃ EvenMinimumPartition r m :=
  ((cutPartitionPairsEquiv r m).symm.subtypeEquiv (fun p => by
    constructor
    · intro h
      apply (cutPartitionPairsEquiv r m).injective
      rw [Equiv.apply_symm_apply]
      exact h
    · intro h
      simp only [partitionInvolute, h, Equiv.apply_symm_apply])).trans
    ((fixedEquiv r m).trans (evenPartitionEquiv r m))

theorem partition_signed_sum (r m : ℕ) :
    (∑ p : PartitionPairs r m, (-1 : ℤ) ^ p.1.val) =
      Fintype.card (EvenMinimumPartition r m) := by
  calc
    _ = ∑ p : CutPair r m, sign p :=
      (Fintype.sum_equiv (cutPartitionPairsEquiv r m) _ _ (fun _ => rfl)).symm
    _ = (Fintype.card (EvenWord r m) : ℤ) := signed_sum_eq_fixed r m
    _ = _ := by rw [Fintype.card_congr (evenPartitionEquiv r m)]

private theorem convolution_eq_even_minimum_partitions (r m : ℕ) :
    stirlingConvolution r m = Fintype.card (EvenMinimumPartition r m) := by
  rw [convolution_eq_even_words, Fintype.card_congr (evenPartitionEquiv r m)]

/-- The weight per surviving object is obtained by freely decorating the m
nonrecord letters with bits. -/
abbrev DecoratedFixed (r m : ℕ) := (Fin m → Bool) × EvenMinimumPartition r m

private theorem decorated_fixed_card (r m : ℕ) :
    (Fintype.card (DecoratedFixed r m) : ℤ) = 2 ^ m * stirlingConvolution r m := by
  rw [convolution_eq_even_minimum_partitions, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  rfl

/-- The left-hand carrier of Corollary 4.7. -/
def OddPartitions (r m : ℕ) :=
  {p : Partition (2 * r) m // ∀ b ∈ p.val.parts, b.card % 2 = 1}

noncomputable instance : Fintype (OddPartitions r m) := Fintype.ofFinite
  {p : Partition (2 * r) m // ∀ b ∈ p.val.parts, b.card % 2 = 1}

/-- The exact remaining input to transport the involution to Corollary 4.7's
left-hand count is the bit-decorated fixed-point bijection. -/
theorem corollary_4_7_of_equiv (r m : ℕ) (e : OddPartitions r m ≃ DecoratedFixed r m) :
    (Fintype.card (OddPartitions r m) : ℤ) =
      2 ^ m * (∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ k * Nat.stirlingSecond (k + r) r * Nat.stirlingSecond (m - k + r) r) := by
  rw [Fintype.card_congr e]
  exact decorated_fixed_card r m

end D5.S3.Combinatorics.Partitions.OddBlocks.Cuts
