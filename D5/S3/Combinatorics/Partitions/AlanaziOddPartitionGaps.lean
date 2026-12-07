/- GID: D5/S3/Combinatorics/Partitions/AlanaziOddPartitionGaps
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Partitions/AlanaziOddPartitionGaps
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Staircase and weighted gap bijections for parity-separated partitions at odd weight. -/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! # Weighted gaps for separated parity blocks

A staircase removes the strictness of the lower block. Successive differences
then give a weighted gap description of each fixed-block fiber. -/

namespace AlanaziParity

open scoped BigOperators

/-- The parity-free halves of the lower and upper parts. -/
structure HalfBlocks (parity lower upper : ℕ) where
  lowerHalf : Fin lower → ℕ
  upperHalf : Fin upper → ℕ
  lower_pos : ∀ i, 0 < lowerHalf i
  upper_pos : ∀ i, 0 < upperHalf i
  lower_strict : StrictMono lowerHalf
  upper_mono : Monotone upperHalf
  separated : ∀ i j, lowerHalf i + parity ≤ upperHalf j

/-- Weakly increasing positive lists, represented by their indexed entries. -/
def PositiveTuples (length : ℕ) :=
  {f : Fin length → ℕ // Monotone f ∧ ∀ i, 0 < f i}

private theorem strict_gap {n : ℕ} {a : Fin n → ℕ} (ha : StrictMono a)
    {i j : Fin n} (hij : i ≤ j) : a i + j.val ≤ a j + i.val := by
  have h (d : ℕ) : ∀ j : Fin n, j.val = i.val + d → a i + d ≤ a j := by
    induction d with
    | zero =>
        intro j hj
        have : j = i := Fin.ext (by omega)
        subst j
        omega
    | succ d ih =>
        intro j hj
        let prev : Fin n := ⟨i.val + d, by omega⟩
        have hprev := ih prev rfl
        have hlt : prev < j := by
          change i.val + d < j.val
          omega
        have := ha hlt
        omega
  have := h (j.val - i.val) j (by
    have : i.val ≤ j.val := hij
    omega)
  have : i.val ≤ j.val := hij
  omega

/-- The amount subtracted from each upper half. -/
def upperOffset (parity lower : ℕ) : ℕ :=
  lower - (1 - parity)

private theorem upperOffset_eq_of_pos {parity lower : ℕ}
    (hp : parity ≤ 1) (hl : 0 < lower) :
    upperOffset parity lower = lower - 1 + parity := by
  unfold upperOffset
  omega

private theorem lowerHalf_gt_index {p l u : ℕ} (b : HalfBlocks p l u) (i : Fin l) :
    i.val < b.lowerHalf i := by
  let first : Fin l := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hgap := strict_gap b.lower_strict (i := first) (j := i) (Nat.zero_le i.val)
  have hpos := b.lower_pos first
  change b.lowerHalf first + i.val ≤ b.lowerHalf i + 0 at hgap
  omega

private theorem upperHalf_gt_offset {p l u : ℕ} (hp : p ≤ 1)
    (b : HalfBlocks p l u) (j : Fin u) : upperOffset p l < b.upperHalf j := by
  by_cases hl : 0 < l
  · let last : Fin l := ⟨l - 1, by omega⟩
    have hlast := lowerHalf_gt_index b last
    have hb := b.separated last j
    rw [upperOffset_eq_of_pos hp hl]
    change l - 1 < b.lowerHalf last at hlast
    omega
  · have hl' : l = 0 := by omega
    simpa [hl', upperOffset] using b.upper_pos j

private def normalize {p l u : ℕ} (hp : p ≤ 1)
    (b : HalfBlocks p l u) : PositiveTuples (l + u) := by
  let f : Fin (l + u) → ℕ := Fin.addCases
    (fun i => b.lowerHalf i - i.val) (fun j => b.upperHalf j - upperOffset p l)
  refine ⟨f, ?_, ?_⟩
  · intro i j
    refine Fin.addCases ?_ ?_ i <;> refine (fun a => Fin.addCases ?_ ?_ j)
    · intro c h
      simp only [f, Fin.addCases_left]
      have hac : a ≤ c := h
      have hgap := strict_gap b.lower_strict hac
      have ha := lowerHalf_gt_index b a
      have hc := lowerHalf_gt_index b c
      omega
    · intro c _
      simp only [f, Fin.addCases_left, Fin.addCases_right]
      have hl : 0 < l := Nat.zero_lt_of_lt a.isLt
      let last : Fin l := ⟨l - 1, by omega⟩
      have hgap := strict_gap b.lower_strict (i := a) (j := last) (by
        change a.val ≤ l - 1
        have := a.isLt
        omega)
      change b.lowerHalf a + (l - 1) ≤ b.lowerHalf last + a.val at hgap
      have hsep := b.separated last c
      rw [upperOffset_eq_of_pos hp hl]
      omega
    · intro c h
      change l + a.val ≤ c.val at h
      have := c.isLt
      omega
    · intro c h
      simp only [f, Fin.addCases_right]
      have hac : a ≤ c := by
        change l + a.val ≤ l + c.val at h
        exact Nat.le_of_add_le_add_left h
      exact Nat.sub_le_sub_right (b.upper_mono hac) _
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro a
      simpa [f] using Nat.sub_pos_of_lt (lowerHalf_gt_index b a)
    · intro a
      simpa [f] using Nat.sub_pos_of_lt (upperHalf_gt_offset hp b a)

private def denormalize {p l u : ℕ} (hp : p ≤ 1)
    (x : PositiveTuples (l + u)) : HalfBlocks p l u where
  lowerHalf i := x.val (Fin.castAdd u i) + i.val
  upperHalf j := x.val (Fin.natAdd l j) + upperOffset p l
  lower_pos i := Nat.add_pos_left (x.property.2 _) _
  upper_pos j := Nat.add_pos_left (x.property.2 _) _
  lower_strict := by
    intro i j hij
    exact Nat.add_lt_add_of_le_of_lt (x.property.1 (show Fin.castAdd u i ≤ Fin.castAdd u j from
      Nat.le_of_lt hij)) hij
  upper_mono := by
    intro i j hij
    exact Nat.add_le_add_right (x.property.1 (show Fin.natAdd l i ≤ Fin.natAdd l j from
      Nat.add_le_add_left hij l)) _
  separated := by
    intro i j
    have hi := i.isLt
    have hmono := x.property.1 (show Fin.castAdd u i ≤ Fin.natAdd l j by
      change i.val ≤ l + j.val
      omega)
    rw [upperOffset_eq_of_pos hp (by omega)]
    omega

/-- Subtract the zero-based staircase from the lower block and the upper offset
from the upper block. The inverse adds the same amounts. -/
def staircaseEquiv (p l u : ℕ) (hp : p ≤ 1) :
    HalfBlocks p l u ≃ PositiveTuples (l + u) where
  toFun := normalize hp
  invFun := denormalize hp
  left_inv := by
    intro b
    cases b with
    | mk a c ha hc hstr hmono hsep =>
      let b : HalfBlocks p l u := ⟨a, c, ha, hc, hstr, hmono, hsep⟩
      have ha' : (denormalize hp (normalize hp b)).lowerHalf = b.lowerHalf := by
        funext i
        simp only [denormalize, normalize, Fin.addCases_left]
        exact Nat.sub_add_cancel (Nat.le_of_lt (lowerHalf_gt_index b i))
      have hc' : (denormalize hp (normalize hp b)).upperHalf = b.upperHalf := by
        funext j
        simp only [denormalize, normalize, Fin.addCases_right]
        exact Nat.sub_add_cancel (Nat.le_of_lt (upperHalf_gt_offset hp b j))
      generalize denormalize hp (normalize hp b) = restored at ha' hc' ⊢
      cases restored
      cases ha'
      cases hc'
      rfl
  right_inv := by
    intro x
    apply Subtype.ext
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp [normalize, denormalize]
    · intro a
      simp [normalize, denormalize]

/-- Total weight contributed by the lower staircase alone. -/
def triangular (l : ℕ) : ℕ := ∑ i : Fin l, i.val

/-- The sum of the half-parts before and after the staircase. -/
theorem staircase_sum {p l u : ℕ} (hp : p ≤ 1) (b : HalfBlocks p l u) :
    (∑ i, b.lowerHalf i) + (∑ j, b.upperHalf j) =
      (∑ i, (staircaseEquiv p l u hp b).val i) + triangular l + u * upperOffset p l := by
  let x := staircaseEquiv p l u hp b
  have h := (staircaseEquiv p l u hp).symm_apply_apply b
  change denormalize hp x = b at h
  conv_lhs => rw [← h]
  simp only [denormalize, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, triangular]
  rw [Fin.sum_univ_add]
  dsimp [x]
  ring

/-- Actual parts in the two blocks, in increasing order. -/
def lowerParts {p l u : ℕ} (b : HalfBlocks p l u) : List ℕ :=
  List.ofFn fun i => 2 * b.lowerHalf i + p

def upperParts {p l u : ℕ} (b : HalfBlocks p l u) : List ℕ :=
  List.ofFn fun j => 2 * b.upperHalf j + (1 - p)

def blockWeight {p l u : ℕ} (b : HalfBlocks p l u) : ℕ :=
  (lowerParts b).sum + (upperParts b).sum

theorem blockWeight_eq {p l u : ℕ} (b : HalfBlocks p l u) :
    blockWeight b =
      2 * ((∑ i, b.lowerHalf i) + ∑ j, b.upperHalf j) + l * p + u * (1 - p) := by
  simp only [blockWeight, lowerParts, upperParts, List.sum_ofFn,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [Nat.cast_id]
  ring

/-- The source family in Convention BW, with either parity block allowed empty. -/
@[expose] public def InSeparatedFamily {n : ℕ} (p : ℕ) (q : Nat.Partition n) : Prop :=
  (1 ∉ q.parts) ∧
  (q.parts.filter (fun a => a % 2 = p)).Nodup ∧
  ∀ a ∈ q.parts, ∀ b ∈ q.parts, a % 2 = p → b % 2 ≠ p → a < b

def lowerCount {n : ℕ} (p : ℕ) (q : Nat.Partition n) : ℕ :=
  (q.parts.filter (fun a => a % 2 = p)).card

def upperCount {n : ℕ} (p : ℕ) (q : Nat.Partition n) : ℕ :=
  (q.parts.filter (fun a => a % 2 ≠ p)).card

abbrev FixedFamily (p l u n : ℕ) :=
  {q : Nat.Partition n // InSeparatedFamily p q ∧ lowerCount p q = l ∧ upperCount p q = u}

theorem counts_add {n : ℕ} (p : ℕ) (q : Nat.Partition n) :
    lowerCount p q + upperCount p q = q.parts.card := by
  have h := congrArg Multiset.card
    (Multiset.filter_add_not (fun a : ℕ => a % 2 = p) q.parts)
  simpa only [lowerCount, upperCount, Multiset.card_add] using h

private theorem lowerParts_strict {p l u : ℕ} (b : HalfBlocks p l u) :
    (lowerParts b).Pairwise (· < ·) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  have := b.lower_strict hij
  omega

private theorem upperParts_mono {p l u : ℕ} (b : HalfBlocks p l u) :
    (upperParts b).Pairwise (· ≤ ·) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  have := b.upper_mono hij.le
  omega

private theorem lowerParts_mem {p l u a : ℕ} (hp : p ≤ 1) (b : HalfBlocks p l u)
    (ha : a ∈ lowerParts b) : 2 ≤ a ∧ a % 2 = p := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  have := b.lower_pos i
  omega

private theorem upperParts_mem {p l u a : ℕ} (hp : p ≤ 1) (b : HalfBlocks p l u)
    (ha : a ∈ upperParts b) : 2 ≤ a ∧ a % 2 ≠ p := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  have := b.upper_pos i
  omega

private theorem split_parts {p l u : ℕ} (hp : p ≤ 1) (b : HalfBlocks p l u) :
    let parts := (lowerParts b : Multiset ℕ) + (upperParts b : Multiset ℕ)
    parts.filter (fun a => a % 2 = p) = (lowerParts b : Multiset ℕ) ∧
    parts.filter (fun a => a % 2 ≠ p) = (upperParts b : Multiset ℕ) := by
  simp only [Multiset.filter_add]
  have h1 : (lowerParts b : Multiset ℕ).filter (fun a => a % 2 = p) = lowerParts b :=
    Multiset.filter_eq_self.mpr fun a ha => (lowerParts_mem hp b ha).2
  have h2 : (upperParts b : Multiset ℕ).filter (fun a => a % 2 = p) = 0 :=
    Multiset.filter_eq_nil.mpr fun a ha => (upperParts_mem hp b ha).2
  have h3 : (lowerParts b : Multiset ℕ).filter (fun a => a % 2 ≠ p) = 0 :=
    Multiset.filter_eq_nil.mpr fun a ha hn => hn (lowerParts_mem hp b ha).2
  have h4 : (upperParts b : Multiset ℕ).filter (fun a => a % 2 ≠ p) = upperParts b :=
    Multiset.filter_eq_self.mpr fun a ha => (upperParts_mem hp b ha).2
  simp [h1, h2, h3, h4]

private def toPartition {p l u n : ℕ} (hp : p ≤ 1)
    (x : {b : HalfBlocks p l u // blockWeight b = n}) : FixedFamily p l u n := by
  let b := x.val
  let parts := (lowerParts b : Multiset ℕ) + (upperParts b : Multiset ℕ)
  have hpos : ∀ a ∈ parts, 2 ≤ a := by
    intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact (lowerParts_mem hp b ha).1
    · exact (upperParts_mem hp b ha).1
  let q : Nat.Partition n :=
    ⟨parts, fun ha => by have := hpos _ ha; omega, by
      simpa [parts, blockWeight] using x.property⟩
  have hs := split_parts hp b
  refine ⟨q, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    have := hpos 1 h
    omega
  · change (parts.filter (fun a => a % 2 = p)).Nodup
    rw [hs.1, Multiset.coe_nodup]
    exact (lowerParts_strict b).imp (fun h => Nat.ne_of_lt h)
  · intro a ha c hc hpa hpc
    have ha' : a ∈ parts.filter (fun a => a % 2 = p) := Multiset.mem_filter.mpr ⟨ha, hpa⟩
    have hc' : c ∈ parts.filter (fun a => a % 2 ≠ p) := Multiset.mem_filter.mpr ⟨hc, hpc⟩
    rw [hs.1] at ha'
    rw [hs.2] at hc'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc'
    have := b.separated i j
    omega
  · change (parts.filter (fun a => a % 2 = p)).card = l
    rw [hs.1]
    simp [lowerParts]
  · change (parts.filter (fun a => a % 2 ≠ p)).card = u
    rw [hs.2]
    simp [upperParts]

private theorem sorted_unique {a b : List ℕ} (ha : a.Pairwise (· ≤ ·))
    (hb : b.Pairwise (· ≤ ·)) (h : (a : Multiset ℕ) = b) : a = b :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2)
    ha hb (Multiset.coe_eq_coe.mp h)

private theorem toPartition_injective {p l u n : ℕ} (hp : p ≤ 1) :
    Function.Injective (toPartition (p := p) (l := l) (u := u) (n := n) hp) := by
  intro x y h
  have he := congrArg (fun q : FixedFamily p l u n => q.val.parts) h
  change (lowerParts x.val : Multiset ℕ) + (upperParts x.val : Multiset ℕ) =
    (lowerParts y.val : Multiset ℕ) + (upperParts y.val : Multiset ℕ) at he
  have hl := congrArg (Multiset.filter (fun a : ℕ => a % 2 = p)) he
  have hu := congrArg (Multiset.filter (fun a : ℕ => a % 2 ≠ p)) he
  rw [(split_parts hp x.val).1, (split_parts hp y.val).1] at hl
  rw [(split_parts hp x.val).2, (split_parts hp y.val).2] at hu
  have hl' := sorted_unique ((lowerParts_strict x.val).imp Nat.le_of_lt)
    ((lowerParts_strict y.val).imp Nat.le_of_lt) hl
  have hu' := sorted_unique (upperParts_mono x.val) (upperParts_mono y.val) hu
  have hlf : x.val.lowerHalf = y.val.lowerHalf := by
    have hf := List.ofFn_injective hl'
    funext i
    have hi := congrFun hf i
    omega
  have huf : x.val.upperHalf = y.val.upperHalf := by
    have hf := List.ofFn_injective hu'
    funext i
    have hi := congrFun hf i
    omega
  apply Subtype.ext
  generalize hx : x.val = a at hlf huf ⊢
  generalize hy : y.val = b at hlf huf ⊢
  cases a
  cases b
  cases hlf
  cases huf
  rfl

/-- Index the sorted multiset at its specified cardinality. -/
private def sortedEntries (s : Multiset ℕ) {k : ℕ} (hk : s.card = k) : Fin k → ℕ :=
  fun i => (s.sort).get (Fin.cast (by rw [Multiset.length_sort, hk]) i)

private theorem sortedEntries_list (s : Multiset ℕ) {k : ℕ} (hk : s.card = k) :
    List.ofFn (sortedEntries s hk) = s.sort := by
  apply List.ext_getElem (by simpa using hk.symm.trans (Multiset.length_sort (s := s) (· ≤ ·)).symm)
  intro i hi hj
  rw [List.getElem_ofFn]
  rfl

private theorem sortedEntries_mem (s : Multiset ℕ) {k : ℕ} (hk : s.card = k) (i : Fin k) :
    sortedEntries s hk i ∈ s := by
  rw [← Multiset.mem_sort (r := (· ≤ ·))]
  rw [← sortedEntries_list s hk]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

private theorem sortedEntries_mono (s : Multiset ℕ) {k : ℕ} (hk : s.card = k) :
    Monotone (sortedEntries s hk) := by
  have h := Multiset.pairwise_sort s (· ≤ ·)
  rw [← sortedEntries_list s hk] at h
  intro i j hij
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact List.pairwise_ofFn.mp h hlt
  · rfl

private theorem sortedEntries_strict (s : Multiset ℕ) {k : ℕ} (hk : s.card = k)
    (hn : s.Nodup) : StrictMono (sortedEntries s hk) := by
  have h : (s.sort).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]
    exact hn
  rw [← sortedEntries_list s hk] at h
  have hi : Function.Injective (sortedEntries s hk) := by
    intro i j he
    have hget := List.nodup_iff_injective_get.mp h
    have he' : (List.ofFn (sortedEntries s hk)).get (Fin.cast (by simp) i) =
        (List.ofFn (sortedEntries s hk)).get (Fin.cast (by simp) j) := by
      simpa [List.get_ofFn] using he
    have hindex := congrArg (fun k : Fin (List.ofFn (sortedEntries s hk)).length => k.val)
      (hget he')
    exact Fin.ext hindex
  intro i j hij
  exact lt_of_le_of_ne (sortedEntries_mono s hk hij.le) (fun he => hij.ne (hi he))

private def sortedPreimage {p l u n : ℕ} (hp : p ≤ 1) (q : FixedFamily p l u n) :
    {x : {b : HalfBlocks p l u // blockWeight b = n} // toPartition hp x = q} := by
  let low := q.val.parts.filter (fun a => a % 2 = p)
  let high := q.val.parts.filter (fun a => a % 2 ≠ p)
  let a := sortedEntries low q.property.2.1
  let c := sortedEntries high q.property.2.2
  have ha (i : Fin l) : a i ∈ q.val.parts ∧ a i % 2 = p :=
    Multiset.mem_filter.mp (sortedEntries_mem low q.property.2.1 i)
  have hc (j : Fin u) : c j ∈ q.val.parts ∧ c j % 2 ≠ p :=
    Multiset.mem_filter.mp (sortedEntries_mem high q.property.2.2 j)
  have hpos (v : ℕ) (hv : v ∈ q.val.parts) : 2 ≤ v := by
    have h := q.val.parts_pos hv
    have hne : v ≠ 1 := fun h => q.property.1.1 (h ▸ hv)
    omega
  have haMono : StrictMono a := sortedEntries_strict low q.property.2.1 q.property.1.2.1
  have hcMono : Monotone c := sortedEntries_mono high q.property.2.2
  let b : HalfBlocks p l u :=
    { lowerHalf := fun i => a i / 2
      upperHalf := fun j => c j / 2
      lower_pos := fun i => by have := hpos _ (ha i).1; omega
      upper_pos := fun j => by have := hpos _ (hc j).1; omega
      lower_strict := by
        intro i j hij
        change a i / 2 < a j / 2
        have h := haMono hij
        have hi := (ha i).2
        have hj := (ha j).2
        omega
      upper_mono := fun i j hij => Nat.div_le_div_right (hcMono hij)
      separated := by
        intro i j
        have h := q.property.1.2.2 _ (ha i).1 _ (hc j).1 (ha i).2 (hc j).2
        have hi := (ha i).2
        have hj := (hc j).2
        omega }
  have hb1 : lowerParts b = List.ofFn a := by
    unfold lowerParts
    congr 1
    funext i
    change 2 * (a i / 2) + p = a i
    have := (ha i).2
    omega
  have hb2 : upperParts b = List.ofFn c := by
    unfold upperParts
    congr 1
    funext j
    change 2 * (c j / 2) + (1 - p) = c j
    have := (hc j).2
    omega
  have hparts : (lowerParts b : Multiset ℕ) + (upperParts b : Multiset ℕ) = q.val.parts := by
    rw [hb1, hb2]
    have haList : (List.ofFn a : Multiset ℕ) = low := by
      rw [show List.ofFn a = low.sort from sortedEntries_list low q.property.2.1]
      exact Multiset.sort_eq _ _
    have hcList : (List.ofFn c : Multiset ℕ) = high := by
      rw [show List.ofFn c = high.sort from sortedEntries_list high q.property.2.2]
      exact Multiset.sort_eq _ _
    exact (congrArg₂ (· + ·) haList hcList).trans (Multiset.filter_add_not _ _)
  have hw : blockWeight b = n := by
    have h := congrArg Multiset.sum hparts
    rw [Multiset.sum_add, Multiset.sum_coe, Multiset.sum_coe, q.val.parts_sum] at h
    exact h
  refine ⟨⟨b, hw⟩, ?_⟩
  exact Subtype.ext (Nat.Partition.ext hparts)

/-- A fixed-count family of Mathlib partitions is exactly the two half-blocks
with prescribed total weight. -/
def partitionBlocksEquiv (p l u n : ℕ) (hp : p ≤ 1) :
    FixedFamily p l u n ≃ {b : HalfBlocks p l u // blockWeight b = n} where
  toFun q := (sortedPreimage hp q).val
  invFun := toPartition hp
  left_inv q := (sortedPreimage hp q).property
  right_inv x := toPartition_injective hp (sortedPreimage hp (toPartition hp x)).property

def tupleSum {s : ℕ} (x : PositiveTuples s) : ℕ := ∑ i, x.val i

/-- Weight of the partition reconstructed from a normalized tuple. -/
def restoredWeight (p l u : ℕ) (x : PositiveTuples (l + u)) : ℕ :=
  2 * (tupleSum x + triangular l + u * upperOffset p l) + l * p + u * (1 - p)

private theorem blockWeight_restored {p l u : ℕ} (hp : p ≤ 1) (b : HalfBlocks p l u) :
    blockWeight b = restoredWeight p l u (staircaseEquiv p l u hp b) := by
  rw [blockWeight_eq, staircase_sum hp b]
  rfl

/-- The all-weight bridge, retaining both block counts and the unhalved weight. -/
def partitionTupleEquiv (p l u n : ℕ) (hp : p ≤ 1) :
    FixedFamily p l u n ≃ {x : PositiveTuples (l + u) // restoredWeight p l u x = n} :=
  (partitionBlocksEquiv p l u n hp).trans <|
    Equiv.subtypeEquiv (staircaseEquiv p l u hp) fun b => by rw [blockWeight_restored hp b]

/-- A partition's weight has the parity of its number of odd parts. In a fixed
family this is the lower count for A and the upper count for B. -/
theorem weight_mod_two_eq_odd_count {p l u n : ℕ} (hp : p ≤ 1)
    (q : FixedFamily p l u n) : n % 2 = (l * p + u * (1 - p)) % 2 := by
  have h := ((partitionTupleEquiv p l u n hp) q).property
  unfold restoredWeight at h
  omega

/-- At each half-weight m, either family's normalized tuple uses its weight
above the all-ones tuple, plus the corresponding fixed-block exponent. -/
def NormalizedAt (s exponent m : ℕ) :=
  {x : PositiveTuples s // tupleSum x + exponent = m + s}

private def prependPositive {s : ℕ} (a : ℕ) (tail : PositiveTuples s) :
    PositiveTuples (s + 1) := by
  let f : Fin (s + 1) → ℕ := Fin.cons (a + 1) (fun i => a + tail.val i)
  refine ⟨f, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · intro _
      refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · simp only [f, Fin.cons_zero, Fin.cons_succ]
        have := tail.property.2 j
        omega
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        change i.val + 1 ≤ 0 at h
        omega
      · intro h
        change i.val + 1 ≤ j.val + 1 at h
        simp only [f, Fin.cons_succ]
        exact Nat.add_le_add_left (tail.property.1 (show i ≤ j by
          change i.val ≤ j.val
          omega)) a
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [f]
    · simp only [f, Fin.cons_succ]
      exact Nat.add_pos_right _ (tail.property.2 i)

private def removeFirst {s : ℕ} (x : PositiveTuples (s + 1)) : PositiveTuples s :=
  ⟨fun i => x.val i.succ - (x.val 0 - 1),
    fun _ _ h => Nat.sub_le_sub_right (x.property.1 (Fin.succ_le_succ_iff.mpr h)) _,
    fun i => by
      have h := x.property.1 (Fin.zero_le i.succ)
      have h0 := x.property.2 0
      exact Nat.sub_pos_of_lt (by omega)⟩

private def positiveConsEquiv (s : ℕ) :
    PositiveTuples (s + 1) ≃ ℕ × PositiveTuples s where
  toFun x := (x.val 0 - 1, removeFirst x)
  invFun y := prependPositive y.1 y.2
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · have h := x.property.2 0
      change x.val 0 - 1 + 1 = x.val 0
      omega
    · change x.val 0 - 1 + (x.val i.succ - (x.val 0 - 1)) = x.val i.succ
      have h := x.property.1 (Fin.zero_le i.succ)
      omega
  right_inv := by
    rintro ⟨a, tail⟩
    apply Prod.ext
    · change a + 1 - 1 = a
      omega
    · apply Subtype.ext
      funext i
      change a + tail.val i - (a + 1 - 1) = tail.val i
      omega

/-- The first gap is the first entry minus one. Each later gap is the next
entry minus its predecessor. The inverse forms positive partial sums. -/
def gapsEquiv : (s : ℕ) → PositiveTuples s ≃ (Fin s → ℕ)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ⟨fun i => Fin.elim0 i,
        fun {i} => Fin.elim0 i, fun i => Fin.elim0 i⟩
      left_inv := fun _ => Subtype.ext (funext fun i => Fin.elim0 i)
      right_inv := fun _ => funext fun i => Fin.elim0 i }
  | s + 1 =>
    (positiveConsEquiv s).trans <|
      ((Equiv.refl ℕ).prodCongr (gapsEquiv s)).trans (Fin.consEquiv (fun _ => ℕ))

/-- The sum above the all-ones tuple counts each gap once for every subsequent
entry, including the entry at which the gap is taken. -/
def gapWeight {s : ℕ} (g : Fin s → ℕ) : ℕ :=
  ∑ i, (s - i.val) * g i

private theorem tupleSum_prepend {s : ℕ} (a : ℕ) (tail : PositiveTuples s) :
    tupleSum (prependPositive a tail) = (s + 1) * a + 1 + tupleSum tail := by
  simp only [tupleSum, prependPositive, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id]
  ring

theorem tupleSum_eq_gapWeight {s : ℕ} (x : PositiveTuples s) :
    tupleSum x = s + gapWeight (gapsEquiv s x) := by
  induction s with
  | zero => simp [tupleSum, gapWeight]
  | succ s ih =>
      let y := positiveConsEquiv s x
      have h := (positiveConsEquiv s).symm_apply_apply x
      change prependPositive y.1 y.2 = x at h
      conv_lhs => rw [← h, tupleSum_prepend, ih y.2]
      change (s + 1) * y.1 + 1 + (s + gapWeight (gapsEquiv s y.2)) =
        s + 1 + gapWeight (Fin.cons y.1 (gapsEquiv s y.2))
      unfold gapWeight
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Nat.sub_zero,
        Fin.val_succ, Nat.add_sub_add_right]
      omega

/-- The coefficient model uses nonnegative gap tuples with weights
`s, s-1, ..., 1` and the family's fixed exponent. -/
def WeightedGapsAt (s exponent m : ℕ) :=
  {g : Fin s → ℕ // gapWeight g + exponent = m}

def normalizedGapsEquiv (s exponent m : ℕ) :
    NormalizedAt s exponent m ≃ WeightedGapsAt s exponent m :=
  Equiv.subtypeEquiv (gapsEquiv s) fun x => by
    rw [tupleSum_eq_gapWeight]
    omega

end AlanaziParity

namespace AlanaziOdd

open AlanaziParity

noncomputable section

/-- Convention (A) for either family whose distinct lower block is required. -/
def InConventionA {n : ℕ} (p : ℕ) (q : Nat.Partition n) : Prop :=
  InSeparatedFamily p q ∧ 0 < lowerCount p q

def count (p n : ℕ) : ℕ := Nat.card {q : Nat.Partition n // InConventionA p q}

def aExponent (j u : ℕ) : ℕ := j + u + (triangular j + u * j + j / 2)

def bExponent (l k : ℕ) : ℕ := l * (l + 1) / 2 + k * l + k / 2

theorem triangular_twice (j : ℕ) : 2 * triangular j + j = j * j := by
  have h : triangular j * 2 = j * (j - 1) := by
    rw [triangular, Fin.sum_univ_eq_sum_range (fun i : ℕ => i) j]
    exact Finset.sum_range_id_mul_two j
  cases j with
  | zero => simp [triangular]
  | succ j =>
    rw [Nat.succ_sub_one] at h
    calc
      _ = triangular (j + 1) * 2 + (j + 1) := by ring
      _ = _ := by rw [h]; ring

theorem aExponent_twice {j u : ℕ} (hj : Odd j) :
    2 * aExponent j u + 1 = j * j + 2 * (u * j) + 2 * (j + u) := by
  have htri := triangular_twice j
  have hmod := Nat.odd_iff.mp hj
  unfold aExponent
  omega

theorem bExponent_twice {l k : ℕ} (hk : Odd k) :
    2 * bExponent l k + 1 = l * (l + 1) + 2 * (k * l) + k := by
  have hmod := Nat.odd_iff.mp hk
  have hl : (l * (l + 1)) % 2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod l 1 2]
    have hm := Nat.mod_lt l (by decide : 0 < 2)
    rcases show l % 2 = 0 ∨ l % 2 = 1 by omega with h | h <;> simp [h]
  unfold bExponent
  omega

private theorem bExponent_shift {l k : ℕ} (hl : 0 < l) :
    bExponent l k = l + k + (triangular l + k * upperOffset 0 l + k / 2) := by
  have htri := triangular_twice l
  have h1 : l * (l + 1) = l * l + l := by ring
  have hoff : l = upperOffset 0 l + 1 := by simp [upperOffset]; omega
  have h2 : k * l = k * upperOffset 0 l + k := by
    calc
      k * l = k * (upperOffset 0 l + 1) := congrArg (k * ·) hoff
      _ = _ := by ring
  rw [bExponent, h1, h2]
  omega

def aGapEquiv (j u m : ℕ) (hj : Odd j) :
    FixedFamily 1 j u (2 * m + 1) ≃ WeightedGapsAt (j + u) (aExponent j u) m :=
  (partitionTupleEquiv 1 j u (2 * m + 1) (by decide)).trans <|
    (Equiv.subtypeEquiv (Equiv.refl _) fun t => by
      change restoredWeight 1 j u t = 2 * m + 1 ↔ tupleSum t + aExponent j u = m + (j + u)
      have hmod := Nat.odd_iff.mp hj
      simp only [restoredWeight, aExponent, upperOffset, Nat.sub_self, Nat.sub_zero,
        Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      omega).trans (normalizedGapsEquiv _ _ _)

def bGapEquiv (l k m : ℕ) (hl : 0 < l) (hk : Odd k) :
    FixedFamily 0 l k (2 * m + 1) ≃ WeightedGapsAt (l + k) (bExponent l k) m :=
  (partitionTupleEquiv 0 l k (2 * m + 1) (by decide)).trans <|
    (Equiv.subtypeEquiv (Equiv.refl _) fun t => by
      change restoredWeight 0 l k t = 2 * m + 1 ↔ tupleSum t + bExponent l k = m + (l + k)
      have hmod := Nat.odd_iff.mp hk
      simp only [restoredWeight, bExponent_shift hl, Nat.sub_zero,
        Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      omega).trans (normalizedGapsEquiv _ _ _)

theorem odd_lower {j u m : ℕ} (q : FixedFamily 1 j u (2 * m + 1)) : Odd j := by
  have h := weight_mod_two_eq_odd_count (by decide : (1 : ℕ) ≤ 1) q
  simp at h
  exact Nat.odd_iff.mpr (by omega)

theorem odd_upper {l k m : ℕ} (q : FixedFamily 0 l k (2 * m + 1)) : Odd k := by
  have h := weight_mod_two_eq_odd_count (by decide : (0 : ℕ) ≤ 1) q
  simp at h
  exact Nat.odd_iff.mpr (by omega)

theorem length_le_half {p m : ℕ} {q : Nat.Partition (2 * m + 1)}
    (hq : InSeparatedFamily p q) : q.parts.card ≤ m := by
  have bound (s : Multiset ℕ) (hs : ∀ a ∈ s, 2 ≤ a) : 2 * s.card ≤ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := hs a (Multiset.mem_cons_self _ _)
      have hb := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  have h := bound q.parts fun a ha => by
    have hp := q.parts_pos ha
    have hne : a ≠ 1 := fun he => hq.1 (he ▸ ha)
    omega
  rw [q.parts_sum] at h
  omega

end

end AlanaziOdd
