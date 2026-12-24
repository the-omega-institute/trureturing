/- GID: D5/S3/Combinatorics/Partitions/KumarEquationOneFive/DurfeeStep
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:pure-combinatorics)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Fin]
   utility: none
   digest: The bottom-up Durfee cut and three-letter regrouping form a local weighted step. -/

import D5.S3.Combinatorics.Partitions.FerrersRowCoordinates
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Partitions.KumarEquationOneFive

open D5.S3.Combinatorics.Partitions.FerrersRowCoordinates (Rows rowList rowList_sorted)
open scoped BigOperators

/-! ## Bottom-up Durfee cut -/

private def row {h w : ℕ} (B : Rows h w) (i : Fin h) : ℕ := (B.val i).val

private theorem row_le {h w : ℕ} (B : Rows h w) (i : Fin h) : row B i ≤ w :=
  Nat.le_of_lt_succ (B.val i).isLt

private theorem row_anti {h w : ℕ} (B : Rows h w) : Antitone (row B) :=
  fun _ _ hij => B.property hij

private def rowsOf {h w : ℕ} (f : Fin h → ℕ) (hw : ∀ i, f i ≤ w)
    (ha : Antitone f) : Rows h w :=
  ⟨fun i => ⟨f i, Nat.lt_succ_of_le (hw i)⟩, fun _ _ hij => ha hij⟩

private theorem rows_ext {h w : ℕ} {B C : Rows h w}
    (heq : ∀ i, row B i = row C i) : B = C :=
  Subtype.ext (funext fun i => Fin.ext (heq i))

/-- Area in the ambient row coordinates, including the padded zero rows. -/
def area {h w : ℕ} (B : Rows h w) : ℕ := ∑ i, (B.val i).val

/-- The number of rows below the cut. -/
abbrev CutIndex (c r : ℕ) := {d : ℕ // 1 ≤ d ∧ d ≤ min c r}

/-- The rows to the right of the core, followed by the rows below the core. -/
private abbrev Pieces {c r : ℕ} (d : CutIndex c r) :=
  Rows (r - d.val) (d.val - 1) × Rows d.val (c - d.val)

private abbrev Cut (c r : ℕ) := Σ d : CutIndex c r, Pieces d

private theorem index_le_width {c r : ℕ} (d : CutIndex c r) : d.val ≤ c :=
  (le_min_iff.mp d.property.2).1

private theorem index_le_height {c r : ℕ} (d : CutIndex c r) : d.val ≤ r :=
  (le_min_iff.mp d.property.2).2

/-- The first `k` rows clear the candidate core. The inequality uses addition
so that it tests the signed candidate width even when `k < r - c`. -/
private def clears {c r : ℕ} (B : Rows r (c - 1)) (k : ℕ) : Prop :=
  ∀ i : Fin r, i.val < k → c + k ≤ row B i + r

private noncomputable def topCount {c r : ℕ} (B : Rows r (c - 1)) : ℕ := by
  classical
  exact Nat.findGreatest (clears B) r

private theorem topCount_le {c r : ℕ} (B : Rows r (c - 1)) : topCount B ≤ r := by
  classical
  exact Nat.findGreatest_le r

private theorem topCount_clears {c r : ℕ} (B : Rows r (c - 1)) :
    clears B (topCount B) := by
  classical
  apply Nat.findGreatest_spec (m := 0) (Nat.zero_le r)
  intro i hi
  omega

private theorem topCount_lt {c r : ℕ} (hc : 0 < c) (hr : 0 < r)
    (B : Rows r (c - 1)) : topCount B < r := by
  by_contra! hn
  have heq : topCount B = r := Nat.le_antisymm (topCount_le B) hn
  let i : Fin r := ⟨0, hr⟩
  have hi : i.val < topCount B := by
    change 0 < topCount B
    omega
  have h := topCount_clears B i hi
  have hw := row_le B i
  omega

private theorem le_topCount {c r k : ℕ} {B : Rows r (c - 1)} (hk : k ≤ r)
    (hB : clears B k) : k ≤ topCount B := by
  classical
  exact Nat.le_findGreatest hk hB

private noncomputable def cutIndex {c r : ℕ} (hc : 0 < c) (hr : 0 < r)
    (B : Rows r (c - 1)) : CutIndex c r :=
  ⟨r - topCount B, by
    have hlt := topCount_lt hc hr B
    refine ⟨by omega, le_min_iff.mpr ⟨?_, Nat.sub_le _ _⟩⟩
    by_cases hcr : c ≤ r
    · have hl : r - c ≤ topCount B :=
        le_topCount (Nat.sub_le r c) (fun i _ => by omega)
      omega
    · omega⟩

private theorem cutIndex_top {c r : ℕ} (hc : 0 < c) (hr : 0 < r)
    (B : Rows r (c - 1)) : r - (cutIndex hc hr B).val = topCount B := by
  change r - (r - topCount B) = topCount B
  have h := topCount_le B
  omega

private def CutBounds {c r : ℕ} (B : Rows r (c - 1)) (d : CutIndex c r) : Prop :=
  (∀ i : Fin r, i.val < r - d.val → c - d.val ≤ row B i) ∧
  (∀ i : Fin r, r - d.val ≤ i.val → row B i ≤ c - d.val)

private theorem cutIndex_bounds {c r : ℕ} (hc : 0 < c) (hr : 0 < r)
    (B : Rows r (c - 1)) : CutBounds B (cutIndex hc hr B) := by
  let d := cutIndex hc hr B
  have hd := index_le_width d
  have hdr := index_le_height d
  have htop : r - d.val = topCount B := cutIndex_top hc hr B
  change CutBounds B d
  constructor
  · intro i hi
    have h := topCount_clears B i (by omega)
    omega
  · intro i hi
    by_contra! hn
    let k : Fin r := ⟨topCount B, topCount_lt hc hr B⟩
    have hki : k ≤ i := by
      change topCount B ≤ i.val
      omega
    have hrow := row_anti B hki
    have hclears : clears B (topCount B + 1) := by
      intro j hj
      have hjk : j ≤ k := by
        change j.val ≤ topCount B
        omega
      have hrow' := row_anti B hjk
      omega
    have hmax := le_topCount (Nat.succ_le_of_lt (topCount_lt hc hr B)) hclears
    omega

private theorem cutIndex_unique {c r : ℕ} (hc : 0 < c) (hr : 0 < r)
    {B : Rows r (c - 1)} {d : CutIndex c r} (hb : CutBounds B d) :
    cutIndex hc hr B = d := by
  have hdc := index_le_width d
  have hdr := index_le_height d
  have hd0 := d.property.1
  have htop := topCount_clears B
  have hle : r - d.val ≤ topCount B :=
    le_topCount (Nat.sub_le _ _) (fun i hi => by
      have h := hb.1 i hi
      omega)
  have hge : topCount B ≤ r - d.val := by
    by_contra! hn
    let i : Fin r := ⟨r - d.val, by omega⟩
    have h₁ := hb.2 i (le_refl _)
    have h₂ := htop i (show i.val < topCount B from hn)
    omega
  apply Subtype.ext
  change r - topCount B = d.val
  omega

private def topRow {c r : ℕ} (d : CutIndex c r) (i : Fin (r - d.val)) : Fin r :=
  ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩

private def bottomRow {c r : ℕ} (d : CutIndex c r) (j : Fin d.val) : Fin r :=
  ⟨r - d.val + j.val, by have := index_le_height d; have := j.isLt; omega⟩

private def splitAt {c r : ℕ} (B : Rows r (c - 1)) (d : CutIndex c r)
    (hb : CutBounds B d) : Pieces d :=
  (rowsOf (fun i => row B (topRow d i) - (c - d.val))
    (fun i => by
      have := row_le B (topRow d i)
      have := index_le_width d
      have := d.property.1
      omega)
    (fun i j hij => Nat.sub_le_sub_right (row_anti B (show topRow d i ≤ topRow d j from hij)) _),
   rowsOf (fun j => row B (bottomRow d j))
    (fun j => hb.2 (bottomRow d j) (Nat.le_add_right _ _))
    (fun i j hij => row_anti B
      (show bottomRow d i ≤ bottomRow d j from Nat.add_le_add_left hij _)))

private def joinRow {c r : ℕ} (d : CutIndex c r) (P : Pieces d) (i : Fin r) : ℕ :=
  if h : i.val < r - d.val then
    row P.1 ⟨i.val, h⟩ + (c - d.val)
  else
    row P.2 ⟨i.val - (r - d.val), by
      have := index_le_height d
      have := i.isLt; omega⟩

private theorem joinRow_top {c r : ℕ} (d : CutIndex c r) (P : Pieces d)
    (i : Fin (r - d.val)) : joinRow d P (topRow d i) = row P.1 i + (c - d.val) := by
  exact dite_eq_left i.isLt

private theorem joinRow_bottom {c r : ℕ} (d : CutIndex c r) (P : Pieces d)
    (j : Fin d.val) : joinRow d P (bottomRow d j) = row P.2 j := by
  unfold joinRow
  have hn : ¬ (bottomRow d j).val < r - d.val :=
    not_lt_of_ge (Nat.le_add_right (r - d.val) j.val)
  rw [dite_eq_right hn]
  apply congrArg (row P.2)
  apply Fin.ext
  exact Nat.add_sub_cancel_left _ _

private def join {c r : ℕ} (d : CutIndex c r) (P : Pieces d) : Rows r (c - 1) :=
  rowsOf (joinRow d P)
    (fun i => by
      have hd := index_le_width d
      have hd0 := d.property.1
      unfold joinRow
      split
      · rename_i h
        have hb := row_le P.1 ⟨i.val, h⟩
        omega
      · have hb := row_le P.2 ⟨i.val - (r - d.val), by
          have := index_le_height d
          have := i.isLt; omega⟩
        omega)
    (by
      intro i j hij
      change i.val ≤ j.val at hij
      unfold joinRow
      split <;> split
      · exact Nat.add_le_add_right (row_anti P.1 hij) _
      · omega
      · exact le_trans (row_le P.2 _) (Nat.le_add_left _ _)
      · exact row_anti P.2 (Nat.sub_le_sub_right hij _))

private theorem join_bounds {c r : ℕ} (d : CutIndex c r) (P : Pieces d) :
    CutBounds (join d P) d := by
  constructor
  · intro i hi
    change c - d.val ≤ joinRow d P i
    rw [joinRow, dite_eq_left hi]
    exact Nat.le_add_left _ _
  · intro i hi
    change joinRow d P i ≤ c - d.val
    rw [joinRow, dite_eq_right (not_lt_of_ge hi)]
    exact row_le P.2 _

private theorem join_splitAt {c r : ℕ} (B : Rows r (c - 1)) (d : CutIndex c r)
    (hb : CutBounds B d) : join d (splitAt B d hb) = B := by
  apply rows_ext
  intro i
  change joinRow d (splitAt B d hb) i = row B i
  unfold joinRow
  split
  · rename_i hi
    change row B i - (c - d.val) + (c - d.val) = row B i
    exact Nat.sub_add_cancel (hb.1 i hi)
  · rename_i hi
    let j : Fin d.val := ⟨i.val - (r - d.val), by
      have := index_le_height d
      have := i.isLt; omega⟩
    change row B (bottomRow d j) = row B i
    apply congrArg (row B)
    apply Fin.ext
    change r - d.val + (i.val - (r - d.val)) = i.val
    omega

private theorem splitAt_join {c r : ℕ} (d : CutIndex c r) (P : Pieces d)
    (hb : CutBounds (join d P) d) : splitAt (join d P) d hb = P := by
  apply Prod.ext
  · apply rows_ext
    intro i
    change joinRow d P (topRow d i) - (c - d.val) = row P.1 i
    rw [joinRow_top, Nat.add_sub_cancel]
  · apply rows_ext
    intro j
    exact joinRow_bottom d P j

private theorem splitAt_sigma_congr {c r : ℕ} (B : Rows r (c - 1))
    {d e : CutIndex c r} (he : d = e) (hd : CutBounds B d) (hb : CutBounds B e) :
    (⟨d, splitAt B d hd⟩ : Cut c r) = ⟨e, splitAt B e hb⟩ := by
  subst e
  rfl

/-- The first local Durfee cut, with row gluing as its inverse. -/
private noncomputable def durfeeCut {c r : ℕ} (hc : 0 < c) (hr : 0 < r) :
    Rows r (c - 1) ≃ Cut c r where
  toFun B := ⟨cutIndex hc hr B, splitAt B (cutIndex hc hr B) (cutIndex_bounds hc hr B)⟩
  invFun x := join x.1 x.2
  left_inv B := join_splitAt B (cutIndex hc hr B) (cutIndex_bounds hc hr B)
  right_inv := by
    rintro ⟨d, P⟩
    have hb := join_bounds d P
    have he := cutIndex_unique hc hr hb
    exact (splitAt_sigma_congr _ he (cutIndex_bounds hc hr (join d P)) hb).trans
      (congrArg (Sigma.mk d) (splitAt_join d P hb))

private theorem sum_univ_split {r k d : ℕ} (h : k + d = r) (f : Fin r → ℕ) :
    ∑ i, f i =
      (∑ i : Fin k, f ⟨i.val, by have := i.isLt; omega⟩) +
      ∑ j : Fin d, f ⟨k + j.val, by have := j.isLt; omega⟩ := by
  subst r
  exact Fin.sum_univ_add f

private theorem join_area {c r : ℕ} (d : CutIndex c r) (P : Pieces d) :
    area (join d P) = area P.1 + area P.2 + (r - d.val) * (c - d.val) := by
  have hsum : r - d.val + d.val = r := Nat.sub_add_cancel (index_le_height d)
  change (∑ i, joinRow d P i) = _
  rw [sum_univ_split hsum]
  change ((∑ i, joinRow d P (topRow d i)) + ∑ j, joinRow d P (bottomRow d j)) = _
  simp only [joinRow_top, joinRow_bottom, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, area, row]
  exact Nat.add_right_comm _ _ _

/-- The cut partitions the area into the two residual diagrams and the core. -/
private theorem area_durfeeCut {c r : ℕ} (hc : 0 < c) (hr : 0 < r) (B : Rows r (c - 1)) :
    let x := durfeeCut hc hr B
    area B = area x.2.1 + area x.2.2 + (r - x.1.val) * (c - x.1.val) := by
  let e := durfeeCut hc hr
  let x := e B
  have h : join x.1 x.2 = B := e.symm_apply_apply B
  exact (congrArg area h).symm.trans (join_area x.1 x.2)

/-! ## Three-letter interleavings -/

/-- Words with the given numbers of ones and zeros, respectively. -/
private abbrev Binary (ones zeros : ℕ) :=
  {w : List Bool // w.count true = ones ∧ w.count false = zeros}

private theorem binary_length (w : List Bool) :
    w.length = w.count true + w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private def rowLengths : List Bool → List ℕ
  | [] => []
  | false :: w => rowLengths w
  | true :: w => w.count false :: rowLengths w

private theorem rowLengths_length (w : List Bool) :
    (rowLengths w).length = w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [rowLengths, ih]

private theorem rowLengths_bound (w : List Bool) :
    ∀ x ∈ rowLengths w, x ≤ w.count false := by
  induction w with
  | nil => simp [rowLengths]
  | cons b w ih =>
    cases b
    · intro x hx
      exact (ih x hx).trans (by simp)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · simpa using ih x hx

private theorem rowLengths_sorted (w : List Bool) :
    (rowLengths w).Pairwise (· ≥ ·) := by
  induction w with
  | nil => exact List.Pairwise.nil
  | cons b w ih =>
    cases b
    · exact ih
    · exact List.pairwise_cons.mpr ⟨rowLengths_bound w, ih⟩

/-- Before writing the next one, consume enough zeros to leave its row length. -/
private def writeRows : ℕ → List ℕ → List Bool
  | b, [] => List.replicate b false
  | b, x :: xs => List.replicate (b - x) false ++ true :: writeRows x xs

private theorem rowLengths_prefix (b : ℕ) (w : List Bool) :
    rowLengths (List.replicate b false ++ w) = rowLengths w := by
  induction b with
  | zero => rfl
  | succ b ih => simpa only [List.replicate_succ, List.cons_append, rowLengths] using ih

private theorem writeRows_spec (xs : List ℕ) (b : ℕ)
    (hs : xs.Pairwise (· ≥ ·)) (hb : ∀ x ∈ xs, x ≤ b) :
    (writeRows b xs).count true = xs.length ∧ (writeRows b xs).count false = b ∧
      rowLengths (writeRows b xs) = xs := by
  induction xs generalizing b with
  | nil =>
    have h := rowLengths_prefix b []
    simp [rowLengths] at h
    simp [writeRows, List.count_replicate, h]
  | cons x xs ih =>
    obtain ⟨hbound, htail⟩ := List.pairwise_cons.mp hs
    obtain ⟨ht, hf, hrows⟩ := ih x htail hbound
    have hx : x ≤ b := hb x (by simp)
    simp [writeRows, List.count_append, List.count_replicate, ht, hf, rowLengths_prefix,
      rowLengths, hrows, Nat.sub_add_cancel hx]

private theorem writeRows_rowLengths (w : List Bool) :
    writeRows (w.count false) (rowLengths w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · have hcount : (false :: w).count false = w.count false + 1 := by
        simp
      rw [hcount]
      change writeRows (w.count false + 1) (rowLengths w) = false :: w
      cases h : rowLengths w with
      | nil =>
        rw [h] at ih
        simpa only [writeRows, List.replicate_succ] using congrArg (List.cons false) ih
      | cons x xs =>
        have hx : x ≤ w.count false := rowLengths_bound w x (by simp [h])
        have hsub : w.count false + 1 - x = (w.count false - x) + 1 := by omega
        rw [writeRows, hsub, List.replicate_succ, List.cons_append]
        rw [h, writeRows] at ih
        exact congrArg (List.cons false) ih
    · simpa [rowLengths, writeRows] using congrArg (List.cons true) ih

private theorem rowList_bound {a b : ℕ} (R : Rows a b) :
    ∀ x ∈ rowList R, x ≤ b := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact Nat.le_of_lt_succ (R.val i).isLt

private def readRows {a b : ℕ} (w : Binary a b) : Rows a b :=
  let xs := rowLengths w.val
  have hlen : xs.length = a := (rowLengths_length w.val).trans w.property.1
  ⟨fun i => ⟨xs[i.val]'(by rw [hlen]; exact i.isLt),
      Nat.lt_succ_of_le (w.property.2 ▸ rowLengths_bound w.val _ (List.getElem_mem _))⟩,
    fun i j hij => by
      change xs[j.val]'(by rw [hlen]; exact j.isLt) ≤
        xs[i.val]'(by rw [hlen]; exact i.isLt)
      rcases lt_or_eq_of_le hij with h | rfl
      · exact (List.pairwise_iff_getElem.mp (rowLengths_sorted w.val)) _ _ _ _ h
      · exact le_rfl⟩

private theorem rowList_readRows {a b : ℕ} (w : Binary a b) :
    rowList (readRows w) = rowLengths w.val := by
  apply List.ext_getElem
  · simp [rowList, rowLengths_length, w.property.1]
  · intro n hn _
    simp only [rowList, List.getElem_ofFn]
    rfl

private theorem rowList_injective {a b : ℕ} :
    Function.Injective (rowList (H := a) (U := b)) := by
  intro R S h
  have he := List.ofFn_inj.mp h
  apply Subtype.ext
  funext i
  exact Fin.ext (congrFun he i)

private def writeBinary {a b : ℕ} (R : Rows a b) : Binary a b :=
  let h := writeRows_spec (rowList R) b
    (List.sortedGE_iff_pairwise.mp (rowList_sorted R)) (rowList_bound R)
  ⟨writeRows b (rowList R), ⟨by simpa [rowList] using h.1, h.2.1⟩⟩

/-- The row lengths count the zeros after the corresponding ones. -/
private def rowsBinary (a b : ℕ) : Rows a b ≃ Binary a b where
  toFun := writeBinary
  invFun := readRows
  left_inv R := by
    apply rowList_injective
    exact (rowList_readRows (writeBinary R)).trans
      (writeRows_spec (rowList R) b
        (List.sortedGE_iff_pairwise.mp (rowList_sorted R)) (rowList_bound R)).2.2
  right_inv w := by
    apply Subtype.ext
    change writeRows b (rowList (readRows w)) = w.val
    rw [rowList_readRows]
    exact (congrArg (fun n => writeRows n (rowLengths w.val)) w.property.2.symm).trans
      (writeRows_rowLengths w.val)

/-- The number of inversions with a one before a zero. -/
private def binaryInv : List Bool → ℕ
  | [] => 0
  | false :: w => binaryInv w
  | true :: w => w.count false + binaryInv w

private theorem rowLengths_sum (w : List Bool) : (rowLengths w).sum = binaryInv w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [rowLengths, binaryInv, ih]

/-- The binary encoding preserves area. -/
private theorem inv_rowsBinary {a b : ℕ} (R : Rows a b) :
    binaryInv (rowsBinary a b R).val = area R := by
  rw [← rowLengths_sum]
  change (rowLengths (writeRows b (rowList R))).sum = area R
  rw [(writeRows_spec (rowList R) b
    (List.sortedGE_iff_pairwise.mp (rowList_sorted R)) (rowList_bound R)).2.2]
  simp [rowList, area, List.sum_ofFn]

/-- The letters in a three-letter word, ordered zero, one, two. -/
private inductive Letter
  | zero | one | two
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

/-- The parameters count twos, ones, and zeros, in that order. -/
private abbrev Ternary (a b c : ℕ) :=
  {w : List Letter // w.count .two = a ∧ w.count .one = b ∧ w.count .zero = c}

private def mask {α : Type} (decode : α → Option Bool) (selected : Bool)
    (w : List α) : List Bool :=
  w.map (fun x => if decode x = none then selected else !selected)

private def payload {α : Type} (decode : α → Option Bool) (w : List α) : List Bool :=
  w.filterMap decode

/-- Write the singleton letter at its marked positions and fill the rest in order. -/
private def fill {α : Type} (special : α) (embed : Bool → α) (selected : Bool) :
    List Bool → List Bool → List α
  | [], _ => []
  | b :: bs, bits =>
    if b = selected then special :: fill special embed selected bs bits
    else match bits with
      | [] => []
      | bit :: rest => embed bit :: fill special embed selected bs rest

private theorem read_fill {α : Type} (decode : α → Option Bool) (special : α)
    (embed : Bool → α) (selected : Bool) (hs : decode special = none)
    (he : ∀ b, decode (embed b) = some b)
    (m bits : List Bool) (hlen : bits.length = m.count (!selected)) :
    mask decode selected (fill special embed selected m bits) = m ∧
      payload decode (fill special embed selected m bits) = bits := by
  simp only [mask, payload]
  induction m generalizing bits with
  | nil =>
    cases bits with
    | nil => exact ⟨rfl, rfl⟩
    | cons b bs => simp at hlen
  | cons b bs ih =>
    cases selected <;> cases b
    · have h : bits.length = bs.count true := by simpa using hlen
      obtain ⟨hm, hp⟩ := ih bits h
      simp at hm
      simp [fill, hs, hm, hp]
    · cases bits with
      | nil => simp at hlen
      | cons bit rest =>
        have h : rest.length = bs.count true := by simpa using hlen
        obtain ⟨hm, hp⟩ := ih rest h
        simp at hm
        simp [fill, he, hm, hp]
    · cases bits with
      | nil => simp at hlen
      | cons bit rest =>
        have h : rest.length = bs.count false := by simpa using hlen
        obtain ⟨hm, hp⟩ := ih rest h
        simp at hm
        simp [fill, he, hm, hp]
    · have h : bits.length = bs.count false := by simpa using hlen
      obtain ⟨hm, hp⟩ := ih bits h
      simp at hm
      simp [fill, hs, hm, hp]

private theorem fill_read {α : Type} (decode : α → Option Bool) (special : α)
    (embed : Bool → α) (selected : Bool)
    (hr : ∀ x, (decode x).elim special embed = x) (w : List α) :
    fill special embed selected (mask decode selected w) (payload decode w) = w := by
  simp only [mask, payload]
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases hd : decode x with
    | none =>
      have h : special = x := by simpa [hd] using hr x
      simpa [hd, fill] using congrArg (fun tail => (special :: tail : List α)) ih |>.trans
        (congrArg (fun head => head :: w) h)
    | some b =>
      have h : embed b = x := by simpa [hd] using hr x
      cases selected <;> simp_all [fill]

private def leftDecode : Letter → Option Bool
  | .zero => none
  | .one => some false
  | .two => some true

private def leftEmbed : Bool → Letter
  | false => .one
  | true => .two

private def rightDecode : Letter → Option Bool
  | .zero => some false
  | .one => some true
  | .two => none

private def rightEmbed : Bool → Letter
  | false => .zero
  | true => .one

private theorem left_counts (w : List Letter) :
    (mask leftDecode false w).count true = w.count .two + w.count .one ∧
    (mask leftDecode false w).count false = w.count .zero ∧
    (payload leftDecode w).count true = w.count .two ∧
    (payload leftDecode w).count false = w.count .one := by
  induction w with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons x w ih =>
    cases x <;>
      simp [mask, payload, leftDecode, List.filterMap_cons] at ih ⊢ <;>
      omega

private theorem right_counts (w : List Letter) :
    (mask rightDecode true w).count true = w.count .two ∧
    (mask rightDecode true w).count false = w.count .one + w.count .zero ∧
    (payload rightDecode w).count true = w.count .one ∧
    (payload rightDecode w).count false = w.count .zero := by
  induction w with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons x w ih =>
    cases x <;>
      simp [mask, payload, rightDecode, List.filterMap_cons] at ih ⊢ <;>
      omega

private theorem read_fill_left {a b c : ℕ} (p : Binary (a + b) c × Binary a b) :
    let w := fill Letter.zero leftEmbed false p.1.val p.2.val
    mask leftDecode false w = p.1.val ∧ payload leftDecode w = p.2.val := by
  have hlen : p.2.val.length = p.1.val.count true :=
    (binary_length _).trans (by rw [p.2.property.1, p.2.property.2, p.1.property.1])
  exact read_fill leftDecode Letter.zero leftEmbed false rfl
    (by intro bit; cases bit <;> rfl) p.1.val p.2.val hlen

private theorem read_fill_right {a b c : ℕ} (p : Binary a (b + c) × Binary b c) :
    let w := fill Letter.two rightEmbed true p.1.val p.2.val
    mask rightDecode true w = p.1.val ∧ payload rightDecode w = p.2.val := by
  have hlen : p.2.val.length = p.1.val.count false :=
    (binary_length _).trans (by rw [p.2.property.1, p.2.property.2, p.1.property.2])
  exact read_fill rightDecode Letter.two rightEmbed true rfl
    (by intro bit; cases bit <;> rfl) p.1.val p.2.val hlen

/-- Merge the positive-letter mask and its payload in order. -/
private def leftReading (a b c : ℕ) : (Binary (a + b) c × Binary a b) ≃ Ternary a b c where
  toFun p := by
    let w := fill Letter.zero leftEmbed false p.1.val p.2.val
    obtain ⟨hm, hp⟩ := read_fill_left p
    obtain ⟨_, hz, ht, ho⟩ := left_counts w
    rw [show mask leftDecode false w = p.1.val from hm] at hz
    rw [show payload leftDecode w = p.2.val from hp] at ht ho
    exact ⟨w, ht.symm.trans p.2.property.1, ho.symm.trans p.2.property.2,
      hz.symm.trans p.1.property.2⟩
  invFun w := by
    obtain ⟨hm, hz, ht, ho⟩ := left_counts w.val
    obtain ⟨ha, hb, hc⟩ := w.property
    exact (⟨mask leftDecode false w.val, hm.trans (congrArg₂ Nat.add ha hb), hz.trans hc⟩,
      ⟨payload leftDecode w.val, ht.trans ha, ho.trans hb⟩)
  left_inv p := Prod.ext (Subtype.ext (read_fill_left p).1) (Subtype.ext (read_fill_left p).2)
  right_inv w := by
    apply Subtype.ext
    exact fill_read leftDecode Letter.zero leftEmbed false (by intro x; cases x <;> rfl) w.val

/-- Mark the positions of two and read the remaining letters in order. -/
private def rightReading (a b c : ℕ) : (Binary a (b + c) × Binary b c) ≃ Ternary a b c where
  toFun p := by
    let w := fill Letter.two rightEmbed true p.1.val p.2.val
    obtain ⟨hm, hp⟩ := read_fill_right p
    obtain ⟨ht, _, ho, hz⟩ := right_counts w
    rw [show mask rightDecode true w = p.1.val from hm] at ht
    rw [show payload rightDecode w = p.2.val from hp] at ho hz
    exact ⟨w, ht.symm.trans p.1.property.1, ho.symm.trans p.2.property.1,
      hz.symm.trans p.2.property.2⟩
  invFun w := by
    obtain ⟨ht, hm, ho, hz⟩ := right_counts w.val
    obtain ⟨ha, hb, hc⟩ := w.property
    exact (⟨mask rightDecode true w.val, ht.trans ha, hm.trans (congrArg₂ Nat.add hb hc)⟩,
      ⟨payload rightDecode w.val, ho.trans hb, hz.trans hc⟩)
  left_inv p := Prod.ext (Subtype.ext (read_fill_right p).1) (Subtype.ext (read_fill_right p).2)
  right_inv w := by
    apply Subtype.ext
    exact fill_read rightDecode Letter.two rightEmbed true (by intro x; cases x <;> rfl) w.val

/-- The total number of inversions of types (1,0), (2,0), and (2,1). -/
private def ternaryInv : List Letter → ℕ
  | [] => 0
  | .zero :: w => ternaryInv w
  | .one :: w => w.count .zero + ternaryInv w
  | .two :: w => w.count .zero + w.count .one + ternaryInv w

private theorem inv_left (w : List Letter) :
    binaryInv (mask leftDecode false w) + binaryInv (payload leftDecode w) = ternaryInv w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases left_counts w with ⟨_, hz, _, ho⟩
    cases x <;>
      simp [mask, payload, leftDecode, List.filterMap_cons, binaryInv, ternaryInv] at ih hz ho ⊢ <;>
      omega

private theorem inv_right (w : List Letter) :
    binaryInv (mask rightDecode true w) + binaryInv (payload rightDecode w) = ternaryInv w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases right_counts w with ⟨_, hm, _, hz⟩
    cases x <;>
      simp [mask, payload, rightDecode, List.filterMap_cons, binaryInv, ternaryInv] at ih hm hz ⊢ <;>
      omega

/-- Both binary readings of a ternary word count all its inversions. -/
private theorem inv_readings {a b c : ℕ} (w : Ternary a b c) :
    let l := (leftReading a b c).symm w
    let r := (rightReading a b c).symm w
    (binaryInv l.1.val + binaryInv l.2.val = ternaryInv w.val) ∧
    (binaryInv r.1.val + binaryInv r.2.val = ternaryInv w.val) :=
  ⟨inv_left w.val, inv_right w.val⟩

/-- Regroup a common interleaving with a twos, b ones, and c zeros. -/
private def rectangles (a b c : ℕ) :
    (Rows (a + b) c × Rows a b) ≃ (Rows a (b + c) × Rows b c) :=
  ((rowsBinary (a + b) c).prodCongr (rowsBinary a b)).trans
    ((leftReading a b c).trans (rightReading a b c).symm) |>.trans
      ((rowsBinary a (b + c)).symm.prodCongr (rowsBinary b c).symm)

private theorem area_rectangles {a b c : ℕ} (p : Rows (a + b) c × Rows a b) :
    let q := rectangles a b c p
    area p.1 + area p.2 = area q.1 + area q.2 := by
  let w := leftReading a b c (rowsBinary (a + b) c p.1, rowsBinary a b p.2)
  obtain ⟨hl, hr⟩ := inv_readings w
  change binaryInv (((leftReading a b c).symm w).1.val) +
    binaryInv (((leftReading a b c).symm w).2.val) = ternaryInv w.val at hl
  dsimp only [w] at hl
  rw [Equiv.symm_apply_apply] at hl
  rw [inv_rowsBinary, inv_rowsBinary] at hl
  let q := rectangles a b c p
  have hq :
      area q.1 + area q.2 =
        binaryInv (((rightReading a b c).symm w).1.val) +
        binaryInv (((rightReading a b c).symm w).2.val) := by
    rw [← inv_rowsBinary q.1, ← inv_rowsBinary q.2]
    simp only [q, rectangles, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.apply_symm_apply, w]
  exact hl.trans (hq.trans hr).symm

private def rowsCongr {a a' b b' : ℕ} (ha : a = a') (hb : b = b') :
    Rows a b ≃ Rows a' b' := by
  subst a' b'
  exact Equiv.refl _

private theorem area_rowsCongr {a a' b b' : ℕ} (ha : a = a') (hb : b = b') (R : Rows a b) :
    area (rowsCongr ha hb R) = area R := by
  subst a' b'
  rfl

private theorem regroup_width {s c d : ℕ} (hd : d ≤ c) (hc : c ≤ s) :
    (c - d) + (s - c) = s - d := by omega

/-- The rectangle equivalence of the local construction, for every d ≤ c ≤ s. -/
private def threeLetter {s c d : ℕ} (hd : d ≤ c) (hc : c ≤ s) :
    (Rows c (s - c) × Rows d (c - d)) ≃ (Rows d (s - d) × Rows (c - d) (s - c)) :=
  ((rowsCongr (Nat.add_sub_of_le hd).symm rfl).prodCongr (Equiv.refl _)).trans
    (rectangles d (c - d) (s - c)) |>.trans
      ((rowsCongr rfl (regroup_width hd hc)).prodCongr (Equiv.refl _))

/-- The two pairs of rectangles have exactly the same total area. -/
private theorem area_threeLetter {s c d : ℕ} (hd : d ≤ c) (hc : c ≤ s)
    (p : Rows c (s - c) × Rows d (c - d)) :
    let q := threeLetter hd hc p
    area p.1 + area p.2 = area q.1 + area q.2 := by
  simpa only [threeLetter, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    area_rowsCongr] using
      (area_rectangles (rowsCongr (Nat.add_sub_of_le hd).symm (b := s - c) rfl p.1, p.2))

/-! ## Local weighted step -/

namespace DurfeeStep

/-- The current state consists of its upper rectangle and the diagram yet to cut. -/
abbrev State (s c r : ℕ) := Rows c (s - c) × Rows r (c - 1)

/-- A chosen cut, the child state, and the decoration for the transition. -/
abbrev Step (s c r : ℕ) :=
  Σ d : CutIndex c r, State s d.val (r - d.val) × Rows (c - d.val) (s - c)

/-- State area with the offset for the remaining sum. -/
def weight {s c r : ℕ} (X : State s c r) : ℕ :=
  area X.1 + area X.2 + (s - c) * r

/-- Child weight plus the area and offset of this transition. -/
def stepWeight {s c r : ℕ} (Y : Step s c r) : ℕ :=
  weight Y.2.1 + (s - c) * Y.1.val + area Y.2.2

private def stepFiber {s c r : ℕ} (hc : c ≤ s) (d : CutIndex c r) :
    (Pieces d × Rows c (s - c)) ≃ (State s d.val (r - d.val) × Rows (c - d.val) (s - c)) :=
  let e := threeLetter (le_min_iff.mp d.property.2).1 hc
  { toFun := fun p =>
      let q := e (p.2, p.1.2)
      ((q.1, p.1.1), q.2)
    invFun := fun q =>
      let p := e.symm (q.1.1, q.2)
      ((q.1.2, p.2), p.1)
    left_inv := by
      rintro ⟨⟨R, Q⟩, A⟩
      change ((R, (e.symm (e (A, Q))).2), (e.symm (e (A, Q))).1) = ((R, Q), A)
      rw [Equiv.symm_apply_apply]
    right_inv := by
      rintro ⟨⟨A', R⟩, T⟩
      change (((e (e.symm (A', T))).1, R), (e (e.symm (A', T))).2) = ((A', R), T)
      rw [Equiv.apply_symm_apply] }

/-- One positive step of the recursion. Its inverse first undoes the three-letter
reading and then glues the two Durfee pieces. -/
private noncomputable def localStepEquiv {s c r : ℕ} (hc : c ≤ s) (hc0 : 0 < c) (hr : 0 < r) :
    State s c r ≃ Step s c r :=
  ((Equiv.prodComm _ _).trans ((durfeeCut hc0 hr).prodCongr (Equiv.refl _))).trans
    ((Equiv.sigmaProdDistrib Pieces _).trans (Equiv.sigmaCongrRight (stepFiber hc)))

private theorem localStepEquiv_apply {s c r : ℕ} (hc : c ≤ s) (hc0 : 0 < c) (hr : 0 < r)
    (X : State s c r) :
    let cut := durfeeCut hc0 hr X.2
    let regroup := threeLetter (le_min_iff.mp cut.1.property.2).1 hc (X.1, cut.2.2)
    localStepEquiv hc hc0 hr X = ⟨cut.1, ((regroup.1, cut.2.1), regroup.2)⟩ :=
  rfl

private theorem shift_eq {s c r d : ℕ} (hdc : d ≤ c) (hdr : d ≤ r) (hcs : c ≤ s) :
    (s - c) * r + (r - d) * (c - d) = (s - d) * (r - d) + (s - c) * d := by
  have hs : s - d = (s - c) + (c - d) := by omega
  calc
    (s - c) * r + (r - d) * (c - d) =
        (s - c) * ((r - d) + d) + (r - d) * (c - d) := by
          rw [Nat.sub_add_cancel hdr]
    _ = (s - d) * (r - d) + (s - c) * d := by rw [hs]; ring

/-- The child weight plus the shifted decoration area equals the original weight. -/
private theorem weight_localStep {s c r : ℕ} (hc : c ≤ s) (hc0 : 0 < c) (hr : 0 < r)
    (X : State s c r) :
    weight X = stepWeight (localStepEquiv hc hc0 hr X) := by
  let cut := durfeeCut hc0 hr X.2
  let d := cut.1
  have hdc : d.val ≤ c := (le_min_iff.mp d.property.2).1
  have hdr : d.val ≤ r := (le_min_iff.mp d.property.2).2
  let z := threeLetter hdc hc (X.1, cut.2.2)
  have hcut : area X.2 = area cut.2.1 + area cut.2.2 +
      (r - d.val) * (c - d.val) := area_durfeeCut hc0 hr X.2
  have hread : area X.1 + area cut.2.2 = area z.1 + area z.2 :=
    area_threeLetter hdc hc (X.1, cut.2.2)
  rw [localStepEquiv_apply]
  change area X.1 + area X.2 + (s - c) * r =
    area z.1 + area cut.2.1 + (s - d.val) * (r - d.val) + (s - c) * d.val + area z.2
  rw [hcut]
  have hshift := shift_eq hdc hdr hc
  omega

private theorem area_zero_height {w : ℕ} (R : Rows 0 w) : area R = 0 := by
  simp [area]

/-- At zero remaining size, keep the entire upper rectangle as the last decoration. -/
private def terminalEquiv (s c : ℕ) : State s c 0 ≃ Rows c (s - c) where
  toFun := Prod.fst
  invFun A := (A, ⟨fun i => i.elim0, fun i _ _ => i.elim0⟩)
  left_inv X := by
    apply Prod.ext
    · rfl
    · exact Subtype.ext (funext fun i => i.elim0)
  right_inv _ := rfl

private theorem weight_terminal {s c : ℕ} (X : State s c 0) :
    weight X = area (terminalEquiv s c X) := by
  simp [weight, terminalEquiv, area_zero_height]

/-- One Durfee transition with its pointwise weight law. -/
noncomputable def localStep {s c r : ℕ} (hc : c ≤ s) (hc0 : 0 < c) (hr : 0 < r) :
    {e : State s c r ≃ Step s c r // ∀ X, weight X = stepWeight (e X)} :=
  ⟨localStepEquiv hc hc0 hr, weight_localStep hc hc0 hr⟩

/-- The final decoration with its pointwise weight law. -/
def terminal (s c : ℕ) :
    {e : State s c 0 ≃ Rows c (s - c) // ∀ X, weight X = area (e X)} :=
  ⟨terminalEquiv s c, weight_terminal⟩

end DurfeeStep

end D5.S3.Combinatorics.Partitions.KumarEquationOneFive
