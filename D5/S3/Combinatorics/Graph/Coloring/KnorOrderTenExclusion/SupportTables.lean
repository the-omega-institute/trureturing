/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/SupportTables
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/SingleSupport.one_support_coefficient_cover
   digest: Check support coverage and automorphisms on the survivor conflict graph. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.Support

/-! Check support coverage and automorphisms on the survivor conflict graph. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def Rule.Bounded (r : Rule) : Prop :=
  r.first < 32768 ∧ r.second < 32768 ∧ r.forbid < 32768 ∧ r.forbidBoth < 32768

def Rule.swap (r : Rule) : Rule := ⟨r.second, r.first, r.forbid, r.forbidBoth⟩

theorem Rule.swap_bounded {r : Rule} (h : r.Bounded) : r.swap.Bounded :=
  ⟨h.2.1, h.1, h.2.2⟩

theorem Rule.swap_valid {r : Rule} (h : r.Valid) : r.swap.Valid := by
  intro L c d hL hcd hfit
  apply h L d c hL hcd.symm
  simp only [Rule.fits, Rule.swap, Bool.and_eq_true, beq_iff_eq] at hfit ⊢
  rcases hfit with ⟨⟨⟨ht, hs⟩, hf⟩, hb⟩
  exact ⟨⟨⟨hs, ht⟩, by simpa only [Nat.lor_comm] using hf⟩, by
    rwa [Nat.land_comm (encode (supportOfColor L d))]⟩

def move (p : Equiv.Perm V) (s : Nat) : Nat :=
  encode ((decode s).map p.toEmbedding)

def Rule.move (p : Equiv.Perm V) (r : Rule) : Rule :=
  ⟨Support.move p r.first, Support.move p r.second,
    Support.move p r.forbid, Support.move p r.forbidBoth⟩

theorem Rule.move_bounded (p : Equiv.Perm V) (r : Rule) : (r.move p).Bounded :=
  ⟨encode_lt ((decode r.first).map p.toEmbedding),
    encode_lt ((decode r.second).map p.toEmbedding),
    encode_lt ((decode r.forbid).map p.toEmbedding),
    encode_lt ((decode r.forbidBoth).map p.toEmbedding)⟩

theorem encode_decode {s : Nat} (hs : s < 32768) : encode (decode s) = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [encode_bit]
  have he : (∃ v ∈ decode s, (v : Nat) = i) ↔ s.testBit i = true := by
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact mem_decode.mp hv
    · intro h
      have hi : i < 15 := by
        by_contra hn
        have hz : s.testBit i = false := Nat.testBit_eq_false_of_lt
          (hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 15 ≤ i)))
        simp [hz] at h
      exact ⟨⟨i, hi⟩, mem_decode.mpr h, rfl⟩
  simp only [he]
  cases s.testBit i <;> rfl

theorem disjoint_zero {s t : Nat} (hs : s < 32768) :
    s &&& t = 0 ↔ Disjoint (decode s) (decode t) := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro v hv ht
    have he := congrArg (fun x : Nat => x.testBit v.val) h
    rw [Nat.testBit_land, mem_decode.mp hv, mem_decode.mp ht] at he
    simp at he
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    by_cases hi : i < 15
    · let v : V := ⟨i, hi⟩
      cases hb : s.testBit i <;> cases hc : t.testBit i <;> simp
      have hs' : v ∈ decode s := mem_decode.mpr hb
      have ht' : v ∈ decode t := mem_decode.mpr hc
      exact (Finset.disjoint_left.mp h hs' ht').elim
    · have hz : s.testBit i = false :=
        Nat.testBit_eq_false_of_lt
          (hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 15 ≤ i)))
      simp [hz]

theorem land_lt15 {s t : Nat} (hs : s < 32768) : s &&& t < 32768 := by
  exact (Nat.and_le_left (n := s) (m := t)).trans_lt hs

theorem lor_lt15 {s t : Nat} (hs : s < 32768) (ht : t < 32768) : s ||| t < 32768 := by
  have he : (s ||| t) % 2^15 = s ||| t := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 15
    · simp [hi]
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 15 ≤ i)
      simp [hi, Nat.testBit_eq_false_of_lt (hs.trans_le hpow),
        Nat.testBit_eq_false_of_lt (ht.trans_le hpow)]
  rw [← he]
  exact Nat.mod_lt _ (by decide)

theorem Rule.fits_encode {r : Rule} (hr : r.Bounded) (S T : Finset V) :
    r.fits (encode S) (encode T) = true ↔
      decode r.first ⊆ S ∧ decode r.second ⊆ T ∧
      Disjoint (S ∪ T) (decode r.forbid) ∧ Disjoint (S ∩ T) (decode r.forbidBoth) := by
  have ho : encode S ||| encode T = encode (S ∪ T) := by
    rw [← encode_decode (lor_lt15 (encode_lt S) (encode_lt T)), decode_lor, decode_encode, decode_encode]
  have ha : encode S &&& encode T = encode (S ∩ T) := by
    rw [← encode_decode (land_lt15 (t := encode T) (encode_lt S)), decode_land,
      decode_encode, decode_encode]
  unfold Rule.fits
  simp only [Bool.and_eq_true, beq_iff_eq, ho, ha, submask_encode _ _ hr.1,
    submask_encode _ _ hr.2.1, disjoint_zero (encode_lt (S ∪ T)),
    disjoint_zero (encode_lt (S ∩ T)), decode_encode]
  tauto

theorem Rule.move_valid {r : Rule} (hr : r.Bounded) (h : r.Valid) (p : Equiv.Perm V)
    (hp : ∀ u v, G.Adj (p u) (p v) ↔ G.Adj u v) : (r.move p).Valid := by
  intro L c d hL hcd hfit
  let M (v : V) := L (p v)
  have hs (a : ℚ) (v : V) : v ∈ supportOfColor M a ↔ p v ∈ supportOfColor L a := by
    simp [supportOfColor, M]
  obtain ⟨hS, hT, hF, hB⟩ := (Rule.fits_encode (r.move_bounded p) _ _).mp hfit
  simp only [Rule.move, Support.move, decode_encode] at hS hT hF hB
  obtain ⟨z, hz, hz'⟩ := h M c d (fun v => hL (p v)) hcd
    ((Rule.fits_encode hr _ _).mpr (by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv
        exact (hs c v).mpr (hS (mem_map.mpr ⟨v, hv, rfl⟩))
      · intro v hv
        exact (hs d v).mpr (hT (mem_map.mpr ⟨v, hv, rfl⟩))
      · apply Finset.disjoint_left.mpr
        intro v huv hv
        apply Finset.disjoint_left.mp hF _ (mem_map.mpr ⟨v, hv, rfl⟩)
        rcases mem_union.mp huv with hc | hd
        · exact mem_union_left _ ((hs c v).mp hc)
        · exact mem_union_right _ ((hs d v).mp hd)
      · apply Finset.disjoint_left.mpr
        intro v huv hv
        apply Finset.disjoint_left.mp hB _ (mem_map.mpr ⟨v, hv, rfl⟩)
        exact mem_inter.mpr ⟨(hs c v).mp (mem_inter.mp huv).1,
          (hs d v).mp (mem_inter.mp huv).2⟩))
  refine ⟨fun v => z (p.symm v), fun v => ?_, fun u v huv => ?_⟩
  · simpa [M] using hz (p.symm v)
  · apply hz' _ _
    apply (hp _ _).mp
    simpa only [Equiv.apply_symm_apply] using huv

end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def fullTable (n : Nat) : Nat := 2^(2^n) - 1

def joinTable (n l r : Nat) : Nat :=
  (l &&& fullTable n) ||| (r <<< (2^n))

theorem test_fullTable (n s : Nat) : (fullTable n).testBit s = decide (s < 2^n) := by
  simp [fullTable]

theorem test_join_left {n s : Nat} (h : s < 2^n) (l r : Nat) :
    (joinTable n l r).testBit s = l.testBit s := by
  simp [joinTable, Nat.testBit_shiftLeft, test_fullTable, h, Nat.not_le_of_lt h]

theorem test_join_right {n s : Nat} (h : 2^n ≤ s) (l r : Nat) :
    (joinTable n l r).testBit s = r.testBit (s - 2^n) := by
  simp [joinTable, Nat.testBit_shiftLeft, test_fullTable, h, Nat.not_lt_of_ge h]

theorem pow_next (n : Nat) : 2^(n+1) = 2^n + 2^n := by
  rw [pow_succ]; omega

theorem test_high_left {n s : Nat} (h : s < 2^n) : s.testBit n = false :=
  Nat.testBit_eq_false_of_lt h

theorem test_high_right {n s : Nat} (h : 2^n ≤ s) (h' : s < 2^(n+1)) :
    s.testBit n = true := by
  have hs : s - 2^n < 2^n := by rw [pow_next] at h'; omega
  have he : s = 2^n + (s - 2^n) := by omega
  conv_lhs => rw [he]
  rw [Nat.testBit_two_pow_add_eq, test_high_left hs]
  rfl

def varTable : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i =>
    if i = n then joinTable n 0 (fullTable n)
    else let t := varTable n i; joinTable n t t

theorem test_var (n i s : Nat) (hs : s < 2^n) :
    (varTable n i).testBit s = s.testBit i := by
  induction n generalizing s with
  | zero =>
      have he : s = 0 := by simpa using hs
      subst s
      simp [varTable]
  | succ n ih =>
      rw [varTable]
      by_cases hl : s < 2^n
      · by_cases he : i = n
        · subst i
          rw [ite_eq_left rfl, test_join_left hl, test_high_left hl]
          simp
        · rw [ite_eq_right he, test_join_left hl]
          exact ih s hl
      · have hr : 2^n ≤ s := by omega
        have ht : s - 2^n < 2^n := by rw [pow_next] at hs; omega
        by_cases he : i = n
        · subst i
          rw [ite_eq_left rfl, test_join_right hr, test_fullTable, decide_eq_true ht,
            test_high_right hr hs]
        · rw [ite_eq_right he, test_join_right hr, ih _ ht]
          by_cases hi : i < n
          · have hx : s = 2^n + (s - 2^n) := by omega
            conv_rhs => rw [hx]
            exact (Nat.testBit_two_pow_add_gt hi _).symm
          · have hi' : n + 1 ≤ i := by omega
            have hz (t : Nat) (h : t < 2^(n+1)) : t.testBit i = false :=
              Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hi'))
            rw [hz s hs, hz _ (by rw [pow_next]; omega)]

def zeros (n : Nat) (s : Nat) : Nat :=
  (List.range n).foldr (fun i a =>
    if s.testBit i then a &&& (fullTable n ^^^ varTable n i) else a) (fullTable n)

def ones (n : Nat) (s : Nat) : Nat :=
  (List.range n).foldr (fun i a =>
    if s.testBit i then a &&& varTable n i else a) (fullTable n)

theorem test_maskFold (n m s : Nat) (hs : s < 2^n) (neg : Bool) (xs : List Nat) :
    ((xs.foldr (fun i a =>
      if m.testBit i then a &&& (if neg then fullTable n ^^^ varTable n i else varTable n i)
      else a) (fullTable n)).testBit s = true) ↔
    ∀ i ∈ xs, m.testBit i = true → s.testBit i = !neg := by
  induction xs with
  | nil => simp [test_fullTable, hs]
  | cons i xs ih =>
    rw [List.foldr_cons]
    cases hb : m.testBit i
    · simpa [hb, List.mem_cons] using ih
    · simp only [hb, ite_eq_left, Nat.testBit_land, Bool.and_eq_true, ih]
      have hz : ((if neg then fullTable n ^^^ varTable n i else varTable n i).testBit s = true) ↔
          s.testBit i = !neg := by
        cases neg <;> simp [test_fullTable, test_var, hs]
      rw [hz]
      simp only [List.mem_cons, forall_eq_or_imp, hb, forall_const]
      exact and_comm

theorem test_ones {n m s : Nat} (hm : m < 2^n) (hs : s < 2^n) :
    (ones n m).testBit s = true ↔ submask m s = true := by
  have h := test_maskFold n m s hs false (List.range n)
  change (ones n m).testBit s = true ↔ _ at h
  rw [h]
  simp only [List.mem_range, submask, beq_iff_eq, Bool.not_false]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    by_cases hi : i < n
    · cases hb : m.testBit i
      · simp
      · simp [h i hi hb]
    · rw [Nat.testBit_eq_false_of_lt (hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i)))]
      rfl
  · intro h i _ hi
    have he := congrArg (fun t : Nat => t.testBit i) h
    simpa [hi] using he

theorem test_zeros {n m s : Nat} (hm : m < 2^n) (hs : s < 2^n) :
    (zeros n m).testBit s = true ↔ s &&& m = 0 := by
  have h := test_maskFold n m s hs true (List.range n)
  change (zeros n m).testBit s = true ↔ _ at h
  rw [h]
  simp only [List.mem_range, Bool.not_true]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    by_cases hi : i < n
    · cases hb : m.testBit i
      · simp
      · simp [h i hi hb]
    · rw [Nat.testBit_eq_false_of_lt (hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i)))]
      simp
  · intro h i _ hi
    have he := congrArg (fun t : Nat => t.testBit i) h
    simpa [hi] using he

def count (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count s n + (s.testBit n).toNat

theorem count_filter (s n : Nat) :
    count s n = ((Finset.range n).filter fun i => s.testBit i = true).card := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
      rw [count, ih, Finset.range_add_one, Finset.filter_insert]
      cases h : s.testBit n <;> simp [h]

theorem count_decode (s : Nat) : count s 15 = (decode s).card := by
  rw [count_filter]
  let e : V ↪ Nat := ⟨Fin.val, Fin.val_injective⟩
  have h : (decode s).map e = (Finset.range 15).filter fun i => s.testBit i = true := by
    ext i
    simp only [mem_map, mem_decode, mem_filter, mem_range, e, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨a, ha, he⟩ => he ▸ ⟨a.isLt, ha⟩, fun ⟨hi, ha⟩ => ⟨⟨i, hi⟩, ha, rfl⟩⟩
  rw [← h, Finset.card_map]

theorem count_low {s n : Nat} (h : 2^n ≤ s) :
    count (s - 2^n) n = count s n := by
  have he : s = 2^n + (s - 2^n) := by omega
  have hb (i : Nat) (hi : i < n) : (s - 2^n).testBit i = s.testBit i := by
    conv_rhs => rw [he]
    exact (Nat.testBit_two_pow_add_gt hi _).symm
  rw [count_filter, count_filter]
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [hb i (Finset.mem_range.mp hi)]

def atMost : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, k =>
    if n+1 ≤ k then fullTable (n+1)
    else joinTable n (atMost n k) (if k = 0 then 0 else atMost n (k-1))

theorem count_le (s n : Nat) : count s n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [count]; cases s.testBit n <;> simp_all <;> omega

theorem test_atMost {n k s : Nat} (hs : s < 2^n) :
    (atMost n k).testBit s = true ↔ count s n ≤ k := by
  induction n generalizing s k with
  | zero =>
      have he : s = 0 := by simpa using hs
      simp [atMost, count, he]
  | succ n ih =>
      rw [atMost]
      by_cases hk : n+1 ≤ k
      · rw [ite_eq_left hk, test_fullTable, decide_eq_true hs]
        simp [le_trans (count_le s (n+1)) hk]
      · rw [ite_eq_right hk]
        by_cases hl : s < 2^n
        · rw [test_join_left hl, ih hl, count, test_high_left hl]
          rfl
        · have hr : 2^n ≤ s := by omega
          have ht : s - 2^n < 2^n := by rw [pow_next] at hs; omega
          rw [test_join_right hr, count, test_high_right hr hs]
          by_cases h0 : k = 0
          · subst k
            simp [ite_eq_left, Bool.toNat]
          · rw [ite_eq_right h0, ih ht, count_low hr]
            change count s n ≤ k - 1 ↔ count s n + 1 ≤ k
            omega

end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def maskedNot (x : Nat) : Nat := fullTable 15 ^^^ x

theorem test_not {s x : Nat} (hs : s < 32768) :
    (maskedNot x).testBit s = !x.testBit s := by
  rw [maskedNot, Nat.testBit_xor, test_fullTable, decide_eq_true (show s < 2^15 from hs)]
  cases x.testBit s <;> rfl

theorem test_not_true {s x : Nat} (hs : s < 32768) :
    (maskedNot x).testBit s = true ↔ ¬ x.testBit s = true := by
  rw [test_not hs]
  cases x.testBit s <;> simp

def unionTables {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun x acc => f x ||| acc) 0

theorem test_union {α : Type} (xs : List α) (f : α → Nat) (s : Nat) :
    (unionTables xs f).testBit s = true ↔ ∃ x ∈ xs, (f x).testBit s = true := by
  induction xs with
  | nil => simp [unionTables]
  | cons x xs ih =>
    change (f x ||| unionTables xs f).testBit s = true ↔ _
    simp [ih, List.mem_cons, or_and_right, exists_or]

theorem table_subset {t u s : Nat} (hs : s < 32768)
    (h : t &&& maskedNot u = 0) (ht : t.testBit s = true) : u.testBit s = true := by
  have he := congrArg (fun n : Nat => n.testBit s) h
  simp only [Nat.testBit_land, test_not hs, ht, Bool.true_and, Nat.zero_testBit] at he
  cases he' : u.testBit s <;> simp_all

def triangles : List Nat := [73, 4354, 18944]
def exterior : Nat := 9396
def cyclePairs : List Nat := [36, 1056, 1152, 144, 8208, 8196]
def core : Nat := 17219
def leftPart : Nat := 1044
def rightPart : Nat := 8352

def TriangleFree (s : Nat) : Prop := ∀ t ∈ triangles, submask t s = false
def HasExteriorEdge (s : Nat) : Prop := ∃ e ∈ cyclePairs, submask e s = true
def High (s : Nat) : Prop := TriangleFree s ∧ (decode s).card = 12
def AllowedShape (s : Nat) : Prop :=
  s = core ∨ s &&& exterior = leftPart ∨ s &&& exterior = rightPart

def triangleFreeTable := maskedNot (unionTables triangles (ones 15))
def exteriorEdgeTable := unionTables cyclePairs (ones 15)
def highTable := triangleFreeTable &&& atMost 15 12 &&& maskedNot (atMost 15 11)
def oneInputTable := triangleFreeTable &&& exteriorEdgeTable &&& atMost 15 11
def shapeTable :=
  2^core ||| (ones 15 leftPart &&& zeros 15 rightPart) |||
    (ones 15 rightPart &&& zeros 15 leftPart)
def mixedInputTable :=
  triangleFreeTable &&& maskedNot exteriorEdgeTable &&&
    (maskedNot (atMost 15 6) ||| (maskedNot (atMost 15 5) &&& maskedNot shapeTable))

theorem test_triangles {s : Nat} (hs : s < 32768) :
    triangleFreeTable.testBit s = true ↔ TriangleFree s := by
  rw [triangleFreeTable, test_not hs, Bool.not_eq_true']
  rw [← Bool.not_eq_true]
  rw [test_union]
  simp only [TriangleFree, not_exists, not_and]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [test_ones (by simp [triangles] at ht; rcases ht with rfl | rfl | rfl <;> decide) hs]
  exact Iff.of_eq (Bool.not_eq_true _)

theorem test_exterior {s : Nat} (hs : s < 32768) :
    exteriorEdgeTable.testBit s = true ↔ HasExteriorEdge s := by
  rw [exteriorEdgeTable, test_union]
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  exact test_ones (by
    simp [cyclePairs] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) hs

theorem test_high {s : Nat} (hs : s < 32768) :
    highTable.testBit s = true ↔ High s := by
  simp only [highTable, Nat.testBit_land, Bool.and_eq_true,
    test_triangles hs, test_not_true hs, test_atMost (n := 15) hs, count_decode, High]
  constructor
  · rintro ⟨⟨htri, hle⟩, hlt⟩
    exact ⟨htri, by omega⟩
  · rintro ⟨htri, he⟩
    exact ⟨⟨htri, by omega⟩, by omega⟩

theorem test_one {s : Nat} (hs : s < 32768) :
    oneInputTable.testBit s = true ↔
      TriangleFree s ∧ HasExteriorEdge s ∧ (decode s).card ≤ 11 := by
  simp only [oneInputTable, Nat.testBit_land, Bool.and_eq_true, test_triangles hs,
    test_exterior hs, test_atMost (n := 15) hs, count_decode]
  tauto

theorem oneRuleTable_spec (r : Rule) (hr : r.Bounded) {s : Nat} (hs : s < 32768) :
    (if r.second = 0 then ones 15 r.first &&& zeros 15 r.forbid else 0).testBit s = true ↔
    r.fits s 0 = true := by
  by_cases h : r.second = 0
  · simp [h, test_ones (n := 15) hr.1 hs, test_zeros (n := 15) hr.2.2.1 hs, Rule.fits, submask]
  · simp only [h, ite_false, Nat.zero_testBit, Bool.false_eq_true, Rule.fits, submask,
      Nat.and_zero, Nat.or_zero, Bool.and_eq_true, beq_iff_eq, Nat.zero_and]
    exact ⟨False.elim, fun ⟨⟨⟨_, he⟩, _⟩, _⟩ => h he.symm⟩

def oneRuleTable (r : Rule) : Nat :=
  if r.second = 0 then ones 15 r.first &&& zeros 15 r.forbid else 0

def rightRuleTable (r : Rule) (s : Nat) : Nat :=
  if submask r.first s && (s &&& r.forbid == 0) then
    ones 15 r.second &&& zeros 15 (r.forbid ||| (s &&& r.forbidBoth))
  else 0

theorem rightRuleTable_spec (r : Rule) (hr : r.Bounded) {s t : Nat}
    (hs : s < 32768) (ht : t < 32768) :
    (rightRuleTable r s).testBit t = true ↔ r.fits s t = true := by
  rw [rightRuleTable]
  have he : (s ||| t) &&& r.forbid = 0 ↔ s &&& r.forbid = 0 ∧ t &&& r.forbid = 0 := by
    rw [Nat.and_or_distrib_right, Nat.or_eq_zero_iff]
  have hb : t &&& (r.forbid ||| (s &&& r.forbidBoth)) = 0 ↔
      t &&& r.forbid = 0 ∧ s &&& t &&& r.forbidBoth = 0 := by
    rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff, ← Nat.land_assoc, Nat.land_comm t s]
  by_cases h : (submask r.first s && (s &&& r.forbid == 0)) = true
  · simp only [h, ite_eq_left, Nat.testBit_land, Bool.and_eq_true, test_ones (n := 15) hr.2.1 ht,
      test_zeros (n := 15) (lor_lt15 hr.2.2.1 (land_lt15 hs)) ht, hb, Rule.fits, beq_iff_eq, he]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    tauto
  · simp only [h, ite_false, Nat.zero_testBit, Bool.false_eq_true, Rule.fits,
      Bool.and_eq_true, beq_iff_eq, he]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    tauto

theorem coverage_one (rs : List Rule) (hb : ∀ r ∈ rs, r.Bounded)
    (h : oneInputTable &&& maskedNot (unionTables rs oneRuleTable) = 0) {s : Nat}
    (hs : s < 32768) (htri : TriangleFree s) (he : HasExteriorEdge s)
    (hc : (decode s).card ≤ 11) :
    ∃ r ∈ rs, r.fits s 0 = true := by
  obtain ⟨r, hr, hr'⟩ := (test_union _ _ _).mp
    (table_subset hs h ((test_one hs).mpr ⟨htri, he, hc⟩))
  exact ⟨r, hr, (oneRuleTable_spec r (hb r hr) hs).mp hr'⟩

theorem coverage_right (rs : List Rule) (hb : ∀ r ∈ rs, r.Bounded)
    (target s t : Nat) (hs : s < 32768) (ht : t < 32768)
    (h : target &&& maskedNot (unionTables rs (fun r => rightRuleTable r s)) = 0)
    (hw : target.testBit t = true) :
    ∃ r ∈ rs, r.fits s t = true := by
  obtain ⟨r, hr, hr'⟩ := (test_union _ _ _).mp (table_subset ht h hw)
  exact ⟨r, hr, (rightRuleTable_spec r (hb r hr) hs ht).mp hr'⟩

end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def perm (f g : V → V) (hf : Function.LeftInverse g f) (hg : Function.RightInverse g f) : Equiv.Perm V :=
  ⟨f, g, hf, hg⟩
def p0 := perm ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (by decide) (by decide)
theorem p0_adj : ∀ u v, G.Adj (p0 u) (p0 v) ↔ G.Adj u v := by decide +kernel
def p1 := perm ![0, 9, 10, 3, 4, 5, 6, 13, 14, 1, 2, 12, 11, 7, 8] ![0, 9, 10, 3, 4, 5, 6, 13, 14, 1, 2, 12, 11, 7, 8] (by decide) (by decide)
theorem p1_adj : ∀ u v, G.Adj (p1 u) (p1 v) ↔ G.Adj u v := by decide +kernel
def p2 := perm ![6, 8, 7, 3, 5, 4, 0, 2, 1, 14, 13, 11, 12, 10, 9] ![6, 8, 7, 3, 5, 4, 0, 2, 1, 14, 13, 11, 12, 10, 9] (by decide) (by decide)
theorem p2_adj : ∀ u v, G.Adj (p2 u) (p2 v) ↔ G.Adj u v := by decide +kernel
def p3 := perm ![6, 14, 13, 3, 5, 4, 0, 10, 9, 8, 7, 12, 11, 2, 1] ![6, 14, 13, 3, 5, 4, 0, 10, 9, 8, 7, 12, 11, 2, 1] (by decide) (by decide)
theorem p3_adj : ∀ u v, G.Adj (p3 u) (p3 v) ↔ G.Adj u v := by decide +kernel
def p4 := perm ![9, 0, 10, 11, 2, 7, 14, 13, 6, 1, 4, 12, 3, 5, 8] ![1, 9, 4, 12, 10, 13, 8, 5, 14, 0, 2, 3, 11, 7, 6] (by decide) (by decide)
theorem p4_adj : ∀ u v, G.Adj (p4 u) (p4 v) ↔ G.Adj u v := by decide +kernel
def p5 := perm ![9, 1, 4, 11, 2, 7, 14, 5, 8, 0, 10, 3, 12, 13, 6] ![9, 1, 4, 11, 2, 7, 14, 5, 8, 0, 10, 3, 12, 13, 6] (by decide) (by decide)
theorem p5_adj : ∀ u v, G.Adj (p5 u) (p5 v) ↔ G.Adj u v := by decide +kernel
def p6 := perm ![14, 6, 13, 11, 7, 2, 9, 10, 0, 8, 5, 12, 3, 4, 1] ![8, 14, 5, 12, 13, 10, 1, 4, 9, 6, 7, 3, 11, 2, 0] (by decide) (by decide)
theorem p6_adj : ∀ u v, G.Adj (p6 u) (p6 v) ↔ G.Adj u v := by decide +kernel
def p7 := perm ![14, 8, 5, 11, 7, 2, 9, 4, 1, 6, 13, 3, 12, 10, 0] ![14, 8, 5, 11, 7, 2, 9, 4, 1, 6, 13, 3, 12, 10, 0] (by decide) (by decide)
theorem p7_adj : ∀ u v, G.Adj (p7 u) (p7 v) ↔ G.Adj u v := by decide +kernel
def p8 := perm ![1, 0, 2, 12, 10, 13, 8, 7, 6, 9, 4, 11, 3, 5, 14] ![1, 0, 2, 12, 10, 13, 8, 7, 6, 9, 4, 11, 3, 5, 14] (by decide) (by decide)
theorem p8_adj : ∀ u v, G.Adj (p8 u) (p8 v) ↔ G.Adj u v := by decide +kernel
def p9 := perm ![1, 9, 4, 12, 10, 13, 8, 5, 14, 0, 2, 3, 11, 7, 6] ![9, 0, 10, 11, 2, 7, 14, 13, 6, 1, 4, 12, 3, 5, 8] (by decide) (by decide)
theorem p9_adj : ∀ u v, G.Adj (p9 u) (p9 v) ↔ G.Adj u v := by decide +kernel
def p10 := perm ![8, 6, 7, 12, 13, 10, 1, 2, 0, 14, 5, 11, 3, 4, 9] ![8, 6, 7, 12, 13, 10, 1, 2, 0, 14, 5, 11, 3, 4, 9] (by decide) (by decide)
theorem p10_adj : ∀ u v, G.Adj (p10 u) (p10 v) ↔ G.Adj u v := by decide +kernel
def p11 := perm ![8, 14, 5, 12, 13, 10, 1, 4, 9, 6, 7, 3, 11, 2, 0] ![14, 6, 13, 11, 7, 2, 9, 10, 0, 8, 5, 12, 3, 4, 1] (by decide) (by decide)
theorem p11_adj : ∀ u v, G.Adj (p11 u) (p11 v) ↔ G.Adj u v := by decide +kernel
def autos : List (Equiv.Perm V) := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11]
theorem autos_adj (p : Equiv.Perm V) (hp : p ∈ autos) :
    ∀ u v, G.Adj (p u) (p v) ↔ G.Adj u v := by
  simp only [autos, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p0_adj
  · exact p1_adj
  · exact p2_adj
  · exact p3_adj
  · exact p4_adj
  · exact p5_adj
  · exact p6_adj
  · exact p7_adj
  · exact p8_adj
  · exact p9_adj
  · exact p10_adj
  · exact p11_adj
def orbit (rs : List Rule) : List Rule :=
  autos.flatMap fun p => rs.map fun r => r.move p

theorem orbit_bounded (rs : List Rule) : ∀ r ∈ orbit rs, Rule.Bounded r := by
  intro r hr
  obtain ⟨p, _, h⟩ := List.mem_flatMap.mp hr
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp h
  exact w.move_bounded p

theorem orbit_valid (rs : List Rule) (hb : ∀ r ∈ rs, Rule.Bounded r)
    (hv : ∀ r ∈ rs, Rule.Valid r) : ∀ r ∈ orbit rs, Rule.Valid r := by
  intro r hr
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
  exact Rule.move_valid (hb w hw) (hv w hw) p (autos_adj p hp)

end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def highMasks : List Nat := [12223, 12279, 12286, 16063, 16119, 16126, 16317, 16373, 16380, 26559, 26615, 26622, 28095, 28151, 28158, 30399, 30455, 30462, 30653, 30709, 30716, 31935, 31991, 31998, 32189, 32245, 32252]

theorem highMasks_cover {s : Nat} (hs : s < 32768) (h : High s) : s ∈ highMasks := by
  have hcover : highTable &&& maskedNot (unionTables highMasks (fun a => 2^a)) = 0 :=
    by decide +kernel
  obtain ⟨a, ha, he⟩ := (test_union _ _ _).mp (table_subset hs hcover ((test_high hs).mpr h))
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at he
  exact he ▸ ha

theorem high_at_most {s : Nat} (hs : s < 32768) (ht : TriangleFree s) :
    (decode s).card ≤ 12 := by
  have hh : triangleFreeTable &&& maskedNot (atMost 15 12) = 0 := by decide +kernel
  have h := table_subset hs hh ((test_triangles hs).mpr ht)
  simpa [count_decode] using (test_atMost (n := 15) (k := 12) hs).mp h

theorem high_has_exterior {s : Nat} (hs : s < 32768) (ht : High s) :
    decode exterior ⊆ decode s := by
  have hh : highTable &&& maskedNot (ones 15 exterior) = 0 := by decide +kernel
  exact decode_subset ((test_ones (by decide : exterior < 2^15) hs).mp
    (table_subset hs hh ((test_high hs).mpr ht)))

end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem partitionExterior : leftPart ||| rightPart = exterior := by decide

private theorem shape_bits {s : Nat} (hs : s < 32768) :
    shapeTable.testBit s = true ↔ AllowedShape s := by
  have hex {a b : Nat} (h : a ||| b = exterior) (hd : a &&& b = 0) :
      (submask a s = true ∧ s &&& b = 0) ↔ s &&& exterior = a := by
    rw [← h, Nat.and_or_distrib_left]
    simp only [submask, beq_iff_eq]
    constructor
    · rintro ⟨ha, hb⟩
      rw [Nat.land_comm s a, ha, hb, Nat.or_zero]
    · intro he
      rw [← Nat.and_or_distrib_left] at he
      have ha := congrArg (fun n : Nat => n &&& a) he
      have hb := congrArg (fun n : Nat => n &&& b) he
      simp only [Nat.land_assoc, Nat.and_or_distrib_right, Nat.and_self, hd, Nat.or_zero,
        Nat.zero_or] at ha hb
      rw [Nat.land_comm b a, hd, Nat.or_zero] at ha
      exact ⟨by rwa [Nat.land_comm], hb⟩
  simp only [shapeTable, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true,
    Nat.testBit_two_pow, decide_eq_true_eq, test_ones (n := 15) (by decide : leftPart < 2^15) hs,
    test_ones (n := 15) (by decide : rightPart < 2^15) hs,
    test_zeros (n := 15) (by decide : leftPart < 2^15) hs,
    test_zeros (n := 15) (by decide : rightPart < 2^15) hs,
    hex partitionExterior (by decide), hex ((Nat.lor_comm _ _).trans partitionExterior) (by decide),
    AllowedShape]
  tauto

theorem mixedInputs_spec {s : Nat} (hs : s < 32768) :
    mixedInputTable.testBit s = true ↔
      TriangleFree s ∧ ¬ HasExteriorEdge s ∧
        (6 < (decode s).card ∨ ((decode s).card = 6 ∧ ¬ AllowedShape s)) := by
  simp only [mixedInputTable, Nat.testBit_land, Nat.testBit_lor, Bool.and_eq_true, Bool.or_eq_true,
    test_not_true hs, test_triangles hs, test_exterior hs, test_atMost (n := 15) hs,
    count_decode, shape_bits hs]
  constructor
  · rintro ⟨⟨htri, he⟩, hc | ⟨hc, hshape⟩⟩
    · exact ⟨htri, he, Or.inl (by omega)⟩
    · by_cases hlarge : 6 < (decode s).card
      · exact ⟨htri, he, Or.inl hlarge⟩
      · exact ⟨htri, he, Or.inr ⟨by omega, hshape⟩⟩
  · rintro ⟨htri, he, hc | ⟨hc, hshape⟩⟩
    · exact ⟨⟨htri, he⟩, Or.inl (by omega)⟩
    · exact ⟨⟨htri, he⟩, Or.inr ⟨by omega, hshape⟩⟩

end D5.S3.Combinatorics.Graph.Coloring.Knor.Support
