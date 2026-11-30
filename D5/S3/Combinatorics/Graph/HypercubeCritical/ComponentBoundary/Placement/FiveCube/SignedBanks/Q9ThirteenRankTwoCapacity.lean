/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenRankTwoCapacity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenRankTwoCapacity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rank-two leaf labels bound the combined selected-even capacity in Cases 33 and 51. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27ChosenRed

/-! Selected-even capacity for the two rank-two layouts with three mixed banks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenRankTwoCapacity

open Q9SharedContactCNF (Word)
open Q9FourteenCounterCounts (chosenWords)
open Q9MonochromaticProfiles (Mask)
open Q9ThirteenCase43LeafCounts (Pair)
open private indices leafWord pairWord from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27WordCapacity
open private bankWord mem_bankWord chosenDisplacements markFrom testBit_blocked from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenRankOneCapacity

/-- The two rank-two layouts. -/
inductive Layout
  | case33
  | case51
  deriving DecidableEq

/-- Unsigned transverse rows for the red banks. -/
def redRows : Layout → List (Mask × Pair)
  | .case33 => [(0, (2, 1)), (3, (1, 1)), (5, (1, 0)), (8, (2, 1)),
      (10, (0, 2)), (11, (1, 1)), (12, (0, 1)), (13, (1, 0)), (15, (0, 1))]
  | .case51 => [(0, (2, 2)), (3, (1, 2)), (5, (1, 0)), (6, (0, 1)),
      (8, (2, 2)), (11, (1, 2)), (13, (1, 0)), (14, (0, 1))]

def blueMasks : Layout → List Nat
  | .case33 => [0, 1, 2, 3, 4, 6, 7, 9, 12, 14]
  | .case51 => [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 15]

def mixedMasks : Layout → List Nat
  | .case33 => [0, 3, 12]
  | .case51 => [0, 3, 5]

def bound : Layout → Nat
  | .case33 => 127
  | .case51 => 124

def rowValue (row label : Pair) : ZMod 3 := row.1 * label.1 + row.2 * label.2

private def oddMask (p : Mask) : Bool := (BitVec.ofNat 4 p.val).cpop.toNat % 2 == 1

private inductive RedPosition
  | leaf (i : Fin 5)
  | center
  | pair (i j : Fin 5)

private def redPositions (p : Mask) : List RedPosition :=
  if oddMask p then
    .center :: indices.flatMap (fun i =>
      (indices.filter fun j => decide (i < j)).map (.pair i))
  else indices.map .leaf

private def freeWord : RedPosition → BitVec 5
  | .leaf i => leafWord i
  | .center => 31
  | .pair i j => pairWord i j

private def occupied (values : Fin 5 → ZMod 3) : RedPosition → Bool
  | .leaf i => decide (values i ≠ 0)
  | .center => decide ((indices.map values).sum ≠ 0)
  | .pair i j => decide (values i ≠ values j)

private def redFree (p : Mask) (values : Fin 5 → ZMod 3) : List (BitVec 5) :=
  ((redPositions p).filter (occupied values)).map freeWord

/-- The exact selected-even red word list determined by the five aligned labels. -/
def chosenRed (layout : Layout) (labels : Fin 5 → Pair) : List Word :=
  (redRows layout).flatMap fun (p, row) =>
    (redFree p (fun i => rowValue row (labels i))).map (bankWord p.val)

/-- Each red transverse bank has at least one selected word. -/
def AllRedActive (layout : Layout) (labels : Fin 5 → Pair) : Prop :=
  ∀ entry ∈ redRows layout, ∃ w ∈ chosenRed layout labels, w.toNat / 32 = entry.1.val

private def forbidden (layout : Layout) (labels : Fin 5 → Pair) : Nat :=
  (chosenRed layout labels).foldl (markFrom chosenDisplacements) 0

private def unblocked (mixed : List Nat) (blocked : Nat) (w : Word) : Bool :=
  !blocked.testBit w.toNat &&
    (!mixed.contains (w.toNat / 32) ||
      mixed.all fun q => !blocked.testBit (32 * q + w.toNat % 32))

private def blueCandidates (layout : Layout) : List Word :=
  chosenWords.filter fun w => (blueMasks layout).contains (w.toNat / 32)

/-- All selected-even blue words left by red contacts and mixed-bank synchronization. -/
def availableBlue (layout : Layout) (labels : Fin 5 → Pair) : List Word :=
  (blueCandidates layout).filter (unblocked (mixedMasks layout) (forbidden layout labels))

private def label (d : Fin 9) : Pair :=
  (⟨d.val % 3, Nat.mod_lt _ (by decide)⟩,
    ⟨d.val / 3, (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).2 d.isLt⟩)

private theorem label_surjective : Function.Surjective label := by
  rintro ⟨x, y⟩
  change Fin 3 at x y
  have hx := x.isLt
  have hy := y.isLt
  refine ⟨⟨x.val + 3 * y.val, by omega⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
  · change (x.val + 3 * y.val) % 3 = x.val
    omega
  · change (x.val + 3 * y.val) / 3 = y.val
    omega

private def digit (code i : Nat) : Fin 9 :=
  ⟨code / 9 ^ i % 9, Nat.mod_lt _ (by decide)⟩

private def decode (code : Nat) (i : Fin 5) : Pair := label (digit code i.val)

private theorem decode_surjective : ∀ labels : Fin 5 → Pair, ∃ code < 9 ^ 5,
    decode code = labels := by
  intro labels
  choose ds hds using fun i => label_surjective (labels i)
  let a := (ds 0).val
  let b := (ds 1).val
  let c := (ds 2).val
  let d := (ds 3).val
  let e := (ds 4).val
  let code := a + 9 * b + 81 * c + 729 * d + 6561 * e
  have ha : a < 9 := (ds 0).isLt
  have hb : b < 9 := (ds 1).isLt
  have hc : c < 9 := (ds 2).isLt
  have hd : d < 9 := (ds 3).isLt
  have he : e < 9 := (ds 4).isLt
  refine ⟨code, by change code < 59049; dsimp [code]; omega, ?_⟩
  funext i
  rw [← hds i]
  apply congrArg label
  apply Fin.ext
  fin_cases i
  all_goals
    change code / _ % 9 = _
    dsimp [code] at *
    first
    | change (a + 9*b + 81*c + 729*d + 6561*e) / 1 % 9 = a; omega
    | change (a + 9*b + 81*c + 729*d + 6561*e) / 9 % 9 = b; omega
    | change (a + 9*b + 81*c + 729*d + 6561*e) / 81 % 9 = c; omega
    | change (a + 9*b + 81*c + 729*d + 6561*e) / 729 % 9 = d; omega
    | change (a + 9*b + 81*c + 729*d + 6561*e) / 6561 % 9 = e; omega

private def merge (parts : List Nat) : Nat := parts.foldr (· ||| ·) 0

private theorem bit_merge (parts : List Nat) (k : Nat) :
    (merge parts).testBit k = parts.any (fun b => b.testBit k) := by
  induction parts with
  | nil => simp [merge]
  | cons a parts ih => simpa [merge] using congrArg (a.testBit k || ·) ih

private def domain (width : Nat) : Nat := 2 ^ width - 1

private def block (width : Nat) (j : Fin 9) (bits : Nat) : Nat :=
  (bits &&& domain width) <<< (j.val * width)

private theorem bit_block (width : Nat) (hw : 0 < width) (j : Fin 9) (bits k : Nat) :
    (block width j bits).testBit k =
      (decide (k / width = j.val) && bits.testBit (k % width)) := by
  rw [block, Nat.testBit_shiftLeft]
  by_cases hlo : j.val * width ≤ k
  · have hs : k - j.val * width + j.val * width = k := by omega
    have hdiv : k / width = (k - j.val * width) / width + j.val := by
      rw [← Nat.add_mul_div_left _ _ hw, Nat.mul_comm width j.val, hs]
    have hmod : k % width = (k - j.val * width) % width := by
      conv_lhs => rw [← hs]
      rw [Nat.add_mul_mod_self_right]
    by_cases hi : k - j.val * width < width
    · have hd := Nat.div_eq_of_lt hi
      have hm := Nat.mod_eq_of_lt hi
      simp [hlo, hdiv, hd, hmod, hm, domain, hi]
    · have hd : (k - j.val * width) / width ≠ 0 := by
        have := Nat.le_div_iff_mul_le hw |>.mpr (show 1 * width ≤ k - j.val * width by omega)
        omega
      have hk : k / width ≠ j.val := by omega
      simp [hlo, domain, hi, hk]
  · have hk : k / width ≠ j.val := by
      intro he
      have hm := Nat.div_add_mod k width
      rw [he, Nat.mul_comm] at hm
      omega
    simp [Nat.lt_of_not_ge hlo, hk]

private def nineBlocks (width : Nat) (f : Fin 9 → Nat) : Nat :=
  merge ((List.finRange 9).map fun j => block width j (f j))

private theorem bit_nineBlocks (width : Nat) (hw : 0 < width)
    (f : Fin 9 → Nat) (k : Nat) (hk : k < 9 * width) :
    (nineBlocks width f).testBit k =
      (f ⟨k / width, (Nat.div_lt_iff_lt_mul hw).2 hk⟩).testBit (k % width) := by
  rw [nineBlocks, bit_merge, List.any_map]
  let j : Fin 9 := ⟨k / width, (Nat.div_lt_iff_lt_mul hw).2 hk⟩
  change ((List.finRange 9).any fun i => (block width i (f i)).testBit k) =
    (f j).testBit (k % width)
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, bit_block _ hw,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨i, h, hi⟩ => (show i = j from Fin.ext h.symm) ▸ hi,
    fun h => ⟨j, rfl, h⟩⟩

private def digitBits (pred : Fin 9 → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i =>
    if i = n then nineBlocks (9 ^ n) (fun j => if pred j then domain (9 ^ n) else 0)
    else
      let previous := digitBits pred n i
      nineBlocks (9 ^ n) (fun _ => previous)

private theorem bit_digitBits (pred : Fin 9 → Bool) (n i k : Nat)
    (hi : i < n) (hk : k < 9 ^ n) :
    (digitBits pred n i).testBit k = pred (digit k i) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    have hw : 0 < 9 ^ n := by positivity
    have hk' : k < 9 * 9 ^ n := by simpa [pow_succ, Nat.mul_comm] using hk
    have hmod : k % 9 ^ n < 9 ^ n := Nat.mod_lt _ hw
    rw [digitBits]
    by_cases he : i = n
    · subst i
      rw [ite_eq_left rfl, bit_nineBlocks _ hw _ _ hk']
      have hp : k / 9 ^ n < 9 := (Nat.div_lt_iff_lt_mul hw).2 hk'
      have hd : digit k n = ⟨k / 9 ^ n, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      rw [hd]
      cases pred ⟨k / 9 ^ n, hp⟩ <;> simp [domain, hmod]
    · rw [ite_eq_right he, bit_nineBlocks _ hw _ _ hk', ih _ (by omega) hmod]
      congr 1
      apply Fin.ext
      change k % 9 ^ n / 9 ^ i % 9 = k / 9 ^ i % 9
      have hn : n = i + (n - i) := by omega
      have hs : 9 ^ n = 9 ^ i * (9 * 9 ^ (n - i - 1)) := by
        conv_lhs => rw [hn]
        rw [pow_add]
        congr 1
        conv_lhs => rw [show n - i = (n - i - 1) + 1 by omega]
        rw [pow_succ, Nat.mul_comm]
      rw [hs, Nat.mod_mul_right_div_self]
      exact Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)

-- Bit k records one Boolean value for the labeling decoded from k. Bitwise
-- operations check all 9^5 labelings in parallel.
private def width : Nat := 9 ^ 5

private def profileMask : Nat := domain width

private def modeBits (row : Pair) (i : Fin 5) (t : ZMod 3) : Nat :=
  digitBits (fun d => decide (rowValue row (label d) = t)) 5 i.val

private theorem bit_modeBits (row : Pair) (i : Fin 5) (t : ZMod 3) {k : Nat}
    (hk : k < width) :
    (modeBits row i t).testBit k = decide (rowValue row (decode k i) = t) :=
  bit_digitBits _ _ _ _ i.isLt hk

private def modes : List (ZMod 3) := [0, 1, 2]

private theorem mem_modes (t : ZMod 3) : t ∈ modes := by
  simp only [modes, List.mem_cons, List.not_mem_nil, or_false]
  change Fin 3 at t
  have ht := t.isLt
  rcases t with ⟨t, ht⟩
  interval_cases t
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private def addModeBits (a b : ZMod 3 → Nat) (t : ZMod 3) : Nat :=
  merge (modes.map fun s => a s &&& b (t - s))

private theorem bit_addModeBits {a b : ZMod 3 → Nat} {x y : ZMod 3} {k : Nat}
    (ha : ∀ t, (a t).testBit k = decide (x = t))
    (hb : ∀ t, (b t).testBit k = decide (y = t)) (t : ZMod 3) :
    (addModeBits a b t).testBit k = decide (x + y = t) := by
  rw [addModeBits, bit_merge, List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Function.comp_def, Nat.testBit_and, ha, hb, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨s, _, rfl, rfl⟩
    abel
  · intro h
    exact ⟨x, mem_modes x, rfl, by rw [← h]; abel⟩

private def zeroModeBits (t : ZMod 3) : Nat := if t = 0 then profileMask else 0

private def sumModeBits (row : Pair) (is : List (Fin 5)) : ZMod 3 → Nat :=
  is.foldr (fun i => addModeBits (modeBits row i)) zeroModeBits

private theorem bit_sumModeBits (row : Pair) (is : List (Fin 5)) (t : ZMod 3) {k : Nat}
    (hk : k < width) :
    (sumModeBits row is t).testBit k =
      decide ((is.map (fun i => rowValue row (decode k i))).sum = t) := by
  induction is generalizing t with
  | nil =>
    by_cases ht : t = 0
    · simp [sumModeBits, zeroModeBits, ht, profileMask, domain, hk]
    · simp [sumModeBits, zeroModeBits, ht, Ne.symm ht]
  | cons i is ih =>
    exact bit_addModeBits (fun s => bit_modeBits row i s hk) ih t

private def positionBits (row : Pair) : RedPosition → Nat
  | .leaf i => profileMask ^^^ modeBits row i 0
  | .center => profileMask ^^^ sumModeBits row indices 0
  | .pair i j => profileMask ^^^ merge (modes.map fun t => modeBits row i t &&& modeBits row j t)

private theorem bit_universe {k : Nat} (hk : k < width) : profileMask.testBit k = true := by
  simp [profileMask, domain, hk]

private theorem bit_positionBits (row : Pair) (pos : RedPosition) {k : Nat} (hk : k < width) :
    (positionBits row pos).testBit k = occupied (fun i => rowValue row (decode k i)) pos := by
  cases pos with
  | leaf i => simp [positionBits, occupied, bit_universe hk, bit_modeBits _ _ _ hk]
  | center => simp [positionBits, occupied, bit_universe hk, bit_sumModeBits _ _ _ hk]
  | pair i j =>
    simp only [positionBits, Nat.testBit_xor, bit_universe hk, Bool.true_bne,
      bit_merge, List.any_map, Function.comp_def, occupied, Nat.testBit_and, bit_modeBits _ _ _ hk]
    have h :
        (modes.any fun t => decide (rowValue row (decode k i) = t) &&
          decide (rowValue row (decode k j) = t)) =
          decide (rowValue row (decode k i) = rowValue row (decode k j)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨_, _, hi, hj⟩ => hi.trans hj.symm,
        fun h => ⟨_, mem_modes _, h, rfl⟩⟩
    simpa only [decide_not] using congrArg (! ·) h

private def rowPositions (entry : Mask × Pair) : List (Word × Nat) :=
  (redPositions entry.1).map fun pos =>
    (bankWord entry.1.val (freeWord pos), positionBits entry.2 pos)

private def redPlanes (layout : Layout) : List (Word × Nat) :=
  (redRows layout).flatMap rowPositions

private def activePlane (layout : Layout) : Nat :=
  ((redRows layout).map fun row => merge ((rowPositions row).map Prod.snd)).foldr
    (· &&& ·) profileMask

private def blockedPlane (red : List (Word × Nat)) (w : Word) : Nat :=
  merge ((red.filter fun r => chosenDisplacements.contains (r.1 ^^^ w)).map Prod.snd)

private def bluePlane (mixed : List Nat) (red : List (Word × Nat)) (w : Word) : Nat :=
  let synchronized := if mixed.contains (w.toNat / 32) then
      mixed.map fun p => BitVec.ofNat 9 (32 * p + w.toNat % 32)
    else []
  profileMask ^^^ merge ((w :: synchronized).map (blockedPlane red))

private def capacityPlanes (layout : Layout) : List Nat :=
  let red := redPlanes layout
  red.map Prod.snd ++ (blueCandidates layout).map (bluePlane (mixedMasks layout) red)

-- Binary addition by one independently at each profile bit.
private def addOnePlane (carry : Nat) : List Nat → List Nat
  | [] => [carry]
  | digit :: higher =>
    if carry == 0 then digit :: higher
    else (digit ^^^ carry) :: addOnePlane (digit &&& carry) higher

private def readCount (k : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => (b.testBit k).toNat + 2 * readCount k bs

private theorem readCount_addOne (k carry : Nat) (bs : List Nat) :
    readCount k (addOnePlane carry bs) = readCount k bs + (carry.testBit k).toNat := by
  induction bs generalizing carry with
  | nil => simp [addOnePlane, readCount]
  | cons b bs ih =>
    by_cases hc : carry = 0
    · subst carry
      simp [addOnePlane]
    · simp only [addOnePlane, beq_iff_eq, hc, ite_false, readCount,
        Nat.testBit_xor, ih, Nat.testBit_and]
      cases b.testBit k <;> cases carry.testBit k <;> simp <;> omega

private def countPlanes (bits : List Nat) : List Nat :=
  bits.foldr addOnePlane []

private theorem readCount_countPlanes (k : Nat) (bs : List Nat) :
    readCount k (countPlanes bs) = bs.countP (fun b => b.testBit k) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [countPlanes, List.foldr_cons]
    change readCount k (addOnePlane b (countPlanes bs)) = _
    rw [readCount_addOne, ih]
    cases hb : b.testBit k <;> simp [hb, Nat.add_comm]

private def atLeastPlane (threshold : Nat) : List Nat → Nat
  | [] => if threshold = 0 then profileMask else 0
  | b :: bs =>
    if threshold = 0 then profileMask
    else if threshold % 2 = 0 then atLeastPlane (threshold / 2) bs
    else
      let high := atLeastPlane (threshold / 2 + 1) bs
      high ||| (b &&& atLeastPlane (threshold / 2) bs)

private theorem bit_atLeastPlane {k : Nat} (hk : k < width) (threshold : Nat) (bs : List Nat) :
    (atLeastPlane threshold bs).testBit k = decide (threshold ≤ readCount k bs) := by
  induction bs generalizing threshold with
  | nil =>
    by_cases ht : threshold = 0 <;> simp [atLeastPlane, ht, readCount, bit_universe hk]
  | cons b bs ih =>
    by_cases hz : threshold = 0
    · simp [atLeastPlane, hz, bit_universe hk]
    by_cases he : threshold % 2 = 0
    · simp only [atLeastPlane, hz, he, ite_false, ite_true, ih, readCount]
      congr 1
      cases b.testBit k <;> simp <;> omega
    · simp only [atLeastPlane, hz, he, ite_false, Nat.testBit_or, Nat.testBit_and, ih, readCount]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hb : b.testBit k = true
      · simp [hb]; omega
      · simp [Bool.eq_false_of_not_eq_true hb]; omega

private def violations (layout : Layout) : Nat :=
  activePlane layout &&& atLeastPlane (bound layout + 1) (countPlanes (capacityPlanes layout))

private def readRed (k : Nat) (red : List (Word × Nat)) : List Word :=
  (red.filter fun r => r.2.testBit k).map Prod.fst

private theorem readRed_row (entry : Mask × Pair) {k : Nat} (hk : k < width) :
    readRed k (rowPositions entry) =
      (redFree entry.1 (fun i => rowValue entry.2 (decode k i))).map (bankWord entry.1.val) := by
  simp only [readRed, rowPositions, List.filter_map, Function.comp_def, bit_positionBits _ _ hk,
    List.map_map, redFree]

private theorem readRed_append (k : Nat) (a b : List (Word × Nat)) :
    readRed k (a ++ b) = readRed k a ++ readRed k b := by
  simp [readRed]

private theorem readRed_redPlanes (layout : Layout) {k : Nat} (hk : k < width) :
    readRed k (redPlanes layout) = chosenRed layout (decode k) := by
  unfold redPlanes chosenRed
  induction redRows layout with
  | nil => rfl
  | cons entry rows ih => simp only [List.flatMap_cons, readRed_append, readRed_row _ hk, ih]

private theorem bit_blockedPlane (red : List (Word × Nat)) (w : Word) (k : Nat) :
    (blockedPlane red w).testBit k =
      ((readRed k red).foldl (markFrom chosenDisplacements) 0).testBit w.toNat := by
  apply Bool.eq_iff_iff.mpr
  rw [blockedPlane, bit_merge, List.any_map, testBit_blocked]
  simp only [readRed, Nat.zero_testBit, Bool.false_eq_true, false_or, List.any_eq_true,
    List.mem_filter, List.mem_map, List.contains_iff_mem]
  constructor
  · rintro ⟨r, ⟨hr, hd⟩, hb⟩
    exact ⟨r.1, ⟨r, ⟨hr, hb⟩, rfl⟩, r.1 ^^^ w, hd, by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]⟩
  · rintro ⟨_, ⟨r, ⟨hr, hb⟩, rfl⟩, d, hd, rfl⟩
    refine ⟨r, ⟨hr, ?_⟩, hb⟩
    simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using hd

private theorem bankWord_toNat (q : Nat) (hq : q < 16) (u : BitVec 5) :
    (bankWord q u).toNat = 32 * q + u.toNat := by
  have hu := u.isLt
  simp only [bankWord, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem mixed_small (layout : Layout) : ∀ q ∈ mixedMasks layout, q < 16 := by
  cases layout <;> simp [mixedMasks]

private theorem bit_bluePlane (layout : Layout) (w : Word) {k : Nat} (hk : k < width) :
    (bluePlane (mixedMasks layout) (redPlanes layout) w).testBit k =
      unblocked (mixedMasks layout) (forbidden layout (decode k)) w := by
  have hblock (v : Word) :
      (blockedPlane (redPlanes layout) v).testBit k =
        (forbidden layout (decode k)).testBit v.toNat := by
    rw [bit_blockedPlane, readRed_redPlanes _ hk, forbidden]
  simp only [bluePlane, Nat.testBit_xor, bit_universe hk, Bool.true_bne, bit_merge, List.any_map,
    Function.comp_def, List.any_cons, hblock, Bool.not_or, unblocked]
  by_cases hm : (mixedMasks layout).contains (w.toNat / 32) = true
  · simp only [hm, ite_true, Bool.not_true, Bool.false_or, List.any_map, Function.comp_def,
      List.not_any_eq_all_not]
    have hn (q : Nat) (hq : q ∈ mixedMasks layout) :
        (BitVec.ofNat 9 (32 * q + w.toNat % 32)).toNat = 32 * q + w.toNat % 32 := by
      rw [BitVec.toNat_ofNat]
      have := mixed_small layout q hq
      exact Nat.mod_eq_of_lt (by omega)
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun h q hq => by simpa only [hn q hq] using h q hq,
      fun h q hq => by simpa only [hn q hq] using h q hq⟩
  · have hmem : w.toNat / 32 ∉ mixedMasks layout := fun h => hm (List.contains_iff_mem.mpr h)
    simp [hmem]

private theorem capacity_read (layout : Layout) {k : Nat} (hk : k < width) :
    readCount k (countPlanes (capacityPlanes layout)) =
      (chosenRed layout (decode k)).length + (availableBlue layout (decode k)).length := by
  rw [readCount_countPlanes, capacityPlanes, List.countP_append, List.countP_map, List.countP_map]
  rw [← readRed_redPlanes layout hk]
  simp only [readRed, availableBlue, List.length_map, ← List.countP_eq_length_filter]
  congr 2
  funext w
  exact bit_bluePlane layout w hk

private theorem redRow_unique (layout : Layout) :
    (redRows layout).Pairwise (fun a b => a.1 ≠ b.1) := by
  cases layout <;> decide +kernel

private theorem redFree_nonempty_of_active (layout : Layout) (labels : Fin 5 → Pair)
    (hactive : AllRedActive layout labels) (entry : Mask × Pair) (he : entry ∈ redRows layout) :
    redFree entry.1 (fun i => rowValue entry.2 (labels i)) ≠ [] := by
  obtain ⟨w, hwr, hp⟩ := hactive entry he
  simp only [chosenRed, List.mem_flatMap, List.mem_map] at hwr
  obtain ⟨row, hr, u, hu, rfl⟩ := hwr
  rw [bankWord_toNat _ row.1.isLt] at hp
  have hup := u.isLt
  have hmask : row.1 = entry.1 := Fin.ext (by omega)
  have hrow : row = entry := by
    have hnd : ((redRows layout).map Prod.fst).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact redRow_unique layout
    exact List.inj_on_of_nodup_map hnd hr he hmask
  rw [hrow] at hu
  exact fun hn => by simp [hn] at hu

private theorem bit_active_of_active (layout : Layout) {k : Nat} (hk : k < width)
    (hactive : AllRedActive layout (decode k)) : (activePlane layout).testBit k = true := by
  have hr (entry : Mask × Pair) (he : entry ∈ redRows layout) :
      (merge ((rowPositions entry).map Prod.snd)).testBit k = true := by
    have hne := redFree_nonempty_of_active layout (decode k) hactive entry he
    have h := readRed_row entry hk
    simp only [bit_merge, List.any_map, Function.comp_def, List.any_eq_true]
    by_contra hn
    have hz : ((rowPositions entry).filter fun r => r.2.testBit k) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r hr
      apply hn
      exact ⟨r, List.mem_filter.mp hr⟩
    simp [readRed, hz, hne] at h
  unfold activePlane
  revert hr
  induction redRows layout with
  | nil => simp [bit_universe hk]
  | cons r rows ih =>
    intro hr
    rw [List.map_cons, List.foldr_cons, Nat.testBit_and, hr r List.mem_cons_self,
      ih (fun a ha => hr a (List.mem_cons_of_mem _ ha))]
    rfl

/-- Both layouts have the stated capacity for every labeling using all red banks. -/
private theorem capacity_of_checked (layout : Layout) (hzero : violations layout = 0)
    (labels : Fin 5 → Pair) (hactive : AllRedActive layout labels) :
    (chosenRed layout labels).length + (availableBlue layout labels).length ≤ bound layout := by
  obtain ⟨k, hk, rfl⟩ := decode_surjective labels
  have h := congrArg (fun bits : Nat => bits.testBit k) hzero
  simp only [violations, Nat.testBit_and, bit_active_of_active layout hk hactive, Bool.true_and,
    bit_atLeastPlane hk, capacity_read layout hk, Nat.zero_testBit, decide_eq_false_iff_not] at h
  omega

/-- The forbidden contacts consist of coincidence, two free-axis flips, or a
flip of one of the first two free axes together with a transverse flip. -/
def ForbiddenContact (r b : Word) : Prop := r ^^^ b ∈ chosenDisplacements

private theorem no_contact_bit {layout : Layout} {labels : Fin 5 → Pair} {w : Word}
    (h : ∀ r ∈ chosenRed layout labels, ¬ ForbiddenContact r w) :
    (forbidden layout labels).testBit w.toNat = false := by
  apply Bool.eq_false_of_not_eq_true
  intro hw
  rw [forbidden, testBit_blocked] at hw
  rcases hw with hw | ⟨r, hr, d, hd, rfl⟩
  · simp at hw
  · apply h r hr
    unfold ForbiddenContact
    simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using hd

/-- Selected blue words that meet the bank, contact, and synchronization
conditions lie in the computed available support. -/
theorem blue_subset_available (layout : Layout) (labels : Fin 5 → Pair) (blue : Finset Word)
    (hblue : ∀ w ∈ blue, w ∈ chosenWords ∧ w.toNat / 32 ∈ blueMasks layout)
    (havoid : ∀ w ∈ blue, ∀ r ∈ chosenRed layout labels, ¬ ForbiddenContact r w)
    (hsync : ∀ w ∈ blue, w.toNat / 32 ∈ mixedMasks layout → ∀ q ∈ mixedMasks layout,
      BitVec.ofNat 9 (32 * q + w.toNat % 32) ∈ blue)
    {w : Word} (hw : w ∈ blue) : w ∈ availableBlue layout labels := by
  have ⟨heven, hbank⟩ := hblue w hw
  have hclear := no_contact_bit (havoid w hw)
  apply List.mem_filter.mpr
  refine ⟨List.mem_filter.mpr ⟨heven, List.contains_iff_mem.mpr hbank⟩, ?_⟩
  rw [unblocked, hclear, Bool.not_false, Bool.true_and]
  by_cases hm : w.toNat / 32 ∈ mixedMasks layout
  · rw [List.contains_iff_mem.mpr hm, Bool.not_true, Bool.false_or]
    apply List.all_eq_true.mpr
    intro q hq
    have h := no_contact_bit (havoid _ (hsync w hw hm q hq))
    have hnat : (BitVec.ofNat 9 (32 * q + w.toNat % 32)).toNat = 32 * q + w.toNat % 32 := by
      rw [BitVec.toNat_ofNat]
      have := mixed_small layout q hq
      exact Nat.mod_eq_of_lt (by omega)
    rw [hnat] at h
    simp [h]
  · rw [Bool.eq_false_of_not_eq_true (fun h => hm (List.contains_iff_mem.mp h))]
    rfl

set_option maxRecDepth 30000 in
set_option exponentiation.threshold 60000 in
set_option maxHeartbeats 400000 in
-- The kernel reduces the bitplanes for all 9^5 labelings.
private theorem checked33 : violations .case33 = 0 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option exponentiation.threshold 60000 in
set_option maxHeartbeats 400000 in
-- The kernel reduces the bitplanes for all 9^5 labelings.
private theorem checked51 : violations .case51 = 0 := by
  decide +kernel

/-- Both layouts have the stated capacity for every labeling using all red banks. -/
theorem capacity (layout : Layout) (labels : Fin 5 → Pair)
    (hactive : AllRedActive layout labels) :
    (chosenRed layout labels).length + (availableBlue layout labels).length ≤ bound layout := by
  apply capacity_of_checked layout _ labels hactive
  cases layout
  · exact checked33
  · exact checked51

theorem case33_capacity (labels : Fin 5 → Pair) (hactive : AllRedActive .case33 labels) :
    (chosenRed .case33 labels).length + (availableBlue .case33 labels).length ≤ 127 :=
  capacity .case33 labels hactive

theorem case51_capacity (labels : Fin 5 → Pair) (hactive : AllRedActive .case51 labels) :
    (chosenRed .case51 labels).length + (availableBlue .case51 labels).length ≤ 124 :=
  capacity .case51 labels hactive

/-- The capacity applies to exact red support and every selected blue support
with the allowed transverse masks, no forbidden contacts, and synchronized mixed banks. -/
theorem capacity_of_supports (layout : Layout) (labels : Fin 5 → Pair) (red blue : Finset Word)
    (hred : ∀ w, w ∈ red ↔ w ∈ chosenRed layout labels)
    (hactive : ∀ entry ∈ redRows layout, ∃ w ∈ red, w.toNat / 32 = entry.1.val)
    (hblue : ∀ w ∈ blue, w ∈ chosenWords ∧ w.toNat / 32 ∈ blueMasks layout)
    (havoid : ∀ w ∈ blue, ∀ r ∈ red, ¬ ForbiddenContact r w)
    (hsync : ∀ w ∈ blue, w.toNat / 32 ∈ mixedMasks layout → ∀ q ∈ mixedMasks layout,
      BitVec.ofNat 9 (32 * q + w.toNat % 32) ∈ blue) :
    red.card + blue.card ≤ bound layout := by
  have hr : red ⊆ (chosenRed layout labels).toFinset :=
    fun {_} hw => List.mem_toFinset.mpr ((hred _).mp hw)
  have hb : blue ⊆ (availableBlue layout labels).toFinset :=
    fun {w} hw => List.mem_toFinset.mpr (blue_subset_available layout labels blue hblue
      (fun w hw r hr => havoid w hw r ((hred r).mpr hr)) hsync hw)
  have hact : AllRedActive layout labels := by
    intro row hrow
    obtain ⟨w, hw, hp⟩ := hactive row hrow
    exact ⟨w, (hred w).mp hw, hp⟩
  have hrle := (Finset.card_le_card hr).trans (List.toFinset_card_le (chosenRed layout labels))
  have hble := (Finset.card_le_card hb).trans (List.toFinset_card_le (availableBlue layout labels))
  exact (Nat.add_le_add hrle hble).trans (capacity layout labels hact)

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenRankTwoCapacity
