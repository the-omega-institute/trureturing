/- GID: D5/S3/Combinatorics/TwoTonedTilings/Runs
   generality: I
   mirror-B: D5/B/S3/Combinatorics/TwoTonedTilings/Runs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Maximal runs in positive compositions are counted by a second difference. -/

import Mathlib.Combinatorics.Enumerative.Composition
import D5.S3.Combinatorics.TwoTonedTilings.Carrier

/-! The marked maximal runs of Davis and Simay, Conjecture 3.44. -/

namespace D5.S3.Combinatorics.TwoTonedTilings.Runs

open List

/-- An occurrence of a constant block in a composition, indexed by its zero-based start. -/
@[ext] structure MarkedBlock (n k l : ℕ) where
  composition : Composition n
  start : ℕ
  fits : start + l ≤ composition.blocks.length
  parts : (composition.blocks.drop start).take l = replicate l k

variable {n k l : ℕ}

instance : Finite (MarkedBlock n k l) := by
  let encode (b : MarkedBlock n k l) : Composition n × Fin (n + 1) :=
    (b.composition, ⟨b.start, by
      have hf := b.fits
      have hl : b.composition.blocks.length ≤ n := b.composition.length_le
      omega⟩)
  apply Finite.of_injective encode
  intro b c h
  exact MarkedBlock.ext (congrArg Prod.fst h) (congrArg (fun x => x.2.val) h)

namespace MarkedBlock

/-- Parts before the marked block, in their original order. -/
def before (b : MarkedBlock n k l) : List ℕ := b.composition.blocks.take b.start

/-- Parts after the marked block, in their original order. -/
def after (b : MarkedBlock n k l) : List ℕ := b.composition.blocks.drop (b.start + l)

@[simp] private theorem before_length (b : MarkedBlock n k l) : b.before.length = b.start := by
  have hf := b.fits
  simp [before, Nat.min_eq_left (show b.start ≤ b.composition.blocks.length by omega)]

private theorem decomposition (b : MarkedBlock n k l) :
    b.composition.blocks = b.before ++ replicate l k ++ b.after := by
  have ht := (@List.take_add ℕ b.composition.blocks b.start l).trans
    (congrArg (b.before ++ ·) b.parts)
  rw [← ht]
  exact (List.take_append_drop (b.start + l) b.composition.blocks).symm

/-- Mark the middle segment of a given composition with a displayed factorization. -/
def ofDecomposition (c : Composition n) (pre post : List ℕ)
    (h : c.blocks = pre ++ replicate l k ++ post) : MarkedBlock n k l where
  composition := c
  start := pre.length
  fits := by rw [h]; simp
  parts := by
    rw [h, List.append_assoc, List.drop_append_length]
    simpa only [List.length_replicate] using
      (List.take_append_length (l₁ := replicate l k) (l₂ := post))

@[simp] private theorem ofDecomposition_before (c : Composition n) (pre post : List ℕ)
    (h : c.blocks = pre ++ replicate l k ++ post) :
    (ofDecomposition c pre post h).before = pre := by
  simp only [before, ofDecomposition, h, List.append_assoc, List.take_append_length]

@[simp] private theorem ofDecomposition_after (c : Composition n) (pre post : List ℕ)
    (h : c.blocks = pre ++ replicate l k ++ post) :
    (ofDecomposition c pre post h).after = post := by
  simp only [after, ofDecomposition, h]
  simpa only [List.length_append, List.length_replicate] using
    (List.drop_append_length (l₁ := pre ++ replicate l k) (l₂ := post))

/-- The immediate predecessor exists and equals the marked part. -/
def Left (b : MarkedBlock n k l) : Prop := b.before.getLast? = some k

/-- The immediate successor exists and equals the marked part. -/
def Right (b : MarkedBlock n k l) : Prop := b.after.head? = some k

private theorem left_iff_predecessor (b : MarkedBlock n k l) :
    b.Left ↔ 0 < b.start ∧ b.composition.blocks[b.start - 1]? = some k := by
  unfold Left
  rw [List.getLast?_eq_getElem?, b.before_length]
  by_cases h : b.start = 0
  · simp [h, before]
  · have hi : b.start - 1 < b.start := by omega
    simp [Nat.pos_of_ne_zero h, before, hi]

private theorem right_iff_successor (b : MarkedBlock n k l) :
    b.Right ↔ b.composition.blocks[b.start + l]? = some k := by
  simp [Right, after, List.head?_eq_getElem?, List.getElem?_drop]

end MarkedBlock

/-- The one-red-square count, extended by zero at negative white lengths. -/
noncomputable def aOne (m : ℤ) : ℕ :=
  if m < 0 then 0 else a 0 1 m.toNat

/-- The lists of white tiles on the two sides of the red square. -/
@[ext] structure WhiteSplit (m : ℤ) where
  before : List ℕ
  after : List ℕ
  before_pos : ∀ a ∈ before, 0 < a
  after_pos : ∀ a ∈ after, 0 < a
  weight : (before.sum : ℤ) + (after.sum : ℤ) = m

/-- Cut out the marked block. The inverse inserts it between the two lists and marks
the position immediately after the first list. -/
def markedBlockEquivSplit (n k l : ℕ) (hk : 0 < k) :
    MarkedBlock n k l ≃ WhiteSplit ((n : ℤ) - (k : ℤ) * (l : ℤ)) where
  toFun b := {
    before := b.before
    after := b.after
    before_pos := fun _ ha => b.composition.blocks_pos (List.mem_of_mem_take ha)
    after_pos := fun _ ha => b.composition.blocks_pos (List.mem_of_mem_drop ha)
    weight := by
      have h := congrArg List.sum b.decomposition
      simp only [Composition.blocks_sum, List.sum_append, List.sum_replicate, smul_eq_mul] at h
      have hz := congrArg (fun x : ℕ => (x : ℤ)) h
      push_cast at hz
      rw [mul_comm (k : ℤ) (l : ℤ)]
      omega }
  invFun s :=
    let c : Composition n := {
      blocks := s.before ++ replicate l k ++ s.after
      blocks_pos := by
        intro a ha
        simp only [List.mem_append, List.mem_replicate] at ha
        rcases ha with (h | ⟨hl, rfl⟩) | h
        · exact s.before_pos _ h
        · exact hk
        · exact s.after_pos _ h
      blocks_sum := by
        apply Int.ofNat_inj.mp
        simp only [List.sum_append, List.sum_replicate, smul_eq_mul]
        simp only [Nat.cast_add, Nat.cast_mul]
        have hw := s.weight
        have hm := mul_comm (k : ℤ) (l : ℤ)
        omega }
    MarkedBlock.ofDecomposition c s.before s.after rfl
  left_inv b := by
    apply MarkedBlock.ext
    · exact Composition.ext b.decomposition.symm
    · exact b.before_length
  right_inv s := by
    apply WhiteSplit.ext
    · exact MarkedBlock.ofDecomposition_before _ _ _ rfl
    · exact MarkedBlock.ofDecomposition_after _ _ _ rfl

private theorem oneRed_join (t : Tiling 0 1 m) :
    join (split t.val).1 [(split t.val).2.headD []] = t.val := by
  have hj := join_split t.val
  have hr := t.property.1
  conv at hr => lhs; rw [← hj, reds_join]
  obtain ⟨last, hl⟩ := List.length_eq_one_iff.mp hr
  rw [hl] at hj ⊢
  exact hj

private theorem map_succ_pred (xs : List ℕ) (pos : ∀ a ∈ xs, 0 < a) :
    (xs.map Nat.pred).map Nat.succ = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := Nat.succ_pred_eq_of_pos (pos x (by simp))
    simp only [List.map_cons, hx, ih (fun a ha => pos a (List.mem_cons_of_mem _ ha))]

/-- Cutting at the unique red square gives the white lists on its two sides. -/
def oneRedTilingEquivSplit (m : ℕ) : Tiling 0 1 m ≃ WhiteSplit (m : ℤ) := by
  let structurallySplit : Tiling 0 1 m ≃
      {x : White × White // whiteLength x.1 + whiteLength x.2 = m} := {
    toFun := fun t => by
      refine ⟨((split t.val).1, (split t.val).2.headD []), ?_⟩
      have hw := (congrArg (mass tileWeight) (oneRed_join t)).trans t.property.2.1
      change mass (separatedWeight Nat.succ 1)
        (join (split t.val).1 [(split t.val).2.headD []]) = m + 1 + 0 at hw
      rw [join_mass] at hw
      change mass Nat.succ (split t.val).1 +
          (1 + mass Nat.succ ((split t.val).2.headD []) + 0) = m + 1 + 0 at hw
      dsimp [whiteLength]
      omega
    invFun := fun gaps => ⟨join gaps.val.1 [gaps.val.2], by simp [reds_join], by
      rw [tileWeight, join_mass]
      have hw := gaps.property
      change mass Nat.succ gaps.val.1 + (1 + mass Nat.succ gaps.val.2 + 0) = m + 1 + 0
      dsimp [whiteLength] at hw
      omega,
      ⟨join gaps.val.1 [gaps.val.2], [], rfl, by simp⟩⟩
    left_inv := fun t => Subtype.ext (oneRed_join t)
    right_inv := by
      rintro ⟨⟨first, last⟩, _⟩
      apply Subtype.ext
      change ((split (join first [last])).1, (split (join first [last])).2.headD []) = _
      rw [split_join]
      rfl }
  refine structurallySplit.trans ?_
  refine {
    toFun := fun x => ⟨x.val.1.map Nat.succ, x.val.2.map Nat.succ,
      by simp, by simp, ?_⟩
    invFun := fun s => ⟨(s.before.map Nat.pred, s.after.map Nat.pred), ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · exact_mod_cast x.property
  · change ((s.before.map Nat.pred).map Nat.succ).sum +
      ((s.after.map Nat.pred).map Nat.succ).sum = m
    rw [map_succ_pred _ s.before_pos, map_succ_pred _ s.after_pos]
    exact_mod_cast s.weight
  · rintro ⟨⟨first, last⟩, _⟩
    apply Subtype.ext
    simp [List.map_map, Function.comp_def]
  · intro s
    exact WhiteSplit.ext (map_succ_pred _ s.before_pos) (map_succ_pred _ s.after_pos)

private theorem card_whiteSplit (m : ℤ) : Nat.card (WhiteSplit m) = aOne m := by
  by_cases hm : m < 0
  · have : IsEmpty (WhiteSplit m) := ⟨fun s => by have := s.weight; omega⟩
    simp [aOne, hm]
  · rw [aOne, ite_eq_right hm, a, Nat.card_congr (oneRedTilingEquivSplit m.toNat)]
    rw [Int.toNat_of_nonneg (le_of_not_gt hm)]

private theorem card_markedBlock (n k l : ℕ) (hk : 0 < k) :
    Nat.card (MarkedBlock n k l) = aOne ((n : ℤ) - (k : ℤ) * (l : ℤ)) :=
  (Nat.card_congr (markedBlockEquivSplit n k l hk)).trans (card_whiteSplit _)

namespace MarkedBlock

private theorem before_dropLast_append (b : MarkedBlock n k l) (h : b.Left) :
    b.before.dropLast ++ [k] = b.before := by
  obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp h
  rw [hp]
  simp

private theorem cons_after_tail (b : MarkedBlock n k l) (h : b.Right) :
    k :: b.after.tail = b.after := by
  obtain ⟨post, hp⟩ := List.head?_eq_some_iff.mp h
  rw [hp]
  rfl

private def extendLeft (b : MarkedBlock n k l) (h : b.Left) : MarkedBlock n k (l + 1) :=
  ofDecomposition b.composition b.before.dropLast b.after (by
    calc
      b.composition.blocks = b.before ++ replicate l k ++ b.after := b.decomposition
      _ = (b.before.dropLast ++ [k]) ++ replicate l k ++ b.after := by
        rw [before_dropLast_append b h]
      _ = b.before.dropLast ++ replicate (l + 1) k ++ b.after := by
        simp [List.replicate_succ, List.append_assoc])

private def unmarkLeft (b : MarkedBlock n k (l + 1)) : MarkedBlock n k l :=
  ofDecomposition b.composition (b.before ++ [k]) b.after (by
    simpa [List.replicate_succ, List.append_assoc] using b.decomposition)

private def extendRight (b : MarkedBlock n k l) (h : b.Right) : MarkedBlock n k (l + 1) :=
  ofDecomposition b.composition b.before b.after.tail (by
    calc
      b.composition.blocks = b.before ++ replicate l k ++ b.after := b.decomposition
      _ = b.before ++ replicate l k ++ (k :: b.after.tail) := by rw [cons_after_tail b h]
      _ = b.before ++ replicate (l + 1) k ++ b.after.tail := by
        simp [List.replicate_succ', List.append_assoc])

private def unmarkRight (b : MarkedBlock n k (l + 1)) : MarkedBlock n k l :=
  ofDecomposition b.composition b.before (k :: b.after) (by
    simpa [List.replicate_succ', List.append_assoc] using b.decomposition)

/-- Enlarge the marked segment one place to the left in the original composition. -/
def leftEquiv : {b : MarkedBlock n k l // b.Left} ≃ MarkedBlock n k (l + 1) where
  toFun b := extendLeft b.val b.property
  invFun b := ⟨unmarkLeft b, by simp [Left, unmarkLeft]⟩
  left_inv b := by
    apply Subtype.ext
    apply MarkedBlock.ext
    · rfl
    · change ((extendLeft b.val b.property).before ++ [k]).length = b.val.start
      rw [extendLeft, ofDecomposition_before, before_dropLast_append b.val b.property,
        before_length]
  right_inv b := by
    apply MarkedBlock.ext
    · rfl
    · change (unmarkLeft b).before.dropLast.length = b.start
      simp [unmarkLeft]

/-- Enlarge the marked segment one place to the right in the original composition. -/
def rightEquiv : {b : MarkedBlock n k l // b.Right} ≃ MarkedBlock n k (l + 1) where
  toFun b := extendRight b.val b.property
  invFun b := ⟨unmarkRight b, by simp [Right, unmarkRight]⟩
  left_inv b := by
    apply Subtype.ext
    apply MarkedBlock.ext
    · rfl
    · change (extendRight b.val b.property).before.length = b.val.start
      simp [extendRight]
  right_inv b := by
    apply MarkedBlock.ext
    · rfl
    · change (unmarkRight b).before.length = b.start
      simp [unmarkRight]

/-- If both neighbors equal the marked part, enlarge the mark at both ends. -/
def bothEquiv : {b : MarkedBlock n k l // b.Left ∧ b.Right} ≃ MarkedBlock n k (l + 2) :=
  (show {b : MarkedBlock n k l // b.Left ∧ b.Right} ≃
      {b : {u : MarkedBlock n k l // u.Left} // b.val.Right} from
    { toFun := fun b => ⟨⟨b.val, b.property.1⟩, b.property.2⟩
      invFun := fun b => ⟨b.val.val, b.val.property, b.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans
    ((leftEquiv.subtypeEquiv (fun b => by
      change b.val.Right ↔ (extendLeft b.val b.property).Right
      simp [Right, extendLeft])).trans rightEquiv)

end MarkedBlock

/-- A marked constant block is maximal exactly when neither neighbor extends it. -/
abbrev MarkedRun (n k l : ℕ) := {b : MarkedBlock n k l // 0 < l ∧ ¬b.Left ∧ ¬b.Right}

/-- Total number of marked maximal runs of k of length l in compositions of n. -/
noncomputable def R (n k l : ℕ) : ℕ := Nat.card (MarkedRun n k l)

/-- In any fixed composition the marked runs are exactly its qualifying start positions. -/
def runsInCompositionEquivStarts (c : Composition n) :
    {r : MarkedRun n k l // r.val.composition = c} ≃
      {i : ℕ // 0 < l ∧ i + l ≤ c.blocks.length ∧
        (c.blocks.drop i).take l = replicate l k ∧
        (¬(0 < i ∧ c.blocks[i - 1]? = some k)) ∧ c.blocks[i + l]? ≠ some k} where
  toFun r := by
    rcases r with ⟨⟨b, hl, hLeft, hRight⟩, hComposition⟩
    change b.composition = c at hComposition
    subst c
    exact ⟨b.start, hl, b.fits, b.parts, hLeft ∘ b.left_iff_predecessor.mpr,
      hRight ∘ b.right_iff_successor.mpr⟩
  invFun i :=
    let b : MarkedBlock n k l := ⟨c, i.val, i.property.2.1, i.property.2.2.1⟩
    ⟨⟨b, i.property.1, i.property.2.2.2.1 ∘ b.left_iff_predecessor.mp,
      i.property.2.2.2.2 ∘ b.right_iff_successor.mp⟩, rfl⟩
  left_inv r := by
    rcases r with ⟨⟨b, hl, hLeft, hRight⟩, hComposition⟩
    change b.composition = c at hComposition
    subst c
    rfl
  right_inv i := Subtype.ext rfl

private theorem count_neither {α : Type*} [Finite α] (p q : α → Prop) :
    (Nat.card {x // ¬p x ∧ ¬q x} : ℤ) = (Nat.card α : ℤ) -
      (Nat.card {x // p x} : ℤ) - (Nat.card {x // q x} : ℤ) +
      (Nat.card {x // p x ∧ q x} : ℤ) := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let P := Finset.univ.filter p
  let Q := Finset.univ.filter q
  let M := Finset.univ.filter (fun x => ¬p x ∧ ¬q x)
  have hP := Fintype.card_subtype p
  have hQ := Fintype.card_subtype q
  have hM := Fintype.card_subtype (fun x => ¬p x ∧ ¬q x)
  have hBoth : Fintype.card {x // p x ∧ q x} = (P ∩ Q).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [P, Q]
  have hUnion : M ∪ (P ∪ Q) = Finset.univ := by
    ext x
    by_cases hp : p x <;> by_cases hq : q x <;> simp [P, Q, M, hp, hq]
  have hInter : M ∩ (P ∪ Q) = ∅ := by
    ext x
    by_cases hp : p x <;> by_cases hq : q x <;> simp [P, Q, M, hp, hq]
  have hTotal := Finset.card_union_add_card_inter M (P ∪ Q)
  rw [hUnion, hInter, Finset.card_empty, Nat.add_zero, Finset.card_univ] at hTotal
  have hPQ := Finset.card_union_add_card_inter P Q
  change _ = P.card at hP
  change _ = Q.card at hQ
  change _ = M.card at hM
  simp only [Nat.card_eq_fintype_card, hP, hQ, hM, hBoth]
  omega

/-- Davis–Simay Conjecture 3.44, including the empty composition at n = 0. -/
theorem conjecture_3_44 (n k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (R n k l : ℤ) =
      aOne ((n : ℤ) - (k : ℤ) * (l : ℤ)) -
      2 * (aOne ((n : ℤ) - ((l : ℤ) + 1) * (k : ℤ)) : ℤ) +
      aOne ((n : ℤ) - ((l : ℤ) + 2) * (k : ℤ)) := by
  have e : MarkedRun n k l ≃ {b : MarkedBlock n k l // ¬b.Left ∧ ¬b.Right} :=
    Equiv.subtypeEquivRight (fun b => by simp [hl])
  unfold R
  rw [Nat.card_congr e, count_neither (MarkedBlock.Left (n := n) (k := k) (l := l))
    MarkedBlock.Right]
  rw [Nat.card_congr MarkedBlock.leftEquiv, Nat.card_congr MarkedBlock.rightEquiv,
    Nat.card_congr MarkedBlock.bothEquiv]
  simp only [card_markedBlock _ _ _ hk, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    mul_comm (k : ℤ) ((l : ℤ) + 1), mul_comm (k : ℤ) ((l : ℤ) + 2)]
  omega


end D5.S3.Combinatorics.TwoTonedTilings.Runs
