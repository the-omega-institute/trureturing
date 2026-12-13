/- GID: D5/S3/Combinatorics/Graph/YoshidaCycleProbe/Replay
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-six-cycle-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/YoshidaCycleProbe/PrefixCover.cover7; instance=D5/S3/Combinatorics/Graph/YoshidaCycleProbe/Prefix/Order2.step2_checked
   digest: Replay packed extension certificates and derive coverage from checked blocks. -/

import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Normalization

/-! Bounded replay of packed certificate tables. -/

namespace YoshidaCycleProbe

/-- A page contains equal-width words. The branch offsets give balanced lookup. -/
inductive PackedTable where
  | page (words : Nat)
  | branch (offset : Nat) (left right : PackedTable)

def PackedTable.read (width : Nat) : PackedTable → Nat → Nat
  | .page words, i => words / 2 ^ (width * i) % 2 ^ width
  | .branch offset left right, i =>
    if i < offset then left.read width i else right.read width (i - offset)

/-- A block of consecutive indices can independently be checked by kernel reduction. -/
def checkBlock (f : Nat → Bool) (start count : Nat) : Bool :=
  (List.range count).all (fun i => f (start + i))

theorem checkBlock_sound {f : Nat → Bool} {start count : Nat}
    (h : checkBlock f start count = true) (i : Nat) (hl : start ≤ i)
    (hu : i < start + count) : f i = true := by
  have hi : i - start < count := by omega
  have he := List.all_eq_true.mp h (i - start) (List.mem_range.mpr hi)
  simpa only [Nat.add_sub_of_le hl] using he

theorem replay_split {f : Nat → Bool} {start mid stop : Nat}
    (left : ∀ i, start ≤ i → i < mid → f i = true)
    (right : ∀ i, mid ≤ i → i < stop → f i = true) :
    ∀ i, start ≤ i → i < stop → f i = true := by
  intro i hlo hhi
  by_cases hm : i < mid
  · exact left i hlo hm
  · exact right i (Nat.le_of_not_lt hm) hhi

def decodeExtension (code : Nat) : Extension :=
  ⟨code % 2 ^ 13, code / 2 ^ 13 % 2 ^ 24, code.testBit 37⟩

/-- The flattened index ranges over all combinations of a root and its link colors. -/
def checkStep (n : Nat) (roots : Nat → Nat) (size : Nat) (next : Nat → Nat)
    (k : Nat) (row : Extension) : Bool :=
  checkExtension n (roots (k / 2 ^ n)) (k % 2 ^ n) size next row

theorem covers_of_replay {n size nextSize : Nat} {roots next : Nat → Nat}
    (base : Covers n size roots) (rows : Nat → Extension)
    (h : ∀ k < size * 2 ^ n, checkStep n roots nextSize next k (rows k) = true) :
    Covers (n + 1) nextSize next := by
  apply covers_succ base (fun i link => rows (i * 2 ^ n + link))
  intro i hi link hl
  have hdiv : (i * 2 ^ n + link) / 2 ^ n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hl, Nat.zero_add]
  have hmod : (i * 2 ^ n + link) % 2 ^ n = link := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  have hk : i * 2 ^ n + link < size * 2 ^ n := by
    calc
      _ < (i + 1) * 2 ^ n := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  simpa only [checkStep, hdiv, hmod] using h _ hk

end YoshidaCycleProbe
