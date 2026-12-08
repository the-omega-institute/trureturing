/- GID: D5/S3/Combinatorics/Compositions/BlecherIllumination
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/BlecherIllumination
   mirror-E: none(waiver:symbolic-composition-proof)
   anchors: []
   utility: none
   digest: Northwest visibility and marked counts for ordered positive compositions. -/

import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat

/-!
# Northwest illumination of integer compositions

Finite model for Blecher, Knopfmacher and Mays, *Casting light on integer compositions*,
Sections 1 and 3 and Conjecture 32 (p. 172). A column index is zero-based, a node
height is one-based, and a square is indexed by the height of its bottom edge.
-/

namespace BlecherIllumination

open Finset
open scoped BigOperators

variable {n m : ℕ}

/-- Height of a zero-based column, extended by zero outside the composition. -/
def height (c : Composition n) (j : ℕ) : ℕ :=
  c.blocks[j]?.getD 0

theorem height_eq_getElem (c : Composition n) {j : ℕ} (hj : j < c.length) :
    height c j = c.blocks[j] := by
  simp [height, List.getElem?_eq_getElem hj]

@[simp] private theorem height_coe (c : Composition n) (j : Fin c.length) :
    height c j = c.blocksFun j := by
  simpa only [Composition.blocksFun, List.get_eq_getElem] using height_eq_getElem c j.isLt

theorem height_pos (c : Composition n) {j : ℕ} (hj : j < c.length) :
    0 < height c j := by
  rw [height_eq_getElem c hj]
  exact c.blocks_pos' j hj

theorem height_le (c : Composition n) {j : ℕ} (hj : j < c.length) :
    height c j ≤ n := by
  calc
    height c j = c.blocksFun ⟨j, hj⟩ := height_coe c ⟨j, hj⟩
    _ ≤ n := c.blocksFun_le ⟨j, hj⟩

/-- The paper's skew height, with its index shifted to start at zero. -/
def skewHeight (c : Composition n) (j : ℕ) : ℕ :=
  height c j + j

/-- Maximum skew height of the first `k` positions. The empty maximum is zero.
Use `k ≤ c.length` for a prefix of the composition. -/
def prefixMax (c : Composition n) (k : ℕ) : ℕ :=
  (range k).sup (skewHeight c)

@[simp] private theorem prefixMax_zero (c : Composition n) : prefixMax c 0 = 0 := by
  simp [prefixMax]

private theorem prefixMax_succ (c : Composition n) (j : ℕ) :
    prefixMax c (j + 1) = max (skewHeight c j) (prefixMax c j) := by
  unfold prefixMax
  rw [Finset.range_add_one, Finset.sup_insert]

private theorem skewHeight_le_prefixMax (c : Composition n) {i k : ℕ} (hi : i < k) :
    skewHeight c i ≤ prefixMax c k :=
  Finset.le_sup (f := skewHeight c) (mem_range.mpr hi)

private theorem le_prefixMax (c : Composition n) {j : ℕ} (hj : j ≤ c.length) :
    j ≤ prefixMax c j := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ i =>
    have hpos := height_pos c (j := i) (by omega)
    have hmax := skewHeight_le_prefixMax c (i := i) (k := i + 1) (by omega)
    unfold skewHeight at hmax
    omega

/-- The maximum increase caused by column `j`, also the number of lit nodes there. -/
def recordJump (c : Composition n) (j : ℕ) : ℕ :=
  skewHeight c j - prefixMax c j

abbrev StrictRecord (c : Composition n) (j : ℕ) : Prop :=
  0 < recordJump c j

abbrev LargeJump (c : Composition n) (j : ℕ) : Prop :=
  0 < j ∧ 2 ≤ recordJump c j

theorem strictRecord_iff (c : Composition n) (j : ℕ) :
    StrictRecord c j ↔ prefixMax c j < skewHeight c j := by
  change 0 < skewHeight c j - prefixMax c j ↔ _
  omega

private theorem largeJump_iff (c : Composition n) (j : ℕ) :
    LargeJump c j ↔ 0 < j ∧ prefixMax c j + 2 ≤ skewHeight c j := by
  change (0 < j ∧ 2 ≤ skewHeight c j - prefixMax c j) ↔ _
  omega

@[simp] theorem recordJump_zero (c : Composition n) :
    recordJump c 0 = height c 0 := by
  simp [recordJump, skewHeight]

private theorem prefixMax_add_recordJump (c : Composition n) (j : ℕ) :
    prefixMax c j + recordJump c j = prefixMax c (j + 1) := by
  rw [prefixMax_succ, recordJump]
  by_cases h : prefixMax c j ≤ skewHeight c j
  · rw [max_eq_left h]
    omega
  · rw [max_eq_right (by omega)]
    omega

/-- Lowest visible lattice height on the vertical line at abscissa `x`. -/
private def leftThreshold (c : Composition n) (x : ℕ) : ℕ :=
  if x = 0 then 0 else prefixMax c x + 1 - x

/-- The finite corner visibility test allows a ray tangent to a blocking column. -/
abbrev CornerLit (c : Composition n) (x y : ℕ) : Prop :=
  leftThreshold c x ≤ y

/-- Compare the ray intercept with the upper-right corners of all columns to its left. -/
private theorem cornerLit_iff_forall (c : Composition n) (x y : ℕ) :
    CornerLit c x y ↔ ∀ i < x, skewHeight c i + 1 ≤ x + y := by
  by_cases hx : x = 0
  · subst x
    simp [leftThreshold]
  · change leftThreshold c x ≤ y ↔ _
    rw [leftThreshold, ite_eq_right hx]
    have hsub : prefixMax c x + 1 - x ≤ y ↔ prefixMax c x + 1 ≤ x + y := by
      omega
    rw [hsub]
    constructor
    · intro h i hi
      have hi' := skewHeight_le_prefixMax c hi
      omega
    · intro h
      have hxy : 0 < x + y := by omega
      have hmax : prefixMax c x ≤ x + y - 1 := by
        unfold prefixMax
        apply Finset.sup_le
        intro i hi
        have hi' := h i (mem_range.mp hi)
        omega
      omega

private theorem cornerLit_right_iff (c : Composition n) (j y : ℕ) :
    CornerLit c (j + 1) y ↔ CornerLit c j (y + 1) ∧ height c j ≤ y := by
  rw [cornerLit_iff_forall c (j + 1) y, cornerLit_iff_forall c j (y + 1)]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have hi' := h i (by omega)
      omega
    · have hj' := h j (by omega)
      unfold skewHeight at hj'
      omega
  · rintro ⟨h, htop⟩ i hi
    by_cases hij : i = j
    · subst i
      unfold skewHeight
      omega
    · have hi' := h i (by omega)
      omega

/-- Heights of visible nodes in column `j`, in the paper's skew nodal model. -/
def litNodeHeights (c : Composition n) (j : ℕ) : Finset ℕ :=
  Ioc (prefixMax c j - j) (height c j)

theorem mem_litNodeHeights (c : Composition n) {j h : ℕ} (hj : j ≤ c.length) :
    h ∈ litNodeHeights c j ↔ 0 < h ∧ h ≤ height c j ∧ prefixMax c j < h + j := by
  rw [litNodeHeights, mem_Ioc]
  have hmax := le_prefixMax c hj
  omega

private theorem litNodeHeights_card (c : Composition n) {j : ℕ} (hj : j ≤ c.length) :
    (litNodeHeights c j).card = recordJump c j := by
  rw [litNodeHeights, Nat.card_Ioc, recordJump, skewHeight]
  have hmax := le_prefixMax c hj
  omega

private theorem mem_litNodeHeights_iff_cornerLit (c : Composition n) {j h : ℕ}
    (hj : j ≤ c.length) :
    h ∈ litNodeHeights c j ↔ 0 < h ∧ h ≤ height c j ∧ CornerLit c j h := by
  rw [mem_litNodeHeights c hj]
  by_cases hfirst : j = 0
  · subst j
    simp [leftThreshold]
    omega
  · change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ leftThreshold c j ≤ h)
    rw [leftThreshold, ite_eq_right hfirst]
    omega

/-- A valid square has a lit left edge, or belongs to the top of its column
and has a lit top edge. The two alternatives use the lower-left and upper-left
corner respectively. A lone tangent corner contributes no lit edge. -/
abbrev CellLit (c : Composition n) (j b : ℕ) : Prop :=
  b < height c j ∧
    (CornerLit c j b ∨ (b + 1 = height c j ∧ CornerLit c j (b + 1)))

/-- The edge test agrees with seeing at least two of the four corners. -/
theorem cellLit_iff_two_corners (c : Composition n) {j b : ℕ} (hb : b < height c j) :
    CellLit c j b ↔
      2 ≤ (if CornerLit c j b then 1 else 0) +
        (if CornerLit c j (b + 1) then 1 else 0) +
        (if CornerLit c (j + 1) b then 1 else 0) +
        (if CornerLit c (j + 1) (b + 1) then 1 else 0) := by
  have hright : ¬ CornerLit c (j + 1) b := by
    intro h
    have htop := ((cornerLit_right_iff c j b).mp h).2
    omega
  by_cases hl : CornerLit c j b
  · have hu : CornerLit c j (b + 1) := by
      exact le_trans hl (Nat.le_succ b)
    by_cases hr : CornerLit c (j + 1) (b + 1) <;>
      simp [CellLit, hb, hl, hu, hright, hr]
  · by_cases hu : CornerLit c j (b + 1)
    · by_cases ht : b + 1 = height c j
      · have hr : CornerLit c (j + 1) (b + 1) := by
          apply (cornerLit_right_iff c j (b + 1)).mpr
          exact ⟨le_trans hu (Nat.le_succ (b + 1)), ht.ge⟩
        simpa [CellLit, hb, hl, hu, hright, hr] using ht
      · have hr : ¬ CornerLit c (j + 1) (b + 1) := by
          intro h
          have htop := ((cornerLit_right_iff c j (b + 1)).mp h).2
          omega
        simp [CellLit, hb, hl, hu, hright, ht, hr]
    · by_cases hr : CornerLit c (j + 1) (b + 1) <;>
        simp [CellLit, hb, hl, hu, hright, hr]

/-- The lit squares in a column, indexed by their bottom heights. -/
def litCellBottoms (c : Composition n) (j : ℕ) : Finset ℕ :=
  (range (height c j)).filter (CellLit c j)

@[simp] theorem mem_litCellBottoms (c : Composition n) (j b : ℕ) :
    b ∈ litCellBottoms c j ↔ CellLit c j b := by
  change (b ∈ (range (height c j)).filter (CellLit c j)) ↔ _
  simp only [mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

@[simp] private theorem litCellBottoms_zero (c : Composition n) :
    litCellBottoms c 0 = range (height c 0) := by
  ext b
  simp [CellLit, leftThreshold]

/-- An illuminated column is exactly a column whose top square is lit. -/
private theorem strictRecord_iff_top_cell (c : Composition n) {j : ℕ} (hj : j < c.length) :
    StrictRecord c j ↔ CellLit c j (height c j - 1) := by
  have hp := height_pos c hj
  have htop : height c j - 1 + 1 = height c j := by omega
  rw [strictRecord_iff, skewHeight]
  change _ ↔ height c j - 1 < height c j ∧
    (leftThreshold c j ≤ height c j - 1 ∨
      (height c j - 1 + 1 = height c j ∧ leftThreshold c j ≤ height c j - 1 + 1))
  rw [htop, leftThreshold]
  by_cases hfirst : j = 0
  · subst j
    simp
    omega
  · rw [ite_eq_right hfirst]
    omega

private theorem litCellBottoms_eq_empty (c : Composition n) (j : ℕ)
    (h : height c j < leftThreshold c j) : litCellBottoms c j = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨hb', hl | ⟨ht, hu⟩⟩ := (mem_litCellBottoms c j b).mp hb
  · change leftThreshold c j ≤ b at hl
    omega
  · change leftThreshold c j ≤ b + 1 at hu
    omega

private theorem litCellBottoms_eq_insert (c : Composition n) {j : ℕ} (hj : j < c.length)
    (ht : leftThreshold c j ≤ height c j) :
    litCellBottoms c j =
      insert (height c j - 1) (Ico (leftThreshold c j) (height c j - 1)) := by
  have hp := height_pos c hj
  ext b
  simp only [mem_litCellBottoms, mem_insert, mem_Ico]
  change (b < height c j ∧
      (leftThreshold c j ≤ b ∨
        (b + 1 = height c j ∧ leftThreshold c j ≤ b + 1))) ↔ _
  omega

/-- Section 3's local cell correction, in additive form. -/
private theorem litCellBottoms_card_add_correction (c : Composition n) {j : ℕ}
    (hj : j < c.length) :
    (litCellBottoms c j).card + (if LargeJump c j then 1 else 0) = recordJump c j := by
  by_cases hfirst : j = 0
  · subst j
    simp [LargeJump]
  · have hmax := le_prefixMax c (Nat.le_of_lt hj)
    have hthreshold : leftThreshold c j = prefixMax c j + 1 - j := ite_eq_right hfirst
    have hjump : recordJump c j = height c j + j - prefixMax c j := rfl
    by_cases htop : leftThreshold c j ≤ height c j
    · have hnot :
          height c j - 1 ∉ Ico (leftThreshold c j) (height c j - 1) := by simp
      rw [litCellBottoms_eq_insert c hj htop, card_insert_of_notMem hnot, Nat.card_Ico]
      by_cases hlarge : LargeJump c j
      · have htwo := hlarge.2
        rw [ite_eq_left hlarge]
        omega
      · have htwo : recordJump c j < 2 := by
          by_cases ht : 2 ≤ recordJump c j
          · exact (hlarge ⟨by omega, ht⟩).elim
          · omega
        rw [ite_eq_right hlarge]
        omega
    · have hempty : height c j < leftThreshold c j := by omega
      have hlarge : ¬ LargeJump c j := by
        intro h
        have htwo := h.2
        omega
      rw [litCellBottoms_eq_empty c j hempty, card_empty, ite_eq_right hlarge]
      omega

def nodeCount (c : Composition n) : ℕ :=
  ∑ j ∈ range c.length, (litNodeHeights c j).card

def cellCount (c : Composition n) : ℕ :=
  ∑ j ∈ range c.length, (litCellBottoms c j).card

def columnCount (c : Composition n) : ℕ :=
  ∑ j ∈ range c.length, if StrictRecord c j then 1 else 0

def largeJumpCount (c : Composition n) : ℕ :=
  ∑ j ∈ range c.length, if LargeJump c j then 1 else 0

private theorem sum_recordJump (c : Composition n) (k : ℕ) :
    (∑ j ∈ range k, recordJump c j) = prefixMax c k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, prefixMax_add_recordJump]

theorem nodeCount_eq_prefixMax (c : Composition n) : nodeCount c = prefixMax c c.length := by
  calc
    nodeCount c = ∑ j ∈ range c.length, recordJump c j := by
      unfold nodeCount
      apply Finset.sum_congr rfl
      intro j hj
      exact litNodeHeights_card c (Nat.le_of_lt (mem_range.mp hj))
    _ = prefixMax c c.length := sum_recordJump c _

theorem length_le_nodeCount (c : Composition n) : c.length ≤ nodeCount c := by
  rw [nodeCount_eq_prefixMax]
  exact le_prefixMax c le_rfl

theorem cellCount_add_largeJumpCount (c : Composition n) :
    cellCount c + largeJumpCount c = nodeCount c := by
  unfold cellCount largeJumpCount nodeCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [litCellBottoms_card_add_correction c hj', litNodeHeights_card c (Nat.le_of_lt hj')]

noncomputable def totalNodes (n : ℕ) : ℕ :=
  ∑ c : Composition n, nodeCount c

noncomputable def totalCells (n : ℕ) : ℕ :=
  ∑ c : Composition n, cellCount c

noncomputable def totalColumns (n : ℕ) : ℕ :=
  ∑ c : Composition n, columnCount c

/-- Replace a valid part by a positive height. The balance equation specifies the output weight. -/
def replacePart (c : Composition n) (j a : ℕ) (hj : j < c.length) (ha : 0 < a)
    (hweight : n + a = m + height c j) : Composition m where
  blocks := c.blocks.set j a
  blocks_pos := by
    intro b hb
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hb
    by_cases h : j = i
    · subst i
      rw [List.getElem_set_self hi] at hget
      exact hget ▸ ha
    · rw [List.getElem_set_ne h hi] at hget
      have hi' : i < c.blocks.length := by simpa using hi
      rw [← hget]
      exact c.blocks_pos (List.getElem_mem hi')
  blocks_sum := by
    have hold := List.sum_set c.blocks j c.blocks[j]
    rw [List.set_getElem_self hj, ite_eq_left hj, c.blocks_sum] at hold
    have hheight := height_eq_getElem c hj
    rw [List.sum_set, ite_eq_left hj]
    omega

@[simp] theorem replacePart_length (c : Composition n) (j a : ℕ) (hj : j < c.length)
    (ha : 0 < a) (hweight : n + a = m + height c j) :
    (replacePart c j a hj ha hweight).length = c.length :=
  List.length_set

@[simp] theorem height_replacePart_self (c : Composition n) (j a : ℕ) (hj : j < c.length)
    (ha : 0 < a) (hweight : n + a = m + height c j) :
    height (replacePart c j a hj ha hweight) j = a := by
  simp [height, replacePart, List.getElem?_set_self hj]

private theorem height_replacePart_of_ne (c : Composition n) {j i a : ℕ} (hj : j < c.length)
    (ha : 0 < a) (hweight : n + a = m + height c j) (hne : j ≠ i) :
    height (replacePart c j a hj ha hweight) i = height c i := by
  simp [height, replacePart, List.getElem?_set_ne hne]

theorem prefixMax_replacePart (c : Composition n) {j k a : ℕ} (hj : j < c.length)
    (ha : 0 < a) (hweight : n + a = m + height c j) (hk : k ≤ j) :
    prefixMax (replacePart c j a hj ha hweight) k = prefixMax c k := by
  unfold prefixMax
  apply Finset.sup_congr rfl
  intro i hi
  have hik := mem_range.mp hi
  simp only [skewHeight, height_replacePart_of_ne c hj ha hweight (by omega : j ≠ i)]

/-- A composition together with one marked illuminated column, including the first. -/
abbrev MarkedRecord (n : ℕ) :=
  Σ c : Composition n, { j : Fin c.length // StrictRecord c (j : ℕ) }

/-- A composition together with one marked illuminated column after the first. -/
abbrev MarkedNonfirstRecord (n : ℕ) :=
  Σ c : Composition n, { j : Fin c.length // 0 < (j : ℕ) ∧ StrictRecord c (j : ℕ) }

/-- A composition together with one marked nonfirst jump of at least two. -/
abbrev MarkedLargeJump (n : ℕ) :=
  Σ c : Composition n, { j : Fin c.length // LargeJump c (j : ℕ) }

/-- A visible node marked by its column and positive height. -/
abbrev MarkedNode (n : ℕ) :=
  Σ c : Composition n, Σ j : Fin c.length, ↥(litNodeHeights c (j : ℕ))

private theorem marked_ext {p : (c : Composition n) → Fin c.length → Prop}
    {u v : Σ c : Composition n, { j : Fin c.length // p c j }}
    (hc : u.1 = v.1) (hj : (u.2.1 : ℕ) = (v.2.1 : ℕ)) : u = v := by
  rcases u with ⟨c, u⟩
  rcases v with ⟨d, v⟩
  change c = d at hc
  subst d
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext hj)))

private def lowerMarked (n : ℕ) (x : MarkedLargeJump (n + 1)) : MarkedNonfirstRecord n := by
  rcases x with ⟨c, j, hjump⟩
  have hlarge := (largeJump_iff c (j : ℕ)).mp hjump
  have hmax := le_prefixMax c (Nat.le_of_lt j.isLt)
  have hskew : skewHeight c j = height c j + j := rfl
  have hheight : 2 ≤ height c j := by
    have htwo := hlarge.2
    omega
  have ha : 0 < height c j - 1 := by omega
  have hw : (n + 1) + (height c j - 1) = n + height c j := by omega
  let d := replacePart c j (height c j - 1) j.isLt ha hw
  have hlen : d.length = c.length := replacePart_length c _ _ _ _ _
  have hpref : prefixMax d j = prefixMax c j :=
    prefixMax_replacePart c j.isLt ha hw le_rfl
  have hpart : height d j = height c j - 1 := height_replacePart_self c _ _ _ _ _
  refine ⟨d, ⟨⟨j, hlen.symm ▸ j.isLt⟩, hlarge.1, ?_⟩⟩
  change StrictRecord d (j : ℕ)
  rw [strictRecord_iff, hpref, skewHeight, hpart]
  have htwo := hlarge.2
  omega

private def raiseMarked (n : ℕ) (x : MarkedNonfirstRecord n) : MarkedLargeJump (n + 1) := by
  rcases x with ⟨c, j, hjump⟩
  have hrecord := (strictRecord_iff c (j : ℕ)).mp hjump.2
  have ha : 0 < height c j + 1 := by omega
  have hw : n + (height c j + 1) = (n + 1) + height c j := by omega
  let d := replacePart c j (height c j + 1) j.isLt ha hw
  have hlen : d.length = c.length := replacePart_length c _ _ _ _ _
  have hpref : prefixMax d j = prefixMax c j :=
    prefixMax_replacePart c j.isLt ha hw le_rfl
  have hpart : height d j = height c j + 1 := height_replacePart_self c _ _ _ _ _
  refine ⟨d, ⟨⟨j, hlen.symm ▸ j.isLt⟩, ?_⟩⟩
  change LargeJump d (j : ℕ)
  rw [largeJump_iff, hpref, skewHeight, hpart]
  unfold skewHeight at hrecord
  exact ⟨hjump.1, by omega⟩

/-- Decreasing the marked part by one sends a nonfirst large jump to a nonfirst strict
record. Increasing that same part is its inverse. -/
def nonfirstJumpEquiv (n : ℕ) : MarkedLargeJump (n + 1) ≃ MarkedNonfirstRecord n where
  toFun := lowerMarked n
  invFun := raiseMarked n
  left_inv := by
    rintro ⟨c, j, hjump⟩
    apply marked_ext
    · apply Composition.ext
      change ((c.blocks.set j (height c j - 1)).set j
        (height (lowerMarked n ⟨c, j, hjump⟩).1 j + 1)) = c.blocks
      have hedit : height (lowerMarked n ⟨c, j, hjump⟩).1 j = height c j - 1 := by
        change (c.blocks.set j (height c j - 1))[(j : ℕ)]?.getD 0 = _
        simp
      rw [hedit, List.set_set]
      have hpos := height_pos c j.isLt
      have hrestore : height c j - 1 + 1 = height c j := by omega
      rw [hrestore, height_eq_getElem c j.isLt, List.set_getElem_self j.isLt]
    · rfl
  right_inv := by
    rintro ⟨c, j, hjump⟩
    apply marked_ext
    · apply Composition.ext
      change ((c.blocks.set j (height c j + 1)).set j
        (height (raiseMarked n ⟨c, j, hjump⟩).1 j - 1)) = c.blocks
      have hedit : height (raiseMarked n ⟨c, j, hjump⟩).1 j = height c j + 1 := by
        change (c.blocks.set j (height c j + 1))[(j : ℕ)]?.getD 0 = _
        simp
      rw [hedit, Nat.add_sub_cancel, List.set_set, height_eq_getElem c j.isLt,
        List.set_getElem_self j.isLt]
    · rfl

end BlecherIllumination
