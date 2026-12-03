/- GID: D5/S1/Words/DoubleOccurrence/Contraction
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/Contraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Canonical blocks contract the positional mate involution. -/

import D5.S1.Words.DoubleOccurrence.PairBound
import Mathlib.Data.Finset.Sort

namespace DoubleOccurrence
namespace Mate

theorem eq_of_toFun_eq {m : ℕ} {p q : Mate m} (h : p.toFun = q.toFun) : p = q := by
  cases p
  cases q
  cases h
  rfl

/-- All the positions in one maximal joined interval. -/
noncomputable def block (p : Mate n) (x : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (p.SameBlock x)

@[simp] theorem mem_block {p : Mate n} {x y : Fin n} : y ∈ p.block x ↔ p.SameBlock x y := by
  classical
  simp [block]

theorem block_nonempty (p : Mate n) (x : Fin n) : (p.block x).Nonempty :=
  ⟨x, mem_block.mpr (.refl _)⟩

/-- The leftmost position of the maximal interval containing a position. -/
noncomputable def blockStart (p : Mate n) (x : Fin n) : Fin n :=
  (p.block x).min' (p.block_nonempty x)

theorem sameBlock_blockStart (p : Mate n) (x : Fin n) : p.SameBlock x (p.blockStart x) :=
  mem_block.mp (Finset.min'_mem _ _)

theorem blockStart_le {p : Mate n} {x y : Fin n} (h : p.SameBlock x y) :
    p.blockStart x ≤ y :=
  Finset.min'_le _ _ (mem_block.mpr h)

theorem blockStart_eq_iff {p : Mate n} {x y : Fin n} :
    p.blockStart x = p.blockStart y ↔ p.SameBlock x y := by
  constructor
  · intro h
    exact .trans _ _ _ (p.sameBlock_blockStart x) (.symm _ _ (h ▸ p.sameBlock_blockStart y))
  · intro h
    have eq : p.block x = p.block y := by
      ext z
      simp only [mem_block]
      exact ⟨.trans _ _ _ (.symm _ _ h), .trans _ _ _ h⟩
    unfold blockStart
    simp only [Finset.min'_eq_inf']
    congr

theorem blockStart_mono (p : Mate n) : Monotone p.blockStart := by
  intro x y hxy
  by_contra hn
  have hs : p.blockStart y ≤ x := le_trans (le_of_lt (lt_of_not_ge hn))
    (blockStart_le (.refl _))
  have hx := (sameBlock_convex (.symm _ _ (p.sameBlock_blockStart y)) hs hxy).2
  exact hn (le_of_eq (blockStart_eq_iff.mpr hx))

/-- The positions serving as block starts. Their increasing order is the
order of the occurrences of the contracted letters. -/
noncomputable def starts (p : Mate n) : Finset (Fin n) := Finset.univ.image p.blockStart

noncomputable def startIndex (p : Mate n) (i : Fin n) : Fin p.starts.card :=
  (p.starts.orderIsoOfFin rfl).symm ⟨p.blockStart i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

noncomputable def startPosition (p : Mate n) (i : Fin p.starts.card) : Fin n :=
  p.starts.orderEmbOfFin rfl i

theorem startPosition_index (p : Mate n) (x : Fin n) :
    p.startPosition (p.startIndex x) = p.blockStart x := by
  rw [startPosition, ← Finset.coe_orderIsoOfFin_apply, startIndex, OrderIso.apply_symm_apply]

@[simp] theorem startIndex_position (p : Mate n) (i : Fin p.starts.card) :
    p.startIndex (p.startPosition i) = i := by
  apply (p.starts.orderEmbOfFin rfl).injective
  change p.startPosition (p.startIndex (p.startPosition i)) = p.startPosition i
  rw [startPosition_index]
  obtain ⟨x, -, eq⟩ := Finset.mem_image.mp (p.starts.orderEmbOfFin_mem rfl i)
  change p.blockStart x = p.startPosition i at eq
  rw [← eq]
  exact blockStart_eq_iff.mpr (.symm _ _ (p.sameBlock_blockStart x))

theorem startIndex_eq_iff {p : Mate n} {i j : Fin n} :
    p.startIndex i = p.startIndex j ↔ p.SameBlock i j := by
  rw [← blockStart_eq_iff, ← p.startPosition_index i, ← p.startPosition_index j]
  refine ⟨congrArg _, fun h => ?_⟩
  exact (p.starts.orderEmbOfFin rfl).injective h

theorem startIndex_mono (p : Mate n) : Monotone p.startIndex := by
  intro x y h
  have le := p.blockStart_mono h
  rw [← p.startPosition_index x, ← p.startPosition_index y] at le
  exact (p.starts.orderEmbOfFin rfl).le_iff_le.mp le

/-- The mate on the contracted occurrences, in order of their intervals. -/
noncomputable def contract (p : Mate n) : Mate p.starts.card where
  toFun i := p.startIndex (p (p.startPosition i))
  involutive i := by
    change p.startIndex (p (p.startPosition (p.startIndex (p (p.startPosition i))))) = i
    rw [p.startPosition_index]
    have he : p.SameBlock (p (p.blockStart (p (p.startPosition i)))) (p.startPosition i) := by
      simpa only [apply_apply] using
        sameBlock_mate (.symm _ _ (p.sameBlock_blockStart (p (p.startPosition i))))
    exact (startIndex_eq_iff.mpr he).trans (p.startIndex_position i)
  ne_self i := by
    intro h
    exact p.not_sameBlock_mate _ (.symm _ _ (startIndex_eq_iff.mp (h.trans (p.startIndex_position i).symm)))

@[simp] theorem contract_index (p : Mate n) (i : Fin n) :
    p.contract (p.startIndex i) = p.startIndex (p i) := by
  change p.startIndex (p (p.startPosition (p.startIndex i))) = p.startIndex (p i)
  rw [p.startPosition_index]
  exact startIndex_eq_iff.mpr (sameBlock_mate (.symm _ _ (p.sameBlock_blockStart i)))

/-- A block occurrence is the first of its pair precisely when its positions
are before their corresponding mates. -/
theorem startIndex_lt_mate_iff (p : Mate n) (i : Fin n) :
    p.startIndex i < p.contract (p.startIndex i) ↔ i < p i := by
  rw [p.contract_index]
  have ne : p.startIndex i ≠ p.startIndex (p i) := fun h =>
    p.not_sameBlock_mate i (startIndex_eq_iff.mp h)
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge (p.startIndex_mono (le_of_not_gt hn))) h
  · exact fun h => lt_of_le_of_ne (p.startIndex_mono (le_of_lt h)) ne

/-- The length and orientation of a contracted letter apply at both of its
occurrences. For a singleton the reversal flag has no effect. -/
structure Expansion {k : ℕ} (q : Mate k) where
  length : Fin k → ℕ
  length_pos : ∀ i, 0 < length i
  length_mate : ∀ i, length (q i) = length i
  reversed : Fin k → Bool
  reversed_mate : ∀ i, reversed (q i) = reversed i
  singleton_forward : ∀ i, length i = 1 → reversed i = false

namespace Expansion

variable {q : Mate k}

/-- The target offset of a position inside a repeat or return interval. -/
def mateOffset (d : Expansion q) (i : Fin k) (r : Fin (d.length i)) : Fin (d.length (q i)) :=
  ⟨if d.reversed i then d.length i - 1 - r.val else r.val, by
    rw [d.length_mate i]
    have := r.isLt
    split <;> omega⟩

@[simp] theorem mateOffset_mateOffset (d : Expansion q) (i : Fin k) (r : Fin (d.length i)) :
    (d.mateOffset (q i) (d.mateOffset i r)).val = r.val := by
  simp only [mateOffset, d.length_mate, d.reversed_mate]
  have := r.isLt
  cases d.reversed i <;> simp
  omega

/-- A layout places the expanded occurrences as consecutive intervals. -/
structure Layout (d : Expansion q) (n : ℕ) where
  start : Fin k → ℕ
  bounded : ∀ i, start i + d.length i ≤ n
  separated : ∀ i j, i < j → start i + d.length i ≤ start j
  touching : ∀ i j, i.val + 1 = j.val → start i + d.length i = start j
  covers : ∀ x : Fin n, ∃ i : Fin k, start i ≤ x.val ∧ x.val < start i + d.length i

variable {d : Expansion q}

def Layout.pos {n} (l : d.Layout n) (i : Fin k) (r : Fin (d.length i)) : Fin n :=
  position (l.start i) (l.bounded i) r

@[simp] theorem Layout.pos_val {n} (l : d.Layout n) (i : Fin k) (r : Fin (d.length i)) :
    (l.pos i r).val = l.start i + r.val := rfl

/-- Exact test for adjacency of positions in two distinct expanded intervals. -/
theorem Layout.step_iff {n} (l : d.Layout n) {i j : Fin k}
    (ne : i ≠ j) (r : Fin (d.length i)) (s : Fin (d.length j)) :
    (l.pos i r).val + 1 = (l.pos j s).val ↔
      i.val + 1 = j.val ∧ r.val + 1 = d.length i ∧ s.val = 0 := by
  simp only [Layout.pos_val]
  have hr := r.isLt
  have hs := s.isLt
  constructor
  · intro h
    have ij : i < j := by
      rcases lt_trichotomy i j with hlt | he | hgt
      · exact hlt
      · exact False.elim (ne he)
      · have hsep := l.separated j i hgt
        omega
    have hsep := l.separated i j ij
    have ij' : i.val + 1 = j.val := by
      change i.val < j.val at ij
      by_contra hn
      let t : Fin k := ⟨i.val + 1, by have := j.isLt; omega⟩
      have sep₁ := l.separated i t (show i.val < i.val + 1 by omega)
      have sep₂ := l.separated t j (show i.val + 1 < j.val by omega)
      have pos := d.length_pos t
      omega
    exact ⟨ij', by omega, by omega⟩
  · rintro ⟨hij, hr, hs⟩
    have := l.touching i j hij
    omega

/-- An expanded pattern has the prescribed offset involution on its positions. -/
def Layout.Realizes {n} (l : d.Layout n) (p : Mate n) : Prop :=
  ∀ i r, p (l.pos i r) = l.pos (q i) (d.mateOffset i r)

/-- Joins inside an expanded interval hold for every prescribed length. -/
theorem Layout.internal_join {n} (l : d.Layout n) {p : Mate n} (h : l.Realizes p)
    {i : Fin k} {r s : Fin (d.length i)} (step : r.val + 1 = s.val) :
    p.Joined (l.pos i r) (l.pos i s) := by
  refine ⟨Or.inl (by simp; omega), ?_, ?_⟩
  · rw [h, h]
    unfold Adjacent
    simp only [Layout.pos_val, mateOffset]
    have := r.isLt
    have := s.isLt
    cases d.reversed i <;> simp <;> omega
  · intro eq
    rw [h] at eq
    have e := congrArg Fin.val eq
    simp only [Layout.pos_val] at e
    have hm := (d.mateOffset i r).isLt
    have hs := s.isLt
    rcases lt_trichotomy (q i) i with hlt | he | hgt
    · have := l.separated _ _ hlt
      omega
    · exact q.ne_self i he
    · have := l.separated _ _ hgt
      omega

/-- At the boundary of two successive occurrences, only the mate-block
order and the endpoint roles determine whether the positions join. -/
theorem Layout.boundary_join_iff {n} (l : d.Layout n) {p : Mate n} (h : l.Realizes p)
    {i j : Fin k} (step : i.val + 1 = j.val) :
    p.Joined (l.pos i ⟨d.length i - 1, by have := d.length_pos i; omega⟩)
        (l.pos j ⟨0, d.length_pos j⟩) ↔
      q i ≠ j ∧
        (((q i).val + 1 = (q j).val ∧ (d.reversed i = false ∨ d.length i = 1) ∧
            (d.reversed j = false ∨ d.length j = 1)) ∨
         ((q j).val + 1 = (q i).val ∧ (d.reversed i = true ∨ d.length i = 1) ∧
            (d.reversed j = true ∨ d.length j = 1))) := by
  let r : Fin (d.length i) := ⟨d.length i - 1, by have := d.length_pos i; omega⟩
  let s : Fin (d.length j) := ⟨0, d.length_pos j⟩
  have pos : i ≠ j := fun e => by rw [e] at step; omega
  have ne : q i ≠ q j := fun e => pos (q.involutive.injective e)
  have adj : (l.pos i r).val + 1 = (l.pos j s).val :=
    (l.step_iff pos r s).mpr ⟨step, by dsimp [r]; have := d.length_pos i; omega, rfl⟩
  have mateAdj : Adjacent (p (l.pos i r)) (p (l.pos j s)) ↔
      (((q i).val + 1 = (q j).val ∧ (d.reversed i = false ∨ d.length i = 1) ∧
          (d.reversed j = false ∨ d.length j = 1)) ∨
       ((q j).val + 1 = (q i).val ∧ (d.reversed i = true ∨ d.length i = 1) ∧
          (d.reversed j = true ∨ d.length j = 1))) := by
    rw [h, h]
    unfold Adjacent
    rw [l.step_iff ne, l.step_iff ne.symm]
    simp only [mateOffset, d.length_mate]
    have hi := d.length_pos i
    have hj := d.length_pos j
    cases d.reversed i <;> cases d.reversed j <;> simp [r, s, *] <;> omega
  have distinct : Adjacent (p (l.pos i r)) (p (l.pos j s)) →
      (p (l.pos i r) ≠ l.pos j s ↔ q i ≠ j) := by
    intro ha
    constructor
    · intro hp eq
      have eq' : q j = i := by rw [← eq, apply_apply]
      apply hp
      apply Fin.ext
      rw [h]
      have ha₁ : (p (l.pos i r)).val + 1 = (p (l.pos j s)).val ∨
          (p (l.pos j s)).val + 1 = (p (l.pos i r)).val := ha
      have hi := (d.mateOffset i r).isLt
      have hj := (d.mateOffset j s).isLt
      rw [h, h] at ha₁
      simp only [Layout.pos_val] at ha₁ ⊢
      simp only [eq, eq'] at ha₁ ⊢
      simp only [mateOffset, d.length_mate] at hi hj
      simp only [mateOffset] at ha₁ ⊢
      have ht := l.touching i j step
      dsimp [s]
      have hr : (if d.reversed i then d.length i - 1 - r.val else r.val) < d.length j := by
        rw [← eq, d.length_mate i]
        exact hi
      have hs : (if d.reversed j then d.length j - 1 - s.val else s.val) < d.length i := by
        rw [← eq', d.length_mate j]
        exact hj
      omega
    · intro neq eq
      rw [h] at eq
      have e := congrArg Fin.val eq
      simp only [Layout.pos_val] at e
      have h₁ := (d.mateOffset i r).isLt
      have h₂ := s.isLt
      rcases lt_trichotomy (q i) j with hlt | he | hgt
      · have := l.separated _ _ hlt
        omega
      · exact neq he
      · have := l.separated _ _ hgt
        omega
  change p.Joined (l.pos i r) (l.pos j s) ↔ _
  exact ⟨fun hh => ⟨(distinct hh.2.1).mp hh.2.2, mateAdj.mp hh.2.1⟩,
    fun hh => ⟨Or.inl adj, mateAdj.mpr hh.2, (distinct (mateAdj.mpr hh.2)).mpr hh.1⟩⟩

end Expansion
/-- The last position of a maximal joined interval. -/
noncomputable def blockEnd (p : Mate n) (x : Fin n) : Fin n :=
  (p.block x).max' (p.block_nonempty x)

theorem sameBlock_blockEnd (p : Mate n) (x : Fin n) : p.SameBlock x (p.blockEnd x) :=
  mem_block.mp (Finset.max'_mem _ _)

theorem le_blockEnd {p : Mate n} {x y : Fin n} (h : p.SameBlock x y) : y ≤ p.blockEnd x :=
  Finset.le_max' _ _ (mem_block.mpr h)

theorem block_iff_bounds (p : Mate n) (x y : Fin n) :
    p.SameBlock x y ↔ p.blockStart x ≤ y ∧ y ≤ p.blockEnd x := by
  constructor
  · intro h
    exact ⟨blockStart_le h, le_blockEnd h⟩
  · rintro ⟨hl, hr⟩
    have h := (sameBlock_convex (.trans _ _ _ (.symm _ _ (p.sameBlock_blockStart x))
      (p.sameBlock_blockEnd x)) hl hr).1
    exact .trans _ _ _ (p.sameBlock_blockStart x) h

noncomputable def width (p : Mate n) (x : Fin n) : ℕ :=
  (p.blockEnd x).val + 1 - (p.blockStart x).val

theorem start_add_width (p : Mate n) (x : Fin n) :
    (p.blockStart x).val + p.width x = (p.blockEnd x).val + 1 := by
  have le : (p.blockStart x).val ≤ (p.blockEnd x).val := blockStart_le (p.sameBlock_blockEnd x)
  unfold width
  omega

theorem width_pos (p : Mate n) (x : Fin n) : 0 < p.width x := by
  have le : (p.blockStart x).val ≤ (p.blockEnd x).val := blockStart_le (p.sameBlock_blockEnd x)
  unfold width
  omega

theorem sameBlock_iff_halfOpen (p : Mate n) (x y : Fin n) :
    p.SameBlock x y ↔ (p.blockStart x).val ≤ y.val ∧ y.val < (p.blockStart x).val + p.width x := by
  rw [block_iff_bounds, start_add_width]
  change _ ↔ (p.blockStart x).val ≤ y.val ∧ y.val + 1 ≤ (p.blockEnd x).val + 1
  rw [Nat.add_le_add_iff_right]
  rfl

theorem blockEnd_eq_of_sameBlock {p : Mate n} {x y : Fin n} (h : p.SameBlock x y) :
    p.blockEnd x = p.blockEnd y :=
  le_antisymm (le_blockEnd (.trans _ _ _ (.symm _ _ h) (p.sameBlock_blockEnd x)))
    (le_blockEnd (.trans _ _ _ h (p.sameBlock_blockEnd y)))

theorem width_eq_of_sameBlock {p : Mate n} {x y : Fin n} (h : p.SameBlock x y) :
    p.width x = p.width y := by
  unfold width
  rw [blockStart_eq_iff.mpr h, blockEnd_eq_of_sameBlock h]

/-- The mate reverses the coordinates of a whole maximal interval or
preserves them, measured from the starts of the two intervals. -/
theorem block_coordinates (p : Mate n) (x : Fin n) :
    p.width (p x) = p.width x ∧
    ∃ rev : Bool, (p.width x = 1 → rev = false) ∧
      ∀ y : Fin n, p.SameBlock x y →
        (p y).val = (p.blockStart (p x)).val +
          (if rev then p.width x - 1 - (y.val - (p.blockStart x).val)
           else y.val - (p.blockStart x).val) := by
  let a := (p.blockStart x).val
  let b := (p.blockStart (p x)).val
  let w := p.width x - 1
  have pos := p.width_pos x
  have hw : w + 1 = p.width x := by dsimp [w]; omega
  have hb : a + (w + 1) ≤ n := by
    rw [hw]
    have h := p.start_add_width x
    have := (p.blockEnd x).isLt
    dsimp [a]
    omega
  let loc := position a hb
  have mem (i : Fin (w + 1)) : p.SameBlock x (loc i) := by
    apply (p.sameBlock_iff_halfOpen x _).mpr
    change a ≤ a + i.val ∧ a + i.val < a + p.width x
    have := i.isLt
    omega
  have joined (i j : Fin (w + 1)) (step : i.val + 1 = j.val) :
      p.Joined (loc i) (loc j) := joined_of_sameBlock_step
    (.trans _ _ _ (.symm _ _ (mem i)) (mem j)) (by change a + i.val + 1 = a + j.val; omega)
  obtain ⟨c, rev, form⟩ := affine_of_joined p hb joined
  have mateLoc (i : Fin (w + 1)) : p.SameBlock (p x) (p (loc i)) := sameBlock_mate (mem i)
  let zero : Fin (w + 1) := ⟨0, by omega⟩
  let last : Fin (w + 1) := ⟨w, by omega⟩
  let low := if rev then last else zero
  let high := if rev then zero else last
  have lowEq : (p (loc low)).val = c := by
    have aux := form low
    cases rev <;> simpa [low, zero, last] using aux
  have highEq : (p (loc high)).val = c + w := by
    have aux := form high
    cases rev <;> simpa [high, zero, last] using aux
  have represent (y : Fin n) (hy : p.SameBlock x y) : ∃ i, y = loc i := by
    have h := (p.sameBlock_iff_halfOpen x y).mp hy
    change a ≤ y.val ∧ y.val < a + p.width x at h
    refine ⟨⟨y.val - a, by omega⟩, Fin.ext ?_⟩
    change y.val = a + (y.val - a)
    omega
  have range (y : Fin n) (hy : p.SameBlock (p x) y) :
      c ≤ y.val ∧ y.val ≤ c + w := by
    have pre : p.SameBlock x (p y) := by simpa only [apply_apply] using sameBlock_mate hy
    obtain ⟨i, eq⟩ := represent _ pre
    have eq' : y = p (loc i) := by simpa only [apply_apply] using congrArg (fun z => p z) eq
    rw [eq', form i]
    have := i.isLt
    cases rev <;> simp
    omega
  have he : b = c := by
    have lower : b ≤ (p (loc low)).val := blockStart_le (mateLoc low)
    exact le_antisymm (lower.trans_eq lowEq) (range _ (p.sameBlock_blockStart (p x))).1
  have hend : (p.blockEnd (p x)).val = c + w := by
    have lower : (p (loc high)).val ≤ (p.blockEnd (p x)).val := le_blockEnd (mateLoc high)
    exact le_antisymm (range _ (p.sameBlock_blockEnd (p x))).2 (highEq.symm.trans_le lower)
  have len : p.width (p x) = p.width x := by
    have h := p.start_add_width (p x)
    change b + p.width (p x) = _ at h
    omega
  have formula (y : Fin n) (hy : p.SameBlock x y) :
      (p y).val = b + (if rev then w - (y.val - a) else y.val - a) := by
    obtain ⟨i, eq⟩ := represent _ hy
    rw [eq, form i, he]
    change c + (if rev then w - i.val else i.val) =
        c + (if rev then w - (a + i.val - a) else a + i.val - a)
    rw [Nat.add_sub_cancel_left]
  refine ⟨len, (if p.width x = 1 then false else rev), ?_, ?_⟩
  · intro h
    simp [h]
  · intro y hy
    by_cases h : p.width x = 1
    · have hmem := (p.sameBlock_iff_halfOpen x y).mp hy
      change a ≤ y.val ∧ y.val < a + p.width x at hmem
      have off : y.val - a = 0 := by omega
      have wzero : w = 0 := by omega
      simpa [a, b, h, off, wzero] using formula y hy
    · simpa [a, b, w, h] using formula y hy

theorem startPosition_contract (p : Mate n) (i : Fin p.starts.card) :
    p.startPosition (p.contract i) = p.blockStart (p (p.startPosition i)) := by
  calc
    _ = p.startPosition (p.contract (p.startIndex (p.startPosition i))) :=
      congrArg (fun j => p.startPosition (p.contract j)) (p.startIndex_position i).symm
    _ = _ := by rw [p.contract_index, p.startPosition_index]

theorem startPosition_is_start (p : Mate n) (i : Fin p.starts.card) :
    p.blockStart (p.startPosition i) = p.startPosition i := by
  rw [← p.startPosition_index, p.startIndex_position]

theorem width_startPosition_contract (p : Mate n) (i : Fin p.starts.card) :
    p.width (p.startPosition (p.contract i)) = p.width (p.startPosition i) := by
  rw [p.startPosition_contract, ← width_eq_of_sameBlock (p.sameBlock_blockStart (p (p.startPosition i)))]
  exact (p.block_coordinates (p.startPosition i)).1

/-- Recover the expansion of a mate map with its canonical occurrence order. -/
noncomputable def contractionData (p : Mate n) : p.contract.Expansion where
  length i := p.width (p.startPosition i)
  length_pos i := p.width_pos _
  length_mate := p.width_startPosition_contract
  reversed i := Classical.choose (p.block_coordinates (p.startPosition (min i (p.contract i)))).2
  reversed_mate i := by simp [min_comm]
  singleton_forward i h := by
    apply (Classical.choose_spec (p.block_coordinates (p.startPosition (min i (p.contract i)))).2).1
    rcases le_total i (p.contract i) with hle | hge
    · simpa [min_eq_left hle] using h
    · simpa [min_eq_right hge, p.width_startPosition_contract] using h

theorem startPosition_increasing (p : Mate n) : StrictMono p.startPosition :=
  (p.starts.orderEmbOfFin rfl).strictMono

theorem end_lt_next_start (p : Mate n) {i j : Fin p.starts.card} (hij : i < j) :
    p.blockEnd (p.startPosition i) < p.startPosition j := by
  by_contra hn
  have hb : p.SameBlock (p.startPosition i) (p.startPosition j) :=
    (p.block_iff_bounds _ _).mpr ⟨by rw [p.startPosition_is_start]; exact (p.startPosition_increasing hij).le,
      le_of_not_gt hn⟩
  have eq := startIndex_eq_iff.mpr hb
  simp only [startIndex_position] at eq
  exact (ne_of_lt hij) eq

/-- Canonical layout obtained by listing the starts of the maximal intervals. -/
noncomputable def contractionLayout (p : Mate n) : p.contractionData.Layout n where
  start i := (p.startPosition i).val
  bounded i := by
    change (p.startPosition i).val + p.width (p.startPosition i) ≤ n
    have equality := p.start_add_width (p.startPosition i)
    rw [p.startPosition_is_start] at equality
    rw [equality]
    exact (p.blockEnd (p.startPosition i)).isLt
  separated i j h := by
    change (p.startPosition i).val + p.width (p.startPosition i) ≤ (p.startPosition j).val
    have endWidth := p.start_add_width (p.startPosition i)
    rw [p.startPosition_is_start] at endWidth
    rw [endWidth]
    exact p.end_lt_next_start h
  touching i j step := by
    change (p.startPosition i).val + p.width (p.startPosition i) = (p.startPosition j).val
    have endWidth := p.start_add_width (p.startPosition i)
    rw [p.startPosition_is_start] at endWidth
    rw [endWidth]
    have ij : i < j := by change i.val < j.val; omega
    have lower : (p.blockEnd (p.startPosition i)).val < (p.startPosition j).val := p.end_lt_next_start ij
    by_contra h
    let x : Fin n := ⟨(p.blockEnd (p.startPosition i)).val + 1, by have := (p.startPosition j).isLt; omega⟩
    have hx₁ : p.startPosition i ≤ x := by
      have b : (p.startPosition i).val ≤ (p.blockEnd (p.startPosition i)).val := le_blockEnd (.refl _)
      change (p.startPosition i).val ≤ (p.blockEnd (p.startPosition i)).val + 1
      omega
    have hx₂ : x ≤ p.startPosition j := lower
    have i_le := p.startIndex_mono hx₁
    have j_ge := p.startIndex_mono hx₂
    rw [p.startIndex_position] at i_le j_ge
    have equal : p.startIndex x = i ∨ p.startIndex x = j := by
      change i.val ≤ (p.startIndex x).val at i_le
      change (p.startIndex x).val ≤ j.val at j_ge
      by_cases ih : (p.startIndex x).val = i.val
      · exact Or.inl (Fin.ext ih)
      · right
        apply Fin.ext
        omega
    rcases equal with e | e
    · have same : p.SameBlock (p.startPosition i) x := startIndex_eq_iff.mp (by rw [p.startIndex_position, e])
      have b : x.val ≤ (p.blockEnd (p.startPosition i)).val := le_blockEnd same
      dsimp [x] at b
      omega
    · have same : p.SameBlock (p.startPosition j) x := startIndex_eq_iff.mp (by rw [p.startIndex_position, e])
      have b := blockStart_le same
      rw [p.startPosition_is_start] at b
      change (p.startPosition j).val ≤ (p.blockEnd (p.startPosition i)).val + 1 at b
      omega
  covers x := by
    let i := p.startIndex x
    have same : p.SameBlock (p.startPosition i) x := startIndex_eq_iff.mp (p.startIndex_position i)
    have h := (p.sameBlock_iff_halfOpen _ _).mp same
    rw [p.startPosition_is_start] at h
    exact ⟨i, h⟩

/-- The actual mate map has the coordinates prescribed by its contraction. -/
theorem contractionLayout_realizes (p : Mate n) :
    p.contractionLayout.Realizes p := by
  let d := p.contractionData
  let l := p.contractionLayout
  have forward (i : Fin p.starts.card) (order : i ≤ p.contract i) (r : Fin (d.length i)) :
      p (l.pos i r) = l.pos (p.contract i) (d.mateOffset i r) := by
    let x := p.startPosition i
    have hx : p.SameBlock x (l.pos i r) := by
      apply (p.sameBlock_iff_halfOpen _ _).mpr
      change (p.blockStart x).val ≤ x.val + r.val ∧
        x.val + r.val < (p.blockStart x).val + p.width x
      rw [show p.blockStart x = x from p.startPosition_is_start i]
      have h : r.val < p.width x := r.isLt
      omega
    have formula := (Classical.choose_spec (p.block_coordinates x).2).2 _ hx
    have off : (l.pos i r).val - (p.blockStart x).val = r.val := by
      rw [show p.blockStart x = x from p.startPosition_is_start i]
      change x.val + r.val - x.val = r.val
      omega
    have startEq : (p.startPosition (p.contract i)).val = (p.blockStart (p x)).val :=
      congrArg Fin.val (p.startPosition_contract i)
    rw [off] at formula
    have hs : d.reversed i = Classical.choose (p.block_coordinates x).2 := by
      change Classical.choose (p.block_coordinates (p.startPosition (min i (p.contract i)))).2 = _
      rw [min_eq_left order]
    apply Fin.ext
    change (p (l.pos i r)).val = (p.startPosition (p.contract i)).val +
      (if d.reversed i then p.width x - 1 - r.val else r.val)
    rw [hs]
    exact formula.trans (congrArg (· + _) startEq.symm)
  intro i r
  by_cases h : i ≤ p.contract i
  · exact forward i h r
  · have order : p.contract i ≤ p.contract (p.contract i) := by
      rw [apply_apply]
      exact (le_of_not_ge h)
    have eq := forward (p.contract i) order (d.mateOffset i r)
    apply p.involutive.injective
    rw [apply_apply, eq]
    apply Fin.ext
    simp only [Expansion.Layout.pos_val, Expansion.mateOffset_mateOffset, apply_apply]
    rfl

end Mate
end DoubleOccurrence
