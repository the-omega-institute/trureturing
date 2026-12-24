/- GID: D5/S3/Observer/GoldenCoding/BaseReadingSequences
   generality: G
   mirror-B: D5/B/S3/Observer/GoldenCoding/BaseReadingSequences
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pairwise consistent floor readings in a base above one are readings or left limits. -/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
The reading of a nonnegative real number `x` at level `l` in base `β` is the natural floor of
`β ^ l * x`. For `β > 1` this module determines the sequences of readings in which any two levels
can be read off one common number. Each is the sequence of all readings of one number, or it is
the limit of such sequences from the left at a number `x > 0` for which some `β ^ l * x` is a
natural number. If all positive integer powers of `β` are irrational, the sequences of the second
kind are the reading sequences of `m / β ^ l`, `m ≥ 1`, with the single entry at level `l` lowered
by one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology
open scoped NNReal

namespace D5.S3.Observer.GoldenCoding.BaseReadingSequences

/-- The readings `⌊β ^ l * x⌋` of `x` in base `β` at all levels `l`. -/
def readingSequence (β x : ℝ≥0) : ℕ → ℕ :=
  fun l => ⌊β ^ l * x⌋₊

/-- Any two entries of `n` are the readings of one nonnegative real number at their levels. -/
def PairwiseConsistent (β : ℝ≥0) (n : ℕ → ℕ) : Prop :=
  ∀ k l : ℕ, ∃ y : ℝ≥0, readingSequence β y k = n k ∧ readingSequence β y l = n l

/-- The sequence `⌈β ^ l * x⌉ - 1`. -/
def leftReadingSequence (β x : ℝ≥0) : ℕ → ℕ :=
  fun l => ⌈β ^ l * x⌉₊ - 1

/-- The reading sequence of `m / β ^ l` with its entry at level `l` replaced by `m - 1`. -/
def loweredReadingSequence (β : ℝ≥0) (l m : ℕ) : ℕ → ℕ :=
  Function.update (readingSequence β (m / β ^ l)) l (m - 1)

variable {β : ℝ≥0}

private theorem reading_eq_iff (l c : ℕ) (x : ℝ≥0) :
    readingSequence β x l = c ↔ (c : ℝ≥0) ≤ β ^ l * x ∧ β ^ l * x < c + 1 :=
  Nat.floor_eq_iff zero_le

private theorem left_eq_iff (l c : ℕ) {x : ℝ≥0} (hx : β ^ l * x ≠ 0) :
    leftReadingSequence β x l = c ↔ (c : ℝ≥0) < β ^ l * x ∧ β ^ l * x ≤ c + 1 := by
  have hceil : 0 < ⌈β ^ l * x⌉₊ := Nat.ceil_pos.2 (pos_iff_ne_zero.2 hx)
  rw [leftReadingSequence, show ⌈β ^ l * x⌉₊ - 1 = c ↔ ⌈β ^ l * x⌉₊ = c + 1 by omega,
    Nat.ceil_eq_iff c.succ_ne_zero]
  push_cast
  simp

private theorem reading_closed (x : ℝ≥0) (l : ℕ) :
    (readingSequence β x l : ℝ≥0) ≤ β ^ l * x ∧ β ^ l * x ≤ readingSequence β x l + 1 :=
  let h := (reading_eq_iff l _ x).1 rfl
  ⟨h.1, h.2.le⟩

private theorem left_closed (hβ : 1 < β) {x : ℝ≥0} (hx : 0 < x) (l : ℕ) :
    (leftReadingSequence β x l : ℝ≥0) ≤ β ^ l * x ∧
      β ^ l * x ≤ leftReadingSequence β x l + 1 :=
  let h := (left_eq_iff l _ (by positivity)).1 rfl
  ⟨h.1.le, h.2⟩

/-- The closed cells of a sequence have no more than one common point. -/
private theorem closed_cells_unique (hβ : 1 < β) {n : ℕ → ℕ} {x y : ℝ≥0}
    (hx : ∀ l, (n l : ℝ≥0) ≤ β ^ l * x ∧ β ^ l * x ≤ n l + 1)
    (hy : ∀ l, (n l : ℝ≥0) ≤ β ^ l * y ∧ β ^ l * y ≤ n l + 1) : x = y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  by_contra hne
  have hgap : (0 : ℝ) < y - x := sub_pos.mpr (NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hxy hne))
  obtain ⟨l, hl⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (NNReal.one_lt_coe.2 hβ)).atTop_mul_const
    hgap).eventually_ge_atTop 2).exists
  have h₁ : (n l : ℝ) ≤ (β : ℝ) ^ l * x := by exact_mod_cast (hx l).1
  have h₂ : (β : ℝ) ^ l * y ≤ n l + 1 := by exact_mod_cast (hy l).2
  linarith [mul_sub ((β : ℝ) ^ l) (y : ℝ) x]

/-- Pairwise consistency already gives one point common to all closed cells. -/
private theorem exists_common_point (hβ : 1 < β) {n : ℕ → ℕ} (hn : PairwiseConsistent β n) :
    ∃ x : ℝ≥0, ∀ l, (n l : ℝ≥0) ≤ β ^ l * x ∧ β ^ l * x ≤ n l + 1 := by
  have hpos (l : ℕ) : 0 < β ^ l := by positivity
  have hle (k l : ℕ) : (n k : ℝ≥0) / β ^ k ≤ (n l + 1) / β ^ l := by
    obtain ⟨y, hk, hl⟩ := hn k l
    exact ((div_le_iff₀' (hpos k)).2 ((reading_eq_iff k _ y).1 hk).1).trans
      ((le_div_iff₀' (hpos l)).2 ((reading_eq_iff l _ y).1 hl).2.le)
  have hbdd : BddAbove (Set.range fun k => (n k : ℝ≥0) / β ^ k) :=
    ⟨_, Set.forall_mem_range.2 fun k => hle k 0⟩
  exact ⟨⨆ k, (n k : ℝ≥0) / β ^ k, fun l =>
    ⟨(div_le_iff₀' (hpos l)).1 (le_ciSup hbdd l),
      (le_div_iff₀' (hpos l)).1 (ciSup_le fun k => hle k l)⟩⟩

/-- At every level, all numbers sufficiently close to `x` from the left have the entry
`⌈β ^ k * x⌉ - 1` as their reading. No condition on the base is needed. -/
theorem eventually_reading_eq_left (β x : ℝ≥0) (k : ℕ) :
    ∀ᶠ y in 𝓝[<] x, readingSequence β y k = leftReadingSequence β x k := by
  rcases eq_or_ne (β ^ k * x) 0 with h0 | h0
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : β ^ k * y = 0 := le_antisymm (h0 ▸ mul_le_mul_right hy.le _) zero_le
    simp [readingSequence, leftReadingSequence, h0, hy0]
  have hcont : Tendsto (fun y : ℝ≥0 => β ^ k * y) (𝓝[<] x) (𝓝 (β ^ k * x)) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  have h := (left_eq_iff k _ h0).1 rfl
  filter_upwards [hcont.eventually_const_lt h.1, self_mem_nhdsWithin] with y hy hyx
  exact (reading_eq_iff k _ y).2 ⟨hy.le,
    (mul_lt_mul_of_pos_left hyx (pos_iff_ne_zero.2 (left_ne_zero_of_mul h0))).trans_le h.2⟩

private theorem left_consistent {x : ℝ≥0} (hx : 0 < x) :
    PairwiseConsistent β (leftReadingSequence β x) := by
  intro i j
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hx⟩
  exact ((eventually_reading_eq_left β x i).and (eventually_reading_eq_left β x j)).exists

private theorem reading_ne_left (hβ : 1 < β) {x : ℝ≥0} (hx : 0 < x)
    (hgrid : ∃ l m : ℕ, β ^ l * x = m) (y : ℝ≥0) :
    readingSequence β y ≠ leftReadingSequence β x := by
  obtain ⟨l, m, hm⟩ := hgrid
  intro h
  obtain rfl : y = x := closed_cells_unique hβ (reading_closed y) (h ▸ left_closed hβ hx)
  have hread : readingSequence β y l = m := by rw [readingSequence, hm, Nat.floor_natCast]
  have hlt := ((left_eq_iff l _ (by positivity)).1 (congrFun h l).symm).1
  rw [hread, hm] at hlt
  exact lt_irrefl _ hlt

private theorem reading_or_left (hβ : 1 < β) {n : ℕ → ℕ} (hn : PairwiseConsistent β n) :
    (∃ x, readingSequence β x = n) ∨
      ∃ x, 0 < x ∧ (∃ l m : ℕ, β ^ l * x = m) ∧ leftReadingSequence β x = n := by
  obtain ⟨x, hx⟩ := exists_common_point hβ hn
  by_cases hlt : ∀ l, β ^ l * x < n l + 1
  · exact .inl ⟨x, funext fun l => (reading_eq_iff l _ x).2 ⟨(hx l).1, hlt l⟩⟩
  push Not at hlt
  obtain ⟨l, hl⟩ := hlt
  have hxl : β ^ l * x = n l + 1 := le_antisymm (hx l).2 hl
  have hx0 : 0 < x := pos_iff_ne_zero.2 fun h => by
    rw [h, mul_zero] at hxl
    exact (Nat.cast_add_one_pos (n l)).ne hxl
  refine .inr ⟨x, hx0, ⟨l, n l + 1, by push_cast; exact hxl⟩,
    funext fun k => (left_eq_iff k _ (by positivity)).2 ⟨?_, (hx k).2⟩⟩
  obtain ⟨y, hk, hy⟩ := hn k l
  have hyx : y < x := lt_of_mul_lt_mul_left (hxl ▸ ((reading_eq_iff l _ y).1 hy).2) zero_le
  exact ((reading_eq_iff k _ y).1 hk).1.trans_lt (mul_lt_mul_of_pos_left hyx (by positivity))

/-- **Classification of reading sequences in a base above one.**
(i) Every reading sequence is pairwise consistent.
(ii) For `x > 0` the sequence `⌈β ^ l * x⌉ - 1` is pairwise consistent.
(iii) If moreover some `β ^ l * x` is a natural number, it is the reading sequence of no number.
(iv) A pairwise consistent sequence is the reading sequence of exactly one number, or it is the
sequence of (iii) for exactly one `x`, and not both. -/
theorem pairwiseConsistent_classification (hβ : 1 < β) :
    (∀ x : ℝ≥0, PairwiseConsistent β (readingSequence β x)) ∧
    (∀ x : ℝ≥0, 0 < x → PairwiseConsistent β (leftReadingSequence β x)) ∧
    (∀ x : ℝ≥0, 0 < x → (∃ l m : ℕ, β ^ l * x = m) →
      ∀ y : ℝ≥0, readingSequence β y ≠ leftReadingSequence β x) ∧
    ∀ n : ℕ → ℕ, PairwiseConsistent β n →
      ((∃! x : ℝ≥0, readingSequence β x = n) ∧
        ¬ ∃ x : ℝ≥0, 0 < x ∧ (∃ l m : ℕ, β ^ l * x = m) ∧ leftReadingSequence β x = n) ∨
      ((∃! x : ℝ≥0, 0 < x ∧ (∃ l m : ℕ, β ^ l * x = m) ∧ leftReadingSequence β x = n) ∧
        ¬ ∃ x : ℝ≥0, readingSequence β x = n) := by
  refine ⟨fun x k l => ⟨x, rfl, rfl⟩, fun x => left_consistent,
    fun x hx hgrid => reading_ne_left hβ hx hgrid, fun n hn => ?_⟩
  rcases reading_or_left hβ hn with ⟨x, rfl⟩ | ⟨x, hx, hgrid, rfl⟩
  · refine .inl ⟨⟨x, rfl, fun y hy => ?_⟩, ?_⟩
    · exact closed_cells_unique hβ (reading_closed y) (hy ▸ reading_closed x)
    · rintro ⟨y, hy, hgrid, h⟩
      exact reading_ne_left hβ hy hgrid x h.symm
  · refine .inr ⟨⟨x, ⟨hx, hgrid, rfl⟩, ?_⟩, fun ⟨y, h⟩ => reading_ne_left hβ hx hgrid y h⟩
    rintro y ⟨hy, -, h⟩
    exact closed_cells_unique hβ (left_closed hβ hy) (h ▸ left_closed hβ hx)

/-- If the positive powers of `β` are irrational, a positive number has a natural multiple
`β ^ l * x` at no more than one level. -/
private theorem level_unique (hirr : ∀ k : ℕ, 1 ≤ k → Irrational ((β : ℝ) ^ k))
    {x : ℝ≥0} {k l a b : ℕ} (hx : x ≠ 0) (hk : β ^ k * x = a) (hl : β ^ l * x = b) : k = l := by
  wlog hkl : k ≤ l generalizing k l a b
  · exact (this hl hk (le_of_not_ge hkl)).symm
  by_contra hne
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_ne hkl hne)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact (hirr 1 le_rfl).ne_zero (by simp)
  have ha : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (pow_ne_zero k hβ0) hx (by simpa using hk)
  refine ((hirr (d + 1) (by omega)).mul_natCast ha).ne_nat b ?_
  have h : β ^ (d + 1) * a = b := by rw [← hl, ← hk]; ring
  exact_mod_cast h

private theorem lowered_eq_left (hβ : 1 < β)
    (hirr : ∀ k : ℕ, 1 ≤ k → Irrational ((β : ℝ) ^ k)) {l m : ℕ} (hm : 1 ≤ m) :
    loweredReadingSequence β l m = leftReadingSequence β (m / β ^ l) := by
  have hgrid : β ^ l * (m / β ^ l) = (m : ℝ≥0) := mul_div_cancel₀ _ (by positivity)
  have hx : (m : ℝ≥0) / β ^ l ≠ 0 := by positivity
  funext k
  rcases eq_or_ne k l with rfl | hk
  · rw [loweredReadingSequence, Function.update_self, leftReadingSequence, hgrid,
      Nat.ceil_natCast]
  · rw [loweredReadingSequence, Function.update_of_ne hk]
    refine ((left_eq_iff k _ (by positivity)).2 ⟨?_, (reading_closed _ k).2⟩).symm
    exact lt_of_le_of_ne (reading_closed _ k).1 fun h => hk (level_unique hirr hx h.symm hgrid)

/-- **Classification for a base with irrational powers.**
(i) Every reading sequence is pairwise consistent.
(ii) For `m ≥ 1`, the reading sequence of `m / β ^ l` lowered by one at level `l` is pairwise
consistent and is the reading sequence of no number.
(iii) A pairwise consistent sequence is the reading sequence of exactly one number, or it is the
lowered sequence of exactly one pair `(l, m)` with `m ≥ 1`, and not both. -/
theorem pairwiseConsistent_classification_of_irrational_pow (hβ : 1 < β)
    (hirr : ∀ k : ℕ, 1 ≤ k → Irrational ((β : ℝ) ^ k)) :
    (∀ x : ℝ≥0, PairwiseConsistent β (readingSequence β x)) ∧
    (∀ l m : ℕ, 1 ≤ m →
      PairwiseConsistent β (loweredReadingSequence β l m) ∧
        ∀ x : ℝ≥0, readingSequence β x ≠ loweredReadingSequence β l m) ∧
    ∀ n : ℕ → ℕ, PairwiseConsistent β n →
      ((∃! x : ℝ≥0, readingSequence β x = n) ∧
        ¬ ∃ p : ℕ × ℕ, 1 ≤ p.2 ∧ loweredReadingSequence β p.1 p.2 = n) ∨
      ((∃! p : ℕ × ℕ, 1 ≤ p.2 ∧ loweredReadingSequence β p.1 p.2 = n) ∧
        ¬ ∃ x : ℝ≥0, readingSequence β x = n) := by
  obtain ⟨hread, hleft, hne, hclass⟩ := pairwiseConsistent_classification hβ
  have hpos {l m : ℕ} (hm : 1 ≤ m) : 0 < (m : ℝ≥0) / β ^ l := by positivity
  have hgrid (l m : ℕ) : β ^ l * (m / β ^ l) = (m : ℝ≥0) := mul_div_cancel₀ _ (by positivity)
  refine ⟨hread, fun l m hm => ?_, fun n hn => ?_⟩
  · rw [lowered_eq_left hβ hirr hm]
    exact ⟨hleft _ (hpos hm), hne _ (hpos hm) ⟨l, m, hgrid l m⟩⟩
  rcases hclass n hn with ⟨hx, hno⟩ | ⟨⟨x, ⟨hx, ⟨l, m, hm⟩, rfl⟩, huniq⟩, hno⟩
  · refine .inl ⟨hx, ?_⟩
    rintro ⟨⟨l, m⟩, hm, h⟩
    exact hno ⟨_, hpos hm, ⟨l, m, hgrid l m⟩, (lowered_eq_left hβ hirr hm).symm.trans h⟩
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h => by
      rw [h, Nat.cast_zero] at hm
      exact (mul_pos (pow_pos (zero_lt_one.trans hβ) l) hx).ne' hm
    have hxm : x = m / β ^ l := eq_div_of_mul_eq (by positivity) (by rw [mul_comm]; exact hm)
    refine .inr ⟨⟨(l, m), ⟨hm1, by rw [lowered_eq_left hβ hirr hm1, hxm]⟩, ?_⟩, hno⟩
    rintro ⟨l', m'⟩ ⟨hm', h⟩
    have hx' : (m' : ℝ≥0) / β ^ l' = x :=
      huniq _ ⟨hpos hm', ⟨l', m', hgrid l' m'⟩, (lowered_eq_left hβ hirr hm').symm.trans h⟩
    have hl' : β ^ l' * x = m' := hx' ▸ hgrid l' m'
    obtain rfl := level_unique hirr hx.ne' hl' hm
    exact Prod.ext rfl (by exact_mod_cast hl'.symm.trans hm)

end D5.S3.Observer.GoldenCoding.BaseReadingSequences
