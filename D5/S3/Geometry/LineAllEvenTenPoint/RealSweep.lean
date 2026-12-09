/- GID: D5/S3/Geometry/LineAllEvenTenPoint/RealSweep
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Real Sweep). -/
import D5.S3.Geometry.LineAllEvenTenPoint.SixPointSweep
import Mathlib.Data.Finset.Sort
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact finite sweep of real affine scores. -/

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {α : Type*} [LinearOrder α]

def score (x y : α → ℝ) (t : ℝ) (i : α) : ℝ := y i - t * x i

def slope (x y : α → ℝ) (i j : α) : ℝ := (y j - y i) / (x j - x i)

theorem score_sub (x y : α → ℝ) {i j : α} (h : x j ≠ x i) (t : ℝ) :
    score x y t j - score x y t i = (x j - x i) * (slope x y i j - t) := by
  have he := (div_mul_cancel₀ (y j - y i) (sub_ne_zero.mpr h))
  change slope x y i j * (x j - x i) = y j - y i at he
  unfold score
  linarith only [he, show (x j - x i) * (slope x y i j - t) =
    slope x y i j * (x j - x i) - t * x j + t * x i by ring]

theorem score_eq_iff (x y : α → ℝ) {i j : α} (h : x j ≠ x i) {t : ℝ} :
    score x y t i = score x y t j ↔ slope x y i j = t := by
  have he := score_sub x y h t
  constructor
  · intro h'
    rw [h', sub_self, eq_comm, mul_eq_zero] at he
    exact sub_eq_zero.mp (he.resolve_left (sub_ne_zero.mpr h))
  · intro h'
    rw [h', sub_self, mul_zero] at he
    exact (sub_eq_zero.mp he).symm

theorem score_lt_iff (x y : α → ℝ) {i j : α} (h : x i < x j) {t : ℝ} :
    score x y t i < score x y t j ↔ t < slope x y i j := by
  rw [← sub_pos (b := score x y t i), score_sub x y (ne_of_gt h),
    mul_pos_iff_of_pos_left (sub_pos.mpr h), sub_pos]

theorem score_gt_iff (x y : α → ℝ) {i j : α} (h : x i < x j) {t : ℝ} :
    score x y t j < score x y t i ↔ slope x y i j < t := by
  rw [← sub_neg (b := score x y t i), score_sub x y (ne_of_gt h)]
  have hpos := sub_pos.mpr h
  rw [mul_neg_iff]
  simp [hpos, hpos.not_gt, sub_neg]

/-- Each event time is included once, even when several secants are parallel. -/
def times (labels : List α) (x y : α → ℝ) : Finset ℝ :=
  (((labels.toFinset ×ˢ labels.toFinset).filter fun p => p.1 < p.2).image
    fun p => slope x y p.1 p.2)

theorem mem_times {labels : List α} {x y : α → ℝ} {t : ℝ} :
    t ∈ times labels x y ↔
      ∃ i ∈ labels, ∃ j ∈ labels, i < j ∧ slope x y i j = t := by
  simp only [times, Finset.mem_image, Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hij⟩, he⟩
    exact ⟨i, hi, j, hj, hij, he⟩
  · rintro ⟨i, hi, j, hj, hij, he⟩
    exact ⟨(i, j), ⟨⟨hi, hj⟩, hij⟩, he⟩

def eventTimes (labels : List α) (x y : α → ℝ) : List ℝ := (times labels x y).sort

theorem eventTimes_sorted (labels : List α) (x y : α → ℝ) :
    (eventTimes labels x y).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

@[simp] theorem mem_eventTimes {labels : List α} {x y : α → ℝ} {t : ℝ} :
    t ∈ eventTimes labels x y ↔ t ∈ times labels x y :=
  Finset.mem_sort _

def values (labels : List α) (f : α → ℝ) : Finset ℝ := labels.toFinset.image f

def fiber (labels : List α) (f : α → ℝ) (v : ℝ) : List α :=
  labels.filter fun i => decide (f i = v)

/-- Complete score fibers, in increasing score order, including singletons. -/
def blocks (labels : List α) (f : α → ℝ) : List (List α) :=
  (values labels f).sort.map (fiber labels f)

@[simp] theorem mem_fiber {labels : List α} {f : α → ℝ} {v : ℝ} {i : α} :
    i ∈ fiber labels f v ↔ i ∈ labels ∧ f i = v := by
  simp [fiber]

@[simp] theorem mem_values {labels : List α} {f : α → ℝ} {v : ℝ} :
    v ∈ values labels f ↔ ∃ i ∈ labels, f i = v := by
  simp [values]

theorem mem_blocks {labels : List α} {f : α → ℝ} {b : List α} :
    b ∈ blocks labels f ↔ ∃ v ∈ values labels f, fiber labels f v = b := by
  simp [blocks]

theorem blocks_nonempty {labels : List α} {f : α → ℝ} {b : List α}
    (hb : b ∈ blocks labels f) : b ≠ [] := by
  obtain ⟨v, hv, rfl⟩ := mem_blocks.mp hb
  obtain ⟨i, hi, he⟩ := mem_values.mp hv
  exact List.ne_nil_of_mem (mem_fiber.mpr ⟨hi, he⟩)

theorem blocks_increasing {labels : List α} {f : α → ℝ}
    (h : labels.Pairwise (· < ·)) {b : List α} (hb : b ∈ blocks labels f) :
    b.Pairwise (· < ·) := by
  obtain ⟨v, _, rfl⟩ := mem_blocks.mp hb
  exact h.filter _

theorem mem_blocks_flatten {labels : List α} {f : α → ℝ} {i : α} :
    i ∈ (blocks labels f).flatten ↔ i ∈ labels := by
  constructor
  · intro hi
    obtain ⟨b, hb, hi⟩ := List.mem_flatten.mp hi
    obtain ⟨v, _, rfl⟩ := mem_blocks.mp hb
    exact (mem_fiber.mp hi).1
  · intro hi
    exact List.mem_flatten.mpr ⟨_, mem_blocks.mpr
      ⟨f i, mem_values.mpr ⟨i, hi, rfl⟩, rfl⟩, mem_fiber.mpr ⟨hi, rfl⟩⟩

theorem same_block_iff {labels : List α} {f : α → ℝ} {i j : α} :
    (∃ b ∈ blocks labels f, i ∈ b ∧ j ∈ b) ↔
      i ∈ labels ∧ j ∈ labels ∧ f i = f j := by
  constructor
  · rintro ⟨b, hb, hi, hj⟩
    obtain ⟨v, _, rfl⟩ := mem_blocks.mp hb
    exact ⟨(mem_fiber.mp hi).1, (mem_fiber.mp hj).1,
      (mem_fiber.mp hi).2.trans (mem_fiber.mp hj).2.symm⟩
  · rintro ⟨hi, hj, he⟩
    exact ⟨_, mem_blocks.mpr ⟨f i, mem_values.mpr ⟨i, hi, rfl⟩, rfl⟩,
      mem_fiber.mpr ⟨hi, rfl⟩, mem_fiber.mpr ⟨hj, he.symm⟩⟩

private theorem between_blocks (labels : List α) (f : α → ℝ) :
    (blocks labels f).Pairwise (fun a b => ∀ i ∈ a, ∀ j ∈ b, f i < f j) := by
  unfold blocks
  exact (Finset.sortedLT_sort _).pairwise.map _ (fun a b hab i hi j hj => by
    rw [(mem_fiber.mp hi).2, (mem_fiber.mp hj).2]
    exact hab)

theorem blocks_flatten_nodup {labels : List α} (h : labels.Nodup) (f : α → ℝ) :
    (blocks labels f).flatten.Nodup := by
  apply List.nodup_flatten.mpr
  constructor
  · intro b hb
    obtain ⟨v, _, rfl⟩ := mem_blocks.mp hb
    exact h.filter _
  · exact (between_blocks labels f).imp fun hab =>
      List.disjoint_left.mpr (by intro i hi hj; exact (lt_irrefl _) (hab i hi i hj))

theorem blocks_flatten_perm {labels : List α} (h : labels.Nodup) (f : α → ℝ) :
    (blocks labels f).flatten.Perm labels :=
  (List.perm_ext_iff_of_nodup (blocks_flatten_nodup h f) h).mpr
    fun _ => mem_blocks_flatten

def before (labels : List α) (x y : α → ℝ) (t : ℝ) : List α :=
  (blocks labels (score x y t)).flatten

def after (labels : List α) (x y : α → ℝ) (t : ℝ) : List α :=
  ((blocks labels (score x y t)).map List.reverse).flatten

private theorem after_perm_before (labels : List α) (x y : α → ℝ) (t : ℝ) :
    (after labels x y t).Perm (before labels x y t) := by
  unfold after before
  generalize blocks labels (score x y t) = bs
  induction bs with
  | nil => exact .nil
  | cons b bs ih => exact (List.reverse_perm b).append ih

def preRel (f : α → ℝ) (i j : α) : Prop := f i < f j ∨ (f i = f j ∧ i < j)
def postRel (f : α → ℝ) (i j : α) : Prop := f i < f j ∨ (f i = f j ∧ j < i)

theorem before_sorted {labels : List α} (h : labels.Pairwise (· < ·))
    (x y : α → ℝ) (t : ℝ) :
    (before labels x y t).Pairwise (preRel (score x y t)) := by
  apply List.pairwise_flatten.mpr
  constructor
  · intro b hb
    obtain ⟨v, _, rfl⟩ := mem_blocks.mp hb
    exact (h.filter _).imp_of_mem fun hi hj hij =>
      Or.inr ⟨(mem_fiber.mp hi).2.trans (mem_fiber.mp hj).2.symm, hij⟩
  · exact (between_blocks _ _).imp fun hab i hi j hj => Or.inl (hab i hi j hj)

theorem after_sorted {labels : List α} (h : labels.Pairwise (· < ·))
    (x y : α → ℝ) (t : ℝ) :
    (after labels x y t).Pairwise (postRel (score x y t)) := by
  apply List.pairwise_flatten.mpr
  constructor
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    apply List.pairwise_reverse.mpr
    obtain ⟨v, _, rfl⟩ := mem_blocks.mp hc
    exact (h.filter _).imp_of_mem fun hi hj hij =>
      Or.inr ⟨(mem_fiber.mp hj).2.trans (mem_fiber.mp hi).2.symm, hij⟩
  · apply List.pairwise_map.mpr
    exact (between_blocks _ _).imp fun hab i hi j hj =>
      Or.inl (hab i (List.mem_reverse.mp hi) j (List.mem_reverse.mp hj))

private theorem before_perm {labels : List α} (h : labels.Pairwise (· < ·))
    (x y : α → ℝ) (t : ℝ) : (before labels x y t).Perm labels :=
  blocks_flatten_perm (h.imp fun h => ne_of_lt h) _

private theorem after_perm {labels : List α} (h : labels.Pairwise (· < ·))
    (x y : α → ℝ) (t : ℝ) : (after labels x y t).Perm labels :=
  (after_perm_before labels x y t).trans (before_perm h x y t)

private theorem preRel_asymm (f : α → ℝ) {i j : α} :
    preRel f i j → preRel f j i → False := by
  rintro (h | ⟨h, hij⟩) (g | ⟨g, hji⟩)
  · exact lt_asymm h g
  · exact h.ne g.symm
  · exact g.ne h.symm
  · exact lt_asymm hij hji

private theorem postRel_asymm (f : α → ℝ) {i j : α} :
    postRel f i j → postRel f j i → False := by
  rintro (h | ⟨h, hij⟩) (g | ⟨g, hji⟩)
  · exact lt_asymm h g
  · exact h.ne g.symm
  · exact g.ne h.symm
  · exact lt_asymm hij hji

def orderAt (labels : List α) (x y : α → ℝ) (t : ℝ) : List α :=
  before labels x y t

theorem orderAt_sorted {labels : List α} {x y : α → ℝ}
    (h : labels.Pairwise (· < ·))
    (hx : ∀ i ∈ labels, ∀ j ∈ labels, i < j → x i < x j)
    {t : ℝ} (ht : t ∉ times labels x y) :
    (orderAt labels x y t).Pairwise (fun i j => score x y t i < score x y t j) := by
  apply (before_sorted h x y t).imp_of_mem
  intro i j hi hj hij
  rcases hij with hlt | ⟨heq, hij⟩
  · exact hlt
  · have hi' := (before_perm h x y t).mem_iff.mp hi
    have hj' := (before_perm h x y t).mem_iff.mp hj
    exact (ht (mem_times.mpr ⟨i, hi', j, hj', hij,
      (score_eq_iff x y (ne_of_gt (hx i hi' j hj' hij))).mp heq⟩)).elim

private theorem equal_of_score_sorted {labels a b : List α} {f : α → ℝ}
    (ha : a.Perm labels) (hb : b.Perm labels)
    (hsa : a.Pairwise (fun i j => f i < f j))
    (hsb : b.Pairwise (fun i j => f i < f j)) : a = b :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hij hji => (lt_asymm hij hji).elim)
    hsa hsb (ha.trans hb.symm)

/-- All strict pairwise comparisons are constant on a closed interval
containing no event time. -/
theorem score_lt_iff_of_no_time {labels : List α} {x y : α → ℝ}
    (hx : ∀ i ∈ labels, ∀ j ∈ labels, i < j → x i < x j)
    {u v : ℝ} (huv : u ≤ v)
    (hgap : ∀ r ∈ times labels x y, r < u ∨ v < r)
    {i j : α} (hi : i ∈ labels) (hj : j ∈ labels) :
    score x y u i < score x y u j ↔ score x y v i < score x y v j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [score_lt_iff x y (hx i hi j hj hij), score_lt_iff x y (hx i hi j hj hij)]
    rcases hgap _ (mem_times.mpr ⟨i, hi, j, hj, hij, rfl⟩) with hr | hr <;> constructor <;> intro h <;> linarith
  · simp
  · rw [score_gt_iff x y (hx j hj i hi hji), score_gt_iff x y (hx j hj i hi hji)]
    rcases hgap _ (mem_times.mpr ⟨j, hj, i, hi, hji, rfl⟩) with hr | hr <;> constructor <;> intro h <;> linarith

theorem orderAt_eq_of_no_time {labels : List α} {x y : α → ℝ}
    (h : labels.Pairwise (· < ·))
    (hx : ∀ i ∈ labels, ∀ j ∈ labels, i < j → x i < x j)
    {u v : ℝ} (huv : u ≤ v)
    (hgap : ∀ r ∈ times labels x y, r < u ∨ v < r) :
    orderAt labels x y u = orderAt labels x y v := by
  have hu : u ∉ times labels x y := fun hm => by rcases hgap u hm with h' | h' <;> linarith
  have hv : v ∉ times labels x y := fun hm => by rcases hgap v hm with h' | h' <;> linarith
  have hp := before_perm h x y u
  refine equal_of_score_sorted hp (before_perm h x y v) ?_ (orderAt_sorted h hx hv)
  exact (orderAt_sorted h hx hu).imp_of_mem fun hi hj hij =>
    (score_lt_iff_of_no_time hx huv hgap (hp.mem_iff.mp hi) (hp.mem_iff.mp hj)).mp hij

/-- Every sample in the open chamber immediately to the left of a tie
has the order obtained by listing each complete tie block increasingly. -/
theorem before_eq_orderAt {labels : List α} {x y : α → ℝ}
    (h : labels.Pairwise (· < ·))
    (hx : ∀ i ∈ labels, ∀ j ∈ labels, i < j → x i < x j)
    {u t : ℝ} (hut : u < t)
    (hgap : ∀ r ∈ times labels x y, r < u ∨ t ≤ r) :
    before labels x y t = orderAt labels x y u := by
  have hu : u ∉ times labels x y := fun hm => by rcases hgap u hm with h' | h' <;> linarith
  have hp := before_perm h x y t
  refine equal_of_score_sorted hp (before_perm h x y u) ?_ (orderAt_sorted h hx hu)
  apply (before_sorted h x y t).imp_of_mem
  intro i j hi hj hij
  have hi' := hp.mem_iff.mp hi
  have hj' := hp.mem_iff.mp hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hs (w : ℝ) := score_lt_iff x y (hx i hi' j hj' hlt) (t := w)
    have he := score_eq_iff x y (ne_of_gt (hx i hi' j hj' hlt)) (t := t)
    apply (hs _).mpr
    rcases hij with hij | ⟨hij, _⟩
    · exact hut.trans ((hs t).mp hij)
    · exact (he.mp hij).symm ▸ hut
  · exact (preRel_asymm _ hij hij).elim
  · have hs (w : ℝ) := score_gt_iff x y (hx j hj' i hi' hgt) (t := w)
    have hr := hgap _ (mem_times.mpr ⟨j, hj', i, hi', hgt, rfl⟩)
    apply (hs _).mpr
    rcases hij with hij | ⟨_, hij⟩
    · exact hr.resolve_right (not_le.mpr ((hs t).mp hij))
    · exact (lt_asymm hij hgt).elim

/-- Every sample in the open chamber immediately to the right of a tie
has the order obtained by reversing each tie block in place. -/
theorem after_eq_orderAt {labels : List α} {x y : α → ℝ}
    (h : labels.Pairwise (· < ·))
    (hx : ∀ i ∈ labels, ∀ j ∈ labels, i < j → x i < x j)
    {t v : ℝ} (htv : t < v)
    (hgap : ∀ r ∈ times labels x y, r ≤ t ∨ v < r) :
    after labels x y t = orderAt labels x y v := by
  have hv : v ∉ times labels x y := fun hm => by rcases hgap v hm with h' | h' <;> linarith
  have hp := after_perm h x y t
  refine equal_of_score_sorted hp (before_perm h x y v) ?_ (orderAt_sorted h hx hv)
  apply (after_sorted h x y t).imp_of_mem
  intro i j hi hj hij
  have hi' := hp.mem_iff.mp hi
  have hj' := hp.mem_iff.mp hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hs (w : ℝ) := score_lt_iff x y (hx i hi' j hj' hlt) (t := w)
    have hr := hgap _ (mem_times.mpr ⟨i, hi', j, hj', hlt, rfl⟩)
    apply (hs _).mpr
    rcases hij with hij | ⟨_, hij⟩
    · exact hr.resolve_left (not_le.mpr ((hs t).mp hij))
    · exact (lt_asymm hlt hij).elim
  · exact (postRel_asymm _ hij hij).elim
  · have hs (w : ℝ) := score_gt_iff x y (hx j hj' i hi' hgt) (t := w)
    have he := score_eq_iff x y (ne_of_gt (hx j hj' i hi' hgt)) (t := t)
    apply (hs _).mpr
    rcases hij with hij | ⟨hij, _⟩
    · exact ((hs t).mp hij).trans htv
    · exact (he.mp hij.symm).trans_lt htv

theorem after_eq_before_of_adjacent {labels : List α} {x y : α → ℝ}
    (h : labels.Pairwise (· < ·))
    (hx : ∀ i ∈ labels, ∀ j ∈ labels, i < j → x i < x j)
    {t u : ℝ} (htu : t < u)
    (hgap : ∀ r ∈ times labels x y, r ≤ t ∨ u ≤ r) :
    after labels x y t = before labels x y u := by
  let v := (t + u) / 2
  have htv : t < v := by dsimp [v]; linarith
  have hvu : v < u := by dsimp [v]; linarith
  rw [after_eq_orderAt h hx htv fun r hr => (hgap r hr).imp_right hvu.trans_le,
    before_eq_orderAt h hx hvu fun r hr => (hgap r hr).imp_left (fun h' => h'.trans_lt htv)]

theorem orderAt_initial {labels : List α} {x y : α → ℝ}
    (h : labels.Pairwise (· < ·))
    (hx : ∀ i ∈ labels, ∀ j ∈ labels, i < j → x i < x j)
    {t : ℝ} (ht : ∀ r ∈ times labels x y, t < r) :
    orderAt labels x y t = labels := by
  refine equal_of_score_sorted (before_perm h x y t) List.Perm.rfl
    (orderAt_sorted h hx (fun hm => (lt_irrefl _) (ht _ hm))) ?_
  exact h.imp_of_mem fun hi hj hij => (score_lt_iff x y (hx _ hi _ hj hij)).mpr
    (ht _ (mem_times.mpr ⟨_, hi, _, hj, hij, rfl⟩))

theorem orderAt_final {labels : List α} {x y : α → ℝ}
    (h : labels.Pairwise (· < ·))
    (hx : ∀ i ∈ labels, ∀ j ∈ labels, i < j → x i < x j)
    {t : ℝ} (ht : ∀ r ∈ times labels x y, r < t) :
    orderAt labels x y t = labels.reverse := by
  refine equal_of_score_sorted (before_perm h x y t) (List.reverse_perm _)
    (orderAt_sorted h hx (fun hm => (lt_irrefl _) (ht _ hm))) ?_
  apply List.pairwise_reverse.mpr
  exact h.imp_of_mem fun hi hj hij => (score_gt_iff x y (hx _ hi _ hj hij)).mpr
    (ht _ (mem_times.mpr ⟨_, hi, _, hj, hij, rfl⟩))

private def blockPairs : List α → List (α × α)
  | [] => []
  | i :: is => (is.map (i, ·)) ++ blockPairs is

private theorem length_blockPairs (b : List α) :
    (blockPairs b).length = pairsIn b.length := by
  induction b with
  | nil => rfl
  | cons i is ih => simp [blockPairs, pairsIn, ih]

private theorem mem_blockPairs {b : List α} (h : b.Pairwise (· < ·)) {i j : α} :
    (i, j) ∈ blockPairs b ↔ i ∈ b ∧ j ∈ b ∧ i < j := by
  induction b with
  | nil => simp [blockPairs]
  | cons a as ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp h
    simp only [blockPairs, List.mem_append, List.mem_map, Prod.mk.injEq, ih hs, List.mem_cons]
    constructor
    · rintro (⟨k, hk, rfl, rfl⟩ | ⟨hi, hj, hij⟩)
      · exact ⟨Or.inl rfl, Or.inr hk, ha _ hk⟩
      · exact ⟨Or.inr hi, Or.inr hj, hij⟩
    · rintro ⟨rfl | hi, rfl | hj, hij⟩
      · exact (lt_irrefl _ hij).elim
      · exact Or.inl ⟨_, hj, rfl, rfl⟩
      · exact (lt_asymm hij (ha _ hi)).elim
      · exact Or.inr ⟨hi, hj, hij⟩

private theorem nodup_blockPairs {b : List α} (h : b.Pairwise (· < ·)) :
    (blockPairs b).Nodup := by
  induction b with
  | nil => simp [blockPairs]
  | cons a as ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp h
    apply List.nodup_append.mpr
    refine ⟨hs.map (a, ·) (fun i j hij he => hij.not_ge (le_of_eq (congrArg Prod.snd he).symm)),
      ih hs, ?_⟩
    intro p hp q hq he
    subst q
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact (lt_irrefl _) (ha _ ((mem_blockPairs hs).mp hq).1)

def tiePairs (labels : List α) (f : α → ℝ) : Finset (α × α) :=
  (labels.toFinset ×ˢ labels.toFinset).filter fun p => p.1 < p.2 ∧ f p.1 = f p.2

theorem mem_tiePairs {labels : List α} {f : α → ℝ} {i j : α} :
    (i, j) ∈ tiePairs labels f ↔ i ∈ labels ∧ j ∈ labels ∧ i < j ∧ f i = f j := by
  simp [tiePairs, and_assoc]

theorem card_tiePairs {labels : List α} {f : α → ℝ} (h : labels.Pairwise (· < ·)) :
    (tiePairs labels f).card = ((blocks labels f).map (fun b => pairsIn b.length)).sum := by
  let ps := ((blocks labels f).map blockPairs).flatten
  have hp : ps.Nodup := by
    apply List.nodup_flatten.mpr
    constructor
    · intro p hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
      exact nodup_blockPairs (blocks_increasing h hb)
    · apply List.pairwise_map.mpr
      apply (between_blocks labels f).imp_of_mem
      intro a b ha hb hab
      apply List.disjoint_left.mpr
      rintro ⟨i, j⟩ hi hj
      exact (lt_irrefl _) (hab i ((mem_blockPairs (blocks_increasing h ha)).mp hi).1
        i ((mem_blockPairs (blocks_increasing h hb)).mp hj).1)
  have hset : ps.toFinset = tiePairs labels f := by
    ext ⟨i, j⟩
    rw [List.mem_toFinset, mem_tiePairs]
    change (i, j) ∈ ((blocks labels f).map blockPairs).flatten ↔ _
    constructor
    · intro hm
      obtain ⟨p, hp, hpij⟩ := List.mem_flatten.mp hm
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hi, hj, hij⟩ := (mem_blockPairs (blocks_increasing h hb)).mp hpij
      obtain ⟨hil, hjl, he⟩ := same_block_iff.mp ⟨b, hb, hi, hj⟩
      exact ⟨hil, hjl, hij, he⟩
    · rintro ⟨hi, hj, hij, he⟩
      obtain ⟨b, hb, hib, hjb⟩ := same_block_iff.mpr ⟨hi, hj, he⟩
      exact List.mem_flatten.mpr ⟨blockPairs b, List.mem_map.mpr ⟨b, hb, rfl⟩,
        (mem_blockPairs (blocks_increasing h hb)).mpr ⟨hib, hjb, hij⟩⟩
  have hlen (bs : List (List α)) :
      (bs.map blockPairs).flatten.length = (bs.map fun b => pairsIn b.length).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [length_blockPairs, ih]
  rw [← hset, List.toFinset_card_of_nodup hp]
  exact hlen _

theorem one_lt_blocks_length {labels : List α} {f : α → ℝ}
    (h : ∃ i ∈ labels, ∃ j ∈ labels, f i ≠ f j) :
    1 < (blocks labels f).length := by
  obtain ⟨i, hi, j, hj, hne⟩ := h
  simpa only [blocks, List.length_map, Finset.length_sort] using
    (Finset.one_lt_card.mpr ⟨f i, mem_values.mpr ⟨i, hi, rfl⟩,
      f j, mem_values.mpr ⟨j, hj, rfl⟩, hne⟩)

def realSchedule (labels : Order) (x y : ℕ → ℝ) : Schedule :=
  (eventTimes labels x y).map (fun t => blocks labels (score x y t))

theorem legal_realSchedule {labels : Order} {x y : ℕ → ℝ}
    (h : labels.Pairwise (· < ·))
    (hx : ∀ i ∈ labels, ∀ j ∈ labels, i < j → x i < x j)
    (hblocks : ∀ t ∈ times labels x y, ∃ i ∈ labels, ∃ j ∈ labels,
      score x y t i ≠ score x y t j)
    (hrepeat : ∀ t ∈ times labels x y, 2 ≤ (tiePairs labels (score x y t)).card) :
    LegalTo labels.reverse labels (realSchedule labels x y) := by
  let E := fun t => blocks labels (score x y t)
  have hadm (t : ℝ) (ht : t ∈ times labels x y) :
      Admissible (before labels x y t) (E t) :=
    ⟨⟨rfl, fun _ => blocks_nonempty⟩, one_lt_blocks_length (hblocks t ht),
      by simpa only [card_tiePairs h, crossedPairs, E] using hrepeat t ht,
      fun _ => blocks_increasing h⟩
  have hpath (t : ℝ) (tail : List ℝ) (hs : (t :: tail).Pairwise (· < ·))
      (hmem : ∀ r ∈ t :: tail, r ∈ times labels x y)
      (hcover : ∀ r ∈ times labels x y, r ≤ t ∨ r ∈ tail) :
      LegalTo labels.reverse (before labels x y t) ((t :: tail).map E) := by
    induction tail generalizing t with
    | nil =>
      refine ⟨hadm t (hmem _ (by simp)), ?_⟩
      change after labels x y t = labels.reverse
      have hlt : t < t + 1 := by linarith
      have htop : ∀ r ∈ times labels x y, r ≤ t := fun r hr =>
        (hcover r hr).resolve_right (by simp)
      rw [after_eq_orderAt h hx hlt fun r hr => Or.inl (htop r hr)]
      exact orderAt_final h hx (fun r hr => (htop r hr).trans_lt hlt)
    | cons u tail ih =>
      obtain ⟨htu, hs'⟩ := List.pairwise_cons.mp hs
      refine ⟨hadm t (hmem _ (by simp)), ?_⟩
      change LegalTo labels.reverse (after labels x y t) ((u :: tail).map E)
      have ht' := htu u (by simp)
      have hgap : ∀ r ∈ times labels x y, r ≤ t ∨ u ≤ r := by
        intro r hr
        rcases hcover r hr with ht | hr
        · exact Or.inl ht
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact Or.inr le_rfl
          · exact Or.inr ((List.pairwise_cons.mp hs').1 r hr).le
      rw [after_eq_before_of_adjacent h hx ht' hgap]
      apply ih u hs' (fun r hr => hmem r (List.mem_cons_of_mem _ hr))
      intro r hr
      rcases hcover r hr with he | he
      · exact Or.inl (he.trans ht'.le)
      · rcases List.mem_cons.mp he with rfl | he
        · exact Or.inl le_rfl
        · exact Or.inr he
  have hs := eventTimes_sorted labels x y
  have he : ∀ r : ℝ, r ∈ eventTimes labels x y ↔ r ∈ times labels x y :=
    fun _ => mem_eventTimes
  unfold realSchedule
  change LegalTo labels.reverse labels ((eventTimes labels x y).map E)
  generalize eventTimes labels x y = ts at hs he ⊢
  cases ts with
  | nil =>
    change labels = labels.reverse
    have hempty (r : ℝ) : r ∉ times labels x y := fun hr => by simpa using (he r).mpr hr
    exact (orderAt_initial h hx (t := 0) (fun r hr => (hempty r hr).elim)).symm.trans
      (orderAt_final h hx (t := 0) (fun r hr => (hempty r hr).elim))
  | cons t tail =>
    have hbot (r : ℝ) (hr : r ∈ times labels x y) : t ≤ r := by
      rcases List.mem_cons.mp ((he r).mpr hr) with rfl | hm
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hs).1 r hm).le
    have hlt : t - 1 < t := by linarith
    have hstart : before labels x y t = labels := by
      rw [before_eq_orderAt h hx hlt (fun r hr => Or.inr (hbot r hr))]
      exact orderAt_initial h hx (fun r hr => hlt.trans_le (hbot r hr))
    have hp := hpath t tail hs (fun r => (he r).mp) (fun r hr =>
      (List.mem_cons.mp ((he r).mpr hr)).imp_left (fun h' => h'.le))
    simpa only [hstart] using hp

theorem realSchedule_mem_sixSchedules {x y : ℕ → ℝ}
    (hx : ∀ i < 6, ∀ j < 6, i < j → x i < x j)
    (hblocks : ∀ t ∈ times (List.range 6) x y,
      ∃ i < 6, ∃ j < 6, score x y t i ≠ score x y t j)
    (hrepeat : ∀ t ∈ times (List.range 6) x y,
      2 ≤ (tiePairs (List.range 6) (score x y t)).card) :
    realSchedule (List.range 6) x y ∈ sixSchedules := by
  apply mem_sixSchedules.mpr
  exact legal_realSchedule List.pairwise_lt_range
    (by simpa only [List.mem_range] using hx)
    (by simpa only [List.mem_range] using hblocks) hrepeat

end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.score_sub
#print axioms LineAllEven42059.Sweep.RealSweep.eventTimes_sorted
#print axioms LineAllEven42059.Sweep.RealSweep.mem_times
#print axioms LineAllEven42059.Sweep.RealSweep.same_block_iff
#print axioms LineAllEven42059.Sweep.RealSweep.card_tiePairs
#print axioms LineAllEven42059.Sweep.RealSweep.orderAt_eq_of_no_time
#print axioms LineAllEven42059.Sweep.RealSweep.before_eq_orderAt
#print axioms LineAllEven42059.Sweep.RealSweep.after_eq_orderAt
#print axioms LineAllEven42059.Sweep.RealSweep.after_eq_before_of_adjacent
#print axioms LineAllEven42059.Sweep.RealSweep.orderAt_initial
#print axioms LineAllEven42059.Sweep.RealSweep.orderAt_final
#print axioms LineAllEven42059.Sweep.RealSweep.legal_realSchedule
#print axioms LineAllEven42059.Sweep.RealSweep.realSchedule_mem_sixSchedules
