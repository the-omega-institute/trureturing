/- GID: D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/Buchweitz/Fringe
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Truncated iterated sumsets of a separated fringe have a sum-of-squares cardinality. -/
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Square counts for a separated fringe

A sum below the cutoff uses at most one high point. Residue blocks
separate the possible high points, and consecutive odd row sizes give
one square for each block.
-/

set_option autoImplicit false

namespace D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe

open Finset
open scoped Pointwise BigOperators

/-- The high fringe point indexed by h (the residue block is numbered h+1). -/
private def high (a R b : ℕ) {W : ℕ} (cap : Fin W → ℕ) (h : Fin W) : ℕ :=
  (R + 1 - cap h) * a + (h.val + 1) * b

/-- The actual four low points and the W separated high points. -/
def fringe (a R b : ℕ) {W : ℕ} (cap : Fin W → ℕ) : Finset ℕ :=
  {0, a, a + 1, a + 2} ∪ univ.image (high a R b cap)

private theorem mem_fringe {a R b W x : ℕ} {cap : Fin W → ℕ} :
    x ∈ fringe a R b cap ↔
      x = 0 ∨ (∃ r ≤ 2, x = a + r) ∨ (∃ h, x = high a R b cap h) := by
  simp only [fringe, mem_union, mem_insert, mem_singleton, mem_image,
    mem_univ, true_and]
  constructor
  · rintro ((h | h | h | h) | ⟨h, hh⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨0, by decide, by simpa using h⟩)
    · exact Or.inr (Or.inl ⟨1, by decide, h⟩)
    · exact Or.inr (Or.inl ⟨2, by decide, h⟩)
    · exact Or.inr (Or.inr ⟨h, hh.symm⟩)
  · rintro (h | ⟨r, hr, h⟩ | ⟨h, hh⟩)
    · exact Or.inl (Or.inl h)
    · have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl (Or.inr (Or.inl (by simpa using h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr ⟨h, hh.symm⟩

theorem zero_mem_fringe (a R b W : ℕ) (cap : Fin W → ℕ) :
    0 ∈ fringe a R b cap :=
  mem_fringe.mpr (Or.inl rfl)

/-- Low points realize every digit from zero through twice the number of
nonzero terms, with the remaining terms equal to zero. -/
private theorem low_mem_nsmul (a R b W : ℕ) (cap : Fin W → ℕ)
    {n i r : ℕ} (hi : i ≤ n) (hr : r ≤ 2 * i) :
    i * a + r ∈ n • fringe a R b cap := by
  induction n generalizing i r with
  | zero =>
      have hi0 : i = 0 := by omega
      have hr0 : r = 0 := by omega
      subst i
      subst r
      simp
  | succ n ih =>
      rw [succ_nsmul, mem_add]
      by_cases hiz : i = 0
      · subst i
        have hr0 : r = 0 := by omega
        subst r
        exact ⟨0, by simpa using (ih (i := 0) (r := 0) (by omega) (by omega)),
          0, zero_mem_fringe a R b W cap, by simp⟩
      · have h'i : i - 1 ≤ n := by omega
        have h'r : r - 2 ≤ 2 * (i - 1) := by omega
        have hd : min r 2 ≤ 2 := min_le_right _ _
        refine ⟨(i - 1) * a + (r - 2), ih h'i h'r,
          a + min r 2, mem_fringe.mpr (Or.inr (Or.inl ⟨min r 2, hd, rfl⟩)), ?_⟩
        have he : (i - 1) * a + a = i * a := by
          rw [← Nat.succ_mul]
          congr 1
          omega
        omega

/-- A high point and i nonzero low terms realize this digit, with zero padding. -/
private theorem high_mem_nsmul (a R b W : ℕ) (cap : Fin W → ℕ)
    {n i r : ℕ} (h : Fin W) (hi : i < n) (hr : r ≤ 2 * i) :
    high a R b cap h + i * a + r ∈ n • fringe a R b cap := by
  cases n with
  | zero => omega
  | succ n =>
      rw [succ_nsmul, mem_add]
      exact ⟨i * a + r, low_mem_nsmul a R b W cap (by omega) hr,
        high a R b cap h, mem_fringe.mpr (Or.inr (Or.inr ⟨h, rfl⟩)), by omega⟩

/-- Below (R+1)a there is room for at most one high term. -/
private theorem truncated_representation {a R b W : ℕ} {cap : Fin W → ℕ}
    (hc : ∀ h, 2 * cap h ≤ R + 1)
    {n x : ℕ} (hx : x ∈ n • fringe a R b cap) (hlt : x < (R + 1) * a) :
    (∃ i ≤ n, ∃ r ≤ 2 * i, x = i * a + r) ∨
    (∃ h : Fin W, ∃ i < n, ∃ r ≤ 2 * i,
      x = high a R b cap h + i * a + r) := by
  induction n generalizing x with
  | zero =>
      have hx0 : x = 0 := by simpa using hx
      exact Or.inl ⟨0, by omega, 0, by omega, by simpa using hx0⟩
  | succ n ih =>
      rw [succ_nsmul, mem_add] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      have hylt : y < (R + 1) * a := by omega
      rcases ih hy hylt with ⟨i, hi, r, hr, hy'⟩ | ⟨h, i, hi, r, hr, hy'⟩
      · rcases mem_fringe.mp hz with hz | ⟨d, hd, hz⟩ | ⟨h, hz⟩
        · exact Or.inl ⟨i, by omega, r, hr, by omega⟩
        · refine Or.inl ⟨i + 1, by omega, r + d, by omega, ?_⟩
          rw [Nat.add_mul]
          simp only [one_mul]
          omega
        · exact Or.inr ⟨h, i, by omega, r, hr, by omega⟩
      · rcases mem_fringe.mp hz with hz | ⟨d, hd, hz⟩ | ⟨k, hz⟩
        · exact Or.inr ⟨h, i, by omega, r, hr, by omega⟩
        · refine Or.inr ⟨h, i + 1, by omega, r + d, by omega, ?_⟩
          rw [Nat.add_mul]
          simp only [one_mul]
          omega
        · exfalso
          have hq : R + 1 ≤ (R + 1 - cap h) + (R + 1 - cap k) := by
            have := hc h
            have := hc k
            omega
          have hm := Nat.mul_le_mul_right a hq
          simp only [Nat.add_mul, one_mul] at hm hlt
          unfold high at hy' hz
          omega

/-- Inclusive interval for one low-digit row in residue block h. -/
private def row (a b q h i : ℕ) : Finset ℕ :=
  Icc ((q + i) * a + h * b) ((q + i) * a + h * b + 2 * i)

private theorem mem_row {a b q h i x : ℕ} :
    x ∈ row a b q h i ↔ ∃ r ≤ 2 * i, x = (q + i) * a + h * b + r := by
  rw [row, mem_Icc]
  constructor
  · intro hx
    exact ⟨x - ((q + i) * a + h * b), by omega, by omega⟩
  · rintro ⟨r, hr, rfl⟩
    omega

/-- A residue block consists of its first k rows. -/
private def block (a b q h k : ℕ) : Finset ℕ :=
  (range k).biUnion (row a b q h)

private theorem mem_block {a b q h k x : ℕ} :
    x ∈ block a b q h k ↔
      ∃ i < k, ∃ r ≤ 2 * i, x = (q + i) * a + h * b + r := by
  simp [block, mem_row]

/-- Each row has exactly 2i+1 elements. -/
private theorem card_row (a b q h i : ℕ) : (row a b q h i).card = 2 * i + 1 := by
  rw [row, Nat.card_Icc]
  omega

/-- Both the quotient and the residue are unique below one full base-a digit. -/
private theorem digit_unique {a q t r s : ℕ}
    (hr : r < a) (hs : s < a) (he : q * a + r = t * a + s) :
    q = t ∧ r = s := by
  have hq : q = t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := Nat.mul_le_mul_right a (show q + 1 ≤ t by omega)
      rw [Nat.add_mul, one_mul] at hm
      omega
    · have hm := Nat.mul_le_mul_right a (show t + 1 ≤ q by omega)
      rw [Nat.add_mul, one_mul] at hm
      omega
  subst t
  exact ⟨rfl, by omega⟩

private theorem residue_bounds {a b R W h i r : ℕ}
    (hb : 2 * R < b) (ha : (W + 1) * b ≤ a)
    (hh : h ≤ W) (hi : i ≤ R) (hr : r ≤ 2 * i) :
    h * b ≤ h * b + r ∧ h * b + r < (h + 1) * b ∧ h * b + r < a := by
  have hm := Nat.mul_le_mul_right b (show h + 1 ≤ W + 1 by omega)
  rw [Nat.add_mul, one_mul] at hm ⊢
  omega

private theorem residue_block_unique {b h k r s : ℕ}
    (hr : r < b) (hs : s < b) (he : h * b + r = k * b + s) :
    h = k := (digit_unique hr hs he).1

/-- Rows in a residue block are pairwise disjoint under separation. -/
private theorem row_disjoint {a b R W q h i j : ℕ}
    (hb : 2 * R < b) (ha : (W + 1) * b ≤ a) (hh : h ≤ W)
    (hi : i ≤ R) (hj : j ≤ R) (hne : i ≠ j) :
    Disjoint (row a b q h i) (row a b q h j) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨r, hr, hx'⟩ := mem_row.mp hx
  obtain ⟨s, hs, hy'⟩ := mem_row.mp hy
  have hres := (residue_bounds hb ha hh hi hr).2.2
  have hres' := (residue_bounds hb ha hh hj hs).2.2
  have he : (q + i) * a + (h * b + r) = (q + j) * a + (h * b + s) := by omega
  have hq := (digit_unique hres hres' he).1
  omega

/-- Distinct residue blocks are disjoint even when their quotient ranges overlap. -/
private theorem block_disjoint {a b R W q t h k u v : ℕ}
    (hb : 2 * R < b) (ha : (W + 1) * b ≤ a)
    (hh : h ≤ W) (hk : k ≤ W) (hu : u ≤ R + 1) (hv : v ≤ R + 1)
    (hne : h ≠ k) : Disjoint (block a b q h u) (block a b t k v) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i, hi, r, hr, hx'⟩ := mem_block.mp hx
  obtain ⟨j, hj, s, hs, hy'⟩ := mem_block.mp hy
  have hres := (residue_bounds hb ha hh (show i ≤ R by omega) hr).2.2
  have hres' := (residue_bounds hb ha hk (show j ≤ R by omega) hs).2.2
  have he : (q + i) * a + (h * b + r) = (t + j) * a + (k * b + s) := by omega
  have hres_eq := (digit_unique hres hres' he).2
  exact hne (residue_block_unique (by omega) (by omega) hres_eq)

private theorem sum_odd (k : ℕ) : ∑ i ∈ range k, (2 * i + 1) = k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private theorem card_block {a b R W q h k : ℕ}
    (hb : 2 * R < b) (ha : (W + 1) * b ≤ a) (hh : h ≤ W)
    (hk : k ≤ R + 1) : (block a b q h k).card = k ^ 2 := by
  unfold block
  rw [card_biUnion]
  · simp only [card_row, sum_odd]
  · intro i hi j hj hij
    simp only [Finset.mem_coe, mem_range] at hi hj
    exact row_disjoint hb ha hh (by omega) (by omega) hij

/-- The finite set of sums of exactly n fringe terms lying below the cutoff. -/
private def truncated (a R b : ℕ) {W : ℕ} (cap : Fin W → ℕ) (n : ℕ) : Finset ℕ :=
  (n • fringe a R b cap).filter (fun x => x < (R + 1) * a)

private theorem mem_truncated_iff {a R b W n x : ℕ} {cap : Fin W → ℕ}
    (hb : 2 * R < b) (ha : (W + 1) * b ≤ a)
    (hc : ∀ h, 2 * cap h ≤ R + 1)
    (hp : ∀ h, 1 ≤ cap h) :
    x ∈ truncated a R b cap n ↔
      x ∈ block a b 0 0 (min n R + 1) ∨
      ∃ h : Fin W, x ∈ block a b (R + 1 - cap h) (h.val + 1) (min n (cap h)) := by
  have hcut : ∀ q h i r : ℕ, q + i ≤ R → h ≤ W → i ≤ R → r ≤ 2 * i →
      (q + i) * a + h * b + r < (R + 1) * a := by
    intro q h i r hq hh hi hr
    have hres := (residue_bounds hb ha hh hi hr).2.2
    have hm := Nat.mul_le_mul_right a (show q + i + 1 ≤ R + 1 by omega)
    rw [Nat.add_mul, one_mul] at hm
    omega
  unfold truncated
  rw [mem_filter]
  constructor
  · rintro ⟨hx, hlt⟩
    rcases truncated_representation hc hx hlt with
      ⟨i, hi, r, hr, he⟩ | ⟨h, i, hi, r, hr, he⟩
    · have hiR : i ≤ R := by
        by_contra hn
        have hm := Nat.mul_le_mul_right a (show R + 1 ≤ i by omega)
        omega
      exact Or.inl (mem_block.mpr ⟨i, by omega, r, hr, by simpa using he⟩)
    · have hcap := hc h
      have hq : R + 1 - cap h + i ≤ R := by
        by_contra hn
        have hm := Nat.mul_le_mul_right a (show R + 1 ≤ R + 1 - cap h + i by omega)
        simp only [Nat.add_mul, one_mul] at hm hlt
        unfold high at he
        omega
      have hij : i < cap h := by omega
      refine Or.inr ⟨h, mem_block.mpr ⟨i, by omega, r, hr, ?_⟩⟩
      rw [Nat.add_mul]
      unfold high at he
      omega
  · rintro (hlo | ⟨h, hhi⟩)
    · obtain ⟨i, hi, r, hr, he⟩ := mem_block.mp hlo
      constructor
      · simp only [zero_add, zero_mul, add_zero] at he
        rw [he]
        exact low_mem_nsmul a R b W cap (by omega) hr
      · rw [he]
        exact hcut 0 0 i r (by omega) (by omega) (by omega) hr
    · obtain ⟨i, hi, r, hr, he⟩ := mem_block.mp hhi
      have hc' := hc h
      have hp' := hp h
      have hh := h.isLt
      constructor
      · have he' : x = high a R b cap h + i * a + r := by
          unfold high
          rw [Nat.add_mul] at he
          omega
        rw [he']
        exact high_mem_nsmul a R b W cap h (by omega) hr
      · rw [he]
        exact hcut (R + 1 - cap h) (h.val + 1) i r (by omega) (by omega) (by omega) hr

/-- Exact set equality with the disjoint residue blocks. -/
private theorem truncated_eq_blocks {a R b W n : ℕ} {cap : Fin W → ℕ}
    (hb : 2 * R < b) (ha : (W + 1) * b ≤ a)
    (hc : ∀ h, 2 * cap h ≤ R + 1) (hp : ∀ h, 1 ≤ cap h) :
    truncated a R b cap n =
      block a b 0 0 (min n R + 1) ∪
        univ.biUnion (fun h : Fin W =>
          block a b (R + 1 - cap h) (h.val + 1) (min n (cap h))) := by
  ext x
  rw [mem_truncated_iff hb ha hc hp]
  simp

/-- Exact truncated additive fringe cardinality for every n, including n=0.
The cap condition places all high points in the upper half of the cutoff. -/
private theorem card_truncated {a R b W : ℕ} (cap : Fin W → ℕ)
    (hb : 2 * R < b) (ha : (W + 1) * b ≤ a)
    (hc : ∀ h, 2 * cap h ≤ R + 1) (hp : ∀ h, 1 ≤ cap h) (n : ℕ) :
    (truncated a R b cap n).card =
      (min n R + 1) ^ 2 + ∑ h : Fin W, (min n (cap h)) ^ 2 := by
  rw [truncated_eq_blocks hb ha hc hp]
  rw [card_union_of_disjoint]
  · rw [card_block hb ha (by omega) (by omega)]
    congr 1
    rw [card_biUnion]
    · apply Finset.sum_congr rfl
      intro h _
      have hc' := hc h
      have hh := h.isLt
      exact card_block hb ha (by omega) (by omega)
    · intro h _ k _ hne
      have hc' := hc h
      have hc'' := hc k
      have hh := h.isLt
      have hk := k.isLt
      exact block_disjoint hb ha (by omega) (by omega) (by omega) (by omega)
        (fun he => hne (Fin.ext (by omega)))
  · rw [Finset.disjoint_left]
    intro x hx hxu
    obtain ⟨h, _, hhx⟩ := mem_biUnion.mp hxu
    have hc' := hc h
    have hh := h.isLt
    have hd : Disjoint (block a b 0 0 (min n R + 1))
        (block a b (R + 1 - cap h) (h.val + 1) (min n (cap h))) :=
      block_disjoint hb ha (by omega) (by omega) (by omega) (by omega) (by omega)
    exact Finset.disjoint_left.mp hd hx hhx

/-- In the construction's parameter range every fringe point is strictly below
L-1, the endpoint needed for reflection to a depth-two gapset. -/
theorem fringe_point_lt_cutoff_sub_one {a R b W x : ℕ} {cap : Fin W → ℕ}
    (hR : 2 ≤ R) (hb : 2 * R < b) (ha : (W + 1) * b ≤ a)
    (hc : ∀ h, 2 ≤ cap h) (hx : x ∈ fringe a R b cap) :
    x + 1 < (R + 1) * a := by
  have hba : b ≤ a := by
    have hm := Nat.mul_le_mul_right b (show 1 ≤ W + 1 by omega)
    simp only [one_mul] at hm
    omega
  have hL := Nat.mul_le_mul_right a (show 3 ≤ R + 1 by omega)
  simp only [Nat.add_mul, one_mul] at hL ⊢
  rcases mem_fringe.mp hx with rfl | ⟨r, hr, rfl⟩ | ⟨h, rfl⟩
  · omega
  · omega
  · have hh := h.isLt
    have hp := hc h
    have hres := (residue_bounds hb ha (h := h.val + 1) (i := 0) (r := 0)
      (by omega) (by omega) (by omega)).2.2
    simp only [add_zero] at hres
    have hm := Nat.mul_le_mul_right a (show (R + 1 - cap h) + 1 ≤ R by omega)
    rw [Nat.add_mul, one_mul] at hm
    unfold high
    omega

/-- The cardinality of the original fringe in the construction's range. -/
theorem card_fringe {a R b W : ℕ} (cap : Fin W → ℕ)
    (hR : 2 ≤ R) (hb : 2 * R < b) (ha : (W + 1) * b ≤ a)
    (hc : ∀ h, 2 * cap h ≤ R + 1) (hp : ∀ h, 2 ≤ cap h) :
    (fringe a R b cap).card = 4 + W := by
  have htr : truncated a R b cap 1 = fringe a R b cap := by
    ext x
    simp only [truncated, one_nsmul, mem_filter, and_iff_left_iff_imp]
    intro hx
    have := fringe_point_lt_cutoff_sub_one hR hb ha hp hx
    omega
  have hcard := card_truncated cap hb ha hc (fun h => by have := hp h; omega) 1
  rw [htr, min_eq_left (show 1 ≤ R by omega)] at hcard
  have hsum : (∑ h : Fin W, min 1 (cap h) ^ 2) = W := by
    have hmin : ∀ h, min 1 (cap h) = 1 := fun h => min_eq_left (by have := hp h; omega)
    simp [hmin]
  rw [hsum] at hcard
  exact hcard

/-- Direct form of the identity with the residue width from the construction. -/
theorem card_truncated_fringe {a R W : ℕ} (cap : Fin W → ℕ)
    (ha : (W + 1) * (2 * R + 1) ≤ a)
    (hc : ∀ h, 2 * cap h ≤ R + 1) (hp : ∀ h, 2 ≤ cap h) (n : ℕ) :
    ((n • fringe a R (2 * R + 1) cap).filter
        (fun x => x < (R + 1) * a)).card =
      (min n R + 1) ^ 2 + ∑ h : Fin W, (min n (cap h)) ^ 2 :=
  card_truncated cap (by omega) ha hc (fun h => by have := hp h; omega) n

end D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe
