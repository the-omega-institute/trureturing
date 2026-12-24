/- GID: D5/S3/Fourier/DiskStripeFiber
   generality: I
   mirror-B: D5/B/S3/Fourier/DiskStripeFiber
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer fibers of open disk slices. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Floor

/-! # Finite fibers of the open disk modulo horizontal frequency four

The finite slice geometry in the stripe section of
https://github.com/the-omega-institute/trureturing-books/issues/10521#issuecomment-7721848807.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Fourier.DiskStripeFiber

/-- The half-width of the horizontal disk slice, zero at exterior heights. -/
def halfWidth (b v : ℝ) : ℝ := Real.sqrt (b ^ 2 - v ^ 2)

/-- The first candidate integer in the open horizontal slice. -/
def lower (b u v : ℝ) : ℤ := ⌊(-halfWidth b v - u) / 4⌋ + 1

/-- The exclusive upper endpoint in the open horizontal slice. -/
def upper (b u v : ℝ) : ℤ := ⌈(halfWidth b v - u) / 4⌉

/-- The integer frequencies of the disk at the prescribed parameters. -/
def fiber (b u v : ℝ) : Finset ℤ := Finset.Ico (lower b u v) (upper b u v)

private theorem mem_fiber_iff_horizontal (b u v : ℝ) (j : ℤ) :
    j ∈ fiber b u v ↔ -halfWidth b v < u + 4 * (j : ℝ) ∧
      u + 4 * (j : ℝ) < halfWidth b v := by
  rw [fiber, lower, upper, Finset.mem_Ico]
  have hcast := Int.cast_mem_Ioo_iff (n := j)
    (a := (-halfWidth b v - u) / 4) (b := (halfWidth b v - u) / 4)
  rw [Set.mem_Ioo, Finset.mem_Ioo] at hcast
  rw [← Int.lt_iff_add_one_le, ← hcast]
  constructor <;> rintro ⟨hl, hr⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The interval enumerates exactly the integers whose translated frequencies lie in the disk. -/
theorem mem_fiber_iff (b u v : ℝ) (j : ℤ) :
    j ∈ fiber b u v ↔ (u + 4 * (j : ℝ)) ^ 2 + v ^ 2 < b ^ 2 := by
  rw [mem_fiber_iff_horizontal, ← abs_lt, halfWidth, Real.lt_sqrt (abs_nonneg _), sq_abs]
  constructor <;> intro h <;> linarith

/-- At and beyond the vertical boundary, the strict interval is empty. -/
theorem fiber_eq_empty_of_height (b u v : ℝ) (h : b ^ 2 - v ^ 2 ≤ 0) :
    fiber b u v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hd := (mem_fiber_iff b u v j).mp hj
  linarith [sq_nonneg (u + 4 * (j : ℝ))]

/-- All integer indices between two members of a disk fiber also belong to it. -/
theorem mem_fiber_of_between {b u v : ℝ} {i j k : ℤ}
    (hi : i ∈ fiber b u v) (hk : k ∈ fiber b u v) (hij : i ≤ j) (hjk : j ≤ k) :
    j ∈ fiber b u v := by
  rw [fiber, Finset.mem_Ico] at hi hk ⊢
  exact ⟨hi.1.trans hij, hjk.trans_lt hk.2⟩

/-- The extreme frequencies in a nonempty open fiber are strictly less than one diameter apart. -/
theorem card_fiber_le (b u v : ℝ) (hb : 0 < b) :
    (fiber b u v).card ≤ ⌈b / 2⌉₊ := by
  by_cases hExterior : b ^ 2 - v ^ 2 ≤ 0
  · simp [fiber_eq_empty_of_height b u v hExterior]
  rw [fiber, Int.card_Ico]
  let n := (upper b u v - lower b u v).toNat
  change n ≤ ⌈b / 2⌉₊
  by_contra! hcard
  have hn₁ : 1 ≤ n := by omega
  let a := lower b u v
  let z := upper b u v - 1
  have hspan : z - a = (n : ℤ) - 1 := by dsimp [n, z, a] at *; omega
  have ha : a ∈ fiber b u v := by
    rw [fiber, Finset.mem_Ico]
    dsimp only [a, n] at *
    omega
  have hz : z ∈ fiber b u v := by
    rw [fiber, Finset.mem_Ico]
    dsimp only [z, n] at *
    omega
  have haL := ((mem_fiber_iff_horizontal b u v a).mp ha).1
  have hzR := ((mem_fiber_iff_horizontal b u v z).mp hz).2
  have hw : halfWidth b v ≤ b := by
    rw [halfWidth, Real.sqrt_le_left hb.le]
    linarith [sq_nonneg v]
  have hspan' : (z : ℝ) - (a : ℝ) = (n : ℝ) - 1 := by exact_mod_cast hspan
  have hlt : ((n - 1 : ℕ) : ℝ) < b / 2 := by
    rw [Nat.cast_sub hn₁, Nat.cast_one]
    linarith
  have hc := Nat.lt_ceil.mpr hlt
  omega

private theorem two_mul_pred_lt {b : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmb : m ≤ ⌈b / 2⌉₊) : 2 * ((m : ℝ) - 1) < b := by
  have h : m - 1 < ⌈b / 2⌉₊ := by omega
  have hlt := Nat.lt_ceil.mp h
  rw [Nat.cast_sub hm, Nat.cast_one] at hlt
  linarith

/-- Each positive admissible size occurs as a fixed block on an open rectangle
inside the fundamental strip. -/
theorem exists_rectangle_fiber_eq (b : ℝ) (hb : 0 < b) (m : ℕ)
    (hm : 1 ≤ m) (hmb : m ≤ ⌈b / 2⌉₊) :
    ∃ (a : ℤ) (uLo uHi vLo vHi : ℝ),
      0 < uLo ∧ uLo < uHi ∧ uHi < 4 ∧ -b < vLo ∧ vLo < vHi ∧ vHi < b ∧
        ∀ u ∈ Set.Ioo uLo uHi, ∀ v ∈ Set.Ioo vLo vHi,
          fiber b u v = Finset.Ico a (a + (m : ℤ)) := by
  let L : ℝ := 2 * ((m : ℝ) - 1)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hLb : L < b := two_mul_pred_lt hm hmb
  let r : ℝ := (L + min b (L + 2)) / 2
  have hmin : L < min b (L + 2) := lt_min hLb (by linarith)
  have hLr : L < r := by dsimp [r]; linarith
  have hrb : r < b := by dsimp [r]; linarith [min_le_left b (L + 2)]
  have hrL : r < L + 2 := by dsimp [r]; linarith [min_le_right b (L + 2)]
  have hr : 0 < r := hL.trans_lt hLr
  let v₀ := Real.sqrt (b ^ 2 - r ^ 2)
  have hvSq : v₀ ^ 2 = b ^ 2 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hv₀ : 0 ≤ v₀ := Real.sqrt_nonneg _
  have hvb : v₀ < b := by nlinarith
  have hw : halfWidth b v₀ = r := by
    unfold halfWidth
    rw [hvSq, show b ^ 2 - (b ^ 2 - r ^ 2) = r ^ 2 by ring, Real.sqrt_sq hr.le]
  let a : ℤ := -((m : ℤ) / 2)
  let s : ℤ := ((m : ℤ) - 1) % 2
  have hs : s = 0 ∨ s = 1 := by dsimp [s]; omega
  have ha : 2 * a + (m : ℤ) - 1 = -s := by dsimp [a, s]; omega
  let θ : ℝ := (r - L) / 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ₁ : θ < 1 := by dsimp [θ]; linarith
  let u₀ : ℝ := 2 * (s : ℝ) + θ
  have hu₀ : 0 < u₀ := by rcases hs with h | h <;> simp [u₀, h] <;> linarith
  have hu₄ : u₀ < 4 := by rcases hs with h | h <;> simp [u₀, h] <;> linarith
  have hfirst : u₀ + 4 * (a : ℝ) = -L + θ := by
    have ha' : 2 * (a : ℝ) + (m : ℝ) - 1 = -(s : ℝ) := by exact_mod_cast ha
    dsimp [u₀, L]
    linarith
  let last : ℤ := a + (m : ℤ) - 1
  have hlast : u₀ + 4 * (last : ℝ) = L + θ := by
    push_cast [last]
    dsimp [L] at hfirst ⊢
    linarith
  let region : Set (ℝ × ℝ) := {p |
    0 < p.1 ∧ p.1 < 4 ∧ -b < p.2 ∧ p.2 < b ∧
    p.1 + 4 * ((a - 1 : ℤ) : ℝ) < -halfWidth b p.2 ∧
    -halfWidth b p.2 < p.1 + 4 * (a : ℝ) ∧
    p.1 + 4 * (last : ℝ) < halfWidth b p.2 ∧
    halfWidth b p.2 < p.1 + 4 * ((last + 1 : ℤ) : ℝ)}
  have hregion : IsOpen region := by
    have hc : Continuous (fun p : ℝ × ℝ => halfWidth b p.2) := by
      unfold halfWidth
      fun_prop
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt (continuous_fst.add continuous_const) hc.neg).inter
      ((isOpen_lt hc.neg (continuous_fst.add continuous_const)).inter
      ((isOpen_lt (continuous_fst.add continuous_const) hc).inter
        (isOpen_lt hc (continuous_fst.add continuous_const))))))))
  have huvr : (u₀, v₀) ∈ region := by
    refine ⟨hu₀, hu₄, by linarith, hvb, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only; rw [hw]; push_cast
    all_goals dsimp [θ] at hfirst hlast ⊢; linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hregion (u₀, v₀) huvr
  let δ := min (ε / 2) (min (u₀ / 2) (min ((4 - u₀) / 2)
    (min ((v₀ + b) / 2) ((b - v₀) / 2))))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (lt_min (by linarith)
      (lt_min (by linarith) (lt_min (by linarith) (by linarith))))
  have hδbounds : δ ≤ ε / 2 ∧ δ ≤ u₀ / 2 ∧ δ ≤ (4 - u₀) / 2 ∧
      δ ≤ (v₀ + b) / 2 ∧ δ ≤ (b - v₀) / 2 := by simp [δ]
  obtain ⟨hδε, hδu, hδ₄, hδv, hδb⟩ := hδbounds
  refine ⟨a, u₀ - δ, u₀ + δ, v₀ - δ, v₀ + δ,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro u hu v hv
  have hp : (u, v) ∈ Metric.ball (u₀, v₀) ε := by
    change max (dist u u₀) (dist v v₀) < ε
    rw [max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    obtain ⟨huL, huR⟩ := hu
    obtain ⟨hvL, hvR⟩ := hv
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨_, _, _, _, hleftOut, hleftIn, hrightIn, hrightOut⟩ := hball hp
  have hEnds : a ≤ last := by dsimp [last]; omega
  have hEnds' : (a : ℝ) ≤ (last : ℝ) := by exact_mod_cast hEnds
  have haMem : a ∈ fiber b u v :=
    (mem_fiber_iff_horizontal b u v a).mpr ⟨hleftIn, by linarith⟩
  have hLastMem : last ∈ fiber b u v :=
    (mem_fiber_iff_horizontal b u v last).mpr ⟨by linarith, hrightIn⟩
  ext j
  rw [Finset.mem_Ico]
  constructor
  · intro hj
    obtain ⟨hjL, hjR⟩ := (mem_fiber_iff_horizontal b u v j).mp hj
    constructor
    · by_contra! hj
      have hj' : (j : ℝ) ≤ ((a - 1 : ℤ) : ℝ) := by exact_mod_cast (show j ≤ a - 1 by omega)
      linarith
    · by_contra! hj
      have hj' : ((last + 1 : ℤ) : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (show last + 1 ≤ j by dsimp [last]; omega)
      linarith
  · rintro ⟨hjL, hjR⟩
    exact mem_fiber_of_between haMem hLastMem hjL (by dsimp [last]; omega)

end D5.S3.Fourier.DiskStripeFiber
