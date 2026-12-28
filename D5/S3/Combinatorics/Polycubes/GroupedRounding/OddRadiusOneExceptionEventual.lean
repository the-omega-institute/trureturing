/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The single-exception real to grid score gap repeats every four odd radii above thirty-two times the axis count plus forty-eight. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionResidueLoss
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

set_option autoImplicit false

open Filter



namespace BoundedAffineEnvelope

private theorem ordered_after_twice_bound {a c : ℤ} {b d B : ℝ} {t : ℕ}
    (slope : a < c) (lower : -B ≤ d) (upper : b ≤ B) (large : 2 * B ≤ t) :
    (a : ℝ) * t + b ≤ (c : ℝ) * t + d := by
  have gap : (a : ℝ) + 1 ≤ c := by exact_mod_cast (show a + 1 ≤ c by omega)
  have comparison := mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg t)
  linarith

private theorem uniform_finite_affine_min {ι : Type*} [Fintype ι] [Nonempty ι]
    (slope : ι → ℤ) (intercept : ι → ℝ) (B : ℝ) (bounded : ∀ i, |intercept i| ≤ B) :
    ∃ i₀ : ι, ∀ t : ℕ, 2 * B ≤ t →
      IsLeast (Set.range (fun i => (slope i : ℝ) * t + intercept i))
        ((slope i₀ : ℝ) * t + intercept i₀) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ slope Finset.univ_nonempty
  let tied := Finset.univ.filter (fun j => slope j = slope i)
  have tied_nonempty : tied.Nonempty := ⟨i, by simp [tied]⟩
  obtain ⟨i₀, hi₀, hleast⟩ := Finset.exists_min_image tied intercept tied_nonempty
  have same : slope i₀ = slope i := (Finset.mem_filter.mp hi₀).2
  refine ⟨i₀, ?_⟩
  intro t ht
  refine ⟨⟨i₀, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  have leastSlope : slope i ≤ slope j := hi j (Finset.mem_univ j)
  obtain hlt | heq := lt_or_eq_of_le leastSlope
  · exact ordered_after_twice_bound (same ▸ hlt) (abs_le.mp (bounded j)).1
      (abs_le.mp (bounded i₀)).2 ht
  · rw [same, heq]
    exact add_le_add_right (hleast j (by simp [tied, heq.symm])) _

private theorem uniform_affine_min {B : ℝ} {a c : ℤ} {b d : ℝ}
    (hb : |b| ≤ B) (hd : |d| ≤ B) :
    ∃ slope : ℤ, ∃ intercept : ℝ, |intercept| ≤ B ∧
      ∀ t : ℕ, 2 * B ≤ t →
        min ((a : ℝ) * t + b) ((c : ℝ) * t + d) = (slope : ℝ) * t + intercept := by
  rcases lt_trichotomy a c with h | h | h
  · exact ⟨a, b, hb, fun _ ht =>
      min_eq_left (ordered_after_twice_bound h (abs_le.mp hd).1 (abs_le.mp hb).2 ht)⟩
  · by_cases hbd : b ≤ d
    · exact ⟨a, b, hb, fun _ _ => min_eq_left (by rw [h]; exact add_le_add_right hbd _)⟩
    · exact ⟨c, d, hd, fun _ _ =>
        min_eq_right (by rw [h]; exact add_le_add_right (le_of_not_ge hbd) _)⟩
  · exact ⟨c, d, hd, fun _ ht =>
      min_eq_right (ordered_after_twice_bound h (abs_le.mp hb).1 (abs_le.mp hd).2 ht)⟩

end BoundedAffineEnvelope


namespace BoundedAffineEnvelope

private def OnTail (T : ℕ) (B : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ slope : ℤ, ∃ intercept : ℝ, |intercept| ≤ B ∧
    ∀ t : ℕ, T ≤ t → f t = (slope : ℝ) * t + intercept

private theorem widen {T : ℕ} {B C : ℝ} {f : ℕ → ℝ}
    (hf : OnTail T B f) (hBC : B ≤ C) : OnTail T C f := by
  obtain ⟨a,b,hb,h⟩ := hf
  exact ⟨a,b,hb.trans hBC,h⟩

private theorem onTail_min {T : ℕ} {B : ℝ} {f g : ℕ → ℝ}
    (cut : 2 * B ≤ (T : ℝ)) (hf : OnTail T B f) (hg : OnTail T B g) :
    OnTail T B (fun t => min (f t) (g t)) := by
  obtain ⟨a,b,hb,hf⟩ := hf
  obtain ⟨c,d,hd,hg⟩ := hg
  obtain ⟨s,z,hz,formula⟩ := uniform_affine_min (a := a) (c := c) hb hd
  refine ⟨s,z,hz,fun t ht => ?_⟩
  dsimp only
  rw [hf t ht, hg t ht]
  exact formula t (cut.trans (by exact_mod_cast ht))

private theorem onTail_neg {T : ℕ} {B : ℝ} {f : ℕ → ℝ}
    (hf : OnTail T B f) : OnTail T B (fun t => -f t) := by
  obtain ⟨s,z,hz,h⟩ := hf
  refine ⟨-s,-z,by simpa only [abs_neg] using hz,fun t ht => ?_⟩
  dsimp only
  rw [h t ht]
  push_cast
  ring

private theorem onTail_max {T : ℕ} {B : ℝ} {f g : ℕ → ℝ}
    (cut : 2 * B ≤ (T : ℝ)) (hf : OnTail T B f) (hg : OnTail T B g) :
    OnTail T B (fun t => max (f t) (g t)) := by
  have eq : (fun t => max (f t) (g t)) = fun t => -min (-f t) (-g t) := by
    funext t
    rcases le_total (f t) (g t) with h | h
    · rw [max_eq_right h, min_eq_right (neg_le_neg h), neg_neg]
    · rw [max_eq_left h, min_eq_left (neg_le_neg h), neg_neg]
  rw [eq]
  exact onTail_neg (onTail_min cut (onTail_neg hf) (onTail_neg hg))

private theorem onTail_add {T : ℕ} {B C : ℝ} {f g : ℕ → ℝ}
    (hf : OnTail T B f) (hg : OnTail T C g) : OnTail T (B+C) (fun t => f t + g t) := by
  obtain ⟨a,b,hb,hf⟩ := hf
  obtain ⟨c,d,hd,hg⟩ := hg
  refine ⟨a+c,b+d,(abs_add_le b d).trans (by linarith),fun t ht => ?_⟩
  dsimp only
  rw [hf t ht,hg t ht]
  push_cast
  ring

private theorem onTail_floor {T : ℕ} {B : ℝ} {f : ℕ → ℝ}
    (hf : OnTail T B f) : OnTail T (B+1) (fun t => (⌊f t⌋ : ℤ)) := by
  obtain ⟨a,b,hb,hf⟩ := hf
  have bounds := abs_le.mp hb
  have low := Int.lt_floor_add_one b
  have high := Int.floor_le b
  refine ⟨a,⌊b⌋,abs_le.mpr ⟨by linarith,by linarith⟩,fun t ht => ?_⟩
  dsimp only
  rw [hf t ht]
  have cast : (a : ℝ) * (t : ℝ) = ((a * (t : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [cast, Int.floor_intCast_add]
  push_cast
  rw [cast]

private theorem onTail_clipped {T : ℕ} {B C : ℝ}
    (left mixed right capacity : ℕ → ℝ) (round : Bool)
    (cut : 2 * (B+C+1) ≤ (T : ℝ)) (cap_nonneg : 0 ≤ C)
    (hleft : ∃ a : ℤ, (2 : ℤ) ∣ a ∧ ∃ b : ℝ, |b| ≤ B ∧
      ∀ t : ℕ, T ≤ t → left t = (a : ℝ) * t + b)
    (hright : ∃ a : ℤ, (2 : ℤ) ∣ a ∧ ∃ b : ℝ, |b| ≤ B ∧
      ∀ t : ℕ, T ≤ t → right t = (a : ℝ) * t + b)
    (hmixed : OnTail T B mixed) (hcap : OnTail T C capacity) :
    OnTail T (B+C+1) (fun t => min (mixed t) (min (left t + capacity t)
      (min (right t) (if round then ((⌊(left t + right t)/2⌋ : ℤ) : ℝ)
        else (left t + right t)/2)))) := by
  obtain ⟨a,⟨i,hi⟩,b,hb,hl⟩ := hleft
  obtain ⟨c,⟨j,hj⟩,d,hd,hr⟩ := hright
  have hmid : OnTail T B (fun t => (left t + right t)/2) := by
    have mid := abs_add_le b d
    refine ⟨i+j,(b+d)/2,?_,fun t ht => ?_⟩
    · rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    · dsimp only
      rw [hl t ht,hr t ht,hi,hj]
      push_cast
      ring
  have hclipped := onTail_add (show OnTail T B left from ⟨a,b,hb,hl⟩) hcap
  have middle : OnTail T (B+C+1) (fun t => if round then ((⌊(left t+right t)/2⌋ : ℤ) : ℝ)
      else (left t+right t)/2) := by
    cases round
    · exact widen hmid (by linarith)
    · exact widen (onTail_floor hmid) (by linarith)
  exact onTail_min cut (widen hmixed (by linarith))
    (onTail_min cut (widen hclipped (by linarith))
      (onTail_min cut (widen (show OnTail T B right from ⟨c,d,hd,hr⟩) (by linarith)) middle))

end BoundedAffineEnvelope

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual

namespace AffineEnvelope

private theorem eventually_line_le_of_slope_lt {a c : ℤ} (h : a < c) (b d : ℝ) :
    ∀ᶠ t : ℕ in atTop, (a : ℝ) * t + b ≤ (c : ℝ) * t + d := by
  obtain ⟨N, hN⟩ := exists_nat_ge (b-d)
  filter_upwards [eventually_ge_atTop N] with t ht
  have hc : (a : ℝ) + 1 ≤ c := by exact_mod_cast (show a + 1 ≤ c by omega)
  have hNt : (N : ℝ) ≤ t := by exact_mod_cast ht
  have hmul : ((a : ℝ) + 1) * t ≤ (c : ℝ) * t :=
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg t)
  linarith

private theorem slope_eq_of_eventually_bounded_gap {a c : ℤ} (b d K : ℝ)
    (bound : ∀ᶠ t : ℕ in atTop, |((a : ℝ)*t + b) - ((c : ℝ)*t + d)| ≤ K) :
    a = c := by
  have excludes {x y : ℤ} {u v : ℝ} (h : x < y)
      (bound : ∀ᶠ t : ℕ in atTop, ((y : ℝ)*t + v) - ((x : ℝ)*t + u) ≤ K) : False := by
    have large := eventually_line_le_of_slope_lt h (u+K+1) v
    have impossible : ∀ᶠ t : ℕ in atTop, False := by
      filter_upwards [large, bound] with t lower upper
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp impossible
    exact hN N le_rfl
  rcases lt_trichotomy a c with h | h | h
  · exact (excludes (u := b) (v := d) h (bound.mono fun _ ht => by linarith [(abs_le.mp ht).1])).elim
  · exact h
  · exact (excludes (u := d) (v := b) h (bound.mono fun _ ht => (abs_le.mp ht).2)).elim

end AffineEnvelope
open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore MembershipParityFill IntervalRowFiber

variable {k m : ℕ} (M : Finset (Finset (Fin k)))
  (rows : Fin (m + 1) → ↥M)

private def size (g : ↥(groups M)) : ℤ := (axesAt M g.val).card

private def signSum (i : Fin (m + 1)) : ℤ :=
  ∑ g : ↥(groups M), if groupMember rows 0 g then 0
    else coeff (groupMember rows i g) * size M g

private def oriented (r : ℕ) (i : Fin (m + 1)) : ℤ :=
  orientedOffset (groupMember rows) (rowOffset M r (fun j => (rows j).val))
    (groupCapacity r) i

private theorem odd_capacity (t e : ℕ) (g : ↥(groups M)) :
    groupCapacity (2 * (2*t+e) + 1) g = groupCapacity (2*e+1) g + 2*(t : ℤ)*size M g := by
  have wide : (2 * (2*t+e) + 1) / 2 = 2 * t + e := by omega
  have base : (2*e+1) / 2 = e := by omega
  simp only [groupCapacity, wide, base, size, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  ring

private theorem odd_offset (t e : ℕ) (i : Fin (m+1)) :
    rowOffset M (2*(2*t+e)+1) (fun j => (rows j).val) i =
    rowOffset M (2*e+1) (fun j => (rows j).val) i := by
  have wide : (2*(2*t+e)+1) % 2 = 1 := by omega
  have base : (2*e+1) % 2 = 1 := by omega
  simp only [rowOffset, low, wide, base]

private theorem oriented_affine (t e : ℕ) (i : Fin (m+1)) :
    oriented M rows (2*(2*t+e)+1) i =
    oriented M rows (2*e+1) i + 4*(t : ℤ)*signSum M rows i := by
  unfold oriented orientedOffset signSum
  rw [odd_offset M rows]
  have pointwise (g : ↥(groups M)) :
      (if groupMember rows 0 g then 0 else
        coeff (groupMember rows i g) * groupCapacity (2*(2*t+e)+1) g) =
      (if groupMember rows 0 g then 0 else
        coeff (groupMember rows i g) * groupCapacity (2*e+1) g) +
        2*(t : ℤ)*(if groupMember rows 0 g then 0 else
          coeff (groupMember rows i g) * size M g) := by
    rw [odd_capacity M]
    split_ifs <;> ring
  simp_rw [pointwise, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private def a (r : ℕ) (i : Fin (m+1)) : ℤ :=
  (oriented M rows r i - oriented M rows r 0 % 2) / 2

private theorem integer_height_affine (t e : ℕ) (u : ℤ) (i : Fin (m+1)) :
    (a M rows (2*(2*t+e)+1) i - u) / 2 =
    (a M rows (2*e+1) i - u) / 2 + (t : ℤ) * signSum M rows i := by
  unfold a
  rw [oriented_affine M rows t e i, oriented_affine M rows t e 0]
  let x := (t : ℤ) * signSum M rows i
  let x₀ := (t : ℤ) * signSum M rows 0
  have hx : 4 * (t : ℤ) * signSum M rows i = 4*x := by dsimp [x]; ring
  have hx₀ : 4 * (t : ℤ) * signSum M rows 0 = 4*x₀ := by dsimp [x₀]; ring
  rw [hx, hx₀]
  change
    ((oriented M rows (2*e+1) i + 4*x -
      (oriented M rows (2*e+1) 0 + 4*x₀) % 2) / 2 - u) / 2 =
    ((oriented M rows (2*e+1) i - oriented M rows (2*e+1) 0 % 2) / 2 - u) / 2 + x
  omega

private theorem real_height_affine (t e : ℕ) (i : Fin (m+1)) :
    (a M rows (2*(2*t+e)+1) i : ℝ) / 2 =
      (a M rows (2*e+1) i : ℝ) / 2 + (t : ℝ) * (signSum M rows i : ℝ) := by
  have affine : a M rows (2*(2*t+e)+1) i =
      a M rows (2*e+1) i + 2*(t : ℤ)*signSum M rows i := by
    unfold a
    rw [oriented_affine M rows t e i, oriented_affine M rows t e 0]
    let x := (t : ℤ) * signSum M rows i
    let x₀ := (t : ℤ) * signSum M rows 0
    have hx : 4 * (t : ℤ) * signSum M rows i = 4*x := by dsimp [x]; ring
    have hx₀ : 4 * (t : ℤ) * signSum M rows 0 = 4*x₀ := by dsimp [x₀]; ring
    have hy : 2 * (t : ℤ) * signSum M rows i = 2*x := by dsimp [x]; ring
    rw [hx, hx₀, hy]
    omega
  rw [affine]
  push_cast
  ring

private theorem pair_slopes_even (i j : Fin (m+1)) :
    (2 : ℤ) ∣ signSum M rows i + signSum M rows j := by
  unfold signSum
  rw [← Finset.sum_add_distrib]
  apply Finset.dvd_sum
  intro g _
  generalize groupMember rows 0 g = root
  generalize groupMember rows i g = left
  generalize groupMember rows j g = right
  cases root <;> cases left <;> cases right <;> simp [coeff]
  all_goals
    rw [← two_mul]
    exact dvd_mul_right 2 _

open GroupedRounding.OneExceptionOptima ThresholdRelaxedTick.PairBounds

private abbrev regularColumns (exception : ↥(groups M)) := {g : ↥(groups M) // g ≠ exception}

private def matrix (exception : ↥(groups M)) : Matrix (Fin (m+1)) (regularColumns M exception) ℤ :=
  fun i g => opposedCol (groupMember rows) i g.val

private def capacitySlope (exception : ↥(groups M)) (i j : Fin (m+1)) : ℤ :=
  ∑ g : regularColumns M exception,
    if matrix M rows exception i g = 0 ∧ matrix M rows exception j g = 0 then size M g.val else 0

private def pairSlope (exception : ↥(groups M)) (i j : Fin (m+1)) : ℤ :=
  signSum M rows i + signSum M rows j + 2 * capacitySlope M rows exception i j

private theorem pairSlope_even (exception : ↥(groups M)) (i j : Fin (m+1)) :
    (2 : ℤ) ∣ pairSlope M rows exception i j :=
  dvd_add (pair_slopes_even M rows i j) (dvd_mul_right 2 _)

private abbrev pairCapacity (exception : ↥(groups M)) (r : ℕ) :=
  fun g : regularColumns M exception => groupCapacity r g.val

private def integerCost (exception : ↥(groups M)) (r : ℕ) (u : ℤ) (i j : Fin (m+1)) : ℤ :=
  integerPairCost (matrix M rows exception) (fun l => (a M rows r l - u) / 2)
    (pairCapacity M exception r) i j

private theorem pair_sum_affine (exception : ↥(groups M)) (t e : ℕ) (i j : Fin (m+1)) :
    (∑ g : regularColumns M exception,
      if matrix M rows exception i g = 0 ∧ matrix M rows exception j g = 0
      then groupCapacity (2*(2*t+e)+1) g.val else 0) =
    (∑ g : regularColumns M exception,
      if matrix M rows exception i g = 0 ∧ matrix M rows exception j g = 0
      then groupCapacity (2*e+1) g.val else 0) + 2*(t : ℤ)*capacitySlope M rows exception i j := by
  unfold capacitySlope
  have one (g : regularColumns M exception) :
      (if matrix M rows exception i g = 0 ∧ matrix M rows exception j g = 0
        then groupCapacity (2*(2*t+e)+1) g.val else 0) =
      (if matrix M rows exception i g = 0 ∧ matrix M rows exception j g = 0
        then groupCapacity (2*e+1) g.val else 0) + 2*(t : ℤ)*
      (if matrix M rows exception i g = 0 ∧ matrix M rows exception j g = 0
        then size M g.val else 0) := by
    split_ifs <;> simp [odd_capacity]
  simp_rw [one, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem integerCost_affine (exception : ↥(groups M)) (t e : ℕ) (u : ℤ)
    (i j : Fin (m+1)) :
    integerCost M rows exception (2*(2*t+e)+1) u i j =
      pairSlope M rows exception i j * t + integerCost M rows exception (2*e+1) u i j := by
  unfold integerCost integerPairCost
  simp only [integer_height_affine]
  rw [pair_sum_affine M rows exception t e i j]
  unfold pairSlope
  ring

private noncomputable def realCost (exception : ↥(groups M)) (r : ℕ) (i j : Fin (m+1)) : ℝ :=
  pairPrice (matrix M rows exception) (fun l => (a M rows r l : ℝ) / 2)
    (fun g => (pairCapacity M exception r g : ℝ)) (i,j)

private theorem realCost_affine (exception : ↥(groups M)) (t e : ℕ) (i j : Fin (m+1)) :
    realCost M rows exception (2*(2*t+e)+1) i j =
      (pairSlope M rows exception i j : ℝ) * t + realCost M rows exception (2*e+1) i j := by
  unfold realCost pairPrice
  simp only [real_height_affine]
  have sumReal := congrArg (fun z : ℤ => (z : ℝ)) (pair_sum_affine M rows exception t e i j)
  push_cast at sumReal
  rw [sumReal]
  unfold pairSlope
  push_cast
  ring

private theorem size_nonneg (g : ↥(groups M)) : 0 ≤ size M g :=
  Int.natCast_nonneg _

private theorem size_sum : ∑ g : ↥(groups M), size M g = (k : ℤ) := by
  unfold size
  rw [← Nat.cast_sum]
  exact_mod_cast (show (∑ g : ↥(groups M), (axesAt M g.val).card) = k by
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach (groups M) (fun W => (axesAt M W).card)).trans (GroupedFillTick.sum_axesAt M))

private theorem small_odd_capacity (e : ℕ) (he : e ≤ 1) (g : ↥(groups M)) :
    0 ≤ groupCapacity (2*e+1) g ∧ groupCapacity (2*e+1) g ≤ size M g := by
  have base : (2*e+1) / 2 = e := by omega
  simp only [groupCapacity, size, base, Nat.cast_mul]
  constructor
  · exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · exact mul_le_of_le_one_right (Int.natCast_nonneg _) (by exact_mod_cast he)

private theorem rowOffset_small (e : ℕ) (i : Fin (m+1)) :
    |rowOffset M (2*e+1) (fun j => (rows j).val) i| ≤ (k : ℤ) := by
  have odd : (2*e+1) % 2 = 1 := by omega
  unfold rowOffset
  calc
    _ ≤ ∑ W ∈ groups M, |rowSign (fun j => (rows j).val) W i * low M (2*e+1) W| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = k := by
      simp only [low, odd, Nat.cast_one, mul_one, abs_mul, rowSign]
      simp only [apply_ite abs, abs_one, abs_neg, ite_self, one_mul,
        abs_of_nonneg (Int.natCast_nonneg _), ← Nat.cast_sum, GroupedFillTick.sum_axesAt]

private theorem oriented_small (e : ℕ) (he : e ≤ 1) (i : Fin (m+1)) :
    |oriented M rows (2*e+1) i| ≤ 3 * (k : ℤ) := by
  let term (g : ↥(groups M)) : ℤ :=
    if groupMember rows 0 g then 0 else coeff (groupMember rows i g) * groupCapacity (2*e+1) g
  have term_bound (g : ↥(groups M)) : |term g| ≤ size M g := by
    obtain ⟨nonneg, upper⟩ := small_odd_capacity M e he g
    unfold term
    cases groupMember rows 0 g <;> cases groupMember rows i g <;>
      simp [coeff, abs_of_nonneg nonneg, upper, size_nonneg M g]
  have total : |∑ g, term g| ≤ (k : ℤ) := by
    calc
      _ ≤ ∑ g, |term g| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ g, size M g := Finset.sum_le_sum fun g _ => term_bound g
      _ = k := size_sum M
  change |rowOffset M (2*e+1) (fun j => (rows j).val) i + 2 * ∑ g, term g| ≤ _
  have triangle := abs_add_le (rowOffset M (2*e+1) (fun j => (rows j).val) i) (2 * ∑ g, term g)
  rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] at triangle
  linarith [rowOffset_small M rows e i]

private theorem height_small (e : ℕ) (he : e ≤ 1) (i : Fin (m+1)) :
    |(a M rows (2*e+1) i : ℝ) / 2| ≤ (3 * (k : ℝ) + 2) / 4 := by
  have bound := abs_le.mp (oriented_small M rows e he i)
  have integer_bound :
      -(3 * (k : ℤ) + 2) ≤ 2 * a M rows (2*e+1) i ∧
        2 * a M rows (2*e+1) i ≤ 3 * (k : ℤ) + 2 := by
    unfold a
    omega
  have lo : -(3 * (k : ℝ) + 2) ≤ 2 * (a M rows (2*e+1) i : ℝ) := by
    exact_mod_cast integer_bound.1
  have hi : 2 * (a M rows (2*e+1) i : ℝ) ≤ 3 * (k : ℝ) + 2 := by
    exact_mod_cast integer_bound.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable (exception : ↥(groups M))

private theorem common_capacity_small (e : ℕ) (he : e ≤ 1) (i j : Fin (m+1)) :
    let f (g : regularColumns M exception) :=
      if matrix M rows exception i g = 0 ∧ matrix M rows exception j g = 0
      then groupCapacity (2*e+1) g.val else 0
    0 ≤ ∑ g, f g ∧ (∑ g, f g) ≤ (k : ℤ) := by
  intro f
  have bounds (g : regularColumns M exception) : 0 ≤ f g ∧ f g ≤ size M g.val := by
    dsimp only [f]
    split_ifs
    · exact small_odd_capacity M e he g.val
    · exact ⟨le_rfl, size_nonneg M g.val⟩
  refine ⟨Finset.sum_nonneg (fun g _ => (bounds g).1), ?_⟩
  calc
    _ ≤ ∑ g : regularColumns M exception, size M g.val :=
      Finset.sum_le_sum fun g _ => (bounds g).2
    _ ≤ ∑ g : ↥(groups M), size M g := by
      classical
      have eq := Finset.sum_subtype (Finset.univ.erase exception)
        (p := fun g => g ≠ exception) (F := inferInstanceAs (Fintype (regularColumns M exception)))
        (by simp) (size M)
      rw [← eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..)
        (fun g _ _ => size_nonneg M g)
    _ = k := size_sum M

private theorem integer_height_small (e : ℕ) (he : e ≤ 1) (u : ℤ) (hu : 0 ≤ u ∧ u ≤ 1)
    (i : Fin (m+1)) :
    |(a M rows (2*e+1) i - u) / 2| ≤ ((3 * (k : ℤ) + 9) / 4) := by
  have bound := abs_le.mp (oriented_small M rows e he i)
  unfold a
  apply abs_le.mpr
  omega

private theorem realCost_small (e : ℕ) (he : e ≤ 1) (i j : Fin (m+1)) :
    |realCost M rows exception (2*e+1) i j| ≤ 3 * (k : ℝ) + 4 := by
  have hcap := common_capacity_small M rows exception e he i j
  set c : ℤ := ∑ g : regularColumns M exception,
    if matrix M rows exception i g = 0 ∧ matrix M rows exception j g = 0
    then groupCapacity (2*e+1) g.val else 0 with hc
  change 0 ≤ c ∧ c ≤ (k : ℤ) at hcap
  have lower : (0 : ℝ) ≤ c := by exact_mod_cast hcap.1
  have upper : (c : ℝ) ≤ k := by exact_mod_cast hcap.2
  unfold realCost pairPrice
  have cast_sum : (c : ℝ) = ∑ g : regularColumns M exception,
      if matrix M rows exception i g = 0 ∧ matrix M rows exception j g = 0
      then (groupCapacity (2*e+1) g.val : ℝ) else 0 := by
    rw [hc]
    push_cast
    rfl
  change |(a M rows (2*e+1) i : ℝ) / 2 + (a M rows (2*e+1) j : ℝ) / 2 + _| ≤ _
  rw [← cast_sum]
  have hi := abs_le.mp (height_small M rows e he i)
  have hj := abs_le.mp (height_small M rows e he j)
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) k],
    by linarith [Nat.cast_nonneg (α := ℝ) k]⟩

private theorem integerCost_small (e : ℕ) (he : e ≤ 1) (u : ℤ) (hu : 0 ≤ u ∧ u ≤ 1)
    (i j : Fin (m+1)) :
    |integerCost M rows exception (2*e+1) u i j| ≤ 3 * (k : ℤ) + 4 := by
  have hcap := common_capacity_small M rows exception e he i j
  have hi := abs_le.mp (integer_height_small M rows e he u hu i)
  have hj := abs_le.mp (integer_height_small M rows e he u hu j)
  unfold integerCost integerPairCost
  dsimp only at hcap
  dsimp only [pairCapacity]
  exact abs_le.mpr ⟨by omega, by omega⟩

open AffineEnvelope Filter
open Finset D5.S3.Combinatorics.Polycubes
open GroupedRounding.OneExceptionOptima

variable {k m : ℕ} (M : Finset (Finset (Fin k)))
  (rows : Fin (m + 1) → ↥M)
  (exception : ↥(groups M))

private def exceptionalBit (i : Fin (m+1)) : Bool :=
  decide (groupMember rows i exception ≠ groupMember rows 0 exception)

private theorem bit_nonempty (varies : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception)
    (b : Bool) : ∃ i, exceptionalBit M rows exception i = b := by
  cases b
  · exact ⟨0, by simp [exceptionalBit]⟩
  · obtain ⟨i, hi⟩ := varies
    exact ⟨i, by simp [exceptionalBit, hi]⟩


open BoundedAffineEnvelope

private theorem uniform_pair_class_minimum {I : Type} [Fintype I] (u : I → Bool)
    (left right : Bool) (hl : ∃ i, u i = left) (hr : ∃ j, u j = right)
    (slope : I → I → ℤ) (intercept : I → I → ℝ)
    (evenSlope : ∀ i j, (2 : ℤ) ∣ slope i j)
    (B : ℝ) (bounded : ∀ i j, |intercept i j| ≤ B)
    (T : ℕ) (cut : 2*B ≤ (T : ℝ)) :
    ∃ a : ℤ, (2 : ℤ) ∣ a ∧ ∃ b : ℝ, |b| ≤ B ∧
      ∀ t : ℕ, T ≤ t →
        IsLeast (pairCostsWithBits (fun i j => (slope i j : ℝ) * t + intercept i j) u left right)
          ((a : ℝ) * t + b) := by
  classical
  let Eligible := {p : I × I // u p.1 = left ∧ u p.2 = right}
  let _ : Nonempty Eligible := by
    obtain ⟨i, hi⟩ := hl
    obtain ⟨j, hj⟩ := hr
    exact ⟨⟨(i,j), hi, hj⟩⟩
  obtain ⟨winner, bound⟩ := uniform_finite_affine_min
    (fun p : Eligible => slope p.val.1 p.val.2) (fun p : Eligible => intercept p.val.1 p.val.2)
    B (fun p => bounded p.val.1 p.val.2)
  refine ⟨slope winner.val.1 winner.val.2, evenSlope _ _, intercept winner.val.1 winner.val.2,
    bounded _ _, fun t ht => ?_⟩
  have value := bound t (cut.trans (by exact_mod_cast ht))
  have agrees :
      Set.range (fun p : Eligible => (slope p.val.1 p.val.2 : ℝ) * t + intercept p.val.1 p.val.2) =
        pairCostsWithBits (fun i j => (slope i j : ℝ) * t + intercept i j) u left right := by
    ext score
    constructor
    · rintro ⟨⟨⟨i,j⟩,hi,hj⟩,rfl⟩
      exact ⟨i,j,hi,hj,rfl⟩
    · rintro ⟨i,j,hi,hj,rfl⟩
      exact ⟨⟨(i,j),hi,hj⟩,rfl⟩
  rwa [← agrees]

private abbrev cutoff (k : ℕ) : ℕ := 8*k+12

private theorem pair_cutoff (k : ℕ) : (2 : ℝ) * (3 * k + 4) ≤ (cutoff k : ℕ) := by
  simp only [cutoff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem real_pair_from_cutoff (e : ℕ) (he : e ≤ 1) (b d : Bool)
    (varies : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) :
    ∃ a : ℤ, (2 : ℤ) ∣ a ∧ ∃ c : ℝ, |c| ≤ 3 * (k : ℝ) + 4 ∧
      ∀ t : ℕ, cutoff k ≤ t →
        IsLeast (pairCostsWithBits (realCost M rows exception (2*(2*t+e)+1))
          (exceptionalBit M rows exception) b d) ((a : ℝ) * t + c) := by
  obtain ⟨a,ha,c,hc,h⟩ := uniform_pair_class_minimum (exceptionalBit M rows exception) b d
    (bit_nonempty M rows exception varies b) (bit_nonempty M rows exception varies d)
    (pairSlope M rows exception) (realCost M rows exception (2*e+1)) (pairSlope_even M rows exception)
    _ (realCost_small M rows exception e he) _ (pair_cutoff k)
  refine ⟨a,ha,c,hc,fun t ht => ?_⟩
  have eq : realCost M rows exception (2*(2*t+e)+1) =
      fun i j => (pairSlope M rows exception i j : ℝ) * t + realCost M rows exception (2*e+1) i j := by
    funext i j
    exact realCost_affine M rows exception t e i j
  rw [eq]
  exact h t ht

private theorem integer_pair_from_cutoff (e : ℕ) (he : e ≤ 1)
    (q : ℤ) (hq : 0 ≤ q ∧ q ≤ 1) (b d : Bool)
    (varies : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) :
    ∃ a : ℤ, (2 : ℤ) ∣ a ∧ ∃ c : ℝ, |c| ≤ 3 * (k : ℝ) + 4 ∧
      ∀ t : ℕ, cutoff k ≤ t →
        IsLeast (pairCostsWithBits (fun i j => (integerCost M rows exception (2*(2*t+e)+1) q i j : ℝ))
          (exceptionalBit M rows exception) b d) ((a : ℝ) * t + c) := by
  have small (i j : Fin (m+1)) : |(integerCost M rows exception (2*e+1) q i j : ℝ)| ≤
      3 * (k : ℝ) + 4 := by
    exact_mod_cast integerCost_small M rows exception e he q hq i j
  obtain ⟨a,ha,c,hc,h⟩ := uniform_pair_class_minimum (exceptionalBit M rows exception) b d
    (bit_nonempty M rows exception varies b) (bit_nonempty M rows exception varies d)
    (pairSlope M rows exception) (fun i j => (integerCost M rows exception (2*e+1) q i j : ℝ))
    (pairSlope_even M rows exception) _ small _ (pair_cutoff k)
  refine ⟨a,ha,c,hc,fun t ht => ?_⟩
  simpa only [integerCost_affine M rows exception, Int.cast_add, Int.cast_mul, Int.cast_natCast] using h t ht

private theorem constant_parity (t e : ℕ) :
    oriented M rows (2*(2*t+e)+1) 0 % 2 = oriented M rows (2*e+1) 0 % 2 := by
  rw [oriented_affine M rows t e 0]
  generalize (t : ℤ) * signSum M rows 0 = x
  rw [mul_assoc]
  omega

private def integerClip (L N R c : ℤ) : ℤ :=
  min N (min (L+c) (min R ((L+R)/2)))

private theorem cast_integerClip (L N R c : ℤ) :
    (integerClip L N R c : ℝ) =
    min (N : ℝ) (min ((L : ℝ)+c) (min (R : ℝ) (⌊((L : ℝ)+R)/2⌋ : ℤ))) := by
  have midpoint : ⌊((L : ℝ)+R)/2⌋ = (L+R)/2 := by
    change ⌊((L : ℝ)+R)/(↑(2 : ℕ) : ℝ)⌋ = (L+R)/2
    rw [← Int.cast_add, Int.floor_div_natCast, Int.floor_intCast]
    rfl
  unfold integerClip
  rw [midpoint]
  push_cast
  rfl

open GroupedRounding.OneExceptionOptima GroupedRounding.OneExceptionResidueLoss

variable {k m : ℕ} (M : Finset (Finset (Fin k)))
  (rows : Fin (m + 1) → ↥M)
  (exception : ↥(groups M))


open BoundedAffineEnvelope

private theorem clipped_cutoff (k : ℕ) : (2 : ℝ) * (3 * k + 4 + k + 1) ≤ (cutoff k : ℕ) := by
  simp only [cutoff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem residue_cutoff (k : ℕ) : (2 : ℝ) * (3 * k + 4 + k + 1 + 1) ≤ (cutoff k : ℕ) := by
  simp only [cutoff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem capacity_from_cutoff (e : ℕ) (he : e ≤ 1) :
    OnTail (cutoff k) k (fun t => (groupCapacity (2*(2*t+e)+1) exception : ℝ)) := by
  have bound := small_odd_capacity M e he exception
  have axes : size M exception ≤ (k : ℤ) := by
    rw [← size_sum M]
    exact Finset.single_le_sum (f := size M) (fun g _ => size_nonneg M g) (Finset.mem_univ exception)
  refine ⟨2*size M exception, groupCapacity (2*e+1) exception, ?_, fun t _ => ?_⟩
  · have intercept : |groupCapacity (2*e+1) exception| ≤ (k : ℤ) := by
      rw [abs_of_nonneg bound.1]
      exact bound.2.trans axes
    exact_mod_cast intercept
  · dsimp only
    rw [odd_capacity M]
    push_cast
    ring

private theorem real_score_from_cutoff (e : ℕ) (he : e ≤ 1)
    (regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) :
    ∃ a : ℤ, ∃ b : ℝ, ∀ t : ℕ, cutoff k ≤ t →
      sSup (realScores M (2*(2*t+e)+1) rows) = (a : ℝ) * t + b := by
  obtain ⟨a,ha,b,hb,hL⟩ := real_pair_from_cutoff M rows exception e he false false varies
  obtain ⟨c,_,d,hd,hN⟩ := real_pair_from_cutoff M rows exception e he false true varies
  obtain ⟨f,hf,g,hg,hR⟩ := real_pair_from_cutoff M rows exception e he true true varies
  let L (t : ℕ) : ℝ := (a : ℝ) * t + b
  let N (t : ℕ) : ℝ := (c : ℝ) * t + d
  let R (t : ℕ) : ℝ := (f : ℝ) * t + g
  let p := oriented M rows (2*e+1) 0 % 2
  obtain ⟨slope,intercept,_,envelope⟩ :=
    onTail_clipped L N R (fun t => (groupCapacity (2*(2*t+e)+1) exception : ℝ)) false
      (clipped_cutoff k) (Nat.cast_nonneg _) ⟨a,ha,b,hb,fun _ _ => rfl⟩
      ⟨f,hf,g,hg,fun _ _ => rfl⟩ ⟨c,d,hd,fun _ _ => rfl⟩ (capacity_from_cutoff M exception e he)
  refine ⟨2*slope,2*intercept+p,fun t ht => ?_⟩
  let r := 2*(2*t+e)+1
  obtain ⟨left,middle,right,hl,hm,hr,optimum⟩ :=
    grouped_real_optimum_one_exception (r := r) M rows exception regular varies
  change IsLeast (pairCostsWithBits (realCost M rows exception r)
    (exceptionalBit M rows exception) false false) left at hl
  change IsLeast (pairCostsWithBits (realCost M rows exception r)
    (exceptionalBit M rows exception) false true) middle at hm
  change IsLeast (pairCostsWithBits (realCost M rows exception r)
    (exceptionalBit M rows exception) true true) right at hr
  change IsGreatest (realScores M r rows)
    (2 * min middle (min (left + groupCapacity r exception) (min right ((left+right)/2))) +
      ((oriented M rows r 0 % 2 : ℤ) : ℝ)) at optimum
  rw [optimum.csSup_eq, hl.unique (hL t ht), hm.unique (hN t ht), hr.unique (hR t ht)]
  have parity : oriented M rows r 0 % 2 = p := constant_parity M rows t e
  rw [parity]
  have env : min (N t) (min (L t + (groupCapacity r exception : ℝ))
      (min (R t) ((L t+R t)/2))) = (slope : ℝ)*t+intercept := envelope t ht
  change 2 * min (N t) (min (L t + (groupCapacity r exception : ℝ))
      (min (R t) ((L t+R t)/2))) + (p : ℝ) = _
  rw [env]
  push_cast
  ring

private theorem integer_clip_from_cutoff (e : ℕ) (he : e ≤ 1)
    (u : ℤ) (hu : 0 ≤ u ∧ u ≤ 1)
    (varies : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) :
    ∃ score : ℕ → ℝ, OnTail (cutoff k) (3 * (k : ℝ) + 4 + k + 1) score ∧
      ∀ t : ℕ, cutoff k ≤ t → ∀ left mid right : ℤ,
      let r := 2*(2*t+e)+1
      let A := fun i j => (integerCost M rows exception r u i j : ℝ)
      let B := exceptionalBit M rows exception
      IsLeast (pairCostsWithBits A B false false) (left : ℝ) →
      IsLeast (pairCostsWithBits A B false true) (mid : ℝ) →
      IsLeast (pairCostsWithBits A B true true) (right : ℝ) →
      score t = (integerClip left mid right (groupCapacity r exception) : ℝ) := by
  obtain ⟨a,ha,b,hb,hL⟩ := integer_pair_from_cutoff M rows exception e he u hu false false varies
  obtain ⟨c,_,d,hd,hN⟩ := integer_pair_from_cutoff M rows exception e he u hu false true varies
  obtain ⟨f,hf,g,hg,hR⟩ := integer_pair_from_cutoff M rows exception e he u hu true true varies
  let L (t : ℕ) : ℝ := (a : ℝ) * t + b
  let N (t : ℕ) : ℝ := (c : ℝ) * t + d
  let R (t : ℕ) : ℝ := (f : ℝ) * t + g
  let cap (t : ℕ) : ℝ := (groupCapacity (2*(2*t+e)+1) exception : ℝ)
  have tail := onTail_clipped L N R cap true (clipped_cutoff k) (Nat.cast_nonneg _)
    ⟨a,ha,b,hb,fun _ _ => rfl⟩ ⟨f,hf,g,hg,fun _ _ => rfl⟩
    ⟨c,d,hd,fun _ _ => rfl⟩ (capacity_from_cutoff M exception e he)
  refine ⟨_, tail, ?_⟩
  intro t ht left mid right r A B hleft hmid hright
  dsimp only [L,N,R]
  rw [(hL t ht).unique hleft, (hN t ht).unique hmid, (hR t ht).unique hright, cast_integerClip]
  rfl

private theorem grid_score_from_cutoff (e : ℕ) (he : e ≤ 1)
    (complete : Function.Surjective rows)
    (regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) :
    ∃ a : ℤ, ∃ b : ℝ, ∀ t : ℕ, cutoff k ≤ t →
      ((groupedBest M (2*(2*t+e)+1) rows).getD 0 : ℝ) = (a : ℝ) * t + b := by
  obtain ⟨score₀,tail₀,h₀⟩ := integer_clip_from_cutoff M rows exception e he 0 (by decide) varies
  obtain ⟨score₁,tail₁,h₁⟩ := integer_clip_from_cutoff M rows exception e he 1 (by decide) varies
  let p := oriented M rows (2*e+1) 0 % 2
  have one : OnTail (cutoff k) 1 (fun _ => 1) := ⟨0,1,by norm_num,fun _ _ => by simp⟩
  obtain ⟨s,b,_,tail⟩ := onTail_max (residue_cutoff k)
    (widen tail₀ (by linarith)) (onTail_add tail₁ one)
  refine ⟨2*s,2*b+p,fun t ht => ?_⟩
  let r := 2*(2*t+e)+1
  obtain ⟨a,b,c,d,e',f,ha,hb,hc,hd,he,hf,optimum⟩ :=
    grouped_integer_optimum_one_exception (r := r) M rows complete exception regular varies
  change groupedBest M r rows = some (2 * max
    (integerClip a b c (groupCapacity r exception))
    (integerClip d e' f (groupCapacity r exception)+1) + oriented M rows r 0 % 2) at optimum
  have parity : oriented M rows r 0 % 2 = p := constant_parity M rows t e
  have first : score₀ t = (integerClip a b c (groupCapacity r exception) : ℝ) := h₀ t ht a b c ha hb hc
  have second : score₁ t = (integerClip d e' f (groupCapacity r exception) : ℝ) := h₁ t ht d e' f hd he hf
  have value := tail t ht
  change max (score₀ t) (score₁ t+1) = _ at value
  rw [optimum, parity]
  simp only [Option.getD_some, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_max, Int.cast_one]
  rw [← first, ← second, value]
  ring

/-- A threshold attained by the grouped grid is feasible in the grouped real box. -/
theorem grid_threshold_real (r : ℕ) (complete : Function.Surjective rows)
    (z : ℤ) (hz : achieves (groupedBest M r rows) z) : (z : ℝ) ∈ realScores M r rows := by
  obtain ⟨counts, box, row⟩ := (cover_oriented_threshold M r rows complete z).mp hz
  let countsReal : ↥(groups M) → ℝ := fun g => (counts g : ℝ)
  let cap : ↥(groups M) → ℝ := fun g => (groupCapacity r g : ℝ)
  let offset := rowOffset M r (fun j => (rows j).val)
  have boxReal : ∀ g, 0 ≤ countsReal g ∧ countsReal g ≤ cap g := by
    intro g
    change (0 : ℝ) ≤ (counts g : ℝ) ∧ (counts g : ℝ) ≤ (groupCapacity r g : ℝ)
    exact_mod_cast box g
  refine ⟨reflect (groupMember rows) cap countsReal,
    reflect_bounds (groupMember rows) cap countsReal boxReal, ?_⟩
  intro i
  change (z : ℝ) ≤ originalRows (groupMember rows) offset
    (reflect (groupMember rows) cap countsReal) i
  rw [show cap = (fun g => (groupCapacity r g : ℝ)) by rfl, orient_exact]
  have observed : (z : ℝ) ≤
      ((orientedRow (R := ℤ) (groupMember rows) offset (groupCapacity r) counts i : ℤ) : ℝ) := by
    exact_mod_cast row i
  unfold orientedRow at observed ⊢
  change _ ≤ (orientedOffset (groupMember rows) offset (groupCapacity r) i : ℝ) +
      2 * (∑ g, (counts g : ℝ)) - 4 * (∑ g,
        (if groupMember rows i g ≠ groupMember rows 0 g then 1 else 0 : ℝ) * (counts g : ℝ))
  push_cast at observed
  simpa only [apply_ite, Int.cast_one, Int.cast_zero] using observed

private theorem bounded_score_gap (r : ℕ)
    (complete : Function.Surjective rows)
    (regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) :
    |sSup (realScores M r rows) - ((groupedBest M r rows).getD 0 : ℤ)| ≤ 3 := by
  obtain ⟨_,_,_,_,_,_,real⟩ := grouped_real_optimum_one_exception (r := r) M rows exception regular varies
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,grid⟩ :=
    grouped_integer_optimum_one_exception (r := r) M rows complete exception regular varies
  let p := (groupedBest M r rows).getD 0
  have grid_eq : groupedBest M r rows = some p := by
    dsimp [p]
    rw [grid]
    rfl
  have hgrid : achieves (groupedBest M r rows) p := ⟨p,grid_eq,le_rfl⟩
  have low := real.2 (grid_threshold_real M rows r complete p hgrid)
  obtain ⟨q, hq, bound, _⟩ :=
    single_exception_residue_loss M rows complete exception regular _ real.1
  obtain ⟨v,hv,hq⟩ := hq
  rw [grid_eq, Option.some.injEq] at hv
  subst v
  have hqp : (q : ℝ) ≤ p := by exact_mod_cast hq
  change |sSup (realScores M r rows) - (p : ℝ)| ≤ 3
  rw [real.csSup_eq]
  apply abs_le.mpr
  constructor <;> linarith


/-- The exact real and grid scores have constant difference within each odd residue
class once the radius reaches thirty-two times the number of axes plus forty-eight. -/
theorem grouped_gap_mod_four_above
    (complete : Function.Surjective rows)
    (regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception)
    (r : ℕ) (large : 32*k+48 ≤ r) (odd : r % 2 = 1) :
    sSup (realScores M (r+4) rows) - ((groupedBest M (r+4) rows).getD 0 : ℤ) =
      sSup (realScores M r rows) - ((groupedBest M r rows).getD 0 : ℤ) := by
  let t := r / 4
  let e := (r % 4) / 2
  have e_small : e ≤ 1 := by dsimp [e]; omega
  have t_large : cutoff k ≤ t := by dsimp [cutoff,t]; omega
  have radius : r = 2*(2*t+e)+1 := by dsimp [t,e]; omega
  have next_radius : r+4 = 2*(2*(t+1)+e)+1 := by omega
  obtain ⟨a,b,real⟩ := real_score_from_cutoff M rows exception e e_small regular varies
  obtain ⟨c,d,grid⟩ := grid_score_from_cutoff M rows exception e e_small complete regular varies
  have bound : ∀ᶠ u : ℕ in atTop, |((a : ℝ)*u+b)-((c : ℝ)*u+d)| ≤ 3 := by
    filter_upwards [eventually_ge_atTop (cutoff k)] with u hu
    rw [← real u hu, ← grid u hu]
    exact bounded_score_gap M rows exception _ complete regular varies
  have same := slope_eq_of_eventually_bounded_gap b d 3 bound
  have next_t_large : cutoff k ≤ t+1 := by omega
  rw [next_radius, radius, real _ t_large, real _ next_t_large,
    grid _ t_large, grid _ next_t_large, same]
  ring

open FillTimePeriodicity ComplementaryFillShift OrderedFillProbe
open CooperativeFillTime ConvexFillRate OddBoundaryCapacity

/-- At a least attainable tick, the physical floor discrepancy equals the grouped floor gap. -/
theorem physical_gap_eq_grouped_gap {d k m : ℕ}
    (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (hSign : (signFamily L R D).Nonempty) (hk : (bilateralAxes L R).card ≤ D)
    (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M)
    (complete : Function.Surjective rows)
    (feasible : M ⊆ (thresholdSigns (marginGap L R ∘ e) (2*(D : ℤ)-baseCapacity L R)).image posSet)
    (cover : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2*(D : ℤ)-baseCapacity L R)).image posSet,
      ∃ W ∈ M, W ⊆ S)
    (r tick : ℕ) (least : IsLeast {n | AttainableBy L R (r+1) D n} tick) :
    ⌊(2*((r : ℝ)+1)*D-(k : ℝ)*r+sSup (realScores M r rows))/2⌋ - (tick : ℤ) =
      ⌊(sSup (realScores M r rows) - ((groupedBest M r rows).getD 0 : ℤ))/2⌋ := by
  have cardinal : (bilateralAxes L R).card = k := by
    simpa [Axis] using (Fintype.card_congr e).symm
  have timing := least_tick_grid_identity L R D r tick hk hSign least.1 least.2
  rw [cardinal] at timing
  let p := gridLevel (signFamily L R D) hSign r
  have actual : groupedBest M r rows = some p :=
    GroupedFillTick.RectangleScore.rectangleBest_eq L R D r e hSign hk M rows complete feasible cover
  change (2 : ℤ) * tick = 2 * (r + 1) * D - k * (r : ℤ) + p at timing
  have real_timing : (2 : ℝ) * (tick : ℝ) = 2 * ((r : ℝ) + 1) * D - k * (r : ℝ) + (p : ℝ) := by
    exact_mod_cast timing
  have identity : (2*((r : ℝ)+1)*D-(k : ℝ)*r+sSup (realScores M r rows))/2 =
      (tick : ℝ) + (sSup (realScores M r rows)-(p : ℝ))/2 := by linarith
  rw [actual, Option.getD_some, identity, Int.floor_natCast_add]
  omega

private theorem physical_tail_of_least {d k m : ℕ}
    (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (hSign : (signFamily L R D).Nonempty) (hk : (bilateralAxes L R).card ≤ D)
    (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M)
    (complete : Function.Surjective rows)
    (feasible : M ⊆ (thresholdSigns (marginGap L R ∘ e) (2*(D : ℤ)-baseCapacity L R)).image posSet)
    (cover : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2*(D : ℤ)-baseCapacity L R)).image posSet,
      ∃ W ∈ M, W ⊆ S)
    (exception : ↥(groups M))
    (regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception)
    (T : ℕ → ℕ)
    (least : ∀ r, IsLeast {n | AttainableBy L R (r+1) D n} (T r)) :
    let deviation (r : ℕ) : ℤ :=
      ⌊(2*((r : ℝ)+1)*D-(k : ℝ)*r+sSup (realScores M r rows))/2⌋ - (T r : ℤ)
    ∀ r : ℕ, 32*k+48 ≤ r → r % 2 = 1 → deviation (r+4) = deviation r := by
  intro deviation
  have agree (r : ℕ) :
      deviation r = ⌊(sSup (realScores M r rows) - ((groupedBest M r rows).getD 0 : ℤ))/2⌋ :=
    physical_gap_eq_grouped_gap L R D e hSign hk M rows complete feasible cover r (T r) (least r)
  intro r hr odd
  rw [agree, agree]
  exact congrArg (fun gap : ℝ => ⌊gap/2⌋)
    (grouped_gap_mod_four_above M rows exception complete regular varies r hr odd)
/-- Every reachable wall-free rectangle satisfying the cover assumptions has
a period-four floor discrepancy at odd radii at least thirty-two times its axis count plus forty-eight. -/
theorem physical_floor_mod_four_above {d k m : ℕ}
    (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (reachable : (feasibleVectors L R D).Nonempty) (hk : (bilateralAxes L R).card ≤ D)
    (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M)
    (complete : Function.Surjective rows)
    (feasible : M ⊆ (thresholdSigns (marginGap L R ∘ e) (2*(D : ℤ)-baseCapacity L R)).image posSet)
    (cover : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2*(D : ℤ)-baseCapacity L R)).image posSet,
      ∃ W ∈ M, W ⊆ S)
    (exception : ↥(groups M))
    (regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) :
    ∃ T : ℕ → ℕ, (∀ r, IsLeast {n | AttainableBy L R (r+1) D n} (T r)) ∧
      let deviation (r : ℕ) : ℤ :=
        ⌊(2*((r : ℝ)+1)*D-(k : ℝ)*r+sSup (realScores M r rows))/2⌋ - (T r : ℤ)
      ∀ r : ℕ, 32*k+48 ≤ r → r % 2 = 1 → deviation (r+4) = deviation r := by
  obtain ⟨_,_,_,N,hN,_⟩ := eventual_optimal_fill_period L R D hk reachable
  let T (r : ℕ) : ℕ := N (r+1)
  have least (r : ℕ) : IsLeast {n | AttainableBy L R (r+1) D n} (T r) := by
    exact hN (r+1) (by omega)
  refine ⟨T,least,?_⟩
  exact physical_tail_of_least L R D e (signFamily_nonempty L R D reachable) hk
    M rows complete feasible cover exception regular varies T least

end D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual
