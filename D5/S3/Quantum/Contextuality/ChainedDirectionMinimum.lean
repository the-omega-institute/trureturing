/- GID: D5/S3/Quantum/Contextuality/ChainedDirectionMinimum
   generality: G
   mirror-B: D5/B/S3/Quantum/Contextuality/ChainedDirectionMinimum
   mirror-E: none(waiver:pure-mathematics)
   anchors: []
   utility: none
   digest: The least chained sum over a finite direction set closed under quarter turns is a least gap sum. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
Directions are classes of angles modulo `π`. A chain of `2 n` directions taken from a finite set
closed under the quarter turn is continued by its first direction turned by `π / 2`. The least sum
of the squared sines of its `2 n` steps equals the least sum of the squared sines of the gaps left
in a quarter turn by `min (2 n) N` of the `N` available points.
-/

set_option autoImplicit false

noncomputable section

open Finset Real

namespace D5.S3.Quantum.Contextuality.ChainedDirectionMinimum

/-- The squared sine as a function of an angle modulo `π`. -/
def sinSq : AddCircle π → ℝ :=
  Function.Periodic.lift (f := fun t : ℝ => sin t ^ 2) fun t => by simp [sin_add_pi]

/-- The first `2 n` entries of `x` are directions in `D`, and the entry after them is the first
direction turned by `π / 2`. -/
def IsChain (D : Finset (AddCircle π)) (n : ℕ) (x : ℕ → AddCircle π) : Prop :=
  (∀ i < 2 * n, x i ∈ D) ∧ x (2 * n) = x 0 + ((π / 2 : ℝ) : AddCircle π)

/-- The sum of the squared sines of the `2 n` steps. -/
def chainedSum (n : ℕ) (x : ℕ → AddCircle π) : ℝ :=
  ∑ i ∈ range (2 * n), sinSq (x (i + 1) - x i)

/-- The representatives of the directions in `D` that lie in `[0, π / 2)`. When `D` is closed
under the quarter turn there is exactly one for each class of `D` modulo `π / 2`. -/
def quarterPoints (D : Finset (AddCircle π)) : Finset ℝ :=
  haveI : Fact (0 < π) := ⟨pi_pos⟩
  (D.image fun x => (AddCircle.equivIco π 0 x : ℝ)).filter (· < π / 2)

/-- The `i`-th point of `T` in increasing order, counted from zero. -/
def point (T : Finset ℝ) (i : ℕ) : ℝ :=
  T.sort.getD i 0

/-- The sum of the squared sines of the gaps between consecutive points of `T`, where the last
gap ends at the first point advanced by `π / 2`. -/
def gapSum (T : Finset ℝ) : ℝ :=
  ∑ i ∈ range T.card,
    sin ((if i + 1 < T.card then point T (i + 1) else point T 0 + π / 2) - point T i) ^ 2

/-- The gap sums of the `k`-point subsets of the quarter-turn representatives of `D`. -/
def gapSums (D : Finset (AddCircle π)) (k : ℕ) : Set ℝ :=
  gapSum '' {T | T ⊆ quarterPoints D ∧ T.card = k}

/-- The least gap sum of a `k`-point subset. -/
def leastGapSum (D : Finset (AddCircle π)) (k : ℕ) : ℝ :=
  sInf (gapSums D k)

@[simp] private theorem sinSq_coe (t : ℝ) : sinSq (t : AddCircle π) = sin t ^ 2 :=
  Function.Periodic.lift_coe _ t

/-! ### Superadditivity of the squared sine on a quarter turn -/

private theorem defect (x y : ℝ) :
    sin (x + y) ^ 2 = sin x ^ 2 + sin y ^ 2 + 2 * sin x * sin y * cos (x + y) := by
  rw [sin_add, cos_add]
  linear_combination sin x ^ 2 * sin_sq_add_cos_sq y + sin y ^ 2 * sin_sq_add_cos_sq x

private theorem superadditive {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ π / 2) :
    sin x ^ 2 + sin y ^ 2 ≤ sin (x + y) ^ 2 := by
  have hpi := pi_pos
  have h1 := sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have h2 := sin_nonneg_of_nonneg_of_le_pi hy (by linarith)
  have h3 := cos_nonneg_of_mem_Icc (x := x + y) ⟨by linarith, h⟩
  rw [defect]
  have := mul_nonneg (mul_nonneg h1 h2) h3
  nlinarith

private theorem strict_superadditive {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x + y < π / 2) :
    sin x ^ 2 + sin y ^ 2 < sin (x + y) ^ 2 := by
  have hpi := pi_pos
  have h1 := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have h2 := sin_pos_of_pos_of_lt_pi hy (by linarith)
  have h3 := cos_pos_of_mem_Ioo (x := x + y) ⟨by linarith, h⟩
  rw [defect]
  have := mul_pos (mul_pos h1 h2) h3
  nlinarith

/-! ### The accumulated gap cost along a periodic sequence of points -/

private def gap (t : ℤ → ℝ) (j : ℤ) : ℝ := sin (t (j + 1) - t j) ^ 2

private def cum (t : ℤ → ℝ) : ℤ → ℝ
  | Int.ofNat n => ∑ i ∈ range n, gap t i
  | Int.negSucc n => -∑ i ∈ range (n + 1), gap t (-(i : ℤ) - 1)

private theorem cum_succ (t : ℤ → ℝ) (j : ℤ) : cum t (j + 1) = cum t j + gap t j := by
  rcases j with n | n
  · exact sum_range_succ _ n
  · rcases n with _ | n
    · rw [show (Int.negSucc 0 + 1) = Int.ofNat 0 from rfl]
      simp [cum]
    · rw [show (Int.negSucc (n + 1) + 1) = Int.negSucc n from rfl]
      simp only [cum]
      rw [sum_range_succ _ (n + 1)]
      have : (-((n + 1 : ℕ) : ℤ) - 1) = Int.negSucc (n + 1) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [this]; ring

private theorem cum_mono (t : ℤ → ℝ) : Monotone (cum t) :=
  monotone_int_of_le_succ fun j => by
    rw [cum_succ]; exact le_add_of_nonneg_right (sq_nonneg _)

private theorem cum_natCast (t : ℤ → ℝ) (m : ℕ) : cum t m = ∑ i ∈ range m, gap t i := rfl

/-- A strictly increasing sequence that advances by a quarter turn every `k` indices. -/
private structure Lattice (k : ℕ) (t : ℤ → ℝ) : Prop where
  mono : StrictMono t
  period : ∀ j, t (j + k) = t j + π / 2

private theorem Lattice.cum_period {k : ℕ} {t : ℤ → ℝ} (h : Lattice k t) (j : ℤ) :
    cum t (j + k) = cum t j + cum t k := by
  have step (i : ℤ) : cum t (i + 1 + k) - cum t (i + 1) = cum t (i + k) - cum t i := by
    have e : gap t (i + k) = gap t i := by
      unfold gap
      rw [show i + k + 1 = i + 1 + k by ring, h.period, h.period]
      congr 2; ring
    rw [show i + 1 + k = i + k + 1 by ring, cum_succ, cum_succ, e]; ring
  have all : cum t (j + k) - cum t j = cum t (0 + k) - cum t 0 := by
    induction j using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [step, ih]
    | pred i ih =>
      rw [← ih, ← step (-(i : ℤ) - 1)]; simp
  have z : cum t 0 = 0 := rfl
  rw [zero_add, z] at all
  linarith

private theorem Lattice.cum_le {k : ℕ} {t : ℤ → ℝ} (h : Lattice k t) (a : ℤ) (m : ℕ)
    (hm : t (a + m) - t a ≤ π / 2) :
    cum t (a + m) - cum t a ≤ sin (t (a + m) - t a) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : a + ((m + 1 : ℕ) : ℤ) = a + m + 1 := by push_cast; ring
    rw [e] at hm ⊢
    have h1 : 0 ≤ t (a + m) - t a := sub_nonneg.2 (h.mono.monotone (by omega))
    have h2 : 0 ≤ t (a + m + 1) - t (a + m) := sub_nonneg.2 (h.mono.monotone (by omega))
    have h3 := superadditive h1 h2 (by linarith)
    rw [show t (a + m) - t a + (t (a + m + 1) - t (a + m)) = t (a + m + 1) - t a by ring] at h3
    have h4 := ih (by linarith)
    rw [cum_succ]
    unfold gap
    linarith

private theorem Lattice.cum_lt {k : ℕ} {t : ℤ → ℝ} (h : Lattice k t) {a b : ℤ} (hab : a + 2 ≤ b)
    (hm : t b - t a < π / 2) : cum t b - cum t a < sin (t b - t a) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + (m + 1 : ℕ) + 1 := ⟨(b - a - 2).toNat, by omega⟩
  have h1 : 0 < t (a + (m + 1 : ℕ)) - t a := sub_pos.2 (h.mono (by omega))
  have h2 : 0 < t (a + (m + 1 : ℕ) + 1) - t (a + (m + 1 : ℕ)) := sub_pos.2 (h.mono (by omega))
  have h3 := strict_superadditive h1 h2 (by linarith)
  rw [show t (a + (m + 1 : ℕ)) - t a + (t (a + (m + 1 : ℕ) + 1) - t (a + (m + 1 : ℕ))) =
    t (a + (m + 1 : ℕ) + 1) - t a by ring] at h3
  have h4 := h.cum_le a (m + 1) (by linarith)
  rw [cum_succ]
  unfold gap
  linarith

/-- The accumulated cost is a lower bound for every step of at most a quarter turn. -/
private theorem Lattice.cum_sub_le {k : ℕ} {t : ℤ → ℝ} (h : Lattice k t) (a b : ℤ)
    (hm : |t b - t a| ≤ π / 2) : cum t b - cum t a ≤ sin (t b - t a) ^ 2 := by
  rcases le_total a b with hab | hab
  · obtain ⟨m, rfl⟩ := Int.le.dest hab
    exact h.cum_le a m (le_of_abs_le hm)
  · exact (sub_nonpos.2 (cum_mono t hab)).trans (sq_nonneg _)

/-- A walk through the points that ends an odd number of quarter turns away from its start costs
at least one period. -/
private theorem Lattice.walk {k : ℕ} {t : ℤ → ℝ} (h : Lattice k t) (J : ℕ → ℤ) (m : ℕ) (q : ℤ)
    (hstep : ∀ i < m, |t (J (i + 1)) - t (J i)| ≤ π / 2)
    (hend : J m = J 0 + (1 + 2 * q) * k) :
    cum t k ≤ ∑ i ∈ range m, sin (t (J (i + 1)) - t (J i)) ^ 2 := by
  have hk : (0 : ℤ) ≤ k := by positivity
  rcases le_or_gt 0 q with hq | hq
  · have h1 : ∑ i ∈ range m, (cum t (J (i + 1)) - cum t (J i)) ≤
        ∑ i ∈ range m, sin (t (J (i + 1)) - t (J i)) ^ 2 :=
      sum_le_sum fun i hi => h.cum_sub_le _ _ (hstep i (mem_range.1 hi))
    rw [sum_range_sub (fun i => cum t (J i))] at h1
    have h2 : cum t (J 0 + k) ≤ cum t (J m) := cum_mono t (by rw [hend]; nlinarith)
    rw [h.cum_period] at h2
    linarith
  · have h1 : ∑ i ∈ range m, (cum t (J i) - cum t (J (i + 1))) ≤
        ∑ i ∈ range m, sin (t (J (i + 1)) - t (J i)) ^ 2 :=
      sum_le_sum fun i hi => by
        rw [← neg_sub (t (J i)), sin_neg, neg_sq]
        exact h.cum_sub_le _ _ (by rw [abs_sub_comm]; exact hstep i (mem_range.1 hi))
    rw [sum_range_sub' (fun i => cum t (J i))] at h1
    have h2 : cum t (J m + k) ≤ cum t (J 0) := cum_mono t (by rw [hend]; nlinarith)
    rw [h.cum_period] at h2
    linarith

/-! ### The periodic sequence of a finite set of points in a quarter turn -/

private def spread (T : Finset ℝ) (j : ℤ) : ℝ :=
  point T (j % (T.card : ℤ)).toNat + (j / (T.card : ℤ) : ℤ) * (π / 2)

private theorem point_eq {T : Finset ℝ} {i : ℕ} (hi : i < T.card) :
    point T i = T.sort[i]'(by simpa using hi) := by
  simp [point, List.getD_eq_getElem?_getD, hi]

private theorem point_mem {T : Finset ℝ} {i : ℕ} (hi : i < T.card) : point T i ∈ T := by
  rw [point_eq hi, ← Finset.mem_sort (· ≤ ·)]
  exact List.getElem_mem _

private theorem exists_point {T : Finset ℝ} {p : ℝ} (hp : p ∈ T) :
    ∃ i < T.card, point T i = p := by
  rw [← Finset.mem_sort (· ≤ ·)] at hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  have hi' : i < T.card := by simpa using hi
  exact ⟨i, hi', point_eq hi'⟩

private theorem point_lt {T : Finset ℝ} {i j : ℕ} (hij : i < j) (hj : j < T.card) :
    point T i < point T j := by
  rw [point_eq hj, point_eq (hij.trans hj)]
  exact (Finset.sortedLT_sort T).strictMono_get (a := ⟨i, by simpa using hij.trans hj⟩)
    (b := ⟨j, by simpa using hj⟩) hij

private theorem spread_add (T : Finset ℝ) (hT : 0 < T.card) {i : ℕ} (hi : i < T.card) (m : ℤ) :
    spread T (i + m * T.card) = point T i + m * (π / 2) := by
  have h0 : (T.card : ℤ) ≠ 0 := by omega
  have h1 : ((i : ℤ) + m * T.card) % T.card = i := by
    rw [Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : ((i : ℤ) + m * T.card) / T.card = m := by
    rw [Int.add_mul_ediv_right _ _ h0, Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  rw [spread, h1, h2, Int.toNat_natCast]

private theorem spread_nat {T : Finset ℝ} {i : ℕ} (hi : i < T.card) :
    spread T i = point T i := by
  simpa using spread_add T (by omega) hi 0

private theorem exists_index (T : Finset ℝ) (hT : 0 < T.card) (j : ℤ) :
    ∃ i < T.card, ∃ m : ℤ, j = i + m * T.card := by
  have h0 : (0 : ℤ) < T.card := by omega
  have h1 := Int.emod_nonneg j h0.ne'
  have h2 := Int.emod_lt_of_pos j h0
  refine ⟨(j % T.card).toNat, by omega, j / T.card, ?_⟩
  rw [Int.toNat_of_nonneg h1]
  linarith [Int.emod_add_mul_ediv j T.card, mul_comm (j / (T.card : ℤ)) T.card]

private def InQuarter (T : Finset ℝ) : Prop := ∀ p ∈ T, 0 ≤ p ∧ p < π / 2

private theorem spread_lattice {T : Finset ℝ} (hT : 0 < T.card) (hq : InQuarter T) :
    Lattice T.card (spread T) := by
  constructor
  · refine strictMono_int_of_lt_succ fun j => ?_
    obtain ⟨i, hi, m, rfl⟩ := exists_index T hT j
    rw [spread_add T hT hi]
    rcases Nat.lt_or_ge (i + 1) T.card with h | h
    · rw [show (i : ℤ) + m * T.card + 1 = ((i + 1 : ℕ) : ℤ) + m * T.card by push_cast; ring,
        spread_add T hT h]
      linarith [point_lt (Nat.lt_succ_self i) h]
    · have e : T.card = i + 1 := by omega
      rw [show (i : ℤ) + m * T.card + 1 = ((0 : ℕ) : ℤ) + (m + 1) * T.card by
        rw [e]; push_cast; ring, spread_add T hT hT]
      have h1 := (hq _ (point_mem hi)).2
      have h2 := (hq _ (point_mem hT)).1
      push_cast; linarith
  · intro j
    obtain ⟨i, hi, m, rfl⟩ := exists_index T hT j
    rw [show (i : ℤ) + m * T.card + T.card = i + (m + 1) * T.card by ring, spread_add T hT hi,
      spread_add T hT hi]
    push_cast; ring

private theorem gapSum_eq {T : Finset ℝ} (hT : 0 < T.card) :
    gapSum T = cum (spread T) T.card := by
  rw [cum_natCast, gapSum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [gap, spread_nat hi]
  congr 3
  split_ifs with h
  · exact_mod_cast (spread_nat h).symm
  · have e : T.card = i + 1 := by omega
    have := spread_add T hT hT 1
    rw [show ((0 : ℕ) : ℤ) + 1 * T.card = i + 1 by rw [e]; push_cast; ring] at this
    rw [this]; simp

private theorem spread_surj {T : Finset ℝ} {p : ℝ} (hp : p ∈ T) (m : ℤ) :
    ∃ j, spread T j = p + m * (π / 2) := by
  obtain ⟨i, hi, rfl⟩ := exists_point hp
  exact ⟨_, spread_add T (by omega) hi m⟩

private theorem spread_form {T : Finset ℝ} (hT : 0 < T.card) (j : ℤ) :
    ∃ p ∈ T, ∃ m : ℤ, spread T j = p + m * (π / 2) := by
  obtain ⟨i, hi, m, rfl⟩ := exists_index T hT j
  exact ⟨_, point_mem hi, m, spread_add T hT hi m⟩

/-- Inserting points into a set of at least two points lowers the gap sum strictly. -/
private theorem gapSum_refine {S T : Finset ℝ} (hS : 0 < S.card) (hq : InQuarter T) (hST : S ⊆ T) :
    gapSum T ≤ gapSum S ∧ (2 ≤ S.card → S.card < T.card → gapSum T < gapSum S) := by
  have hT : 0 < T.card := hS.trans_le (card_le_card hST)
  have hqS : InQuarter S := fun p hp => hq p (hST hp)
  have LS := spread_lattice hS hqS
  have LT := spread_lattice hT hq
  have ex (j : ℤ) : ∃ l, spread T l = spread S j := by
    obtain ⟨p, hp, m, e⟩ := spread_form hS j
    rw [e]; exact spread_surj (hST hp) m
  choose J hJ using ex
  have hJm : StrictMono J := fun a b hab => by
    rw [← LT.mono.lt_iff_lt, hJ, hJ]; exact LS.mono hab
  have hend : J S.card = J 0 + T.card := by
    apply LT.mono.injective
    rw [LT.period, hJ, hJ, ← LS.period, zero_add]
  have hle (i : ℤ) : spread S (i + 1) - spread S i ≤ π / 2 := by
    have := LS.mono.monotone (show i + 1 ≤ i + S.card by omega)
    rw [LS.period] at this; linarith
  have hnn (i : ℤ) : 0 ≤ spread S (i + 1) - spread S i :=
    sub_nonneg.2 (LS.mono.monotone (by omega))
  have term (i : ℕ) : cum (spread T) (J (i + 1 : ℕ)) - cum (spread T) (J i) ≤ gap (spread S) i := by
    have := LT.cum_sub_le (J i) (J (i + 1 : ℕ)) (by
      rw [hJ, hJ]; push_cast; rw [abs_of_nonneg (hnn i)]; exact hle i)
    rw [hJ, hJ] at this
    rw [gap]; exact_mod_cast this
  have tot : ∑ i ∈ range S.card, (cum (spread T) (J (i + 1 : ℕ)) - cum (spread T) (J i)) =
      gapSum T := by
    rw [sum_range_sub (fun i : ℕ => cum (spread T) (J i)), hend]
    have := LT.cum_period (J 0)
    rw [gapSum_eq hT, this]; simp
  rw [gapSum_eq hS, cum_natCast, ← tot]
  refine ⟨sum_le_sum fun i _ => term i, fun h2 hlt => sum_lt_sum (fun i _ => term i) ?_⟩
  by_contra hno
  push Not at hno
  have one (i : ℕ) (hi : i < S.card) : J (i + 1 : ℕ) - J i ≤ 1 := by
    by_contra hbig
    have hs : spread S (i + 1) - spread S i < π / 2 := by
      have := LS.mono (show (i : ℤ) + 1 < i + S.card by omega)
      rw [LS.period] at this; linarith
    have := LT.cum_lt (a := J i) (b := J (i + 1 : ℕ)) (by omega) (by
      rw [hJ, hJ]; exact_mod_cast hs)
    rw [hJ, hJ] at this
    refine absurd (hno i (mem_range.2 hi)) (not_le.2 ?_)
    rw [gap]; exact_mod_cast this
  have bound : ∑ i ∈ range S.card, (J (i + 1 : ℕ) - J i) ≤ ∑ i ∈ range S.card, (1 : ℤ) :=
    sum_le_sum fun i hi => one i (mem_range.1 hi)
  rw [sum_range_sub (fun i : ℕ => J i), hend] at bound
  simp at bound
  omega

/-! ### Directions modulo a half turn -/

private theorem mem_quarterPoints {D : Finset (AddCircle π)} {p : ℝ} :
    p ∈ quarterPoints D ↔ (0 ≤ p ∧ p < π / 2) ∧ (p : AddCircle π) ∈ D := by
  have : Fact (0 < π) := ⟨pi_pos⟩
  have hpi := pi_pos
  simp only [quarterPoints, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨⟨(AddCircle.equivIco π 0 x).2.1, h⟩, by rwa [AddCircle.coe_equivIco]⟩
  · rintro ⟨⟨h0, h1⟩, h⟩
    exact ⟨⟨_, h, AddCircle.equivIco_coe_of_mem ⟨h0, by linarith⟩⟩, h1⟩

private theorem inQuarter_quarterPoints (D : Finset (AddCircle π)) : InQuarter (quarterPoints D) :=
  fun _ hp => (mem_quarterPoints.1 hp).1

private theorem turn_mem {D : Finset (AddCircle π)}
    (hD : ∀ x ∈ D, x + ((π / 2 : ℝ) : AddCircle π) ∈ D) {r : ℝ} (hr : (r : AddCircle π) ∈ D)
    (m : ℤ) : ((r + m * (π / 2) : ℝ) : AddCircle π) ∈ D := by
  induction m using Int.induction_on with
  | zero => simpa using hr
  | succ i ih =>
    have := hD _ ih
    rw [← AddCircle.coe_add] at this
    convert this using 2; push_cast; ring
  | pred i ih =>
    have := hD _ ih
    rw [← AddCircle.coe_add] at this
    have e : (r + (-(i : ℤ) : ℤ) * (π / 2) + π / 2 : ℝ) =
        (r + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (π / 2)) + π := by push_cast; ring
    rw [e, AddCircle.coe_add_period] at this
    exact this

private theorem exists_short (z : AddCircle π) : ∃ r : ℝ, |r| ≤ π / 2 ∧ (r : AddCircle π) = z := by
  have : Fact (0 < π) := ⟨pi_pos⟩
  have h := (AddCircle.equivIco π (-(π / 2)) z).2
  refine ⟨AddCircle.equivIco π (-(π / 2)) z, abs_le.2 ⟨h.1, ?_⟩, AddCircle.coe_equivIco⟩
  have := h.2
  linarith

/-- Every chain costs at least the gap sum of the points that it visits. -/
private theorem exists_gapSum_le {D : Finset (AddCircle π)}
    (hD : ∀ x ∈ D, x + ((π / 2 : ℝ) : AddCircle π) ∈ D) {n : ℕ} (hn : 0 < n)
    {x : ℕ → AddCircle π} (hx : IsChain D n x) :
    ∃ T ⊆ quarterPoints D, 0 < T.card ∧ T.card ≤ 2 * n ∧ gapSum T ≤ chainedSum n x := by
  have hpi : 0 < π / 2 := by positivity
  choose ρ hρ hρx using exists_short
  let y : ℕ → ℝ := fun i => ρ (x 0) + ∑ j ∈ range i, ρ (x (j + 1) - x j)
  have ystep (i : ℕ) : y (i + 1) - y i = ρ (x (i + 1) - x i) := by
    simp only [y, sum_range_succ]; ring
  have yx (i : ℕ) : (y i : AddCircle π) = x i := by
    induction i with
    | zero => simp [y, hρx]
    | succ i ih =>
      rw [show y (i + 1) = y i + ρ (x (i + 1) - x i) by rw [← ystep]; ring, AddCircle.coe_add, ih,
        hρx]
      abel
  let T : Finset ℝ := (range (2 * n)).image fun i => toIcoMod hpi 0 (y i)
  have hmem {i : ℕ} (hi : i < 2 * n) : toIcoMod hpi 0 (y i) ∈ T :=
    mem_image_of_mem _ (mem_range.2 hi)
  have hTD : T ⊆ quarterPoints D := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    refine mem_quarterPoints.2 ⟨toIcoMod_mem_Ico' hpi (y i), ?_⟩
    have := turn_mem hD (r := y i) (by rw [yx]; exact hx.1 i (mem_range.1 hi))
      (-toIcoDiv hpi 0 (y i))
    rw [← self_sub_toIcoDiv_zsmul]
    convert this using 2
    rw [zsmul_eq_mul]; push_cast; ring
  have hT : 0 < T.card := card_pos.2 ⟨_, hmem (by omega : 0 < 2 * n)⟩
  have L := spread_lattice hT fun p hp => inQuarter_quarterPoints D p (hTD hp)
  have lift {i : ℕ} (hi : i < 2 * n) (m : ℤ) : ∃ j, spread T j = y i + m * (π / 2) := by
    obtain ⟨j, hj⟩ := spread_surj (hmem hi) (toIcoDiv hpi 0 (y i) + m)
    refine ⟨j, hj.trans ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul hpi 0 (y i)
    rw [zsmul_eq_mul] at this
    push_cast; linarith
  obtain ⟨q, hq⟩ : ∃ q : ℤ, y (2 * n) = y 0 + (1 + 2 * q : ℤ) * (π / 2) := by
    have e : ((y (2 * n) : ℝ) : AddCircle π) = ((y 0 + π / 2 : ℝ) : AddCircle π) :=
      (yx (2 * n)).trans (hx.2.trans (by rw [AddCircle.coe_add, yx 0]))
    obtain ⟨q, hq⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 e)
    refine ⟨-q, ?_⟩
    rw [zsmul_eq_mul] at hq
    push_cast; linarith
  have ex (i : ℕ) : ∃ j, i ≤ 2 * n → spread T j = y i := by
    rcases lt_trichotomy i (2 * n) with h | h | h
    · obtain ⟨j, hj⟩ := lift h 0
      exact ⟨j, fun _ => by simpa using hj⟩
    · obtain ⟨j, hj⟩ := lift (show 0 < 2 * n by omega) (1 + 2 * q)
      exact ⟨j, fun _ => by rw [hj, h, hq]⟩
    · exact ⟨0, fun h' => absurd h' (by omega)⟩
  choose J hJ using ex
  have hend : J (2 * n) = J 0 + (1 + 2 * q) * T.card := by
    apply L.mono.injective
    have turns (j m : ℤ) : spread T (j + m * T.card) = spread T j + m * (π / 2) := by
      obtain ⟨i, hi, l, rfl⟩ := exists_index T hT j
      rw [show (i : ℤ) + l * T.card + m * T.card = i + (l + m) * T.card by ring,
        spread_add T hT hi, spread_add T hT hi]
      push_cast; ring
    rw [turns, hJ _ le_rfl, hJ 0 (by omega), hq]
  refine ⟨T, hTD, hT, card_image_le.trans (by simp), ?_⟩
  have := L.walk J (2 * n) q (fun i hi => by
    rw [hJ _ (by omega), hJ _ (by omega), ystep]; exact hρ _) hend
  rw [gapSum_eq hT]
  refine this.trans (le_of_eq (sum_congr rfl fun i hi => ?_))
  have hi := mem_range.1 hi
  rw [hJ _ (by omega), hJ _ (by omega), ← yx, ← yx, ← AddCircle.coe_sub, sinSq_coe]

/-- The points of a set of at most `2 n` representatives, visited in order, form a chain whose
cost is the gap sum of the set. -/
private theorem exists_chain {D : Finset (AddCircle π)}
    (hD : ∀ x ∈ D, x + ((π / 2 : ℝ) : AddCircle π) ∈ D) {n : ℕ} {T : Finset ℝ}
    (hTD : T ⊆ quarterPoints D) (hT : 0 < T.card) (hn : T.card ≤ 2 * n) :
    ∃ x, IsChain D n x ∧ chainedSum n x = gapSum T := by
  have L := spread_lattice hT fun p hp => inQuarter_quarterPoints D p (hTD hp)
  refine ⟨fun i => (spread T (min i T.card : ℕ) : AddCircle π), ⟨fun i _ => ?_, ?_⟩, ?_⟩
  · obtain ⟨p, hp, m, e⟩ := spread_form hT (min i T.card : ℕ)
    simp only [e]
    exact turn_mem hD (mem_quarterPoints.1 (hTD hp)).2 m
  · have := L.period 0
    rw [zero_add] at this
    simp only [min_eq_right hn, this, Nat.zero_min, Nat.cast_zero, AddCircle.coe_add]
  · rw [chainedSum, gapSum_eq hT, cum_natCast, ← sum_range_add_sum_Ico _ hn]
    have z : ∑ i ∈ Ico T.card (2 * n), sinSq ((spread T (min (i + 1) T.card : ℕ) : AddCircle π) -
        (spread T (min i T.card : ℕ) : AddCircle π)) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi := (mem_Ico.1 hi).1
      rw [min_eq_right hi, min_eq_right (by omega), sub_self, ← AddCircle.coe_zero, sinSq_coe]
      simp
    rw [z, add_zero]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [min_eq_left (by omega), min_eq_left (by omega), ← AddCircle.coe_sub, sinSq_coe, gap]
    push_cast; rfl

private theorem isLeast_leastGapSum (D : Finset (AddCircle π)) {k : ℕ}
    (hk : k ≤ (quarterPoints D).card) : IsLeast (gapSums D k) (leastGapSum D k) := by
  have fin : (gapSums D k).Finite :=
    ((quarterPoints D).powerset.finite_toSet.subset fun T hT => by
      simpa using hT.1).image _
  obtain ⟨T, hT⟩ := exists_subset_card_eq hk
  exact ⟨Set.Nonempty.csInf_mem ⟨_, T, hT, rfl⟩ fin, fun _ h => csInf_le fin.bddBelow h⟩

private theorem leastGapSum_succ (D : Finset (AddCircle π)) {k : ℕ} (hk : 0 < k)
    (hk' : k < (quarterPoints D).card) :
    leastGapSum D (k + 1) ≤ leastGapSum D k ∧
      (2 ≤ k → leastGapSum D (k + 1) < leastGapSum D k) := by
  obtain ⟨S, ⟨hS, hSk⟩, e⟩ := (isLeast_leastGapSum D hk'.le).1
  obtain ⟨p, hp, hpS⟩ := exists_mem_notMem_of_card_lt_card (hSk ▸ hk')
  have hTD : insert p S ⊆ quarterPoints D := insert_subset hp hS
  have hcard : (insert p S).card = k + 1 := by rw [card_insert_of_notMem hpS, hSk]
  have hle := (isLeast_leastGapSum D hk').2 ⟨_, ⟨hTD, hcard⟩, rfl⟩
  have hr := gapSum_refine (hSk ▸ hk) (fun q hq => inQuarter_quarterPoints D q (hTD hq))
    (subset_insert p S)
  rw [← e]
  exact ⟨hle.trans hr.1, fun h2 => hle.trans_lt (hr.2 (hSk ▸ h2) (by omega))⟩

private theorem leastGapSum_antitone (D : Finset (AddCircle π)) {k l : ℕ} (hk : 0 < k)
    (hkl : k ≤ l) (hl : l ≤ (quarterPoints D).card) : leastGapSum D l ≤ leastGapSum D k := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
    exact (leastGapSum_succ D (by omega) (by omega)).1.trans (ih (by omega))

private theorem leastGapSum_strictAnti (D : Finset (AddCircle π)) :
    StrictAntiOn (leastGapSum D) (Set.Icc 2 (quarterPoints D).card) := by
  intro k hk l hl hkl
  exact (leastGapSum_antitone D (by omega) (Nat.succ_le_of_lt hkl) hl.2).trans_lt
    ((leastGapSum_succ D (by have := hk.1; omega) (hkl.trans_le hl.2)).2 hk.1)

/-- **Minimal chained sum over a finite direction set.** Let `D` be a nonempty finite set of
directions modulo `π` that is closed under the quarter turn, and let `N` be the number of its
classes modulo `π / 2`. The least cost of a chain of `2 n` directions in `D`, closed by the first
direction turned by `π / 2`, is the least gap sum of `min (2 n) N` points in a quarter turn. The
least gap sums strictly decrease from two points to `N` points. Every chain costs at least the gap
sum of all `N` points, and some chain attains it exactly when `N ≤ 2 n`. -/
theorem minimal_chained_sum (D : Finset (AddCircle π)) (hne : D.Nonempty)
    (hD : ∀ x ∈ D, x + ((π / 2 : ℝ) : AddCircle π) ∈ D) :
    (∀ k ≤ (quarterPoints D).card, IsLeast (gapSums D k) (leastGapSum D k)) ∧
    (∀ n, 0 < n → IsLeast {c | ∃ x, IsChain D n x ∧ chainedSum n x = c}
      (leastGapSum D (min (2 * n) (quarterPoints D).card))) ∧
    StrictAntiOn (leastGapSum D) (Set.Icc 2 (quarterPoints D).card) ∧
    ∀ n, 0 < n →
      (∀ x, IsChain D n x → leastGapSum D (quarterPoints D).card ≤ chainedSum n x) ∧
      ((∃ x, IsChain D n x ∧ chainedSum n x = leastGapSum D (quarterPoints D).card) ↔
        (quarterPoints D).card ≤ 2 * n) := by
  have hN : 0 < (quarterPoints D).card := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨T, hT, h0, -⟩ := exists_gapSum_le hD (n := 1) one_pos
      (x := fun i => if i = 2 then z + ((π / 2 : ℝ) : AddCircle π) else z)
      ⟨fun i hi => by simp [show i ≠ 2 by omega, hz], by simp⟩
    exact h0.trans_le (card_le_card hT)
  have main (n : ℕ) (hn : 0 < n) : IsLeast {c | ∃ x, IsChain D n x ∧ chainedSum n x = c}
      (leastGapSum D (min (2 * n) (quarterPoints D).card)) := by
    constructor
    · obtain ⟨T, ⟨hT, hk⟩, e⟩ := (isLeast_leastGapSum D (min_le_right (2 * n) _)).1
      rw [← e]
      exact exists_chain hD hT (by omega) (by omega)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨T, hT, h0, h2, hle⟩ := exists_gapSum_le hD hn hx
      have hc := card_le_card hT
      exact (leastGapSum_antitone D h0 (le_min h2 hc) (min_le_right _ _)).trans
        (((isLeast_leastGapSum D hc).2 ⟨T, ⟨hT, rfl⟩, rfl⟩).trans hle)
  refine ⟨fun k hk => isLeast_leastGapSum D hk, main, leastGapSum_strictAnti D, fun n hn => ?_⟩
  have low (x : ℕ → AddCircle π) (hx : IsChain D n x) :=
    (main n hn).2 ⟨x, hx, rfl⟩
  refine ⟨fun x hx => (leastGapSum_antitone D (by omega) (min_le_right _ _) le_rfl).trans
    (low x hx), ?_, fun h => ?_⟩
  · rintro ⟨x, hx, e⟩
    by_contra h
    have h1 := low x hx
    rw [e, min_eq_left (by omega)] at h1
    exact absurd h1 (not_le.2 (leastGapSum_strictAnti D ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩
      (by omega)))
  · simpa [min_eq_right h] using (main n hn).1

end D5.S3.Quantum.Contextuality.ChainedDirectionMinimum
