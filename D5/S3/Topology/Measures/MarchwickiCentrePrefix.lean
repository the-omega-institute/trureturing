/- GID: D5/S3/Topology/Measures/MarchwickiCentrePrefix
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/MarchwickiCentrePrefix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact finite-prefix gap criterion for centre intervals in indexed achievement sums. -/

module

import all D5.S3.Topology.Measures.MarchwickiOddCentre.DigitSeries
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-! Omega original.

The third clause of Marchwicki's Question 4.8 (arXiv:2612.25562v1)
has an exact criterion using distinct finite prefix values and a uniform
positive margin at all depths. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Topology.Measures.MarchwickiCentrePrefix

open MarchwickiOddCentre

noncomputable section

/-- The actual p-fold indexed sum of convergent subseries of a. -/
public def indexedSum (a : ℕ → ℝ) (p : ℕ) : Set ℝ :=
  {x | ∃ f : Fin p → ℝ, (∀ i, ∃ A : Set ℕ, HasSum (fun j : A => a j.val) (f i)) ∧
    ∑ i, f i = x}

/-- All distinct weighted prefix values of length n, including the empty prefix. -/
public def prefixValues (a : ℕ → ℝ) (p n : ℕ) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun d : Fin n → Fin (p + 1) => ∑ i, (d i : ℕ) * a i)

/-- The mass of the remaining terms for a normalized series. -/
public def remaining (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 - ∑ i ∈ Finset.range n, a i

/-- The union of closed intervals of common length r starting at values in s. -/
public def intervalCover (s : Finset ℝ) (r : ℝ) : Set ℝ :=
  {x | ∃ u ∈ s, x ∈ Icc u (u + r)}

/-- Consecutiveness refers to distinct ordered values, independent of their digit representations. -/
public def Consecutive (s : Finset ℝ) (u v : ℝ) : Prop :=
  u ∈ s ∧ v ∈ s ∧ u < v ∧ ∀ w ∈ s, ¬ (u < w ∧ w < v)

private lemma remaining_eq {a : ℕ → ℝ} (ha : HasSum a 1) (n : ℕ) :
    remaining a n = ∑' j : ℕ, a (j + n) := by
  have h := ha.summable.sum_add_tsum_nat_add n
  rw [ha.tsum_eq] at h
  unfold remaining
  linarith

private lemma prefix_extrema (a : ℕ → ℝ) (p n : ℕ) :
    0 ∈ prefixValues a p n ∧
      (p : ℝ) * (∑ i ∈ Finset.range n, a i) ∈ prefixValues a p n := by
  classical
  unfold prefixValues
  constructor
  · exact Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, by simp⟩
  · refine Finset.mem_image.mpr ⟨fun _ => ⟨p, Nat.lt_succ_self p⟩, Finset.mem_univ _, ?_⟩
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]

private lemma prefix_mem_sum {a : ℕ → ℝ} (ha : Summable a) (hp : ∀ i, 0 ≤ a i)
    {p n : ℕ} {u : ℝ} (hu : u ∈ prefixValues a p n) :
    u ∈ minkowski p (achievement a) := by
  classical
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hu
  let c (i : ℕ) : Fin (p + 1) := if h : i < n then d ⟨i, h⟩ else 0
  apply (mem_minkowski_iff ha hp).mpr
  refine ⟨c, (countTerm_summable ha hp c).hasSum_iff.mpr ?_⟩
  rw [tsum_eq_sum (s := Finset.range n)]
  · rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [countTerm, c, i.isLt]
  · intro i hi
    simp [countTerm, c, show ¬ i < n from fun h => hi (Finset.mem_range.mpr h)]

private lemma minkowski_compact {a : ℕ → ℝ} (ha : Summable a) (hp : ∀ i, 0 ≤ a i)
    (p : ℕ) : IsCompact (minkowski p (achievement a)) := by
  have he : minkowski p (achievement a) =
      range (fun c : ℕ → Fin (p + 1) => ∑' i, countTerm a c i) := by
    ext x
    rw [mem_minkowski_iff ha hp]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.tsum_eq⟩, fun ⟨c, hc⟩ =>
      ⟨c, hc ▸ (countTerm_summable ha hp c).hasSum⟩⟩
  rw [he]
  apply isCompact_range
  refine continuous_tsum (fun i => ?_) (ha.mul_left (p : ℝ)) (fun i c => ?_)
  · exact ((continuous_of_discreteTopology (f := fun d : Fin (p + 1) => (d.val : ℝ))).comp
      (continuous_apply i)).mul continuous_const
  · rw [countTerm, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp i))]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (c i).isLt) (hp i)

/-- The actual indexed sum is exactly the intersection of every finite-prefix cover. -/
public theorem minkowski_eq_iInter_prefixCover {a : ℕ → ℝ} (ha : HasSum a 1)
    (hp : ∀ i, 0 ≤ a i) (p : ℕ) :
    indexedSum a p =
      ⋂ n : ℕ, intervalCover (prefixValues a p n) ((p : ℝ) * remaining a n) := by
  change minkowski p (achievement a) = _
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (mem_minkowski_iff ha.summable hp).mp hx
    apply mem_iInter.mpr
    intro n
    let u : ℝ := ∑ i : Fin n, (c i : ℕ) * a i
    refine ⟨u, Finset.mem_image.mpr ⟨fun i => c i, Finset.mem_univ _, rfl⟩, ?_⟩
    have hsplit : u + (∑' j, countTerm a c (j + n)) = x := by
      change (∑ i : Fin n, countTerm a c i) + _ = _
      rw [Fin.sum_univ_eq_sum_range, hc.summable.sum_add_tsum_nat_add, hc.tsum_eq]
    have hnonneg : 0 ≤ (∑' j, countTerm a c (j + n)) :=
      tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) (hp _)
    have hle : (∑' j, countTerm a c (j + n)) ≤ (p : ℝ) * remaining a n := by
      rw [remaining_eq ha, ← tsum_mul_left]
      exact Summable.tsum_le_tsum
        (fun j => mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.le_of_lt_succ (c (j + n)).isLt) (hp _))
        ((summable_nat_add_iff n).mpr hc.summable)
        (((summable_nat_add_iff n).mpr ha.summable).mul_left _)
    exact ⟨by linarith, by linarith⟩
  · intro hx
    choose u hu hxu using fun n => mem_iInter.mp hx n
    have hr : Tendsto (fun n => (p : ℝ) * remaining a n) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ha.tendsto_sum_nat
      simpa [remaining] using (tendsto_const_nhds (x := (p : ℝ))).mul h
    have ht : Tendsto u atTop (𝓝 x) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le
        (show Tendsto (fun n => x - (p : ℝ) * remaining a n) atTop (𝓝 x) by
          simpa using tendsto_const_nhds.sub hr) tendsto_const_nhds
      · intro n
        linarith [(hxu n).2]
      · exact fun n => (hxu n).1
    exact (minkowski_compact ha.summable hp p).isClosed.mem_of_tendsto ht
      (Eventually.of_forall fun n => prefix_mem_sum ha.summable hp (hu n))

/-- A nondegenerate closed interval inside the endpoint hull is covered exactly
when every long consecutive gap misses it. -/
public theorem finite_gap_iff (s : Finset ℝ) {r b l h : ℝ}
    (hr : 0 ≤ r) (hzero : 0 ∈ s) (hb : b ∈ s)
    (hl : 0 ≤ l) (hlh : l < h) (hh : h ≤ b + r) :
    Icc l h ⊆ intervalCover s r ↔
      ∀ u v, Consecutive s u v → r < v - u → l < v → h ≤ u + r := by
  classical
  constructor
  · intro hcover u v huv hgap hv
    by_contra! hleft
    have hm : max l (u + r) < min h v := by
      exact max_lt (lt_min hlh hv) (lt_min hleft (by linarith))
    let x := (max l (u + r) + min h v) / 2
    have hx₁ : max l (u + r) < x := by dsimp [x]; linarith
    have hx₂ : x < min h v := by dsimp [x]; linarith
    obtain ⟨w, hw, hwx⟩ := hcover (show x ∈ Icc l h from
      ⟨(le_max_left _ _).trans hx₁.le, hx₂.le.trans (min_le_left _ _)⟩)
    have huw : u < w := by
      have := (le_max_right l (u + r)).trans_lt hx₁
      linarith [hwx.2]
    have hwv : w < v := hwx.1.trans_lt (hx₂.trans_le (min_le_right _ _))
    exact huv.2.2.2 w hw ⟨huw, hwv⟩
  · intro hgap x hx
    by_contra hnc
    let left := s.filter (fun z => z ≤ x)
    have hleft : left.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨hzero, hl.trans hx.1⟩⟩
    let u := left.max' hleft
    have hu := Finset.mem_filter.mp (left.max'_mem hleft)
    have hux : u + r < x := by
      by_contra! h
      exact hnc ⟨u, hu.1, hu.2, h⟩
    let right := s.filter (fun z => x < z)
    have hright : right.Nonempty := by
      refine ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩⟩
      by_contra! hbx
      exact hnc ⟨b, hb, hbx, hx.2.trans hh⟩
    let v := right.min' hright
    have hv := Finset.mem_filter.mp (right.min'_mem hright)
    have huv : Consecutive s u v := by
      refine ⟨hu.1, hv.1, (le_add_of_nonneg_right hr).trans_lt (hux.trans hv.2), ?_⟩
      intro w hw hwuv
      by_cases hwx : w ≤ x
      · exact (not_lt_of_ge (left.le_max' w (Finset.mem_filter.mpr ⟨hw, hwx⟩))) hwuv.1
      · exact (not_lt_of_ge (right.min'_le w (Finset.mem_filter.mpr ⟨hw, lt_of_not_ge hwx⟩))) hwuv.2
    have h := hgap u v huv (by linarith [hv.2]) (hx.1.trans_lt hv.2)
    linarith [hx.2]

private lemma prefix_reflect {a : ℕ → ℝ} {p n : ℕ} {u : ℝ}
    (hu : u ∈ prefixValues a p n) :
    (p : ℝ) * (∑ i ∈ Finset.range n, a i) - u ∈ prefixValues a p n := by
  classical
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hu
  let e (i : Fin n) : Fin (p + 1) := ⟨p - (d i).val, by omega⟩
  refine Finset.mem_image.mpr ⟨e, Finset.mem_univ _, ?_⟩
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (d i).val ≤ p := Nat.le_of_lt_succ (d i).isLt
  simp only [e, Nat.cast_sub hi]
  ring

/-- A fixed positive radius is valid precisely when the same margin
clears every right-hand consecutive gap at every depth. -/
public theorem centre_interval_iff {a : ℕ → ℝ} (ha : HasSum a 1)
    (hp : ∀ i, 0 ≤ a i) (p : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδp : δ ≤ (p : ℝ) / 2) :
    Icc ((p : ℝ) / 2 - δ) ((p : ℝ) / 2 + δ) ⊆ indexedSum a p ↔
      ∀ (n : ℕ) (u v : ℝ), Consecutive (prefixValues a p n) u v →
        (p : ℝ) * remaining a n < v - u → (p : ℝ) / 2 < v →
        (p : ℝ) / 2 + δ ≤ u + (p : ℝ) * remaining a n := by
  rw [minkowski_eq_iInter_prefixCover ha hp]
  let h : ℝ := (p : ℝ) / 2
  have hnonneg : 0 ≤ h := by dsimp [h]; positivity
  have hfinite (n : ℕ) :
      Icc h (h + δ) ⊆ intervalCover (prefixValues a p n) ((p : ℝ) * remaining a n) ↔
      ∀ u v, Consecutive (prefixValues a p n) u v →
        (p : ℝ) * remaining a n < v - u → h < v →
        h + δ ≤ u + (p : ℝ) * remaining a n := by
    have hr : 0 ≤ (p : ℝ) * remaining a n := by
      rw [remaining_eq ha]
      exact mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun j => hp _)
    have he := prefix_extrema a p n
    apply finite_gap_iff _ hr he.1 he.2 hnonneg (by linarith)
    dsimp [h, remaining]
    linarith only [hδp, show (p : ℝ) * (∑ i ∈ Finset.range n, a i) +
      (p : ℝ) * (1 - ∑ i ∈ Finset.range n, a i) = p by ring]
  constructor
  · intro hc n
    apply (hfinite n).mp
    intro x hx
    exact mem_iInter.mp (hc ⟨by dsimp [h] at hx; linarith [hx.1], hx.2⟩) n
  · intro hg x hx
    apply mem_iInter.mpr
    intro n
    have hc := (hfinite n).mpr (hg n)
    by_cases hcx : h ≤ x
    · exact hc ⟨hcx, hx.2⟩
    · have hx' : (p : ℝ) - x ∈ Icc h (h + δ) := by
        dsimp [h] at *
        exact ⟨by linarith, by linarith [hx.1]⟩
      obtain ⟨u, hu, huv⟩ := hc hx'
      refine ⟨_, prefix_reflect hu, ?_⟩
      dsimp [remaining] at *
      have he : (p : ℝ) * (∑ i ∈ Finset.range n, a i) +
          (p : ℝ) * (1 - ∑ i ∈ Finset.range n, a i) = p := by ring
      exact ⟨by linarith [huv.2], by linarith [huv.1]⟩

/-- Exact classification of positive powers having a centre interval. -/
public theorem centre_interior_iff {a : ℕ → ℝ} (ha : HasSum a 1)
    (hp : ∀ i, 0 ≤ a i) {p : ℕ} (hp' : 0 < p) :
    (p : ℝ) / 2 ∈ interior (indexedSum a p) ↔
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ (p : ℝ) / 2 ∧
        ∀ (n : ℕ) (u v : ℝ), Consecutive (prefixValues a p n) u v →
          (p : ℝ) * remaining a n < v - u → (p : ℝ) / 2 < v →
          (p : ℝ) / 2 + δ ≤ u + (p : ℝ) * remaining a n := by
  let h : ℝ := (p : ℝ) / 2
  have hh : 0 < h := by dsimp [h]; positivity
  constructor
  · intro hc
    obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hc)
    change l < h at hl
    change h < r at hr
    let δ := min h (min ((h - l) / 2) ((r - h) / 2))
    have hδ : 0 < δ := lt_min hh (lt_min (by linarith) (by linarith))
    have hδh : δ ≤ h := min_le_left _ _
    refine ⟨δ, hδ, hδh, (centre_interval_iff ha hp p hδ hδh).mp ?_⟩
    intro x hx
    change x ∈ Icc (h - δ) (h + δ) at hx
    apply hsub
    have hδl : δ ≤ (h - l) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδr : δ ≤ (r - h) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro ⟨δ, hδ, hδh, hg⟩
    have hc := (centre_interval_iff ha hp p hδ hδh).mpr hg
    apply interior_mono hc
    rw [interior_Icc]
    exact ⟨by linarith, by linarith⟩


private lemma indexedSum_add_mem {a : ℕ → ℝ} (ha : Summable a)
    (hp : ∀ i, 0 ≤ a i) {p q : ℕ} {x y : ℝ}
    (hx : x ∈ indexedSum a p) (hy : y ∈ indexedSum a q) :
    x + y ∈ indexedSum a (p + q) := by
  change x ∈ minkowski p (achievement a) at hx
  change y ∈ minkowski q (achievement a) at hy
  change x + y ∈ minkowski (p + q) (achievement a)
  obtain ⟨c, hc⟩ := (mem_minkowski_iff ha hp).mp hx
  obtain ⟨d, hd⟩ := (mem_minkowski_iff ha hp).mp hy
  let e (i : ℕ) : Fin (p + q + 1) := ⟨(c i).val + (d i).val, by
    have h₁ := (c i).isLt
    have h₂ := (d i).isLt
    omega⟩
  refine (mem_minkowski_iff ha hp).mpr ⟨e, ?_⟩
  convert hc.add hd using 1
  funext i
  simp [countTerm, e, Nat.cast_add, add_mul]

private lemma indexedSum_scale_mem {a : ℕ → ℝ} (ha : Summable a)
    (hp : ∀ i, 0 ≤ a i) {p : ℕ} (k : ℕ) {x : ℝ}
    (hx : x ∈ indexedSum a p) : (k : ℝ) * x ∈ indexedSum a (k * p) := by
  change x ∈ minkowski p (achievement a) at hx
  change (k : ℝ) * x ∈ minkowski (k * p) (achievement a)
  obtain ⟨c, hc⟩ := (mem_minkowski_iff ha hp).mp hx
  let d (i : ℕ) : Fin (k * p + 1) :=
    ⟨k * (c i).val, Nat.lt_succ_of_le (Nat.mul_le_mul_left k (Nat.le_of_lt_succ (c i).isLt))⟩
  refine (mem_minkowski_iff ha hp).mpr ⟨d, ?_⟩
  convert hc.mul_left (k : ℝ) using 1
  funext i
  simp [countTerm, d, Nat.cast_mul, mul_assoc]

/-- Successful positive powers are either absent or form two nonempty parity tails. -/
public theorem centre_powers_empty_or_parity_tails {a : ℕ → ℝ} (ha : HasSum a 1)
    (hp : ∀ i, 0 ≤ a i) :
    (∀ p : ℕ, 0 < p → (p : ℝ) / 2 ∉ interior (indexedSum a p)) ∨
      ∃ e o : ℕ, 0 < e ∧ e % 2 = 0 ∧ 0 < o ∧ o % 2 = 1 ∧
        ∀ p : ℕ, 0 < p →
          ((p : ℝ) / 2 ∈ interior (indexedSum a p) ↔
            (p % 2 = 0 ∧ e ≤ p) ∨ (p % 2 = 1 ∧ o ≤ p)) := by
  classical
  let Good (p : ℕ) : Prop := 0 < p ∧ (p : ℝ) / 2 ∈ interior (indexedSum a p)
  have closed_interval {p : ℕ} (hgood : Good p) :
      ∃ δ : ℝ, 0 < δ ∧ Icc ((p : ℝ) / 2 - δ) ((p : ℝ) / 2 + δ) ⊆ indexedSum a p := by
    obtain ⟨δ, hδ, hb, hg⟩ := (centre_interior_iff ha hp hgood.1).mp hgood.2
    exact ⟨δ, hδ, (centre_interval_iff ha hp p hδ hb).mpr hg⟩
  have good_of_interval {p : ℕ} {δ : ℝ} (hpos : 0 < p) (hδ : 0 < δ)
      (hc : Icc ((p : ℝ) / 2 - δ) ((p : ℝ) / 2 + δ) ⊆ indexedSum a p) :
      Good p := by
    refine ⟨hpos, interior_mono hc ?_⟩
    rw [interior_Icc]
    exact ⟨by linarith, by linarith⟩
  have hone : (1 : ℝ) ∈ indexedSum a 2 := by
    change (1 : ℝ) ∈ minkowski 2 (achievement a)
    refine (mem_minkowski_iff ha.summable hp).mpr ⟨fun _ => 1, ?_⟩
    convert ha using 1
    funext i
    norm_num [countTerm]
  have hzero : (0 : ℝ) ∈ indexedSum a 1 :=
    prefix_mem_sum ha.summable hp (prefix_extrema a 1 0).1
  have step (p : ℕ) (hg : Good p) : Good (p + 2) := by
    obtain ⟨δ, hδ, hc⟩ := closed_interval hg
    apply good_of_interval (by omega) hδ
    intro x hx
    have hx' : x - 1 ∈ Icc ((p : ℝ) / 2 - δ) ((p : ℝ) / 2 + δ) := by
      rw [mem_Icc] at hx ⊢
      push_cast at hx
      constructor <;> linarith
    simpa using indexedSum_add_mem ha.summable hp (hc hx') hone
  have advance (p k : ℕ) (hg : Good p) : Good (p + 2 * k) := by
    induction k with
    | zero => simpa using hg
    | succ k ih =>
      convert step (p + 2 * k) ih using 1
  by_cases hex : ∃ p, Good p
  · right
    obtain ⟨p, hg⟩ := hex
    obtain ⟨δ, hδ, hc⟩ := closed_interval hg
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have hkδ : 1 < (k : ℝ) * δ := by
      have := (div_lt_iff₀ hδ).mp hk
      linarith
    let m : ℕ := 2 * k
    have hm : 0 < (m : ℝ) := by
      dsimp [m]
      push_cast
      have hkpos : 0 < (k : ℝ) := by nlinarith [show 0 ≤ (k : ℝ) by positivity]
      positivity
    have hwide : 1 / 2 < (m : ℝ) * δ := by
      dsimp [m]
      push_cast
      linarith
    let q := m * p
    have hq : 0 < q := Nat.mul_pos (by exact_mod_cast hm) hg.1
    have hqeven : q % 2 = 0 := by
      dsimp [q, m]
      rw [Nat.mul_assoc]
      omega
    have hscaled : Icc ((q : ℝ) / 2 - (m : ℝ) * δ) ((q : ℝ) / 2 + (m : ℝ) * δ) ⊆
        indexedSum a q := by
      intro x hx
      have hy : x / (m : ℝ) ∈ Icc ((p : ℝ) / 2 - δ) ((p : ℝ) / 2 + δ) := by
        rw [mem_Icc] at hx ⊢
        rw [le_div_iff₀ hm, div_le_iff₀ hm]
        dsimp [q] at hx
        push_cast at hx
        constructor <;> nlinarith [hx.1, hx.2]
      have hmem := indexedSum_scale_mem ha.summable hp m (hc hy)
      rwa [mul_div_cancel₀ _ hm.ne'] at hmem
    have hqgood : Good q := good_of_interval hq (by linarith) hscaled
    have hoddgood : Good (q + 1) := by
      apply good_of_interval (by omega) (show 0 < (m : ℝ) * δ - 1 / 2 by linarith)
      intro x hx
      have hx' : x ∈ Icc ((q : ℝ) / 2 - (m : ℝ) * δ) ((q : ℝ) / 2 + (m : ℝ) * δ) := by
        rw [mem_Icc] at hx ⊢
        push_cast at hx
        constructor <;> linarith
      simpa using indexedSum_add_mem ha.summable hp (hscaled hx') hzero
    have heven : ∃ e, Good e ∧ e % 2 = 0 := ⟨q, hqgood, hqeven⟩
    have hodd : ∃ o, Good o ∧ o % 2 = 1 := ⟨q + 1, hoddgood, by omega⟩
    let e := Nat.find heven
    let o := Nat.find hodd
    have he := Nat.find_spec heven
    have ho := Nat.find_spec hodd
    refine ⟨e, o, he.1.1, he.2, ho.1.1, ho.2, ?_⟩
    intro j hj
    constructor
    · intro hjgood
      by_cases hjEven : j % 2 = 0
      · exact Or.inl ⟨hjEven, Nat.find_min' heven ⟨⟨hj, hjgood⟩, hjEven⟩⟩
      · have hjOdd : j % 2 = 1 := by omega
        exact Or.inr ⟨hjOdd, Nat.find_min' hodd ⟨⟨hj, hjgood⟩, hjOdd⟩⟩
    · intro hjtail
      rcases hjtail with ⟨hjpar, hjle⟩ | ⟨hjpar, hjle⟩
      · have h : j = e + 2 * ((j - e) / 2) := by omega
        rw [h]
        exact (advance e ((j - e) / 2) he.1).2
      · have h : j = o + 2 * ((j - o) / 2) := by omega
        rw [h]
        exact (advance o ((j - o) / 2) ho.1).2
  · left
    exact fun p hp hgood => hex ⟨p, hp, hgood⟩

end
end D5.S3.Topology.Measures.MarchwickiCentrePrefix
