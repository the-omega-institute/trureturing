/- GID: D5/S3/Geometry/AngularReadouts/ThresholdedPolarization
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThresholdedPolarization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp threshold for recovering a real unit vector from clipped axes and signed pairs. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.AngularReadouts.ThresholdedPolarization

open scoped BigOperators

/-- The positive part of an intensity above a common threshold. -/
def clip (t intensity : ℝ) : ℝ := max 0 (intensity - t)

/-- Coordinate unit sphere, using the sum of squares. -/
def UnitVector {n : ℕ} (x : Fin n → ℝ) : Prop := ∑ i, x i ^ 2 = 1

/-- Agreement on all axis readings and both labeled pair readings.
The distinct indices may be listed in either order, since both pair intensities are symmetric. -/
def SameReadout {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : Prop :=
  (∀ i, clip t (x i ^ 2) = clip t (y i ^ 2)) ∧
  ∀ i j, i ≠ j →
    clip t ((x i + x j) ^ 2 / 2) = clip t ((y i + y j) ^ 2 / 2) ∧
    clip t ((x i - x j) ^ 2 / 2) = clip t ((y i - y j) ^ 2 / 2)

/-- All unit vectors with the same observations agree up to an overall sign. -/
def Recovers (n : ℕ) (t : ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, UnitVector x → UnitVector y → SameReadout t x y → x = y ∨ x = -y

private theorem clip_eq_zero_iff {t s : ℝ} : clip t s = 0 ↔ s ≤ t := by
  unfold clip
  constructor
  · intro h
    have := le_max_right 0 (s - t)
    linarith
  · intro h
    exact max_eq_left (sub_nonpos.mpr h)

private theorem visible {t s r : ℝ} (h : t < s) (hr : clip t s = clip t r) : s = r := by
  have hs : 0 < clip t s := by
    unfold clip
    exact (sub_pos.mpr h).trans_le (le_max_right _ _)
  have ht : t < r := by
    by_contra! hle
    rw [hr, clip_eq_zero_iff.mpr hle] at hs
    exact (lt_irrefl _ hs)
  unfold clip at hr
  rw [max_eq_right (sub_nonneg.mpr h.le), max_eq_right (sub_nonneg.mpr ht.le)] at hr
  linarith

private theorem clip_strict {t s r : ℝ} (hs : t < s) (hr : r < s) :
    clip t r < clip t s := by
  unfold clip
  rw [max_eq_right (sub_nonneg.mpr hs.le), max_lt_iff]
  constructor <;> linarith

private theorem recover_pos {t a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hv : 2 * t < (a + b)^2)
    (hp : clip t ((a + b)^2 / 2) = clip t ((a + c)^2 / 2))
    (hm : clip t ((a - b)^2 / 2) = clip t ((a - c)^2 / 2)) : b = c := by
  have hprod : 0 < a * b := mul_pos ha hb
  have hlt : clip t ((a - b)^2 / 2) < clip t ((a + b)^2 / 2) :=
    clip_strict (by linarith) (by nlinarith)
  rw [hp, hm] at hlt
  have hc : 0 < c := by
    by_contra! hn
    have hac : a * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hn
    have hh : (a + c)^2 / 2 - t ≤ (a - c)^2 / 2 - t := by nlinarith
    exact (not_le_of_gt hlt) (max_le_max le_rfl hh)
  have hsq := visible (by linarith : t < (a + b)^2 / 2) hp
  have hfac : (b - c) * (2 * a + b + c) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with he | he
  · linarith
  · linarith

private theorem recover_nonzero {t a b c : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    (hv : 2 * t < (a + |b|)^2)
    (hp : clip t ((a + b)^2 / 2) = clip t ((a + c)^2 / 2))
    (hm : clip t ((a - b)^2 / 2) = clip t ((a - c)^2 / 2)) : b = c := by
  rcases lt_or_gt_of_ne hb with hn | hn
  · rw [abs_of_neg hn] at hv
    have h := recover_pos ha (neg_pos.mpr hn) hv
      (by simpa only [sub_eq_add_neg] using hm)
      (by simpa only [sub_neg_eq_add] using hp)
    exact neg_inj.mp h
  · rw [abs_of_pos hn] at hv
    exact recover_pos ha hn hv hp hm

private theorem unit_neg {n : ℕ} {x : Fin n → ℝ} (hx : UnitVector x) : UnitVector (-x) := by
  simpa only [UnitVector, Pi.neg_apply, neg_sq] using hx

private theorem readout_neg {n : ℕ} {t : ℝ} {x y : Fin n → ℝ} (h : SameReadout t x y) :
    SameReadout t (-x) y := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · simpa only [Pi.neg_apply, neg_sq] using h₁ j
  · have hp : (-x i + -x j)^2 = (x i + x j)^2 := by ring
    have hm : (-x i - -x j)^2 = (x i - x j)^2 := by ring
    simpa only [Pi.neg_apply, hp, hm] using h₂ i j hij

private theorem readout_flip {n : ℕ} {t : ℝ} {x y : Fin n → ℝ} (h : SameReadout t x y) :
    SameReadout t y x :=
  ⟨fun j => (h.1 j).symm, fun i j hij => ⟨(h.2 i j hij).1.symm, (h.2 i j hij).2.symm⟩⟩

private theorem sum_sq_le {n : ℕ} {x : Fin n → ℝ} (s : Finset (Fin n)) {p : ℝ}
    (hp : ∀ j ∈ s, x j ^ 2 ≤ p) : ∑ j ∈ s, x j ^ 2 ≤ (s.card : ℝ) * p := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum hp : ∑ j ∈ s, x j ^ 2 ≤ ∑ _j ∈ s, p)

/-- At a positive maximal coordinate, every nonzero partner has a strictly visible label. -/
theorem anchor_visible {n : ℕ} {t : ℝ} {x : Fin n → ℝ} {i j : Fin n}
    (hn : 2 ≤ n) (ht : 2 * ((n : ℝ) - 1) * t ≤ 1)
    (hx : UnitVector x) (ha : 0 < x i) (hi : ∀ l, x l ^ 2 ≤ x i ^ 2)
    (hj : x j ≠ 0) : 2 * t < (x i + |x j|) ^ 2 := by
  have hnℝ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 1 ≤ (n : ℝ) - 1 := by linarith
  have hcard : ((Finset.univ.erase j).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hle := sum_sq_le (Finset.univ.erase j) (fun l _ => hi l)
  rw [hcard] at hle
  have hu := Finset.sum_erase_add Finset.univ (fun l => x l ^ 2) (Finset.mem_univ j)
  change ∑ l, x l ^ 2 = 1 at hx
  rw [hx] at hu
  have hb := abs_pos.mpr hj
  have hP := mul_pos ha hb
  have hlt : x i ^ 2 + |x j| ^ 2 < (x i + |x j|) ^ 2 := by nlinarith
  have hmul := mul_lt_mul_of_pos_left hlt (by linarith : 0 < (n : ℝ) - 1)
  have hsq := mul_nonneg (sub_nonneg.mpr hN) (sq_nonneg |x j|)
  have ht' : 2 * ((n : ℝ) - 1) * t < ((n : ℝ) - 1) * (x i + |x j|)^2 := by
    rw [sq_abs] at hsq hmul
    nlinarith
  by_contra! h
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ (n : ℝ) - 1)
  nlinarith

private theorem anchored {n : ℕ} {t : ℝ} (hn : 2 ≤ n)
    (ht : 2 * ((n : ℝ) - 1) * t ≤ 1) {x y : Fin n → ℝ}
    (hx : UnitVector x) (hy : UnitVector y) (h : SameReadout t x y) {i : Fin n}
    (ha : 0 < x i) (hi : x i = y i) (hmx : ∀ j, x j^2 ≤ x i^2)
    (hmy : ∀ j, y j^2 ≤ y i^2) : x = y := by
  funext j
  by_cases hij : i = j
  · simpa only [← hij] using hi
  have hp := (h.2 i j hij).1
  have hm := (h.2 i j hij).2
  rw [← hi] at hp hm
  by_cases hzero : x j = 0
  · by_cases hz : y j = 0
    · rw [hzero, hz]
    · exact (recover_nonzero (hi ▸ ha) hz (anchor_visible hn ht hy (hi ▸ ha) hmy hz)
        (hi ▸ hp.symm) (hi ▸ hm.symm)).symm
  · exact recover_nonzero ha hzero (anchor_visible hn ht hx ha hmx hzero) hp hm

/-- Under the threshold bound, the axis data identify a common nonzero maximal coordinate in magnitude. -/
theorem axis_center {n : ℕ} {t : ℝ} (hn : 2 ≤ n)
    (ht : 2 * ((n : ℝ) - 1) * t ≤ 1) {x y : Fin n → ℝ}
    (hx : UnitVector x) (hy : UnitVector y) (h : ∀ j, clip t (x j^2) = clip t (y j^2)) :
    ∃ i, 0 < x i^2 ∧ x i^2 = y i^2 ∧
      (∀ j, x j^2 ≤ x i^2) ∧ (∀ j, y j^2 ≤ y i^2) := by
  have hnℝ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨i, _, hxi⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin n => x j ^ 2) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hm : ∀ j, x j^2 ≤ x i^2 := fun j => hxi j (Finset.mem_univ j)
  have hs := sum_sq_le Finset.univ (fun j _ => hm j)
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  change ∑ j, x j^2 = 1 at hx
  rw [hx] at hs
  have hpos : 0 < x i^2 := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hle
    linarith
  by_cases hv : t < x i^2
  · have he := visible hv (h i)
    refine ⟨i, hpos, he, hm, fun j => ?_⟩
    by_contra! hlt
    have h' := clip_strict ((he ▸ hv).trans hlt) hlt
    rw [← he, ← h j] at h'
    exact (not_le_of_gt h') (max_le_max le_rfl (sub_le_sub_right (hm j) _))
  · have hxt : ∀ j, x j^2 ≤ t := fun j => (hm j).trans (not_lt.mp hv)
    have hyt : ∀ j, y j^2 ≤ t := fun j =>
      clip_eq_zero_iff.mp ((h j).symm.trans (clip_eq_zero_iff.mpr (hxt j)))
    have ht₀ : 0 ≤ t := (sq_nonneg _).trans (hxt i)
    have hcap : (n : ℝ) * t ≤ 1 := by
      have := mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) ht₀
      nlinarith
    have hall (z : Fin n → ℝ) (hz : UnitVector z) (hzt : ∀ j, z j^2 ≤ t) (j : Fin n) :
        z j^2 = t := by
      apply le_antisymm (hzt j)
      by_contra! hlt
      have hsum : ∑ l, z l^2 < ∑ _l : Fin n, t :=
        Finset.sum_lt_sum (fun l _ => hzt l) ⟨j, Finset.mem_univ j, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      exact (not_lt_of_ge hcap) (hz ▸ hsum)
    refine ⟨i, hpos, (hall _ hx hxt i).trans (hall _ hy hyt i).symm, hm, fun j => ?_⟩
    rw [hall _ hy hyt j, hall _ hy hyt i]

private theorem center {n : ℕ} {t : ℝ} (hn : 2 ≤ n)
    (ht : 2 * ((n : ℝ) - 1) * t ≤ 1) {x y : Fin n → ℝ}
    (hx : UnitVector x) (hy : UnitVector y) (h : SameReadout t x y) :
    ∃ i, 0 < x i^2 ∧ x i^2 = y i^2 ∧
      (∀ j, x j^2 ≤ x i^2) ∧ (∀ j, y j^2 ≤ y i^2) :=
  axis_center hn ht hx hy h.1

private theorem recover_below {n : ℕ} {t : ℝ} (hn : 2 ≤ n)
    (ht : 2 * ((n : ℝ) - 1) * t ≤ 1) : Recovers n t := by
  intro x y hx hy h
  obtain ⟨i, hpos, he, hmx, hmy⟩ := center hn ht hx hy h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hi | hi
  · rcases lt_or_gt_of_ne (by intro hz; simp [hz] at hpos : x i ≠ 0) with hneg | hpos'
    · have e := anchored hn ht (unit_neg hx) (unit_neg hy)
        (readout_flip (readout_neg (readout_flip (readout_neg h))))
        (by simpa only [Pi.neg_apply] using neg_pos.mpr hneg)
        (by simp only [Pi.neg_apply, hi])
        (by simpa only [Pi.neg_apply, neg_sq] using hmx)
        (by simpa only [Pi.neg_apply, neg_sq] using hmy)
      exact Or.inl (neg_inj.mp e)
    · exact Or.inl (anchored hn ht hx hy h hpos' hi hmx hmy)
  · rcases lt_or_gt_of_ne (by intro hz; simp [hz] at hpos : x i ≠ 0) with hneg | hpos'
    · have e := anchored hn ht (unit_neg hx) hy (readout_neg h)
        (by simpa only [Pi.neg_apply] using neg_pos.mpr hneg)
        (by simp only [Pi.neg_apply, hi, neg_neg])
        (by simpa only [Pi.neg_apply, neg_sq] using hmx) hmy
      exact Or.inr (neg_eq_iff_eq_neg.mp e)
    · exact Or.inr (anchored hn ht hx (unit_neg hy) (readout_flip (readout_neg (readout_flip h)))
        hpos' hi hmx (by simpa only [Pi.neg_apply, neg_sq] using hmy))

private theorem collision_above {n : ℕ} {t : ℝ} (hn : 2 ≤ n)
    (ht : 1 < 2 * ((n : ℝ) - 1) * t) : ¬ Recovers n t := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht₀ : 0 ≤ t := by
    by_contra! hneg
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * ((n : ℝ) - 1)) hneg.le
    linarith
  let δ := 2 * ((n : ℝ) - 1) * t - 1
  let e := min (1 / 2 : ℝ) (δ / 4)
  have hδ : 0 < δ := sub_pos.mpr ht
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he₁ : e ≤ 1 / 2 := min_le_left _ _
  have he₂ : e ≤ δ / 4 := min_le_right _ _
  have hb : (1 + e)^2 < 2 * ((n : ℝ) - 1) * t := by
    have hsq := mul_nonneg he.le (show 0 ≤ 1 - e by linarith)
    dsimp [δ] at he₂
    nlinarith
  let D := (n : ℝ) - 1 + e^2
  have hD : 0 < D := by dsimp [D]; nlinarith [sq_nonneg e]
  let d := Real.sqrt D
  have hd : 0 < d := Real.sqrt_pos.2 hD
  have hd₂ : d ^ 2 = D := Real.sq_sqrt hD.le
  let a := e / d
  let b := 1 / d
  have hnorm : a^2 + ((n : ℝ) - 1) * b^2 = 1 := by
    simp only [a, b, div_pow, one_pow, hd₂]
    field_simp [hD.ne']
    change e^2 + ((n : ℝ) - 1) = (n : ℝ) - 1 + e^2
    exact add_comm _ _
  have hlim : (a + b)^2 / 2 ≤ t := by
    have heq : (a + b)^2 / 2 = (1 + e)^2 / (2 * D) := by
      rw [show a + b = (1 + e) / d by dsimp [a, b]; rw [add_div, add_comm], div_pow, hd₂]
      rw [div_div, mul_comm D (2 : ℝ)]
    rw [heq, div_le_iff₀ (by positivity : 0 < 2 * D)]
    have hnon := mul_nonneg (sq_nonneg e) ht₀
    dsimp [D]
    nlinarith
  have ha : 0 < a := div_pos he hd
  have hb' : 0 < b := one_div_pos.mpr hd
  have hsub : (a - b)^2 / 2 ≤ t := by
    have := mul_nonneg ha.le hb'.le
    nlinarith
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have ho : o ≠ z := by intro h; have := congrArg Fin.val h; contradiction
  let x : Fin n → ℝ := fun j => if j = z then a else b
  let y : Fin n → ℝ := fun j => if j = z then -a else b
  have hx : UnitVector x := by
    unfold UnitVector
    rw [← Finset.sum_erase_add Finset.univ (fun j => x j ^ 2) (Finset.mem_univ z)]
    have hxz : x z = a := ite_eq_left rfl
    have hsum :
        ∑ j ∈ (Finset.univ.erase z), x j ^ 2 = ∑ _j ∈ (Finset.univ.erase z), b ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show x j = b from ite_eq_right (Finset.ne_of_mem_erase hj)]
    rw [hsum, hxz, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, add_comm]
    exact hnorm
  have heq : ∀ j, x j^2 = y j^2 := by intro j; by_cases h : j = z <;> simp [x, y, h]
  have hy : UnitVector y := by simpa only [UnitVector, ← heq] using hx
  have hread : SameReadout t x y := by
    refine ⟨fun j => congrArg (clip t) (heq j), fun i j hij => ?_⟩
    by_cases hi : i = z <;> by_cases hj : j = z
    · exact (hij (hi.trans hj.symm)).elim
    · simp only [x, y, hi, hj, ite_true, ite_false]
      simp only [show -a + b = -(a - b) by ring, show -a - b = -(a + b) by ring,
        neg_sq, clip_eq_zero_iff.mpr hlim, clip_eq_zero_iff.mpr hsub, and_self]
    · simp only [x, y, hi, hj, ite_true, ite_false]
      simp only [show b + a = a + b by ring, show b + -a = -(a - b) by ring,
        show b - a = -(a - b) by ring, show b - -a = a + b by ring,
        neg_sq, clip_eq_zero_iff.mpr hlim, clip_eq_zero_iff.mpr hsub, and_self]
    · simp [x, y, hi, hj]
  intro h
  rcases h x y hx hy hread with hxy | hxy
  · have h := congrFun hxy z
    simp [x, y] at h
    linarith
  · have h := congrFun hxy o
    simp [x, y, ho] at h
    linarith

/-- The exact threshold for labeled clipped coordinate and signed-pair intensities
on the real unit sphere. Equality in the bound still permits recovery. -/
theorem sharp_threshold (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    Recovers n t ↔ 2 * ((n : ℝ) - 1) * t ≤ 1 :=
  ⟨fun h => le_of_not_gt fun hlt => collision_above hn hlt h, recover_below hn⟩

end D5.S3.Geometry.AngularReadouts.ThresholdedPolarization
