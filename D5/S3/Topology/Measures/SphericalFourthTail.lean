/- GID: D5/S3/Topology/Measures/SphericalFourthTail
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/SphericalFourthTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The attained closed coordinate tail on the sphere at a prescribed fourth moment. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

/-! The upper boundary of the joint range of fourth moment and closed threshold count
is obtained from the unit simplex of squared coordinates. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace D5.S3.Topology.Measures.SphericalFourthTail

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

/-- The largest possible number of coordinates with squares at least the threshold. -/
def maxCount (d : ℕ) (t : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun j : ℕ => (j : ℝ) * t ≤ 1) d

/-- Minimum fourth energy for the given count in the initial regime. -/
def lowerEnergy (d : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * t^2 + (1 - (j : ℝ) * t)^2 / ((d : ℝ) - j)

/-- Fourth energy of the profile with all spare mass on one counted coordinate. -/
def upperEnergy (t : ℝ) (k : ℕ) : ℝ :=
  (1 - ((k : ℝ) - 1) * t)^2 + ((k : ℝ) - 1) * t^2

/-- Left edge of the constant-count segment. -/
def plateauStart (d : ℕ) (t : ℝ) : ℝ :=
  if t > 1 / (d : ℝ) then lowerEnergy d t (maxCount d t) else 1 / (d : ℝ)

/-- The graph of the optimal expected count in the three closed regimes. -/
def Boundary (d : ℕ) (t c r : ℝ) : Prop :=
  let K := maxCount d t
  let U := upperEnergy t K
  (∃ j : ℕ, j < K ∧ 1 / (d : ℝ) < t ∧ c ∈ Icc (lowerEnergy d t j) (lowerEnergy d t (j+1)) ∧
    r = j + (c - lowerEnergy d t j) / (lowerEnergy d t (j+1) - lowerEnergy d t j)) ∨
  (c ∈ Icc (plateauStart d t) U ∧ r = K) ∨
  (c ∈ Icc U 1 ∧ r = 1 + (1 - c) / (2*t - (K : ℝ)*t^2))

theorem maxCount_le (d : ℕ) (t : ℝ) : maxCount d t ≤ d := by
  classical
  exact Nat.findGreatest_le _

theorem maxCount_mul (d : ℕ) (t : ℝ) : (maxCount d t : ℝ) * t ≤ 1 := by
  classical
  exact Nat.findGreatest_spec (P := fun j : ℕ => (j : ℝ)*t ≤ 1)
    (Nat.zero_le d) (by simp)

theorem le_maxCount {d j : ℕ} {t : ℝ} (hj : j ≤ d) (ht : (j : ℝ)*t ≤ 1) :
    j ≤ maxCount d t := by
  classical
  exact Nat.le_findGreatest hj ht

def simplex {d : ℕ} (y : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1

def energy {d : ℕ} (y : Fin d → ℝ) : ℝ := ∑ i, (y i)^2

def counted {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter (fun i => t ≤ y i)

theorem counted_card_le {d : ℕ} {t : ℝ} {y : Fin d → ℝ} (hy : simplex y) :
    (counted t y).card ≤ maxCount d t := by
  apply le_maxCount
  · simpa using Finset.card_le_univ (counted t y)
  · calc
      ((counted t y).card : ℝ) * t = ∑ _i ∈ counted t y, t := by simp
      _ ≤ ∑ i ∈ counted t y, y i :=
        Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
      _ ≤ 1 := hy.2 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hy.1 i)

theorem energy_range {d : ℕ} {y : Fin d → ℝ} (hy : simplex y) :
    energy y ∈ Icc (1 / (d : ℝ)) 1 := by
  constructor
  · have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := y)
    simp only [hy.2, one_pow, Finset.card_univ, Fintype.card_fin] at h
    exact div_le_of_le_mul₀ (Nat.cast_nonneg d) (Finset.sum_nonneg (fun i _ => sq_nonneg (y i))) (by simpa [energy, mul_comm] using h)
  · simpa [energy, hy.2] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ => hy.1 i)

private theorem lowerEnergy_eq {d j : ℕ} {t : ℝ} (h : j < d) :
    lowerEnergy d t j = 2*t - (d : ℝ)*t^2 + (1 - (d : ℝ)*t)^2 / ((d : ℝ)-j) := by
  have h' : (j : ℝ) < d := by exact_mod_cast h
  unfold lowerEnergy
  field_simp [ne_of_gt (sub_pos.mpr h')]
  ring

theorem lowerEnergy_le {d : ℕ} {t : ℝ} {y : Fin d → ℝ}
    (ht : 1 / (d : ℝ) < t) (hK : maxCount d t < d) (hy : simplex y) :
    lowerEnergy d t (counted t y).card ≤ energy y := by
  let s := counted t y
  let k := s.card
  have hk : k < d := (counted_card_le hy).trans_lt hK
  have hk' : (k : ℝ) < d := by exact_mod_cast hk
  have hd : 0 < (d : ℝ) := (Nat.cast_nonneg k).trans_lt hk'
  have ht' : 0 ≤ (d : ℝ)*t-1 := by
    have := (div_lt_iff₀ hd).mp ht
    linarith
  let z : Fin d → ℝ := fun i => t - y i
  have hsum : ∑ i, z i = (d : ℝ)*t - 1 := by simp [z, Finset.sum_sub_distrib, hy.2]
  have hcounted : ∑ i ∈ s, z i ≤ 0 :=
    Finset.sum_nonpos (fun i hi => sub_nonpos.mpr (Finset.mem_filter.mp hi).2)
  have hsplit := Finset.sum_sdiff (s₁ := s) (s₂ := Finset.univ) (f := z) (Finset.subset_univ s)
  have hle : (d : ℝ)*t-1 ≤ ∑ i ∈ Finset.univ \ s, z i := by linarith
  have hcard : ((Finset.univ \ s).card : ℝ) = (d : ℝ)-k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hk.le]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ \ s) (f := z)
  rw [hcard] at hcs
  have hsum2 : ∑ i, (z i)^2 = energy y + (d : ℝ)*t^2 - 2*t := by
    simp_rw [z, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [energy, hy.2]
    ring
  have htotal : ((d : ℝ)*t-1)^2 ≤ ((d : ℝ)-k) * (∑ i, (z i)^2) :=
    ((pow_le_pow_left₀ ht' hle 2).trans hcs).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => sq_nonneg (z i))) (sub_pos.mpr hk').le)
  have hdiv : (1 - (d : ℝ)*t)^2 / ((d : ℝ)-k) ≤ ∑ i, (z i)^2 := by
    apply (div_le_iff₀ (sub_pos.mpr hk')).mpr
    rw [mul_comm]
    linarith only [htotal, show (1 - (d : ℝ)*t)^2 = ((d : ℝ)*t-1)^2 by ring]
  change lowerEnergy d t k ≤ energy y
  rw [lowerEnergy_eq hk]
  linarith

theorem lowerEnergy_sub {d j k : ℕ} {t : ℝ} (hj : j < d) (hk : k < d) :
    lowerEnergy d t k - lowerEnergy d t j =
      (1 - (d : ℝ)*t)^2 * ((k : ℝ)-j) / (((d : ℝ)-k)*((d : ℝ)-j)) := by
  have hj' : (j : ℝ) < d := by exact_mod_cast hj
  have hk' : (k : ℝ) < d := by exact_mod_cast hk
  rw [lowerEnergy_eq hj, lowerEnergy_eq hk]
  field_simp [ne_of_gt (sub_pos.mpr hj'), ne_of_gt (sub_pos.mpr hk')]
  ring

theorem lowerEnergy_step_pos {d j : ℕ} {t : ℝ} (hj : j+1 < d)
    (ht : 1 / (d : ℝ) < t) : 0 < lowerEnergy d t (j+1) - lowerEnergy d t j := by
  have hj' : (j : ℝ)+1 < d := by exact_mod_cast hj
  have hd : 0 < (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h := (div_lt_iff₀ hd).mp ht
  rw [lowerEnergy_sub (by omega : j < d) hj, Nat.cast_add, Nat.cast_one]
  apply div_pos
  · rw [show (j : ℝ)+1-j = 1 by ring, mul_one]
    exact sq_pos_of_ne_zero (by linarith)
  · exact mul_pos (by linarith) (by linarith)

theorem initial_support {d j k : ℕ} {t : ℝ} (hj : j+1 < d) (hk : k < d) :
    ((k : ℝ)-j) * (lowerEnergy d t (j+1) - lowerEnergy d t j) ≤
      lowerEnergy d t k - lowerEnergy d t j := by
  have hj' : (j : ℝ)+1 < d := by exact_mod_cast hj
  have hk' : (k : ℝ) < d := by exact_mod_cast hk
  have hsign : 0 ≤ ((k : ℝ)-j) * ((k : ℝ)-j-1) := by
    by_cases h : k ≤ j
    · have h' : (k : ℝ) ≤ j := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : (j : ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
      exact mul_nonneg (by linarith) (by linarith)
  rw [lowerEnergy_sub (by omega : j < d) hj, lowerEnergy_sub (by omega : j < d) hk,
    Nat.cast_add, Nat.cast_one]
  have h₁ : 0 < (d : ℝ)-(j+1) := by linarith
  have h₂ : 0 < (d : ℝ)-j := by linarith
  have h₃ : 0 < (d : ℝ)-k := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos h₁ h₂) (mul_pos h₃ h₂)]
  have hpos := mul_nonneg (mul_nonneg (sq_nonneg (1 - (d : ℝ)*t)) hsign) h₂.le
  linarith only [hpos, show
    (1 - (d : ℝ)*t)^2 * (((k : ℝ)-j)*((k : ℝ)-j-1)) * ((d : ℝ)-j) =
    (1 - (d : ℝ)*t)^2 * ((k : ℝ)-j) * (((d : ℝ)-(j+1))*((d : ℝ)-j)) -
    ((k : ℝ)-j) * ((1 - (d : ℝ)*t)^2 * ((j : ℝ)+1-j)) *
      (((d : ℝ)-k)*((d : ℝ)-j)) by ring]

theorem final_support {d : ℕ} {t : ℝ} {y : Fin d → ℝ}
    (ht : 0 < t) (hy : simplex y) :
    (((counted t y).card : ℝ)-1) * (2*t-(maxCount d t : ℝ)*t^2) ≤ 1-energy y := by
  let s := counted t y
  let k := s.card
  let K := maxCount d t
  have hK : (K : ℝ)*t ≤ 1 := maxCount_mul d t
  have hden : 0 < 2*t-(K : ℝ)*t^2 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hK)]
  change ((k : ℝ)-1) * (2*t-(K : ℝ)*t^2) ≤ 1-energy y
  by_cases h : k = 0
  · rw [h, Nat.cast_zero]
    linarith [(energy_range hy).2]
  · have hk : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hkK : (k : ℝ) ≤ K := by exact_mod_cast counted_card_le hy
    let p : Fin d → ℝ := fun i => if i ∈ s then t else 0
    let z : Fin d → ℝ := fun i => y i - p i
    have hpi (i : Fin d) : 0 ≤ p i ∧ p i ≤ t := by by_cases hi : i ∈ s <;> simp [p, hi, ht.le]
    have hzi (i : Fin d) : 0 ≤ z i := by
      by_cases hi : i ∈ s
      · simpa [z, p, hi] using (Finset.mem_filter.mp hi).2
      · simpa [z, p, hi] using hy.1 i
    have hpsum : ∑ i, p i = (k : ℝ)*t := by simp [p, k]
    have hzsum : ∑ i, z i = 1-(k : ℝ)*t := by simp [z, Finset.sum_sub_distrib, hpsum, hy.2]
    have hp2 : ∑ i, (p i)^2 = (k : ℝ)*t^2 := by
      calc
        (∑ i, (p i)^2) = ∑ i, t*p i := Finset.sum_congr rfl (fun i _ => by
          by_cases hi : i ∈ s <;> simp [p, hi, pow_two])
        _ = _ := by rw [← Finset.mul_sum, hpsum]; ring
    have hcross : ∑ i, 2*p i*z i ≤ 2*t*(1-(k : ℝ)*t) := by
      rw [← hzsum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpi i).2 (by norm_num)) (hzi i))
    have hsq : ∑ i, (z i)^2 ≤ (1-(k : ℝ)*t)^2 := by
      rw [← hzsum]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hzi i)
    have he : energy y = (∑ i, (p i)^2) + (∑ i, 2*p i*z i) + ∑ i, (z i)^2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by dsimp [z]; ring)
    have hr := mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hkK)) (sq_nonneg t)
    rw [hp2] at he
    linarith only [he, hcross, hsq, hr, show
      (k : ℝ)*t^2 + 2*t*(1-(k : ℝ)*t) + (1-(k : ℝ)*t)^2 =
        1 - ((k : ℝ)-1) * (2*t-(K : ℝ)*t^2) - ((k : ℝ)-1)*((K : ℝ)-k)*t^2 by ring]


private def firstIndices (d j : ℕ) : Finset (Fin d) := Finset.univ.filter (fun i => i.val < j)

private theorem card_prefix {d j : ℕ} (hj : j ≤ d) : (firstIndices d j).card = j := by
  rw [firstIndices, Fin.card_filter_val_lt, min_eq_right hj]

private theorem two_values {d : ℕ} (s : Finset (Fin d)) (a b : ℝ) :
    (∑ i : Fin d, if i ∈ s then a else b) = (s.card : ℝ)*a + ((d : ℝ)-s.card)*b := by
  classical
  have hs := Finset.card_le_univ s
  rw [Fintype.card_fin] at hs
  rw [Finset.sum_ite]
  have h₁ : Finset.univ.filter (fun i => i ∈ s) = s := by ext i; simp
  have h₂ : Finset.univ.filter (fun i => i ∉ s) = Finset.univ \ s := by ext i; simp
  rw [h₁, h₂, Finset.sum_const, Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ s)]
  simp [Nat.cast_sub hs]

private theorem two_values_sq {d : ℕ} (s : Finset (Fin d)) (a b : ℝ) :
    energy (fun i => if i ∈ s then a else b) = (s.card : ℝ)*a^2 + ((d : ℝ)-s.card)*b^2 := by
  unfold energy
  convert two_values s (a^2) (b^2) using 2
  split <;> simp [*]

private theorem counted_two_values {d : ℕ} (s : Finset (Fin d)) {a b t : ℝ}
    (ha : t ≤ a) (hb : b < t) :
    counted t (fun i => if i ∈ s then a else b) = s := by
  ext i
  by_cases hi : i ∈ s <;> simp [counted, hi, ha, not_le.mpr hb]

theorem lower_profile {d j : ℕ} {t : ℝ} (hj : j < d) (hjt : (j : ℝ)*t ≤ 1)
    (ht : 1/(d : ℝ) < t) :
    ∃ y : Fin d → ℝ, simplex y ∧ energy y = lowerEnergy d t j ∧ (counted t y).card = j := by
  have hj' : (j : ℝ) < d := by exact_mod_cast hj
  have hd : 0 < (d : ℝ) := (Nat.cast_nonneg j).trans_lt hj'
  have hdt := (div_lt_iff₀ hd).mp ht
  have ht₀ : 0 ≤ t := (div_nonneg zero_le_one hd.le).trans ht.le
  let b := (1-(j : ℝ)*t)/((d : ℝ)-j)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hjt) (sub_pos.mpr hj').le
  have hbt : b < t := (div_lt_iff₀ (sub_pos.mpr hj')).mpr (by linarith)
  refine ⟨fun i => if i ∈ firstIndices d j then t else b, ⟨fun i => ?_, ?_⟩, ?_, ?_⟩
  · dsimp
    split <;> assumption
  · rw [two_values, card_prefix hj.le]
    dsimp [b]
    field_simp [ne_of_gt (sub_pos.mpr hj')]
    ring
  · rw [two_values_sq, card_prefix hj.le]
    unfold lowerEnergy b
    field_simp [ne_of_gt (sub_pos.mpr hj')]
  · rw [counted_two_values _ le_rfl hbt, card_prefix hj.le]

theorem uniform_profile {d : ℕ} {t : ℝ} (hd : 0 < d) (ht : t ≤ 1/(d : ℝ)) :
    ∃ y : Fin d → ℝ, simplex y ∧ energy y = 1/(d : ℝ) ∧ (counted t y).card = d := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨fun _ => 1/(d : ℝ), ⟨fun _ => by positivity, ?_⟩, ?_, ?_⟩
  · simp [hd'.ne']
  · simp [energy]
    field_simp
  · rw [show counted t (fun _ : Fin d => 1/(d : ℝ)) = Finset.univ by ext i; simp only [counted, Finset.mem_filter, ht, and_true]]
    simp

theorem upper_profile {d k : ℕ} {t : ℝ} (hk : 1 ≤ k) (hkd : k ≤ d)
    (hkt : (k : ℝ)*t ≤ 1) (ht : 0 < t) :
    ∃ y : Fin d → ℝ, simplex y ∧ energy y = upperEnergy t k ∧ (counted t y).card = k := by
  classical
  let i₀ : Fin d := ⟨0, by omega⟩
  let s := firstIndices d k
  have hi₀ : i₀ ∈ s := by simpa [s, firstIndices, i₀] using (show 0 < k by omega)
  have hs : s.card = k := card_prefix hkd
  let r := 1-(k : ℝ)*t
  let v : Fin d → ℝ := fun i => if i ∈ s then t else 0
  let y : Fin d → ℝ := fun i => if i = i₀ then t+r else v i
  have hr : 0 ≤ r := sub_nonneg.mpr hkt
  have hvsum : ∑ i, v i = (k : ℝ)*t := by simp [v, hs]
  have hvsq : energy v = (k : ℝ)*t^2 := by simp [v, two_values_sq, hs]
  have hv₀ : v i₀ = t := ite_eq_left hi₀
  have hy₀ : y i₀ = t+r := ite_eq_left rfl
  have hcongr {f : ℝ → ℝ} :
      ∑ i ∈ Finset.univ.erase i₀, f (y i) = ∑ i ∈ Finset.univ.erase i₀, f (v i) :=
    Finset.sum_congr rfl (fun i hi => by rw [show y i = v i from ite_eq_right (Finset.mem_erase.mp hi).1])
  have hsum (f : ℝ → ℝ) :
      (∑ i, f (y i)) + f (v i₀) = (∑ i, f (v i)) + f (y i₀) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hcongr]
    ring
  refine ⟨y, ⟨fun i => ?_, ?_⟩, ?_, ?_⟩
  · dsimp [y, v]
    split <;> positivity
  · have h := hsum id
    simp only [id_eq, hvsum, hv₀, hy₀] at h
    dsimp [r] at h
    linarith
  · have h := hsum (fun a => a^2)
    change energy y + (v i₀)^2 = energy v + (y i₀)^2 at h
    rw [hvsq, hv₀, hy₀] at h
    unfold upperEnergy
    dsimp [r] at h
    linarith only [h, show (t+(1-(k : ℝ)*t))^2 = (1-((k : ℝ)-1)*t)^2 by ring]
  · suffices counted t y = s by rw [this, hs]
    ext i
    by_cases hi : i = i₀
    · subst i
      simp [counted, hy₀, hr, hi₀]
    · by_cases his : i ∈ s <;> simp [counted, y, v, hi, his, not_le.mpr ht]

theorem plate_profile {d : ℕ} {t : ℝ} (hd : 0 < d) (hK : maxCount d t < d ↔ 1/(d : ℝ) < t) :
    ∃ y : Fin d → ℝ, simplex y ∧ energy y = plateauStart d t ∧
      (counted t y).card = maxCount d t := by
  by_cases ht : 1/(d : ℝ) < t
  · rw [plateauStart, ite_eq_left ht]
    exact lower_profile (hK.mpr ht) (maxCount_mul d t) ht
  · have heq : maxCount d t = d := le_antisymm (maxCount_le d t) (Nat.not_lt.mp (mt hK.mp ht))
    rw [plateauStart, ite_eq_right ht, heq]
    exact uniform_profile hd (le_of_not_gt ht)

theorem maxCount_lt_iff {d : ℕ} {t : ℝ} (hd : 0 < d) :
    maxCount d t < d ↔ 1/(d : ℝ) < t := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [div_lt_iff₀ hd', mul_comm t]
  constructor
  · intro h
    exact lt_of_not_ge (fun hdt => (not_le_of_gt h) (le_maxCount le_rfl hdt))
  · intro h
    refine lt_of_le_of_ne (maxCount_le d t) (fun heq => ?_)
    have hk := maxCount_mul d t
    rw [heq] at hk
    linarith

theorem lowerEnergy_zero (d : ℕ) (t : ℝ) :
    lowerEnergy d t 0 = 1/(d : ℝ) := by simp [lowerEnergy]

theorem final_den_pos (d : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < 2*t-(maxCount d t : ℝ)*t^2 := by
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (maxCount_mul d t))]

theorem final_endpoint (d : ℕ) (t : ℝ) :
    1 - upperEnergy t (maxCount d t) =
      ((maxCount d t : ℝ)-1)*(2*t-(maxCount d t : ℝ)*t^2) := by
  unfold upperEnergy
  ring

private theorem boundary_exists {d : ℕ} {t c : ℝ} (hd : 0 < d)
    (hc : c ∈ Icc (1/(d : ℝ)) 1) : ∃ r, Boundary d t c r := by
  let K := maxCount d t
  let U := upperEnergy t K
  by_cases hf : U ≤ c
  · exact ⟨_, Or.inr (Or.inr ⟨⟨hf, hc.2⟩, rfl⟩)⟩
  by_cases hp : plateauStart d t ≤ c
  · exact ⟨_, Or.inr (Or.inl ⟨⟨hp, (lt_of_not_ge hf).le⟩, rfl⟩)⟩
  have ht : 1/(d : ℝ) < t := by
    by_contra h
    exact hp (by rw [plateauStart, ite_eq_right h]; exact hc.1)
  have hp' : c < lowerEnergy d t K := by rw [plateauStart, ite_eq_left ht] at hp; exact lt_of_not_ge hp
  have interval : ∀ k ≤ K, c ≤ lowerEnergy d t k →
      (∃ j < k, c ∈ Icc (lowerEnergy d t j) (lowerEnergy d t (j+1))) ∨
        c = lowerEnergy d t 0 := by
    intro k
    induction k with
    | zero =>
      intro _ h
      exact Or.inr (le_antisymm h (by simpa [lowerEnergy_zero] using hc.1))
    | succ k ih =>
      intro hk hc'
      by_cases h : lowerEnergy d t k ≤ c
      · exact Or.inl ⟨k, Nat.lt_succ_self k, h, hc'⟩
      · rcases ih (by omega) (le_of_not_ge h) with ⟨j,hj,hr⟩ | heq
        · exact Or.inl ⟨j, by omega, hr⟩
        · exact Or.inr heq
  rcases interval K le_rfl hp'.le with ⟨j, hj, hjc⟩ | heq
  · exact ⟨_, Or.inl ⟨j, hj, ht, hjc, rfl⟩⟩
  · have hK : 0 < K := by
      by_contra h
      have hzero : K = 0 := by omega
      simp [hzero, ← heq] at hp'
    have hs := lowerEnergy_step_pos (d := d) (j := 0)
      (by have := (maxCount_lt_iff hd).2 ht; omega) ht
    exact ⟨_, Or.inl ⟨0, hK, ht, ⟨heq.ge, by linarith⟩, rfl⟩⟩

theorem mix_parameters {a b c : ℝ} (hc : c ∈ Icc a b) :
    ∃ w ∈ Icc (0 : ℝ) 1, (1-w)*a+w*b = c := by
  rcases eq_or_lt_of_le (hc.1.trans hc.2) with hab | hab
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith [hc.1, hc.2]⟩
  · let w := (c-a)/(b-a)
    have hden := sub_pos.mpr hab
    have hw : w*(b-a) = c-a := (div_mul_cancel₀ _ hden.ne')
    exact ⟨w, ⟨div_nonneg (sub_nonneg.mpr hc.1) hden.le,
      (div_le_one hden).mpr (by linarith [hc.2])⟩, by linarith only [hw]⟩

private theorem boundary_profiles {d : ℕ} {t c r : ℝ} (hd : 0 < d) (ht : 0 < t) (ht₁ : t ≤ 1)
    (h : Boundary d t c r) :
    ∃ (a b : Fin d → ℝ) (w : ℝ), simplex a ∧ simplex b ∧ w ∈ Icc (0 : ℝ) 1 ∧
      (1-w)*energy a+w*energy b = c ∧
      (1-w)*((counted t a).card : ℝ)+w*((counted t b).card : ℝ) = r ∧
      ∃ m : ℝ, ∀ y : Fin d → ℝ, simplex y → ((counted t y).card : ℝ) ≤ r+m*(energy y-c) := by
  let K := maxCount d t
  have hK₁ : 1 ≤ K := le_maxCount hd (by simpa using ht₁)
  have hKd : K ≤ d := maxCount_le d t
  have hKt : (K : ℝ)*t ≤ 1 := maxCount_mul d t
  rcases h with ⟨j, hj, hdt, hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · have hKlt := (maxCount_lt_iff hd).2 hdt
    have hjK : j+1 ≤ K := hj
    have hjd : j+1 < d := hjK.trans_lt hKlt
    have hjt {k : ℕ} (hk : k ≤ K) : (k : ℝ)*t ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht.le).trans hKt
    obtain ⟨a, ha, hae, hac⟩ := lower_profile (by omega : j < d) (hjt hj.le) hdt
    obtain ⟨b, hb, hbe, hbc⟩ := lower_profile hjd (hjt hjK) hdt
    obtain ⟨w, hw, hwe⟩ := mix_parameters hc
    let Δ := lowerEnergy d t (j+1) - lowerEnergy d t j
    have hΔ : 0 < Δ := lowerEnergy_step_pos hjd hdt
    refine ⟨a, b, w, ha, hb, hw, by simpa only [hae, hbe], ?_, 1/Δ, ?_⟩
    · rw [hac, hbc, Nat.cast_add, Nat.cast_one]
      have hweight : w = (c-lowerEnergy d t j)/Δ := (eq_div_iff hΔ.ne').mpr (by
        dsimp [Δ]
        linarith only [hwe])
      linear_combination hweight
    · intro y hy
      have hs := (initial_support (t := t) hjd ((counted_card_le hy).trans_lt hKlt)).trans
        (sub_le_sub_right (lowerEnergy_le hdt hKlt hy) _)
      have hb := (le_div_iff₀ hΔ).mpr hs
      change _ ≤ (j : ℝ)+(c-lowerEnergy d t j)/Δ + 1/Δ*(energy y-c)
      calc
        _ ≤ (j : ℝ)+(energy y-lowerEnergy d t j)/Δ := by linarith only [hb]
        _ = _ := by ring
  · obtain ⟨a, ha, hae, hac⟩ := plate_profile hd (maxCount_lt_iff hd) (t := t)
    obtain ⟨b, hb, hbe, hbc⟩ := upper_profile hK₁ hKd hKt ht
    obtain ⟨w, hw, hwe⟩ := mix_parameters hc
    refine ⟨a, b, w, ha, hb, hw, by simpa only [hae, hbe], ?_, 0, ?_⟩
    · rw [hac, hbc]; ring
    · intro y hy
      simpa using (show ((counted t y).card : ℝ) ≤ maxCount d t by exact_mod_cast counted_card_le hy)
  · obtain ⟨a, ha, hae, hac⟩ := upper_profile hK₁ hKd hKt ht
    obtain ⟨b, hb, hbe, hbc⟩ := upper_profile (k := 1) le_rfl hd (by simpa using ht₁) ht
    have hbe' : energy b = 1 := by simpa [upperEnergy] using hbe
    obtain ⟨w, hw, hwe⟩ := mix_parameters hc
    let Δ := 2*t-(K : ℝ)*t^2
    have hΔ : 0 < Δ := final_den_pos d ht
    refine ⟨a, b, w, ha, hb, hw, by simpa only [hae, hbe'], ?_, -(1/Δ), ?_⟩
    · rw [hac, hbc, Nat.cast_one, mul_one]
      change (1-w)*(K : ℝ)+w = 1+(1-c)/Δ
      have he : 1-upperEnergy t K = ((K : ℝ)-1)*Δ := final_endpoint d t
      have hproduct : ((1-w)*(K : ℝ)+w-1)*Δ = 1-c := by
        calc
          _ = (1-w)*(((K : ℝ)-1)*Δ) := by ring
          _ = _ := by rw [← he]; linarith only [hwe]
      linarith only [(eq_div_iff hΔ.ne').mpr hproduct]
    · intro y hy
      have hb := (le_div_iff₀ hΔ).mpr (final_support ht hy)
      change _ ≤ 1+(1-c)/Δ + -(1/Δ)*(energy y-c)
      calc
        _ ≤ 1+(1-energy y)/Δ := by linarith only [hb]
        _ = _ := by ring

/-- A Borel probability law on real coordinates supported almost surely on the unit sphere. -/
structure SphereLaw {d : ℕ} (μ : Measure (Fin d → ℝ)) : Prop where
  probability : IsProbabilityMeasure μ
  sphere : ∀ᵐ x ∂μ, (∑ i, (x i)^2) = 1
  perm : ∀ σ : Equiv.Perm (Fin d), μ.map (fun (x : Fin d → ℝ) i => x (σ i)) = μ

/-- Invariance under each coordinate sign flip. -/
def SignInvariant {d : ℕ} (μ : Measure (Fin d → ℝ)) : Prop :=
  ∀ j : Fin d, μ.map (fun (x : Fin d → ℝ) i => if i = j then -x i else x i) = μ

/-- The probability of the closed threshold event in one coordinate. -/
def tail {d : ℕ} (μ : Measure (Fin d → ℝ)) (i : Fin d) (t : ℝ) : ℝ :=
  (μ {x | t ≤ (x i)^2}).toReal

def squared {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun i => (x i)^2

def fourthSum {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, (x i)^4

theorem fourthSum_eq {d : ℕ} (x : Fin d → ℝ) : fourthSum x = energy (squared x) := by
  exact Finset.sum_congr rfl (fun i _ => by dsimp [squared]; ring)

theorem measurable_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Measurable (fun (x : Fin d → ℝ) i => x (σ i)) :=
  Measurable.of_eval (fun i => measurable_pi_apply (σ i))

private theorem measurable_flip {d : ℕ} (j : Fin d) :
    Measurable (fun (x : Fin d → ℝ) i => if i = j then -x i else x i) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i = j <;> simp only [h, ite_true, ite_false] <;> fun_prop

theorem measurable_event {d : ℕ} (i : Fin d) (t : ℝ) :
    MeasurableSet {x : Fin d → ℝ | t ≤ (x i)^2} :=
  measurableSet_le measurable_const (by fun_prop)

private theorem measurable_fourthSum {d : ℕ} : Measurable (fourthSum : (Fin d → ℝ) → ℝ) := by
  unfold fourthSum
  fun_prop

theorem integral_perm {d : ℕ} {μ : Measure (Fin d → ℝ)} (h : SphereLaw μ)
    (σ : Equiv.Perm (Fin d)) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
    (∫ x, f (fun i => x (σ i)) ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_map (measurable_perm σ).aemeasurable hf.aestronglyMeasurable, h.perm σ]

private theorem integrable_coord_fourth {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (h : SphereLaw μ) (i : Fin d) : Integrable (fun x : Fin d → ℝ => (x i)^4) μ := by
  let := h.probability
  refine Integrable.of_bound ((measurable_pi_apply i).pow_const 4).aestronglyMeasurable 1 ?_
  filter_upwards [h.sphere] with x hx
  have hi := Finset.single_le_sum (f := fun j : Fin d => (x j)^2)
    (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  rw [hx] at hi
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), show (x i)^4 = ((x i)^2)^2 by ring]
  exact pow_le_one₀ (sq_nonneg _) hi

theorem integrable_fourthSum {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (h : SphereLaw μ) : Integrable fourthSum μ :=
  integrable_finsetSum _ (fun i _ => integrable_coord_fourth h i)

theorem integral_fourthSum {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (h : SphereLaw μ) (i : Fin d) :
    (∫ x, fourthSum x ∂μ) = (d : ℝ)*(∫ x, (x i)^4 ∂μ) := by
  have eq (j : Fin d) : (∫ x, (x j)^4 ∂μ) = ∫ x, (x i)^4 ∂μ := by
    simpa using integral_perm h (Equiv.swap i j) (f := fun x => (x i)^4) (by fun_prop)
  unfold fourthSum
  rw [integral_finsetSum _ (fun j _ => integrable_coord_fourth h j)]
  simp [eq, nsmul_eq_mul]

private def countFun {d : ℕ} (t : ℝ) (x : Fin d → ℝ) : ℝ := (counted t (squared x)).card

private theorem countFun_eq {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    countFun t x = ∑ i : Fin d, {z : Fin d → ℝ | t ≤ (z i)^2}.indicator (fun _ => (1 : ℝ)) x := by
  change ((Finset.univ.filter (fun i => t ≤ (x i)^2)).card : ℝ) = _
  rw [Finset.natCast_card_filter]
  exact Finset.sum_congr rfl (fun i _ => rfl)

private theorem integrable_countFun {d : ℕ} {μ : Measure (Fin d → ℝ)} (h : SphereLaw μ) (t : ℝ) :
    Integrable (countFun t) μ := by
  let := h.probability
  rw [show countFun t = _ from funext (countFun_eq t)]
  exact integrable_finsetSum _ (fun i _ => (integrable_const 1).indicator (measurable_event i t))

private theorem integral_countFun {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (h : SphereLaw μ) (i : Fin d) (t : ℝ) :
    (∫ x, countFun t x ∂μ) = (d : ℝ)*tail μ i t := by
  let := h.probability
  have eq (j : Fin d) : tail μ j t = tail μ i t := by
    have hm := h.perm (Equiv.swap i j)
    unfold tail
    conv_rhs => rw [← hm, Measure.map_apply (measurable_perm _) (measurable_event i t)]
    simp [Set.preimage]
  rw [show countFun t = _ from funext (countFun_eq t)]
  rw [integral_finsetSum _ (fun j _ => (integrable_const 1).indicator (measurable_event j t))]
  calc
    _ = ∑ j : Fin d, tail μ j t := Finset.sum_congr rfl (fun j _ =>
      integral_indicator_one (measurable_event j t))
    _ = _ := by simp [eq, nsmul_eq_mul]

private theorem law_range {d : ℕ} {μ : Measure (Fin d → ℝ)} (h : SphereLaw μ) :
    (∫ x, fourthSum x ∂μ) ∈ Icc (1/(d : ℝ)) 1 := by
  let := h.probability
  have hbound : ∀ᵐ x ∂μ, fourthSum x ∈ Icc (1/(d : ℝ)) 1 := by
    filter_upwards [h.sphere] with x hx
    rw [fourthSum_eq]
    exact energy_range ⟨fun _ => sq_nonneg _, hx⟩
  constructor
  · simpa using integral_mono_ae (integrable_const (1/(d : ℝ))) (integrable_fourthSum h)
      (hbound.mono (fun _ hx => hx.1))
  · simpa using integral_mono_ae (integrable_fourthSum h) (integrable_const 1)
      (hbound.mono (fun _ hx => hx.2))

private theorem law_support {d : ℕ} {μ : Measure (Fin d → ℝ)} (h : SphereLaw μ)
    {t c r m : ℝ} (hc : (∫ x, fourthSum x ∂μ) = c)
    (hs : ∀ y : Fin d → ℝ, simplex y → ((counted t y).card : ℝ) ≤ r+m*(energy y-c)) :
    (∫ x, countFun t x ∂μ) ≤ r := by
  let := h.probability
  have hi := (integrable_const r).add (((integrable_fourthSum h).sub (integrable_const c)).const_mul m)
  have hle := integral_mono_ae (integrable_countFun h t) hi (μ := μ) (by
    filter_upwards [h.sphere] with x hx
    change countFun t x ≤ r + m*(fourthSum x-c)
    rw [fourthSum_eq]
    exact hs (squared x) ⟨fun _ => sq_nonneg _, hx⟩)
  rw [integral_add' (integrable_const r)
    (((integrable_fourthSum h).sub (integrable_const c)).const_mul m),
    integral_const_mul, integral_sub' (integrable_fourthSum h) (integrable_const c)] at hle
  simpa [hc] using hle

private structure OrbitIndex (d : ℕ) where
  signs : Fin d → Bool
  perm : Equiv.Perm (Fin d)
  deriving Fintype

private instance {d : ℕ} : Nonempty (OrbitIndex d) := ⟨⟨fun _ => false, Equiv.refl _⟩⟩
private instance {d : ℕ} : MeasurableSpace (OrbitIndex d) := ⊤
private instance {d : ℕ} : MeasurableSingletonClass (OrbitIndex d) := ⟨fun _ => trivial⟩

private def orbitPoint {d : ℕ} (a : Fin d → ℝ) (p : OrbitIndex d) (i : Fin d) : ℝ :=
  if p.signs i then -a (p.perm i) else a (p.perm i)

private def orbitUniform (d : ℕ) : Measure (OrbitIndex d) :=
  ((Fintype.card (OrbitIndex d) : ℝ≥0∞)⁻¹) • Measure.count

private instance (d : ℕ) : IsProbabilityMeasure (orbitUniform d) := by
  constructor
  rw [orbitUniform, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)

private theorem uniform_map {d : ℕ} (e : OrbitIndex d ≃ OrbitIndex d) :
    (orbitUniform d).map e = orbitUniform d := by
  have he : Measurable e := Measurable.of_discrete
  have hc : (Measure.count : Measure (OrbitIndex d)).map e = Measure.count := by
    ext s hs
    rw [Measure.map_apply he hs, Measure.count_apply (he hs), Measure.count_apply hs,
      Set.encard_preimage_of_bijective e.bijective]
  rw [orbitUniform, Measure.map_smul _ he.aemeasurable, hc]

/-- The uniform law of the signed-permutation orbit of a real profile, obtained by
uniformly choosing a permutation and a sign at each coordinate. -/
def orbit {d : ℕ} (a : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  (orbitUniform d).map (orbitPoint a)

private theorem orbit_perm {d : ℕ} (a : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    (orbit a).map (fun (x : Fin d → ℝ) i => x (σ i)) = orbit a := by
  let e : OrbitIndex d ≃ OrbitIndex d :=
    { toFun := fun p => ⟨p.signs ∘ σ, σ.trans p.perm⟩
      invFun := fun p => ⟨p.signs ∘ σ.symm, σ.symm.trans p.perm⟩
      left_inv := by intro p; cases p; simp [Function.comp_def]; ext i; simp
      right_inv := by intro p; cases p; simp [Function.comp_def]; ext i; simp }
  have hm : Measurable (orbitPoint a) := Measurable.of_discrete
  rw [orbit, Measure.map_map (measurable_perm σ) hm]
  change (orbitUniform d).map (orbitPoint a ∘ e) = _
  rw [← Measure.map_map hm Measurable.of_discrete, uniform_map e]

private theorem orbit_flip {d : ℕ} (a : Fin d → ℝ) : SignInvariant (orbit a) := by
  intro j
  let flip (p : OrbitIndex d) : OrbitIndex d :=
    ⟨fun i => if i = j then !p.signs i else p.signs i, p.perm⟩
  have hflip : Function.Involutive flip := by
    intro p
    obtain ⟨signs, perm⟩ := p
    simp only [flip, OrbitIndex.mk.injEq, and_true]
    funext i
    by_cases hi : i = j <;> simp [hi]
  let e := hflip.toPerm flip
  have hm : Measurable (orbitPoint a) := Measurable.of_discrete
  have heq : (fun (x : Fin d → ℝ) i => if i = j then -x i else x i) ∘ orbitPoint a =
      orbitPoint a ∘ e := by
    funext p i
    by_cases hi : i = j
    · subst i
      cases hb : p.signs j <;> simp [e, Function.Involutive.toPerm, flip, hb, orbitPoint]
    · simp [e, Function.Involutive.toPerm, flip, hi, orbitPoint]
  rw [orbit, Measure.map_map (measurable_flip j) hm, heq, ← Measure.map_map hm Measurable.of_discrete,
    uniform_map e]

def rootProfile {d : ℕ} (y : Fin d → ℝ) (i : Fin d) : ℝ := Real.sqrt (y i)

private theorem orbit_square {d : ℕ} {y : Fin d → ℝ} (hy : simplex y) (p : OrbitIndex d) :
    squared (orbitPoint (rootProfile y) p) = fun i => y (p.perm i) := by
  funext i
  cases hb : p.signs i <;> simp [squared, orbitPoint, hb, rootProfile, Real.sq_sqrt (hy.1 _)]

private theorem perm_count {d : ℕ} (t : ℝ) (y : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    (counted t (fun i => y (σ i))).card = (counted t y).card := by
  apply Finset.card_nbij σ
  · intro i
    simp [counted]
  · exact σ.injective.injOn
  · intro i hi
    exact ⟨σ.symm i, by simpa [counted] using hi, σ.apply_symm_apply i⟩

private theorem orbit_stats {d : ℕ} {y : Fin d → ℝ} (hy : simplex y) (t : ℝ) :
    SphereLaw (orbit (rootProfile y)) ∧
      (∫ x, fourthSum x ∂orbit (rootProfile y)) = energy y ∧
      (∫ x, countFun t x ∂orbit (rootProfile y)) = (counted t y).card := by
  let a := rootProfile y
  let ν := orbit (rootProfile y)
  have hm : Measurable (orbitPoint a) := Measurable.of_discrete
  have hp : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map_iff hm.aemeasurable |>.mpr inferInstance
  have hs : SphereLaw ν := by
    refine ⟨hp, ?_, orbit_perm a⟩
    change ∀ᵐ x ∂(orbitUniform d).map (orbitPoint a), ∑ i, (x i)^2 = 1
    rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
    exact ae_of_all _ (fun p => by
      change ∑ i, squared (orbitPoint a p) i = 1
      rw [orbit_square hy, Equiv.sum_comp p.perm y, hy.2])
  have hf : ∀ p, fourthSum (orbitPoint a p) = energy y := fun p => by
    rw [fourthSum_eq, orbit_square hy]
    exact Equiv.sum_comp p.perm (fun i => (y i)^2)
  have hc : ∀ p, countFun t (orbitPoint a p) = (counted t y).card := fun p => by
    rw [countFun, orbit_square hy, perm_count]
  refine ⟨hs, ?_, ?_⟩
  · change (∫ x, fourthSum x ∂(orbitUniform d).map (orbitPoint a)) = _
    rw [integral_map hm.aemeasurable measurable_fourthSum.aestronglyMeasurable]
    simp only [hf, integral_const, probReal_univ, one_smul]
  · change (∫ x, countFun t x ∂(orbitUniform d).map (orbitPoint a)) = _
    rw [integral_map hm.aemeasurable (integrable_countFun hs t).aestronglyMeasurable]
    simp only [hc, integral_const, probReal_univ, one_smul]

/-- The mixture with weight w on the second signed-permutation orbit. -/
def orbitMix {d : ℕ} (a b : Fin d → ℝ) (w : ℝ) : Measure (Fin d → ℝ) :=
  ENNReal.ofReal (1-w) • orbit a + ENNReal.ofReal w • orbit b

private theorem mix_stats {d : ℕ} {a b : Fin d → ℝ} {w : ℝ} (ha : simplex a) (hb : simplex b)
    (hw : w ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    let μ := orbitMix (rootProfile a) (rootProfile b) w
    SphereLaw μ ∧ SignInvariant μ ∧
      (∫ x, fourthSum x ∂μ) = (1-w)*energy a+w*energy b ∧
      (∫ x, countFun t x ∂μ) = (1-w)*((counted t a).card : ℝ)+w*((counted t b).card : ℝ) := by
  obtain ⟨hA, hAe, hAc⟩ := orbit_stats ha t
  obtain ⟨hB, hBe, hBc⟩ := orbit_stats hb t
  have h₁ : 0 ≤ 1-w := sub_nonneg.mpr hw.2
  have h₂ : 0 ≤ w := hw.1
  let := hA.probability
  let := hB.probability
  have mixIntegral {f : (Fin d → ℝ) → ℝ}
      (ha : Integrable f (orbit (rootProfile a))) (hb : Integrable f (orbit (rootProfile b))) :
      (∫ x, f x ∂orbitMix (rootProfile a) (rootProfile b) w) =
        (1-w)*(∫ x, f x ∂orbit (rootProfile a)) + w*(∫ x, f x ∂orbit (rootProfile b)) := by
    rw [orbitMix, integral_add_measure (ha.smul_measure ENNReal.ofReal_ne_top)
      (hb.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal h₁, ENNReal.toReal_ofReal h₂, smul_eq_mul, smul_eq_mul]
  refine ⟨⟨⟨?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [orbitMix, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h₁ h₂]
    simp
  · apply ae_add_measure_iff.mpr
    exact ⟨Measure.ae_smul_measure hA.sphere _, Measure.ae_smul_measure hB.sphere _⟩
  · intro σ
    rw [orbitMix, Measure.map_add _ _ (measurable_perm σ), Measure.map_smul _ (measurable_perm σ).aemeasurable,
      Measure.map_smul _ (measurable_perm σ).aemeasurable, hA.perm σ, hB.perm σ]
  · intro j
    rw [orbitMix, Measure.map_add _ _ (measurable_flip j), Measure.map_smul _ (measurable_flip j).aemeasurable,
      Measure.map_smul _ (measurable_flip j).aemeasurable, orbit_flip _ j, orbit_flip _ j]
  · rw [mixIntegral (integrable_fourthSum hA) (integrable_fourthSum hB), hAe, hBe]
  · rw [mixIntegral (integrable_countFun hA t) (integrable_countFun hB t), hAc, hBc]

/-- A signed-permutation orbit of a simplex profile is spherical and preserves
the closed threshold count almost surely. -/
theorem orbit_root_count {d : ℕ} {y : Fin d → ℝ} (hy : simplex y) (t : ℝ) :
    SphereLaw (orbit (rootProfile y)) ∧
      ∀ᵐ x ∂orbit (rootProfile y), (counted t (squared x)).card = (counted t y).card := by
  have h := (orbit_stats hy t).1
  refine ⟨h, ?_⟩
  have hm : Measurable (countFun t : (Fin d → ℝ) → ℝ) := by
    rw [show countFun t = _ from funext (countFun_eq t)]
    exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator (measurable_event i t))
  have hset : MeasurableSet {x : Fin d → ℝ | (counted t (squared x)).card = (counted t y).card} := by
    convert measurableSet_eq_fun hm (measurable_const :
      Measurable (fun _ : Fin d → ℝ => ((counted t y).card : ℝ))) using 1
    ext x
    simp [countFun]
  change ∀ᵐ x ∂(orbitUniform d).map (orbitPoint (rootProfile y)),
    (counted t (squared x)).card = (counted t y).card
  have hpoint : Measurable (orbitPoint (rootProfile y)) := Measurable.of_discrete
  rw [ae_map_iff hpoint.aemeasurable hset]
  exact ae_of_all _ (fun p => by rw [orbit_square hy, perm_count])

/-- Mixing the root profiles preserves spherical and sign symmetry and interpolates
their fourth moments. -/
theorem orbitMix_root_moment {d : ℕ} {a b : Fin d → ℝ} {w : ℝ} (ha : simplex a) (hb : simplex b)
    (hw : w ∈ Icc (0 : ℝ) 1) :
    let μ := orbitMix (rootProfile a) (rootProfile b) w
    SphereLaw μ ∧ SignInvariant μ ∧
      (∫ x, fourthSum x ∂μ) = (1-w)*energy a+w*energy b := by
  obtain ⟨h, hs, he, _⟩ := mix_stats ha hb hw 0
  exact ⟨h, hs, he⟩

/-- The possible scaled coordinate fourth moments are exactly the unit-simplex energy
interval. Each of the three boundary formulas gives the greatest actual closed tail,
attained by a mixture of two signed-permutation orbit laws on the unit sphere. -/
theorem sharp_closed_tail {d : ℕ} (i : Fin d) {t : ℝ} (ht : 0 < t)
    (ht₁ : t ≤ 1) (c : ℝ) :
    (∀ μ : Measure (Fin d → ℝ), SphereLaw μ →
      (d : ℝ)*(∫ x, (x i)^4 ∂μ) = c → c ∈ Icc (1/(d : ℝ)) 1) ∧
    (c ∈ Icc (1/(d : ℝ)) 1 → ∃ r, Boundary d t c r) ∧
    ∀ r, Boundary d t c r →
      (∀ μ : Measure (Fin d → ℝ), SphereLaw μ →
        (d : ℝ)*(∫ x, (x i)^4 ∂μ) = c → tail μ i t ≤ r/(d : ℝ)) ∧
      (∃ (a b : Fin d → ℝ) (w : ℝ), (∑ j, (a j)^2) = 1 ∧ (∑ j, (b j)^2) = 1 ∧
        w ∈ Icc (0 : ℝ) 1 ∧
        let μ := orbitMix a b w
        SphereLaw μ ∧ SignInvariant μ ∧
          (d : ℝ)*(∫ x, (x i)^4 ∂μ) = c ∧ tail μ i t = r/(d : ℝ)) := by
  have hd₀ : 0 < d := i.pos
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd₀
  refine ⟨?_, boundary_exists hd₀, ?_⟩
  · intro μ hm hc
    simpa only [integral_fourthSum hm i, hc] using law_range hm
  · intro r hr
    obtain ⟨a, b, w, ha, hb, hw, hq, hk, m, hs⟩ := boundary_profiles hd₀ ht ht₁ hr
    constructor
    · intro μ hm hc
      have he := law_support hm ((integral_fourthSum hm i).trans hc) hs
      rw [integral_countFun hm i t, mul_comm] at he
      exact (le_div_iff₀ hd').mpr he
    · obtain ⟨hm, hf, he, hi⟩ := mix_stats ha hb hw t
      refine ⟨rootProfile a, rootProfile b, w, ?_, ?_, hw, hm, hf, ?_, ?_⟩
      · simp [rootProfile, Real.sq_sqrt (ha.1 _), ha.2]
      · simp [rootProfile, Real.sq_sqrt (hb.1 _), hb.2]
      · exact (integral_fourthSum hm i).symm.trans (he.trans hq)
      · apply (eq_div_iff hd'.ne').mpr
        rw [mul_comm, ← integral_countFun hm i t, hi, hk]

end

end D5.S3.Topology.Measures.SphericalFourthTail
