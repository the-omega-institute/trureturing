/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Shooting/Midpoint
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Midpoint. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Edge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section

open Set
open scoped BigOperators

namespace Pineda42339

def legValue (k β A s : ℝ) : ℝ :=
  β * Real.cos (k * s) + A * Real.sin (k * s)

theorem legValue_eq_edgeProfile (k β A s : ℝ) :
    legValue k β A s = (edgeProfile k (β, -A) s).1 := by
  simp only [legValue, edgeProfile, rotate]
  ring

/-- The Cauchy coefficient conditions at the center and at the Neumann tips. -/
def StarMode {ι : Type*} [Fintype ι] (length : ι → ℝ) (k β : ℝ) (amplitude : ι → ℝ) : Prop :=
  (∑ i, amplitude i) = 0 ∧
    ∀ i, (edgeProfile k (β, -amplitude i) (length i)).2 = 0

theorem midpoint_mode_coefficients {ι : Type*} [Fintype ι] {h : ℝ}
    (hh : 0 < h) (length : ι → ℝ) (hfit : ∀ i, length i ∈ Ioc 0 h)
    (hLong : ∃ i, length i = h) {β : ℝ} {A : ι → ℝ}
    (hm : StarMode length (Real.pi / (h + h)) β A) :
    β = 0 ∧ ∀ i, A i ≠ 0 → length i = h := by
  let k := Real.pi / (h + h)
  have hkh : k * h = Real.pi / 2 := by
    dsimp [k]
    field_simp [hh.ne']
    ring
  obtain ⟨i, hi⟩ := hLong
  have hNe := hm.2 i
  change (edgeProfile k (β, -A i) (length i)).2 = 0 at hNe
  rw [hi] at hNe
  have hβ : β = 0 := by simpa [edgeProfile, rotate, hkh] using hNe
  refine ⟨hβ, ?_⟩
  intro j hj
  by_contra! hjl
  have hjlt := lt_of_le_of_ne (hfit j).2 hjl
  have hk : 0 < k := div_pos Real.pi_pos (add_pos hh hh)
  have hlj : k * length j < Real.pi / 2 := by
    simpa only [hkh] using mul_lt_mul_of_pos_left hjlt hk
  have hcos : 0 < Real.cos (k * length j) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [mul_pos hk (hfit j).1, Real.pi_pos], hlj⟩
  have hNe' := hm.2 j
  change (edgeProfile k (β, -A j) (length j)).2 = 0 at hNe'
  rw [hβ] at hNe'
  exact (mul_ne_zero hcos.ne' (neg_ne_zero.mpr hj))
    (by simpa only [edgeProfile, rotate, mul_zero, zero_add] using hNe')

theorem exists_midpoint_star_mode {ι : Type*} [Fintype ι] {h : ℝ}
    (hh : 0 < h) (length : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (hi : length i = h) (hj : length j = h) :
    ∃ A : ι → ℝ, A i = 1 ∧ A j = -1 ∧ StarMode length (Real.pi / (h + h)) 0 A := by
  classical
  let A := fun p => (if p = i then (1 : ℝ) else 0) - (if p = j then 1 else 0)
  have hkh : Real.pi / (h + h) * h = Real.pi / 2 := by
    field_simp [hh.ne']
    ring
  refine ⟨A, by simp [A, hij], by simp [A, Ne.symm hij], ⟨?_, ?_⟩⟩
  · simp [A, Finset.sum_sub_distrib]
  · intro p
    by_cases hpi : p = i
    · subst p
      simp [edgeProfile, rotate, hi, hkh]
    · by_cases hpj : p = j
      · subst p
        simp [edgeProfile, rotate, hj, hkh]
      · simp [edgeProfile, rotate, A, hpi, hpj]

private lemma opposite_signs_of_sum_zero {ι : Type*} [Fintype ι] (A : ι → ℝ)
    (hsum : (∑ i, A i) = 0) (hne : ∃ i, A i ≠ 0) :
    (∃ i, 0 < A i) ∧ ∃ j, A j < 0 := by
  classical
  obtain ⟨p, hp⟩ := hne
  constructor
  · by_contra! h
    have hs : 0 < ∑ i, -A i := Finset.sum_pos'
      (fun i _ => neg_nonneg.mpr (h i))
      ⟨p, Finset.mem_univ p, neg_pos.mpr (lt_of_le_of_ne (h p) hp)⟩
    rw [Finset.sum_neg_distrib, hsum, neg_zero] at hs
    exact (lt_irrefl 0) hs
  · by_contra! h
    have hs : 0 < ∑ i, A i :=
      Finset.sum_pos' (fun i _ => h i) ⟨p, Finset.mem_univ p, lt_of_le_of_ne (h p) hp.symm⟩
    rw [hsum] at hs
    exact (lt_irrefl 0) hs

private theorem midpoint_max_tip {ι : Type*} [Fintype ι] {h : ℝ}
    (hh : 0 < h) {length : ι → ℝ} (hfit : ∀ i, length i ∈ Ioc 0 h)
    {A : ι → ℝ} (hshort : ∀ i, A i ≠ 0 → length i = h)
    (hpos : ∃ i, 0 < A i) {i : ι} {s : ℝ} (hs : s ∈ Icc 0 (length i))
    (hmax : ∀ j t, t ∈ Icc 0 (length j) →
      legValue (Real.pi / (h + h)) 0 (A j) t ≤ legValue (Real.pi / (h + h)) 0 (A i) s) :
    s = h ∧ 0 < A i := by
  let k := Real.pi / (h + h)
  have hk : 0 < k := div_pos Real.pi_pos (add_pos hh hh)
  have hkh : k * h = Real.pi / 2 := by
    dsimp [k]
    field_simp [hh.ne']
    ring
  obtain ⟨j, hj⟩ := hpos
  have hlj := hshort j hj.ne'
  have hcomp := hmax j h ⟨hh.le, hlj.ge⟩
  change legValue k 0 (A j) h ≤ legValue k 0 (A i) s at hcomp
  simp only [legValue, zero_mul, zero_add, hkh, Real.sin_pi_div_two, mul_one] at hcomp
  have hangle : k * s ∈ Icc 0 (Real.pi / 2) := by
    refine ⟨mul_nonneg hk.le hs.1, ?_⟩
    rw [← hkh]
    exact mul_le_mul_of_nonneg_left (hs.2.trans (hfit i).2) hk.le
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hangle.1 (by linarith [hangle.2, Real.pi_pos])
  have hi := pos_of_mul_pos_left (hj.trans_le hcomp) hsin
  have hil := hshort i hi.ne'
  refine ⟨?_, hi⟩
  by_contra! hne
  have hlt : s < h := lt_of_le_of_ne (hs.2.trans hil.le) hne
  have hsinlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (x := k * s) (y := k * h) (by linarith [hangle.1, Real.pi_pos])
    hkh.le (mul_lt_mul_of_pos_left hlt hk)
  have hcomp' := hmax i h ⟨hh.le, hil.ge⟩
  change legValue k 0 (A i) h ≤ legValue k 0 (A i) s at hcomp'
  simp only [legValue, zero_mul, zero_add] at hcomp'
  exact (not_lt_of_ge hcomp') (mul_lt_mul_of_pos_left hsinlt hi)

/-- Any two opposite extrema of any nonzero midpoint mode lie at full-length
tips on different legs. The assertion quantifies over all ties. -/
theorem midpoint_star_all_extrema {ι : Type*} [Fintype ι] {h : ℝ}
    (hh : 0 < h) (length : ι → ℝ) (hfit : ∀ i, length i ∈ Ioc 0 h)
    (hLong : ∃ i, length i = h) {β : ℝ} {A : ι → ℝ}
    (hm : StarMode length (Real.pi / (h + h)) β A)
    (hne : β ≠ 0 ∨ ∃ i, A i ≠ 0)
    {i j : ι} {s t : ℝ} (hs : s ∈ Icc 0 (length i)) (ht : t ∈ Icc 0 (length j))
    (hmax : ∀ p u, u ∈ Icc 0 (length p) →
      legValue (Real.pi / (h + h)) β (A p) u ≤ legValue (Real.pi / (h + h)) β (A i) s)
    (hmin : ∀ p u, u ∈ Icc 0 (length p) →
      legValue (Real.pi / (h + h)) β (A j) t ≤ legValue (Real.pi / (h + h)) β (A p) u) :
    s = h ∧ t = h ∧ i ≠ j ∧ s + t = h + h := by
  obtain ⟨hβ, hshort⟩ := midpoint_mode_coefficients hh length hfit hLong hm
  obtain ⟨hpos, hneg⟩ := opposite_signs_of_sum_zero A hm.1 (hne.resolve_left (not_not_intro hβ))
  rw [hβ] at hmax hmin
  obtain ⟨hs', hi⟩ := midpoint_max_tip hh hfit hshort hpos hs hmax
  have hshort' (p : ι) (hp : -A p ≠ 0) : length p = h := hshort p (neg_ne_zero.mp hp)
  have hpos' : ∃ p, 0 < -A p := by
    obtain ⟨p, hp⟩ := hneg
    exact ⟨p, neg_pos.mpr hp⟩
  have hmax' (p : ι) (u : ℝ) (hu : u ∈ Icc 0 (length p)) :
      legValue (Real.pi / (h + h)) 0 (-A p) u ≤ legValue (Real.pi / (h + h)) 0 (-A j) t := by
    simpa [legValue, neg_mul] using neg_le_neg (hmin p u hu)
  obtain ⟨ht', hj⟩ := midpoint_max_tip hh hfit hshort' hpos' ht hmax'
  refine ⟨hs', ht', ?_, by rw [hs', ht']⟩
  rintro rfl
  linarith

end Pineda42339
