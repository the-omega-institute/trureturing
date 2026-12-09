/- GID: D5/S3/Combinatorics/Graph/Kneser/LayerArithmetic
   generality: G
   mirror-B: none(waiver:covered-by-kneser-tameness-blueprint)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Class edge tests and Hall obstructions for Kneser graph layers. -/

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Choose.Basic

/-! Arithmetic of the neighbourhood classes for Question 9.1 of Mijailovic–Petrache. -/

namespace D5.S3.Combinatorics.Graph.Kneser.LayerArithmetic

/-- Distance as a function of the intersection size. -/
private def D (r k t : ℕ) : ℕ :=
  min (2 * ((k - t) ⌈/⌉ r)) (2 * (t ⌈/⌉ r) + 1)

def pairDist (r s h : ℕ) : ℕ := D r (s + h) s

def neighbourDist (r s h i : ℕ) : ℕ := D r (s + h) (h - i)

def Feasible (r h i : ℕ) : Prop := i ≤ r ∧ i ≤ h

/-- Minimum over all distances between opposite neighbourhood classes. -/
def M (r s h i j : ℕ) : ℕ :=
  min (2 * ((h - min i j) ⌈/⌉ r)) (2 * ((s + i + j - r) ⌈/⌉ r) + 1)

def classSize (r s h i : ℕ) : ℕ := h.choose i * (s + r).choose (s + i)

private def Geodesic (r s h i : ℕ) : Prop :=
  Feasible r h i ∧ neighbourDist r s h i + 1 = pairDist r s h

def Star (r s h i : ℕ) : Prop :=
  Feasible r h i ∧ neighbourDist r s h i = pairDist r s h

def Plus (r s h i : ℕ) : Prop :=
  Feasible r h i ∧ neighbourDist r s h i = pairDist r s h + 1

def MinusEdge (r s h i j : ℕ) : Prop :=
  Star r s h i ∧ Star r s h j ∧ M r s h i j + 1 = pairDist r s h

def ZeroEdge (r s h i j : ℕ) : Prop :=
  Plus r s h i ∧ Plus r s h j ∧ M r s h i j = pairDist r s h

private def MinusLayer (r s h i : ℕ) : Prop := ∃ j, MinusEdge r s h i j

def ZeroLayer (r s h i : ℕ) : Prop := ∃ j, ZeroEdge r s h i j

/-- Both classes must remain after the distance-`d` witnesses are removed. -/
def OneEdge (r s h i j : ℕ) : Prop :=
  Plus r s h i ∧ Plus r s h j ∧ ¬ ZeroLayer r s h i ∧ ¬ ZeroLayer r s h j ∧
    M r s h i j = pairDist r s h + 1

private def OneLayer (r s h i : ℕ) : Prop := ∃ j, OneEdge r s h i j

def MixedEdge (r s h i j : ℕ) : Prop :=
  ((Star r s h i ∧ Plus r s h j) ∨ (Plus r s h i ∧ Star r s h j)) ∧
    M r s h i j = pairDist r s h

def Exceptional (r s h : ℕ) : Prop := r = 2 ∧ s % 2 = 1 ∧ h = s + 1

theorem M_comm (r s h i j : ℕ) : M r s h i j = M r s h j i := by
  unfold M
  rw [min_comm i j, Nat.add_right_comm s i j]

private theorem ceil_le {r x q : ℕ} (hr : 0 < r) :
    x ⌈/⌉ r ≤ q ↔ x ≤ r * q := ceilDiv_le_iff_le_mul hr

private theorem ceil_sub_le {r x q : ℕ} (hr : 0 < r) :
    (x - r) ⌈/⌉ r ≤ q ↔ x ≤ r * q + r := by
  rw [ceil_le hr]
  omega

private theorem ceil_eq_succ {r x q : ℕ} (hr : 0 < r)
    (hl : r * q < x) (hu : x ≤ r * q + r) : x ⌈/⌉ r = q + 1 := by
  have h₁ : ¬ x ⌈/⌉ r ≤ q := mt (ceil_le hr).mp (by omega)
  have h₂ : x ⌈/⌉ r ≤ q + 1 := (ceil_le hr).mpr (by simpa [Nat.mul_succ] using hu)
  omega

private theorem ceil_le_add_one {r x y : ℕ} (hr : 0 < r) (h : x ≤ y + r) :
    x ⌈/⌉ r ≤ (y ⌈/⌉ r) + 1 := by
  apply (ceil_le hr).mpr
  rw [Nat.mul_succ]
  have hy := (ceil_le hr).mp (show y ⌈/⌉ r ≤ y ⌈/⌉ r from le_rfl)
  omega

private theorem pairDist_eq (r s h : ℕ) :
    pairDist r s h = min (2 * (h ⌈/⌉ r)) (2 * (s ⌈/⌉ r) + 1) := by
  simp [pairDist, D]

private theorem neighbourDist_eq {r s h i : ℕ} (hi : i ≤ h) :
    neighbourDist r s h i = min (2 * ((s + i) ⌈/⌉ r)) (2 * ((h - i) ⌈/⌉ r) + 1) := by
  unfold neighbourDist D
  rw [show s + h - (h - i) = s + i by omega]

/-- Arithmetic lower bound for every witness test involving class `i`. -/
private theorem neighbourDist_le_M_add_one {r s h i j : ℕ} (hr : 0 < r)
    (hi : Feasible r h i) :
    neighbourDist r s h i ≤ M r s h i j + 1 := by
  rw [neighbourDist_eq hi.2]
  have hEven : (h - i) ⌈/⌉ r ≤ (h - min i j) ⌈/⌉ r := by
    apply (gc_mul_ceilDiv hr).monotone_l
    have := min_le_left i j
    omega
  have hOdd : (s + i) ⌈/⌉ r ≤ ((s + i + j - r) ⌈/⌉ r) + 1 :=
    ceil_le_add_one hr (by omega)
  have h₁ := min_le_right (2 * ((s + i) ⌈/⌉ r)) (2 * ((h - i) ⌈/⌉ r) + 1)
  have h₂ := min_le_left (2 * ((s + i) ⌈/⌉ r)) (2 * ((h - i) ⌈/⌉ r) + 1)
  unfold M
  omega

/-- The even and odd parameter ranges in the symbolic case split. -/
private theorem parameter_split {r s h : ℕ} (hr : 0 < r) (hh : 0 < h) :
    (∃ p v u, 0 < v ∧ v ≤ r ∧ 0 < u ∧ h = r * p + v ∧ s = r * p + u) ∨
    (∃ q e v, e < r ∧ 0 < v ∧ s + e = r * q ∧ h = r * q + v) := by
  let a := s ⌈/⌉ r
  let b := h ⌈/⌉ r
  have ha : s ≤ r * a := (ceil_le hr).mp le_rfl
  have hb : h ≤ r * b := (ceil_le hr).mp le_rfl
  by_cases hab : b ≤ a
  · left
    have hb0 : 0 < b := by
      by_contra! hz
      have : b = 0 := by omega
      simp [this] at hb
      omega
    obtain ⟨p, hp⟩ : ∃ p, b = p + 1 := ⟨b - 1, by omega⟩
    have hlow : r * p < h := by
      by_contra! hn
      have : b ≤ p := (ceil_le hr).mpr hn
      omega
    have slow : r * p < s := by
      by_contra! hn
      have : a ≤ p := (ceil_le hr).mpr hn
      omega
    rw [hp, Nat.mul_succ] at hb
    exact ⟨p, h - r * p, s - r * p, by omega, by omega, by omega, by omega, by omega⟩
  · right
    have hlow : r * a < h := by
      by_contra! hn
      exact hab ((ceil_le hr).mpr hn)
    have he : r * a - s < r := by
      cases hq : a with
      | zero => simp [hr]
      | succ p =>
        have slow : r * p < s := by
          by_contra! hn
          have : a ≤ p := (ceil_le hr).mpr hn
          omega
        rw [Nat.mul_succ]
        omega
    exact ⟨a, r * a - s, h - r * a, he, by omega, by omega, by omega⟩

private theorem ceil_ge {r x q : ℕ} (hr : 0 < r)
    (hx : r * q < x + r) : q ≤ x ⌈/⌉ r := by
  cases q with
  | zero => exact Nat.zero_le _
  | succ p =>
    rw [Nat.mul_succ] at hx
    have hn : ¬ x ⌈/⌉ r ≤ p := mt (ceil_le hr).mp (by omega)
    omega

private theorem even_pairDist {r p u v : ℕ} (hr : 0 < r)
    (hv : 0 < v) (hvr : v ≤ r) (hu : 0 < u) :
    pairDist r (r * p + u) (r * p + v) = 2 * (p + 1) := by
  rw [pairDist_eq, ceil_eq_succ hr (q := p) (by omega) (by omega)]
  have h : ¬ (r * p + u) ⌈/⌉ r ≤ p := mt (ceil_le hr).mp (by omega)
  omega

private theorem even_neighbourDist {r p u v i : ℕ} (hr : 0 < r)
    (hv : 0 < v) (hvr : v ≤ r) (hu : 0 < u)
    (hi : Feasible r (r * p + v) i) :
    neighbourDist r (r * p + u) (r * p + v) i =
      if v ≤ i then 2 * p + 1
      else if u + i ≤ r then 2 * (p + 1) else 2 * (p + 1) + 1 := by
  rw [neighbourDist_eq hi.2]
  have he : ¬ (r * p + u + i) ⌈/⌉ r ≤ p := mt (ceil_le hr).mp (by omega)
  by_cases hvi : v ≤ i
  · rw [ite_eq_left hvi]
    have ho : (r * p + v - i) ⌈/⌉ r = p := by
      apply le_antisymm ((ceil_le hr).mpr (by omega))
      exact ceil_ge hr (by have := hi.1; omega)
    rw [ho]
    omega
  · rw [ite_eq_right hvi, ceil_eq_succ hr (x := r * p + v - i) (q := p) (by omega) (by omega)]
    by_cases hui : u + i ≤ r
    · rw [ite_eq_left hui, ceil_eq_succ hr (x := r * p + u + i) (q := p) (by omega) (by omega)]
      omega
    · rw [ite_eq_right hui]
      have hn : ¬ (r * p + u + i) ⌈/⌉ r ≤ p + 1 := by
        rw [ceil_le hr, Nat.mul_succ]
        omega
      omega

/-- The three initial neighbourhood classes when the pair distance is even. -/
private theorem even_neighbourhood {r p u v i : ℕ} (hr : 0 < r)
    (hv : 0 < v) (hvr : v ≤ r) (hu : 0 < u) :
    (Geodesic r (r * p + u) (r * p + v) i ↔ Feasible r (r * p + v) i ∧ v ≤ i) ∧
    (Star r (r * p + u) (r * p + v) i ↔
      Feasible r (r * p + v) i ∧ i < v ∧ u + i ≤ r) ∧
    (Plus r (r * p + u) (r * p + v) i ↔
      Feasible r (r * p + v) i ∧ i < v ∧ r < u + i) := by
  unfold Geodesic Star Plus
  by_cases hi : Feasible r (r * p + v) i
  · rw [even_pairDist hr hv hvr hu, even_neighbourDist hr hv hvr hu hi]
    by_cases hx : v ≤ i <;> by_cases hy : u + i ≤ r <;> simp [hi, hx, hy] <;> omega
  · simp [hi]

private theorem even_minusEdge {r p u v i j : ℕ} (hr : 0 < r)
    (hv : 0 < v) (hvr : v ≤ r) (hu : 0 < u)
    (hi : Star r (r * p + u) (r * p + v) i)
    (hj : Star r (r * p + u) (r * p + v) j) :
    MinusEdge r (r * p + u) (r * p + v) i j ↔ u + i + j ≤ r := by
  have hil := ((even_neighbourhood hr hv hvr hu).2.1.mp hi).2.1
  have hlower := neighbourDist_le_M_add_one (s := r * p + u) (j := j) hr hi.1
  rw [hi.2, even_pairDist hr hv hvr hu] at hlower
  unfold MinusEdge
  simp only [hi, hj, true_and, even_pairDist hr hv hvr hu]
  unfold M at hlower ⊢
  rw [ceil_eq_succ hr (x := r * p + v - min i j) (q := p)
    (by have := min_le_left i j; omega) (by omega)] at hlower ⊢
  have ht := ceil_sub_le (x := r * p + u + i + j) (q := p) hr
  omega

private theorem even_zeroEdge {r p u v i j : ℕ} (hr : 0 < r)
    (hv : 0 < v) (hvr : v ≤ r) (hu : 0 < u)
    (hi : Plus r (r * p + u) (r * p + v) i)
    (hj : Plus r (r * p + u) (r * p + v) j) :
    ZeroEdge r (r * p + u) (r * p + v) i j := by
  have hil := ((even_neighbourhood hr hv hvr hu).2.2.mp hi).2.1
  have hlower := neighbourDist_le_M_add_one (s := r * p + u) (j := j) hr hi.1
  rw [hi.2, even_pairDist hr hv hvr hu] at hlower
  refine ⟨hi, hj, ?_⟩
  rw [even_pairDist hr hv hvr hu]
  have hupp : M r (r * p + u) (r * p + v) i j ≤ 2 * (p + 1) := by
    unfold M
    rw [ceil_eq_succ hr (x := r * p + v - min i j) (q := p)
      (by have := min_le_left i j; omega) (by omega)]
    exact min_le_left _ _
  omega

private theorem odd_pairDist {r s q e v : ℕ} (hr : 0 < r)
    (he : e < r) (hv : 0 < v) (hs : s + e = r * q) :
    pairDist r s (r * q + v) = 2 * q + 1 := by
  have hsc : s ⌈/⌉ r = q :=
    le_antisymm ((ceil_le hr).mpr (by omega)) (ceil_ge hr (by omega))
  have hhc : ¬ (r * q + v) ⌈/⌉ r ≤ q := mt (ceil_le hr).mp (by omega)
  rw [pairDist_eq, hsc]
  omega

private theorem odd_neighbourDist {r s q e v i : ℕ} (hr : 0 < r)
    (he : e < r) (hv : 0 < v) (hs : s + e = r * q)
    (hi : Feasible r (r * q + v) i) :
    neighbourDist r s (r * q + v) i =
      if i ≤ e then 2 * q else if v ≤ i then 2 * q + 1 else 2 * q + 2 := by
  rw [neighbourDist_eq hi.2]
  have hir := hi.1
  have ho : q ≤ (r * q + v - i) ⌈/⌉ r := ceil_ge hr (by omega)
  by_cases hie : i ≤ e
  · rw [ite_eq_left hie]
    have hsc : (s + i) ⌈/⌉ r = q :=
      le_antisymm ((ceil_le hr).mpr (by omega)) (ceil_ge hr (by omega))
    rw [hsc]
    omega
  · rw [ite_eq_right hie, ceil_eq_succ hr (x := s + i) (q := q) (by omega) (by omega)]
    have h := ceil_le (x := r * q + v - i) (q := q) hr
    split <;> omega

/-- The three initial neighbourhood classes when the pair distance is odd. -/
private theorem odd_neighbourhood {r s q e v i : ℕ} (hr : 0 < r)
    (he : e < r) (hv : 0 < v) (hs : s + e = r * q) :
    (Geodesic r s (r * q + v) i ↔ Feasible r (r * q + v) i ∧ i ≤ e) ∧
    (Star r s (r * q + v) i ↔ Feasible r (r * q + v) i ∧ e < i ∧ v ≤ i) ∧
    (Plus r s (r * q + v) i ↔ Feasible r (r * q + v) i ∧ e < i ∧ i < v) := by
  unfold Geodesic Star Plus
  by_cases hi : Feasible r (r * q + v) i
  · rw [odd_pairDist hr he hv hs, odd_neighbourDist hr he hv hs hi]
    by_cases hx : i ≤ e <;> by_cases hy : v ≤ i <;> simp [hi, hx, hy] <;> omega
  · simp [hi]

private theorem odd_minusEdge {r s q e v i j : ℕ} (hr : 0 < r)
    (he : e < r) (hv : 0 < v) (hs : s + e = r * q)
    (hi : Star r s (r * q + v) i) (hj : Star r s (r * q + v) j) :
    MinusEdge r s (r * q + v) i j := by
  have hiv := ((odd_neighbourhood hr he hv hs).2.1.mp hi).2.2
  have hjv := ((odd_neighbourhood hr he hv hs).2.1.mp hj).2.2
  have hlower := neighbourDist_le_M_add_one (s := s) (j := j) hr hi.1
  rw [hi.2, odd_pairDist hr he hv hs] at hlower
  refine ⟨hi, hj, ?_⟩
  rw [odd_pairDist hr he hv hs]
  have hm : M r s (r * q + v) i j ≤ 2 * q := by
    unfold M
    have h : (r * q + v - min i j) ⌈/⌉ r ≤ q := (ceil_le hr).mpr (by omega)
    exact (min_le_left _ _).trans (by omega)
  omega

private theorem odd_plus_distance {r s q e v i j : ℕ} (hr : 0 < r)
    (he : e < r) (hv : 0 < v) (hs : s + e = r * q) (hi : Plus r s (r * q + v) i) :
    M r s (r * q + v) i j = pairDist r s (r * q + v) ↔ i + j ≤ r + e := by
  have hiv := ((odd_neighbourhood hr he hv hs).2.2.mp hi).2.2
  have hlower := neighbourDist_le_M_add_one (s := s) (j := j) hr hi.1
  rw [hi.2, odd_pairDist hr he hv hs] at hlower
  rw [odd_pairDist hr he hv hs]
  unfold M at hlower ⊢
  have ht := ceil_sub_le (x := s + i + j) (q := q) hr
  have hn : ¬ (r * q + v - min i j) ⌈/⌉ r ≤ q := by
    rw [ceil_le hr]
    have := min_le_left i j
    omega
  omega

private theorem odd_oneEdge {r s q e v i j : ℕ} (hr : 0 < r)
    (he : e < r) (hv : 0 < v) (hs : s + e = r * q)
    (hi : Plus r s (r * q + v) i) (hj : Plus r s (r * q + v) j)
    (hzi : ¬ ZeroLayer r s (r * q + v) i) (hzj : ¬ ZeroLayer r s (r * q + v) j) :
    OneEdge r s (r * q + v) i j ↔ v ≤ min i j + r := by
  have hlower := neighbourDist_le_M_add_one (s := s) (j := j) hr hi.1
  rw [hi.2, odd_pairDist hr he hv hs] at hlower
  have hne : M r s (r * q + v) i j ≠ 2 * q + 1 := by
    intro hm
    exact hzi ⟨j, hi, hj, hm.trans (odd_pairDist hr he hv hs).symm⟩
  unfold OneEdge
  simp only [hi, hj, hzi, hzj, not_false_eq_true, true_and, odd_pairDist hr he hv hs]
  unfold M at hlower hne ⊢
  have hc := ceil_le (x := r * q + v - min i j) (q := q + 1) hr
  rw [Nat.mul_succ] at hc
  omega

private theorem even_minusLayer_iff_star {r p u v i : ℕ} (hr : 0 < r)
    (hv : 0 < v) (hvr : v ≤ r) (hu : 0 < u) :
    MinusLayer r (r * p + u) (r * p + v) i ↔ Star r (r * p + u) (r * p + v) i := by
  constructor
  · rintro ⟨_, hi, _, _⟩
    exact hi
  · intro hi
    have hui := ((even_neighbourhood hr hv hvr hu).2.1.mp hi).2.2
    have hzero : Star r (r * p + u) (r * p + v) 0 :=
      (even_neighbourhood hr hv hvr hu).2.1.mpr
        ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, hv, by omega⟩
    exact ⟨0, (even_minusEdge hr hv hvr hu hi hzero).mpr (by omega)⟩

private theorem even_zeroLayer_iff_plus {r p u v i : ℕ} (hr : 0 < r)
    (hv : 0 < v) (hvr : v ≤ r) (hu : 0 < u) :
    ZeroLayer r (r * p + u) (r * p + v) i ↔ Plus r (r * p + u) (r * p + v) i := by
  constructor
  · rintro ⟨_, hi, _, _⟩
    exact hi
  · exact fun hi => ⟨i, even_zeroEdge hr hv hvr hu hi hi⟩

private theorem even_oneLayer_empty {r p u v i : ℕ} (hr : 0 < r)
    (hv : 0 < v) (hvr : v ≤ r) (hu : 0 < u) :
    ¬ OneLayer r (r * p + u) (r * p + v) i := by
  rintro ⟨_, hi, _, hn, _, _⟩
  exact hn ((even_zeroLayer_iff_plus hr hv hvr hu).mpr hi)

private theorem odd_minusLayer_iff_star {r s q e v i : ℕ} (hr : 0 < r)
    (he : e < r) (hv : 0 < v) (hs : s + e = r * q) :
    MinusLayer r s (r * q + v) i ↔ Star r s (r * q + v) i := by
  constructor
  · rintro ⟨_, hi, _, _⟩
    exact hi
  · exact fun hi => ⟨i, odd_minusEdge hr he hv hs hi hi⟩

private theorem odd_zeroLayer_iff {r s q e v i : ℕ} (hr : 0 < r) (hr₂ : r ≤ 2)
    (he : e < r) (hv : 0 < v) (hs : s + e = r * q) :
    ZeroLayer r s (r * q + v) i ↔
      Plus r s (r * q + v) i ∧ r = 2 ∧ e = 0 ∧ i = 1 := by
  constructor
  · rintro ⟨j, hi, hj, hij⟩
    have hie := ((odd_neighbourhood hr he hv hs).2.2.mp hi).2.1
    have hje := ((odd_neighbourhood hr he hv hs).2.2.mp hj).2.1
    have hij' := (odd_plus_distance hr he hv hs hi).mp hij
    exact ⟨hi, by omega, by omega, by omega⟩
  · rintro ⟨hi, hr', he', hi'⟩
    exact ⟨i, hi, hi, (odd_plus_distance hr he hv hs hi).mpr (by omega)⟩

private theorem odd_oneLayer_iff {r s q e v i : ℕ} (hr : 0 < r)
    (he : e < r) (hv : 0 < v) (hs : s + e = r * q) :
    OneLayer r s (r * q + v) i ↔
      Plus r s (r * q + v) i ∧ ¬ ZeroLayer r s (r * q + v) i ∧ v ≤ i + r := by
  constructor
  · rintro ⟨j, hij⟩
    have ⟨hi, hj, hzi, hzj, _⟩ := hij
    have hm := (odd_oneEdge hr he hv hs hi hj hzi hzj).mp hij
    exact ⟨hi, hzi, by have := min_le_left i j; omega⟩
  · rintro ⟨hi, hzi, hm⟩
    exact ⟨i, (odd_oneEdge hr he hv hs hi hi hzi hzi).mpr (by simpa using hm)⟩

private theorem odd_mixedEdge_empty {r s q e v i j : ℕ} (hr : 0 < r) (hr₂ : r ≤ 2)
    (he : e < r) (hv : 0 < v) (hs : s + e = r * q) :
    ¬ MixedEdge r s (r * q + v) i j := by
  have impossible (a b : ℕ) (ha : Star r s (r * q + v) a)
      (hb : Plus r s (r * q + v) b)
      (hab : M r s (r * q + v) b a = pairDist r s (r * q + v)) : False := by
    have ⟨_, hae, hav⟩ := (odd_neighbourhood hr he hv hs).2.1.mp ha
    have ⟨_, hbe, hbv⟩ := (odd_neighbourhood hr he hv hs).2.2.mp hb
    have hsum := (odd_plus_distance hr he hv hs hb).mp hab
    omega
  rintro ⟨⟨hi, hj⟩ | ⟨hi, hj⟩, hij⟩
  · exact impossible i j hi hj ((M_comm _ _ _ j i).trans hij)
  · exact impossible j i hj hi hij

private theorem even_self_minus_failure {r p u v i : ℕ} (hr : 0 < r) (hr₂ : r ≤ 2)
    (hv : 0 < v) (hvr : v ≤ r) (hu : 0 < u)
    (hi : Star r (r * p + u) (r * p + v) i) :
    ¬ MinusEdge r (r * p + u) (r * p + v) i i ↔
      r = 2 ∧ v = 2 ∧ u = 1 ∧ i = 1 := by
  rw [even_minusEdge hr hv hvr hu hi hi]
  have ⟨_, hiv, hui⟩ := (even_neighbourhood hr hv hvr hu).2.1.mp hi
  omega

/-- The three same-class witness tests and the mixed-edge covering condition. -/
private theorem small_r_witnesses {r s h : ℕ} (hr : 0 < r) (hr₂ : r ≤ 2) (hh : 0 < h) :
    (∀ i, MinusLayer r s h i → ¬ (Exceptional r s h ∧ i = 1) → MinusEdge r s h i i) ∧
    (∀ i, ZeroLayer r s h i → ZeroEdge r s h i i) ∧
    (∀ i, OneLayer r s h i → OneEdge r s h i i) ∧
    (∀ i j, MixedEdge r s h i j → ZeroLayer r s h i ∨ ZeroLayer r s h j) := by
  rcases parameter_split (s := s) hr hh with ⟨p, v, u, hv, hvr, hu, rfl, rfl⟩ |
    ⟨q, e, v, he, hv, hs, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi hex
      have hstar := (even_minusLayer_iff_star hr hv hvr hu).mp hi
      by_contra hself
      obtain ⟨rfl, rfl, rfl, rfl⟩ := (even_self_minus_failure hr hr₂ hv hvr hu hstar).mp hself
      exact hex ⟨⟨rfl, by omega, by omega⟩, rfl⟩
    · intro i hi
      have hplus := (even_zeroLayer_iff_plus hr hv hvr hu).mp hi
      exact even_zeroEdge hr hv hvr hu hplus hplus
    · exact fun _ hi => (even_oneLayer_empty hr hv hvr hu hi).elim
    · rintro i j ⟨⟨_, hj⟩ | ⟨hi, _⟩, _⟩
      · exact Or.inr ((even_zeroLayer_iff_plus hr hv hvr hu).mpr hj)
      · exact Or.inl ((even_zeroLayer_iff_plus hr hv hvr hu).mpr hi)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi _
      have hstar := (odd_minusLayer_iff_star hr he hv hs).mp hi
      exact odd_minusEdge hr he hv hs hstar hstar
    · intro i hi
      have ⟨hplus, hr', he', hi'⟩ := (odd_zeroLayer_iff hr hr₂ he hv hs).mp hi
      exact ⟨hplus, hplus, (odd_plus_distance hr he hv hs hplus).mpr (by omega)⟩
    · intro i hi
      have ⟨hplus, hzi, hm⟩ := (odd_oneLayer_iff hr he hv hs).mp hi
      exact (odd_oneEdge hr he hv hs hplus hplus hzi hzi).mpr (by simpa using hm)
    · exact fun _ _ hm => (odd_mixedEdge_empty hr hr₂ he hv hs hm).elim

/-- In the exception, class 1 in layer `−1` reaches exactly class 0. -/
theorem exceptional_minusEdge_iff {r s h j : ℕ} (hex : Exceptional r s h) :
    MinusEdge r s h 1 j ↔ j = 0 := by
  obtain ⟨rfl, hs, rfl⟩ := hex
  obtain ⟨p, rfl⟩ : ∃ p, s = 2 * p + 1 := ⟨s / 2, by omega⟩
  rw [show 2 * p + 1 + 1 = 2 * p + 2 by omega]
  have hOne : Star 2 (2 * p + 1) (2 * p + 2) 1 :=
    (even_neighbourhood (by decide) (by decide) (by decide) (by decide)).2.1.mpr
      ⟨⟨by decide, by omega⟩, by decide, by decide⟩
  have hZero : Star 2 (2 * p + 1) (2 * p + 2) 0 :=
    (even_neighbourhood (by decide) (by decide) (by decide) (by decide)).2.1.mpr
      ⟨⟨by decide, by omega⟩, by decide, by decide⟩
  constructor
  · intro hj
    have hh := (even_minusEdge (by decide) (by decide) (by decide) (by decide) hOne hj.2.1).mp hj
    omega
  · rintro rfl
    exact (even_minusEdge (by decide) (by decide) (by decide) (by decide) hOne hZero).mpr (by decide)

theorem exceptional_classSize {r s h : ℕ} (hex : Exceptional r s h) :
    classSize r s h 1 = 2 * classSize r s h 0 ∧ classSize r s h 0 < classSize r s h 1 := by
  obtain ⟨rfl, _, rfl⟩ := hex
  have hchoose := Nat.choose_succ_right_eq (s + 2) s
  have hsub : s + 2 - s = 2 := by omega
  rw [hsub] at hchoose
  have heq : classSize 2 s (s + 1) 1 = 2 * classSize 2 s (s + 1) 0 := by
    simpa [classSize, Nat.mul_comm] using hchoose
  refine ⟨heq, ?_⟩
  have hpos : 0 < classSize 2 s (s + 1) 0 := by
    simpa [classSize] using (Nat.choose_pos (n := s + 2) (k := s) (by omega))
  omega

/-- At a disjoint pair, the plus classes have indices 1 through `r`. -/
private theorem disjoint_plus_iff {r h i : ℕ} (hr : 0 < r) (hrh : r + 2 ≤ h) :
    Plus r 0 h i ↔ 1 ≤ i ∧ i ≤ r := by
  have h := (odd_neighbourhood (s := 0) (q := 0) (e := 0) (v := h)
    (i := i) hr hr (by omega) (by simp)).2.2
  simp only [Nat.mul_zero, Nat.zero_add, Feasible] at h
  rw [h]
  omega

private theorem disjoint_zeroEdge_iff {r h i j : ℕ} (hr : 0 < r) (hrh : r + 2 ≤ h) :
    ZeroEdge r 0 h i j ↔ 1 ≤ i ∧ i ≤ r ∧ 1 ≤ j ∧ j ≤ r ∧ i + j ≤ r := by
  constructor
  · rintro ⟨hi, hj, hm⟩
    have hij := (odd_plus_distance (s := 0) (q := 0) (e := 0) (v := h) hr hr
      (by omega) (by simp) (by simpa using hi)).mp (by simpa using hm)
    obtain ⟨hi, hir⟩ := (disjoint_plus_iff hr hrh).mp hi
    obtain ⟨hj, hjr⟩ := (disjoint_plus_iff hr hrh).mp hj
    exact ⟨hi, hir, hj, hjr, by omega⟩
  · rintro ⟨hi, hir, hj, hjr, hij⟩
    have hpi := (disjoint_plus_iff hr hrh).mpr ⟨hi, hir⟩
    have hpj := (disjoint_plus_iff hr hrh).mpr ⟨hj, hjr⟩
    have hm := (odd_plus_distance (s := 0) (q := 0) (e := 0) (v := h) (j := j) hr hr
      (by omega) (by simp) (by simpa using hpi)).mpr (by omega)
    exact ⟨hpi, hpj, by simpa using hm⟩

private theorem le_choose_of_interior {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    n ≤ n.choose j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases h₁ : j = 1
    · simp [h₁]
    by_cases h₂ : j = n
    · simp [h₂, Nat.choose_succ_self_right]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    have hleft := ih (j := i) (by omega) (by omega)
    have hright := Nat.choose_pos (n := n) (k := i + 1) (by omega)
    omega

private theorem lt_choose_of_interior {n j : ℕ} (hj : 2 ≤ j) (hjn : j + 2 ≤ n) :
    n < n.choose j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  have h₁ := le_choose_of_interior (n := m) (j := i) (by omega) (by omega)
  have h₂ := le_choose_of_interior (n := m) (j := i + 1) (by omega) (by omega)
  omega

/-- A class in the distance-`d` witness layer sees only a strictly smaller class. -/
theorem disjoint_hall_obstruction {r h : ℕ} (hr : 3 ≤ r) (hrh : r + 2 ≤ h) :
    (∀ j, ZeroEdge r 0 h (r - 1) j ↔ j = 1) ∧
    classSize r 0 h 1 < classSize r 0 h (r - 1) := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [disjoint_zeroEdge_iff (by omega) hrh]
    omega
  · have hr₁ : r - 1 + 1 = r := by omega
    have hc : r.choose (r - 1) = r := by
      calc
        r.choose (r - 1) = (r - 1 + 1).choose (r - 1) :=
          congrArg (fun n => n.choose (r - 1)) hr₁.symm
        _ = r - 1 + 1 := Nat.choose_succ_self_right _
        _ = r := hr₁
    have hc' := lt_choose_of_interior (n := h) (j := r - 1) (by omega) (by omega)
    simpa [classSize, hc] using Nat.mul_lt_mul_of_pos_right hc' (show 0 < r by omega)

/-- The exceptional intersection exists exactly in the residue class `k ≡ 3 mod 4`. -/
theorem exceptional_exists_iff {k : ℕ} :
    (∃ s h, s + h = k ∧ Exceptional 2 s h) ↔ k % 4 = 3 := by
  constructor
  · rintro ⟨s, h, hk, _, hs, hh⟩
    omega
  · intro hk
    exact ⟨2 * (k / 4) + 1, 2 * (k / 4) + 2, by omega, rfl, by omega, by omega⟩

/-- The witness and covering conditions that suffice after identifying graph classes. -/
def SameClassWitnessesAndCover (r s h : ℕ) : Prop :=
  (∀ i, MinusLayer r s h i → MinusEdge r s h i i) ∧
  (∀ i, ZeroLayer r s h i → ZeroEdge r s h i i) ∧
  (∀ i, OneLayer r s h i → OneEdge r s h i i) ∧
  (∀ i j, MixedEdge r s h i j → ZeroLayer r s h i ∨ ZeroLayer r s h j)

theorem small_r_witnesses_and_cover_iff {r s h : ℕ} (hr : 0 < r) (hr₂ : r ≤ 2)
    (hh : 0 < h) : SameClassWitnessesAndCover r s h ↔ ¬ Exceptional r s h := by
  constructor
  · intro hall hex
    have hedge := exceptional_minusEdge_iff (j := 0) hex
    have hself := hall.1 1 ⟨0, hedge.mpr rfl⟩
    have : (1 : ℕ) = 0 := (exceptional_minusEdge_iff hex).mp hself
    omega
  · intro hex
    obtain ⟨hm, hz, ho, hc⟩ := small_r_witnesses (s := s) hr hr₂ hh
    exact ⟨fun i hi => hm i hi (fun he => hex he.1), hz, ho, hc⟩

/-- The all-pairs parameter classification for the arithmetic witness and covering conditions. -/
theorem all_pairs_witnesses_and_cover_iff {r k : ℕ} (hr : 0 < r) (hrk : r + 2 ≤ k) :
    (∀ s h, s + h = k → 0 < h → SameClassWitnessesAndCover r s h) ↔
      r = 1 ∨ (r = 2 ∧ k % 4 ≠ 3) := by
  constructor
  · intro hall
    have hr₂ : r ≤ 2 := by
      by_contra! hn
      have h := (disjoint_hall_obstruction (by omega) hrk).1
      have hself := (hall 0 k (by simp) (by omega)).2.1 (r - 1) ⟨1, (h 1).mpr rfl⟩
      have := (h (r - 1)).mp hself
      omega
    rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      intro hk
      obtain ⟨s, h, hsum, hex⟩ := exceptional_exists_iff.mpr hk
      have hh : 0 < h := by have := hex.2.2; omega
      exact (small_r_witnesses_and_cover_iff (by decide) (by decide) hh).mp
        (hall s h hsum hh) hex
  · intro hgood s h hsum hh
    have hr₂ : r ≤ 2 := by rcases hgood with h | ⟨h, _⟩ <;> omega
    apply (small_r_witnesses_and_cover_iff hr hr₂ hh).mpr
    intro hex
    rcases hgood with h | ⟨rfl, hk⟩
    · have := hex.1
      omega
    · exact hk (exceptional_exists_iff.mp ⟨s, h, hsum, hex⟩)

end D5.S3.Combinatorics.Graph.Kneser.LayerArithmetic
