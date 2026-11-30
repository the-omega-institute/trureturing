/- GID: D5/S3/Combinatorics/Partitions/ShlykCleanReduction/BarycentricReplacement
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Partitions/ShlykCleanReduction/BarycentricReplacement
   mirror-E: none(waiver:shlyk-clean-reduction)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.Independent]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.claim; result=D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.result; claim=D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.claim
   digest: Barycentric vertex replacement and the type-t21 obstruction in numerator coordinates. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The replaced barycentric coordinate determines the coefficient of the inserted point.
For the type-t21 configuration the other coordinates give both the exact index and
the obstruction to a clean replacement. -/

open scoped BigOperators
open Finset

set_option autoImplicit false

namespace D5.S3.Combinatorics.Partitions.ShlykCleanReduction.BarycentricReplacement

section Replacement

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem replacementCoordinate (d : ℝ) (z w : ι → ℝ) (j k : ι) :
    (∑ i, w i * (if i = j then z k else if i = k then d else 0)) =
      w j * z k + (if k = j then 0 else d * w k) := by
  rw [← sum_erase_add _ _ (mem_univ j)]
  have hrest : (∑ i ∈ univ.erase j, w i * (if i = j then z k else if i = k then d else 0)) =
      ∑ i ∈ univ.erase j, if i = k then d * w i else 0 := by
    apply sum_congr rfl
    intro i hi
    simp only [ite_eq_right (ne_of_mem_erase hi)]
    split <;> simp [mul_comm]
  rw [hrest]
  by_cases h : k = j
  · subst k
    simp
  · simp [h, add_comm]

/-- A vertex replacement in barycentric coordinates, scaled to have coordinate sum `d`.
The replaced coordinate determines the new weight and the other weights follow by subtraction. -/
theorem barycentric_replacement (d : ℝ) (z y w : ι → ℝ) (j : ι)
    (hd : 0 < d) (hz : ∑ i, z i = d) (hy : ∑ i, y i = d) (hj : 0 < z j) :
    ((∑ i, w i = 1) ∧
      ∀ k, (∑ i, w i * (if i = j then z k else if i = k then d else 0)) = y k) ↔
    w = fun k => if k = j then y j / z j else (y k - (y j / z j) * z k) / d := by
  constructor
  · rintro ⟨_, h⟩
    have hwj : w j = y j / z j := by
      apply (eq_div_iff hj.ne').2
      have hcoord := h j
      rw [replacementCoordinate d z w j j] at hcoord
      simpa using hcoord
    funext k
    by_cases hk : k = j
    · simpa [hk] using hwj
    · rw [ite_eq_right hk, eq_div_iff hd.ne']
      have hi := h k
      rw [replacementCoordinate, ite_eq_right hk, hwj] at hi
      linarith only [hi]
  · intro hw
    have hwj : w j = y j / z j := by simp [hw]
    have hcoord (k : ι) :
        (∑ i, w i * (if i = j then z k else if i = k then d else 0)) = y k := by
      rw [replacementCoordinate]
      by_cases hk : k = j
      · subst k
        rw [ite_eq_left rfl, add_zero, hwj, div_mul_cancel₀ _ hj.ne']
      · have hwi : w k = (y k - (y j / z j) * z k) / d := by simp [hw, hk]
        rw [ite_eq_right hk, hwj, hwi, mul_comm d, div_mul_cancel₀ _ hd.ne']
        ring
    refine ⟨?_, hcoord⟩
    have hscaled : (∑ k, (w j * z k + if k = j then 0 else d * w k)) = d :=
      (sum_congr rfl (fun k _ => (replacementCoordinate d z w j k).symm.trans (hcoord k))).trans hy
    rw [sum_add_distrib, ← mul_sum, hz] at hscaled
    have hrest : (∑ k : ι, if k = j then 0 else d * w k) = ∑ k ∈ univ.erase j, d * w k := by
      rw [← sum_erase_add _ _ (mem_univ j)]
      simp only [ite_true, add_zero]
      exact sum_congr rfl (fun k hk => ite_eq_right (ne_of_mem_erase hk))
    rw [hrest, ← mul_sum, mul_comm (w j), ← mul_add, add_comm,
      sum_erase_add _ _ (mem_univ j)] at hscaled
    exact (mul_right_inj' hd.ne').mp (hscaled.trans (mul_one d).symm)

/-- Nonnegative replacement weights are equivalent to the cross-multiplied
barycentric inequalities. -/
theorem barycentric_replacement_iff (d : ℝ) (z y : ι → ℝ) (j : ι)
    (hd : 0 < d) (hz : ∑ i, z i = d) (hy : ∑ i, y i = d)
    (hj : 0 < z j) (hyj : 0 ≤ y j) :
    (∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ k, (∑ i, w i * (if i = j then z k else if i = k then d else 0)) = y k) ↔
    ∀ i, y j * z i ≤ z j * y i := by
  have hsign (i : ι) :
      0 ≤ (y i - (y j / z j) * z i) / d ↔ y j * z i ≤ z j * y i := by
    rw [le_div_iff₀ hd, zero_mul, sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hj, mul_comm (y i)]
  constructor
  · rintro ⟨w, hw, hsum, hcoord⟩ i
    by_cases hi : i = j
    · rw [hi, mul_comm]
    · apply (hsign i).1
      simpa only [(barycentric_replacement d z y w j hd hz hy hj).1 ⟨hsum, hcoord⟩, ite_eq_right hi]
        using hw i
  · intro h
    let w (i : ι) := if i = j then y j / z j else (y i - (y j / z j) * z i) / d
    refine ⟨w, ?_, (barycentric_replacement d z y w j hd hz hy hj).2 rfl⟩
    intro i
    by_cases hi : i = j
    · simpa only [w, ite_eq_left hi] using div_nonneg hyj hj.le
    · simpa only [w, ite_eq_right hi] using (hsign i).2 (h i)

end Replacement

/-- Unnormalized barycentric coordinates, with denominator 63. The five vertices
are followed by E, F, P, P′, q and the center. -/
def point : Fin 11 → Fin 5 → ℕ :=
  ![![63, 0, 0, 0, 0],
    ![0, 63, 0, 0, 0],
    ![0, 0, 63, 0, 0],
    ![0, 0, 0, 63, 0],
    ![0, 0, 0, 0, 63],
    ![0, 0, 21, 42, 0],
    ![0, 0, 42, 21, 0],
    ![0, 9, 3, 24, 27],
    ![0, 9, 24, 3, 27],
    ![0, 27, 9, 9, 18],
    ![21, 15, 12, 12, 3]]

/-- The first five labels in the table correspond to the coordinate vertices. -/
def vertexId (i : Fin 5) : Fin 11 := i.castLE (by decide)

@[simp] theorem vertexId_val (i : Fin 5) : (vertexId i).val = i.val := rfl

/-- Replace vertex `j` by the point with label `z`. -/
def replaceVertex (z : Fin 11) (j i : Fin 5) : Fin 11 :=
  if i = j then z else vertexId i

theorem point_injective : Function.Injective point := by
  show ∀ a b : Fin 11, point a = point b → a = b
  decide

theorem point_sum (p : Fin 11) : ∑ i, point p i = 63 :=
  (by decide : ∀ p : Fin 11, ∑ i, point p i = 63) p

theorem vertex_point (i j : Fin 5) : point (vertexId i) j = if i = j then 63 else 0 :=
  (by decide : ∀ i j : Fin 5, point (vertexId i) j = if i = j then 63 else 0) i j

theorem center_point : point 10 = ![21, 15, 12, 12, 3] := rfl

/-- Exactly one point has all five barycentric coordinates positive. -/
theorem interior_iff_center (p : Fin 11) : (∀ i, 0 < point p i) ↔ p = 10 :=
  (by decide : ∀ p : Fin 11, (∀ i, 0 < point p i) ↔ p = 10) p

private theorem point_sum_real (p : Fin 11) : ∑ i, (point p i : ℝ) = 63 := by
  exact_mod_cast point_sum p

private theorem vertexPoint_real (i j : Fin 5) :
    (point (vertexId i) j : ℝ) = if i = j then 63 else 0 := by
  rw [vertex_point]
  split <;> norm_num

private theorem sum_vertex_coordinate (w : Fin 5 → ℝ) (k : Fin 5) :
    (∑ i, w i * (point (vertexId i) k : ℝ)) = 63 * w k := by
  simp [vertexPoint_real, mul_ite, Finset.sum_ite_eq', mul_comm]

/-- The type-t21 coefficients give a strictly positive five-vertex representation. -/
theorem center_weights :
    let w : Fin 5 → ℝ := ![7/21, 5/21, 4/21, 4/21, 1/21]
    (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      ∀ k, (∑ i, w i * (point (vertexId i) k : ℝ)) = (point 10 k : ℝ) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · rw [Fin.sum_univ_five]
    norm_num
  · intro k
    rw [sum_vertex_coordinate, center_point]
    fin_cases k <;> norm_num

theorem vertices_affineIndependent :
    AffineIndependent ℝ (fun i : Fin 5 => fun j : Fin 5 => (point (vertexId i) j : ℝ)) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hsum h k
  rw [Finset.weightedVSub_eq_linear_combination _ hsum] at h
  have hk : (∑ i, w i * (point (vertexId i) k : ℝ)) = 0 := by
    simpa only [sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun h k
  rw [sum_vertex_coordinate] at hk
  linarith only [hk]

private theorem first_coordinate (p : Fin 11) (h0 : p ≠ 0) (hx : p ≠ 10) :
    point p 0 = 0 :=
  (by decide : ∀ p : Fin 11, p ≠ 0 → p ≠ 10 → point p 0 = 0) p h0 hx

private theorem second_coordinate (p : Fin 11) (h1 : p ≠ 1) (hx : p ≠ 10) :
    2 * point p 1 ≤ 3 * point p 4 :=
  (by decide : ∀ p : Fin 11, p ≠ 1 → p ≠ 10 → 2 * point p 1 ≤ 3 * point p 4) p h1 hx

private theorem first_two_mem (s : Finset (Fin 11)) (w : Fin 11 → ℝ)
    (hx : (10 : Fin 11) ∉ s) (hw : ∀ p ∈ s, 0 ≤ w p)
    (hcoord : ∀ i : Fin 5, ∑ p ∈ s, w p * (point p i : ℝ) = (point 10 i : ℝ)) :
    (0 : Fin 11) ∈ s ∧ (1 : Fin 11) ∈ s := by
  constructor
  · by_contra hn
    have h : (∑ p ∈ s, w p * (point p 0 : ℝ)) = 0 := by
      apply sum_eq_zero
      intro p hp
      have := first_coordinate p (ne_of_mem_of_not_mem hp hn) (ne_of_mem_of_not_mem hp hx)
      simp [this]
    have h0 := hcoord 0
    rw [h] at h0
    norm_num [center_point] at h0
  · by_contra hn
    have h : (∑ p ∈ s, 2 * (w p * (point p 1 : ℝ))) ≤ ∑ p ∈ s, 3 * (w p * (point p 4 : ℝ)) := by
      apply sum_le_sum
      intro p hp
      have hb : (2 : ℝ) * point p 1 ≤ 3 * point p 4 := by
        exact_mod_cast second_coordinate p (ne_of_mem_of_not_mem hp hn) (ne_of_mem_of_not_mem hp hx)
      calc
        _ = w p * (2 * point p 1) := by ring
        _ ≤ w p * (3 * point p 4) := mul_le_mul_of_nonneg_left hb (hw p hp)
        _ = _ := by ring
    rw [← mul_sum, ← mul_sum, hcoord, hcoord] at h
    norm_num [center_point] at h

private theorem high_coordinate (p : Fin 11) (hx : p ≠ 10) (hp : point p 4 ≠ 0) :
    point p 2 ≤ point p 4 :=
  (by decide : ∀ p : Fin 11, p ≠ 10 → point p 4 ≠ 0 → point p 2 ≤ point p 4) p hx hp

/-- The residual target after fixing the fifth coordinate has a different
third-to-fourth ratio from every eligible point whose fifth coordinate is zero. -/
private theorem mixed_determinant (a b : Fin 11)
    (hax : a ≠ 10) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbx : b ≠ 10)
    (ha : point a 4 ≠ 0) (hb : point b 4 = 0) :
    (12 * (point a 4 : ℤ) - 3 * point a 2) * point b 3 ≠
      (12 * (point a 4 : ℤ) - 3 * point a 3) * point b 2 :=
  (by decide : ∀ a b : Fin 11, a ≠ 10 → b ≠ 0 → b ≠ 1 → b ≠ 10 →
    point a 4 ≠ 0 → point b 4 = 0 →
    (12 * (point a 4 : ℤ) - 3 * point a 2) * point b 3 ≠
      (12 * (point a 4 : ℤ) - 3 * point a 3) * point b 2) a b hax hb0 hb1 hbx ha hb

private theorem no_mixed_pair (a b : Fin 11) (u v : ℝ)
    (hax : a ≠ 10) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbx : b ≠ 10)
    (ha : point a 4 ≠ 0) (hb : point b 4 = 0)
    (h2 : u * (point a 2 : ℝ) + v * (point b 2 : ℝ) = 12)
    (h3 : u * (point a 3 : ℝ) + v * (point b 3 : ℝ) = 12)
    (h4 : u * (point a 4 : ℝ) + v * (point b 4 : ℝ) = 3) : False := by
  have h4' : u * (point a 4 : ℝ) = 3 := by simpa [hb] using h4
  have hd :
      (12 * (point a 4 : ℝ) - 3 * point a 2) * point b 3 =
        (12 * (point a 4 : ℝ) - 3 * point a 3) * point b 2 := by
    linear_combination -(point a 4 : ℝ) * (point b 3 : ℝ) * h2 +
      (point a 4 : ℝ) * (point b 2 : ℝ) * h3 +
      ((point a 2 : ℝ) * (point b 3 : ℝ) - (point a 3 : ℝ) * (point b 2 : ℝ)) * h4'
  exact mixed_determinant a b hax hb0 hb1 hbx ha hb (by exact_mod_cast hd)

private theorem no_pair (a b : Fin 11) (u v : ℝ)
    (ha : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 10) (hb : b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 10)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h2 : u * (point a 2 : ℝ) + v * (point b 2 : ℝ) = 12)
    (h3 : u * (point a 3 : ℝ) + v * (point b 3 : ℝ) = 12)
    (h4 : u * (point a 4 : ℝ) + v * (point b 4 : ℝ) = 3) : False := by
  by_cases ha4 : point a 4 = 0
  · by_cases hb4 : point b 4 = 0
    · norm_num [ha4, hb4] at h4
    · exact no_mixed_pair b a v u hb.2.2 ha.1 ha.2.1 ha.2.2 hb4 ha4
        (by simpa only [add_comm] using h2)
        (by simpa only [add_comm] using h3)
        (by simpa only [add_comm] using h4)
  · by_cases hb4 : point b 4 = 0
    · exact no_mixed_pair a b u v ha.2.2 hb.1 hb.2.1 hb.2.2 ha4 hb4 h2 h3 h4
    · have ha' : (point a 2 : ℝ) ≤ point a 4 := by
        exact_mod_cast high_coordinate a ha.2.2 ha4
      have hb' : (point b 2 : ℝ) ≤ point b 4 := by
        exact_mod_cast high_coordinate b hb.2.2 hb4
      have h := add_le_add (mul_le_mul_of_nonneg_left ha' hu) (mul_le_mul_of_nonneg_left hb' hv)
      rw [h2, h4] at h
      norm_num at h

/-- Any nonnegative real representation excluding the center uses at least five
distinct table points. The first two vertices are forced, and no pair of other
points can supply the last three coordinates. -/
theorem index_five_lower_bound (s : Finset (Fin 11)) (w : Fin 11 → ℝ)
    (hx : (10 : Fin 11) ∉ s) (hw : ∀ p ∈ s, 0 ≤ w p)
    (hcoord : ∀ i : Fin 5, ∑ p ∈ s, w p * (point p i : ℝ) = (point 10 i : ℝ)) :
    5 ≤ s.card := by
  obtain ⟨h0, h1⟩ := first_two_mem s w hx hw hcoord
  let r := (s.erase 0).erase 1
  have h1' : (1 : Fin 11) ∈ s.erase 0 := mem_erase.mpr ⟨by decide, h1⟩
  have hr (p : Fin 11) (hp : p ∈ r) : p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 10 := by
    obtain ⟨h1p, hpr⟩ := mem_erase.mp hp
    obtain ⟨h0p, hps⟩ := mem_erase.mp hpr
    exact ⟨h0p, h1p, ne_of_mem_of_not_mem hps hx⟩
  have hw' (p : Fin 11) (hp : p ∈ r) : 0 ≤ w p :=
    hw p (mem_of_mem_erase (mem_of_mem_erase hp))
  have hrest (k : Fin 5) (hk : 2 ≤ k.val) :
      (∑ p ∈ r, w p * (point p k : ℝ)) = (point 10 k : ℝ) := by
    have hzero : point 0 k = 0 ∧ point 1 k = 0 :=
      (by decide : ∀ k : Fin 5, 2 ≤ k.val → point 0 k = 0 ∧ point 1 k = 0) k hk
    have h := hcoord k
    rw [← sum_erase_add _ _ h0, ← sum_erase_add _ _ h1'] at h
    simpa [r, hzero.1, hzero.2] using h
  by_contra! hn
  have hcard : r.card ≤ 2 := by
    dsimp [r]
    rw [card_erase_of_mem h1', card_erase_of_mem h0]
    omega
  have h2 : (∑ p ∈ r, w p * (point p 2 : ℝ)) = 12 := by simpa [center_point] using hrest 2 (by decide)
  have h3 : (∑ p ∈ r, w p * (point p 3 : ℝ)) = 12 := by simpa [center_point] using hrest 3 (by decide)
  have h4 : (∑ p ∈ r, w p * (point p 4 : ℝ)) = 3 := by simpa [center_point] using hrest 4 (by decide)
  have hcases : r.card = 0 ∨ r.card = 1 ∨ r.card = 2 := by omega
  rcases hcases with hc | hc | hc
  · rw [card_eq_zero.mp hc, sum_empty] at h4
    norm_num at h4
  · obtain ⟨a, ha⟩ := card_eq_one.mp hc
    have har : a ∈ r := by simp [ha]
    exact no_pair a a (w a) 0 (hr a har) (hr a har) (hw' a har) le_rfl
      (by simpa [ha] using h2) (by simpa [ha] using h3) (by simpa [ha] using h4)
  · obtain ⟨a, b, hab, hr'⟩ := card_eq_two.mp hc
    have har : a ∈ r := by simp [hr']
    have hbr : b ∈ r := by simp [hr']
    exact no_pair a b (w a) (w b) (hr a har) (hr b hbr) (hw' a har) (hw' b hbr)
      (by simpa [hr', hab] using h2) (by simpa [hr', hab] using h3)
      (by simpa [hr', hab] using h4)

private theorem replacement_sum (z : Fin 11) (j k : Fin 5) (w : Fin 5 → ℝ) :
    (∑ i, w i * (point (replaceVertex z j i) k : ℝ)) =
      ∑ i, w i * (if i = j then (point z k : ℝ) else if i = k then 63 else 0) := by
  apply sum_congr rfl
  intro i _
  by_cases h : i = j <;> simp [replaceVertex, h, vertexPoint_real]

private theorem center_replacement_positive (z : Fin 11) (j : Fin 5) (w : Fin 5 → ℝ)
    (hx : ∀ k : Fin 5, ∑ i, w i * (point (replaceVertex z j i) k : ℝ) = (point 10 k : ℝ)) :
    0 < point z j := by
  by_contra! hz
  have hzero : point z j = 0 := Nat.eq_zero_of_le_zero hz
  have h := hx j
  rw [replacement_sum, replacementCoordinate 63 (fun k => (point z k : ℝ)) w j j,
    ite_eq_left rfl] at h
  simp [hzero] at h
  have hpos := (interior_iff_center 10).2 rfl j
  exact (Nat.ne_of_gt hpos) (by exact_mod_cast h.symm)

private theorem replacement_cases (z : Fin 11) (j : Fin 5)
    (hz : 5 ≤ z.val) (hzx : z ≠ 10) (hj : 0 < point z j)
    (hx : ∀ k : Fin 5, point 10 j * point z k ≤ point z j * point 10 k) :
    (z = 5 ∧ j = 3) ∨ (z = 6 ∧ j = 2) ∨ ((z = 7 ∨ z = 8 ∨ z = 9) ∧ j = 4) :=
  (by decide : ∀ (z : Fin 11) (j : Fin 5), 5 ≤ z.val → z ≠ 10 → 0 < point z j →
    (∀ k : Fin 5, point 10 j * point z k ≤ point z j * point 10 k) →
    (z = 5 ∧ j = 3) ∨ (z = 6 ∧ j = 2) ∨ ((z = 7 ∨ z = 8 ∨ z = 9) ∧ j = 4)) z j hz hzx hj hx

/-- The five admissible boundary replacements keep the center strictly inside.
The same list is exhaustive even when boundary membership of the center is allowed. -/
theorem center_replacement_iff (z : Fin 11) (j : Fin 5)
    (hz : 5 ≤ z.val) (hzx : z ≠ 10) :
    let represents (w : Fin 5 → ℝ) :=
      (∑ i, w i = 1) ∧ ∀ k : Fin 5,
        ∑ i, w i * (point (replaceVertex z j i) k : ℝ) = (point 10 k : ℝ)
    let admissible := (z = 5 ∧ j = 3) ∨ (z = 6 ∧ j = 2) ∨ ((z = 7 ∨ z = 8 ∨ z = 9) ∧ j = 4)
    ((∃ w, (∀ i, 0 ≤ w i) ∧ represents w) ↔ admissible) ∧
      ((∃ w, (∀ i, 0 < w i) ∧ represents w) ↔ admissible) := by
  dsimp only
  have hnecessary
      (h : ∃ w : Fin 5 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        ∀ k : Fin 5, ∑ i, w i * (point (replaceVertex z j i) k : ℝ) = (point 10 k : ℝ)) :
      (z = 5 ∧ j = 3) ∨ (z = 6 ∧ j = 2) ∨ ((z = 7 ∨ z = 8 ∨ z = 9) ∧ j = 4) := by
    obtain ⟨w, hw, hsum, hx⟩ := h
    have hj := center_replacement_positive z j w hx
    apply replacement_cases z j hz hzx hj
    have h := (barycentric_replacement_iff 63 (fun k => (point z k : ℝ))
      (fun k => (point 10 k : ℝ)) j (by norm_num) (point_sum_real z) (point_sum_real 10)
      (by exact_mod_cast hj) (Nat.cast_nonneg (point 10 j))).1
      ⟨w, hw, hsum, fun k => (replacement_sum z j k w).symm.trans (hx k)⟩
    intro k
    exact_mod_cast h k
  have hsufficient
      (h : (z = 5 ∧ j = 3) ∨ (z = 6 ∧ j = 2) ∨ ((z = 7 ∨ z = 8 ∨ z = 9) ∧ j = 4)) :
      ∃ w : Fin 5 → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
        ∀ k : Fin 5, ∑ i, w i * (point (replaceVertex z j i) k : ℝ) = (point 10 k : ℝ) := by
    have ⟨hj, hcross⟩ :=
      (by decide : ∀ (z : Fin 11) (j : Fin 5),
        (z = 5 ∧ j = 3) ∨ (z = 6 ∧ j = 2) ∨ ((z = 7 ∨ z = 8 ∨ z = 9) ∧ j = 4) →
        0 < point z j ∧ ∀ k, k ≠ j → point 10 j * point z k < point z j * point 10 k) z j h
    let c : ℝ := (point 10 j : ℝ) / (point z j : ℝ)
    let w (k : Fin 5) : ℝ := if k = j then c else ((point 10 k : ℝ) - c * point z k) / 63
    have hj' : (0 : ℝ) < point z j := by exact_mod_cast hj
    obtain ⟨hsum, hcoord⟩ := (barycentric_replacement 63 (fun k => (point z k : ℝ))
      (fun k => (point 10 k : ℝ)) w j (by norm_num) (point_sum_real z) (point_sum_real 10) hj').2 rfl
    refine ⟨w, ?_, hsum, fun k => (replacement_sum z j k w).trans (hcoord k)⟩
    intro k
    by_cases hk : k = j
    · have hpos : (0 : ℝ) < point 10 j := by exact_mod_cast (interior_iff_center 10).2 rfl j
      simpa only [w, ite_eq_left hk, c] using div_pos hpos hj'
    · have hlt : c * (point z k : ℝ) < (point 10 k : ℝ) := by
        dsimp only [c]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hj', mul_comm (point 10 k : ℝ)]
        exact_mod_cast hcross k hk
      simpa only [w, ite_eq_right hk] using div_pos (sub_pos.mpr hlt) (by norm_num : (0 : ℝ) < 63)
  refine ⟨⟨hnecessary, ?_⟩, ⟨?_, hsufficient⟩⟩
  · intro h
    obtain ⟨w, hw, hsum, hcoord⟩ := hsufficient h
    exact ⟨w, fun i => (hw i).le, hsum, hcoord⟩
  · rintro ⟨w, hw, hsum, hcoord⟩
    exact hnecessary ⟨w, fun i => (hw i).le, hsum, hcoord⟩

private theorem replacement_extra_certificate (z : Fin 11) (j : Fin 5)
    (h : (z = 5 ∧ j = 3) ∨ (z = 6 ∧ j = 2) ∨ ((z = 7 ∨ z = 8 ∨ z = 9) ∧ j = 4)) :
    ∃ p : Fin 11, p ≠ 10 ∧ (∀ i, p ≠ replaceVertex z j i) ∧
      ∀ k : Fin 5, point p j * point z k ≤ point z j * point p k := by
  refine ⟨if z = 5 then 6 else 5, ?_⟩
  exact (by decide : ∀ (z : Fin 11) (j : Fin 5),
    (z = 5 ∧ j = 3) ∨ (z = 6 ∧ j = 2) ∨ ((z = 7 ∨ z = 8 ∨ z = 9) ∧ j = 4) →
    let p : Fin 11 := if z = 5 then 6 else 5
    p ≠ 10 ∧ (∀ i, p ≠ replaceVertex z j i) ∧
      ∀ k : Fin 5, point p j * point z k ≤ point z j * point p k) z j h

/-- Each extra boundary point that can replace a vertex while keeping the
center in the convex hull leaves another nonvertex point in that hull. -/
theorem replacement_obstruction (z : Fin 11) (j : Fin 5)
    (hz : 5 ≤ z.val) (hzx : z ≠ 10)
    (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hx : ∀ k : Fin 5, ∑ i, w i * (point (replaceVertex z j i) k : ℝ) =
      (point 10 k : ℝ)) :
    ∃ p : Fin 11, p ≠ 10 ∧ (∀ i, p ≠ replaceVertex z j i) ∧
      ∃ u : Fin 5 → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧
        ∀ k : Fin 5, ∑ i, u i * (point (replaceVertex z j i) k : ℝ) = (point p k : ℝ) := by
  have hj := center_replacement_positive z j w hx
  have hcase := (center_replacement_iff z j hz hzx).1.mp ⟨w, hw, hsum, hx⟩
  let criterion (p : Fin 11) :=
    barycentric_replacement_iff 63 (fun k => (point z k : ℝ)) (fun k => (point p k : ℝ))
      j (by norm_num) (point_sum_real z) (point_sum_real p) (by exact_mod_cast hj)
      (Nat.cast_nonneg (point p j))
  obtain ⟨p, hpx, hpv, hple⟩ := replacement_extra_certificate z j hcase
  obtain ⟨u, hu, hus, huc⟩ := (criterion p).2 (fun k => by exact_mod_cast hple k)
  exact ⟨p, hpx, hpv, u, hu, hus, fun k => (replacement_sum z j k u).trans (huc k)⟩

end D5.S3.Combinatorics.Partitions.ShlykCleanReduction.BarycentricReplacement
