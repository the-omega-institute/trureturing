/- GID: D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Geometry/OrderPolytopeCopies/PlanarShadow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A triangular surplus bound for planar shadows of real sets. -/

import D5.S3.Combinatorics.Geometry.OrderPolytopeCopies.ScaleGroups
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum

/-! A triangular surplus bound for planar shadows of real sets. -/

namespace MouOrderPolytope
open scoped Pointwise

section Fibers

variable {X Y : Type*}

open scoped Classical in
/-- The set of first coordinates occurring over a fixed second coordinate. -/
noncomputable def fiber (A : Finset (X × Y)) (y : Y) : Finset X :=
  (A.filter fun p => p.2 = y).image Prod.fst

open scoped Classical in
@[simp] theorem mem_fiber {A : Finset (X × Y)} {y : Y} {x : X} :
    x ∈ fiber A y ↔ (x, y) ∈ A := by
  simp [fiber, Prod.exists, and_comm]

open scoped Classical in
private theorem card_fiber_le (A : Finset (X × Y)) (y : Y) : (fiber A y).card ≤ A.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

open scoped Classical in
theorem card_eq_sum_fiber (A : Finset (X × Y)) (S : Finset Y)
    (h : ∀ p ∈ A, p.2 ∈ S) : A.card = ∑ y ∈ S, (fiber A y).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := S) h]
  apply Finset.sum_congr rfl
  intro y _
  symm
  apply Finset.card_image_of_injOn
  rintro ⟨x, u⟩ hx ⟨z, v⟩ hz he
  rw [Finset.coe_filter] at hx hz
  have hu : u = y := hx.2
  have hv : v = y := hz.2
  exact Prod.ext he (hu.trans hv.symm)

open scoped Classical in
/-- The rows of cardinality at least i+1. -/
noncomputable def rows (A : Finset (X × Y)) (i : ℕ) : Finset Y :=
  (A.image Prod.snd).filter fun y => i < (fiber A y).card

open scoped Classical in
@[simp] theorem mem_rows {A : Finset (X × Y)} {i : ℕ} {y : Y} :
    y ∈ rows A i ↔ i < (fiber A y).card := by
  rw [rows, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (fiber A y).card)
  exact Finset.mem_image.mpr ⟨(x, y), mem_fiber.mp hx, rfl⟩

theorem rows_antitone (A : Finset (X × Y)) : Antitone (rows A) := by
  intro i j hij y hy
  exact mem_rows.mpr (hij.trans_lt (mem_rows.mp hy))

open scoped Classical in
theorem card_eq_sum_rows (A : Finset (X × Y)) (k : ℕ) (hk : A.card ≤ k) :
    A.card = ∑ i ∈ Finset.range k, (rows A i).card := by
  have he (i : ℕ) : (rows A i).card =
      ∑ y ∈ A.image Prod.snd, if i < (fiber A y).card then 1 else 0 := by
    simp [rows]
  simp_rw [he]
  rw [Finset.sum_comm, card_eq_sum_fiber A (A.image Prod.snd)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
  have heq : (Finset.range k).filter (fun i => i < (fiber A y).card) =
      Finset.range (fiber A y).card := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le ((card_fiber_le A y).trans hk), h⟩⟩
  rw [heq, Finset.card_range]

end Fibers

section Triangle

open scoped Classical in
noncomputable def standardTriangle : Finset Plane := {(0, 0), (1, 0), (0, 1)}

private theorem add_one_le_of_shift (B C : Finset ℝ) (hB : B.Nonempty)
    (h₀ : B ⊆ C) (h₁ : ∀ x ∈ B, x + 1 ∈ C) : B.card + 1 ≤ C.card := by
  let b := B.max' hB
  have hb : b ∈ B := Finset.max'_mem _ _
  have hnot : b + 1 ∉ B := by
    intro h
    have hle : b + 1 ≤ b := Finset.le_max' _ _ h
    linarith
  have hsub : insert (b + 1) B ⊆ C := Finset.insert_subset_iff.mpr ⟨h₁ b hb, h₀⟩
  simpa only [Finset.card_insert_of_notMem hnot] using Finset.card_le_card hsub

open scoped Classical in
private theorem add_standardTriangle_mem (A : Finset Plane) {x y d e : ℝ}
    (h : (x, y) ∈ A) (hd : (d, e) ∈ standardTriangle) :
    (x + d, y + e) ∈ A + standardTriangle := Finset.mem_add.mpr ⟨_, h, _, hd, rfl⟩

open scoped Classical in
private theorem plane_card_le_shadow (A : Finset Plane) : A.card ≤ (A + standardTriangle).card := by
  apply Finset.card_le_card
  rintro ⟨x, y⟩ h
  simpa only [add_zero] using
    add_standardTriangle_mem A h (d := 0) (e := 0) (by simp [standardTriangle])

open scoped Classical in
private theorem rows_shadow_step (A : Finset Plane) (i : ℕ) :
    rows A i ⊆ rows (A + standardTriangle) (i + 1) := by
  intro y hy
  rw [mem_rows] at hy ⊢
  have h := add_one_le_of_shift (fiber A y) (fiber (A + standardTriangle) y)
    (Finset.card_pos.mp (by omega)) ?_ ?_
  · omega
  · intro x hx
    simpa only [mem_fiber, add_zero] using
      add_standardTriangle_mem A (mem_fiber.mp hx) (d := 0) (e := 0) (by simp [standardTriangle])
  · intro x hx
    simp only [mem_fiber]
    simpa only [add_zero] using
      add_standardTriangle_mem A (mem_fiber.mp hx) (d := 1) (e := 0) (by simp [standardTriangle])

open scoped Classical in
private theorem rows_shadow_grow (A : Finset Plane) (i : ℕ) (hp : (rows A i).Nonempty) :
    (rows A i).card + 1 ≤ (rows (A + standardTriangle) i).card := by
  apply add_one_le_of_shift _ _ hp
  · exact (rows_shadow_step A i).trans (rows_antitone _ (Nat.le_succ i))
  · intro y hy
    rw [mem_rows] at hy ⊢
    have hsub : fiber A y ⊆ fiber (A + standardTriangle) (y + 1) := by
      intro x hx
      simp only [mem_fiber]
      simpa only [add_zero] using
        add_standardTriangle_mem A (mem_fiber.mp hx) (d := 0) (e := 1) (by simp [standardTriangle])
    exact hy.trans_le (Finset.card_le_card hsub)

open scoped Classical in
private theorem rows_card_add_index_le_surplus (A : Finset Plane) (i : ℕ)
    (hi : (rows A i).Nonempty) :
    (rows A i).card + (i + 1) + A.card ≤ (A + standardTriangle).card := by
  let B := A + standardTriangle
  let k := B.card
  let a := fun j => (rows A j).card
  let b := fun j => (rows B j).card
  have hAk : A.card ≤ k := plane_card_le_shadow A
  have hik : i < k := by
    obtain ⟨y, hy⟩ := hi
    exact (mem_rows.mp hy).trans_le ((card_fiber_le A y).trans hAk)
  have hsplitA := Finset.sum_range_add_sum_Ico a (show i ≤ k from hik.le)
  have hsplitB := Finset.sum_range_add_sum_Ico b (show i + 1 ≤ k + 1 by omega)
  have hhead : (∑ j ∈ Finset.range i, a j) + (i + 1) + a i ≤
      ∑ j ∈ Finset.range (i + 1), b j := by
    calc
      (∑ j ∈ Finset.range i, a j) + (i + 1) + a i
          = ∑ j ∈ Finset.range (i + 1), (a j + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
                Nat.nsmul_eq_mul, mul_one, Finset.sum_range_succ]
              omega
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        exact rows_shadow_grow A j (hi.mono (rows_antitone A (by
          simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)))
  have htail : (∑ j ∈ Finset.Ico i k, a j) ≤ ∑ j ∈ Finset.Ico (i + 1) (k + 1), b j := by
    rw [← Finset.sum_Ico_add' b i k 1]
    exact Finset.sum_le_sum (fun j _ => Finset.card_le_card (rows_shadow_step A j))
  have ha : A.card = ∑ j ∈ Finset.range k, a j := card_eq_sum_rows A k hAk
  have hb : B.card = ∑ j ∈ Finset.range (k + 1), b j := card_eq_sum_rows B _ (by omega)
  change a i + (i + 1) + A.card ≤ B.card
  omega

open scoped Classical in
/-- A planar triangle expansion has enough surplus to contain all occupied row layers
under a triangular bound. -/
theorem plane_shadow_surplus (A : Finset Plane) :
    A.card ≤ ((A + standardTriangle).card - A.card).choose 2 := by
  let B := A + standardTriangle
  let s := B.card - A.card
  have hs : A.card ≤ B.card := plane_card_le_shadow A
  have hrow (i : ℕ) : (rows A i).card ≤ s - (i + 1) := by
    by_cases h : (rows A i).Nonempty
    · exact Nat.le_sub_of_add_le (Nat.le_sub_of_add_le
        (rows_card_add_index_le_surplus A i h))
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hz : A.card = ∑ i ∈ Finset.range s, (rows A i).card := by
    rw [card_eq_sum_rows A (max A.card s) (Nat.le_max_left ..),
      ← Finset.sum_range_add_sum_Ico _ (Nat.le_max_right A.card s)]
    have hzero : ∑ i ∈ Finset.Ico s (max A.card s), (rows A i).card = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have h := (Finset.mem_Ico.mp hi).1
      have hr := hrow i
      omega
    rw [hzero, add_zero]
  change A.card ≤ s.choose 2
  calc
    A.card = _ := hz
    _ ≤ ∑ i ∈ Finset.range s, (s - (i + 1)) := Finset.sum_le_sum (fun i _ => hrow i)
    _ = ∑ i ∈ Finset.range s, i := by
      rw [← Finset.sum_range_reflect (fun i => i) s]
      apply Finset.sum_congr rfl
      intro i _
      omega
    _ = s.choose 2 := by
      induction s with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, show 2 = 1 + 1 by rfl,
          Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

private theorem planarCount_le_of_choose (m s : ℕ) (hm : m ≤ 7)
    (hb : m ≤ s.choose 2) : planarCount m ≤ m + s := by
  rcases (show s < 5 ∨ 5 ≤ s by omega) with hl | hl
  · interval_cases s <;> norm_num [Nat.choose] at hb <;>
      interval_cases m <;> norm_num [planarCount] at *
  · interval_cases m <;> norm_num [planarCount] <;> omega

open scoped Classical in
theorem planarCount_le_plane_shadow (A : Finset Plane) (hA : A.card ≤ 7) :
    planarCount A.card ≤ (A + standardTriangle).card := by
  have hs := plane_card_le_shadow A
  exact (planarCount_le_of_choose _ _ hA (plane_shadow_surplus A)).trans
    (by omega)

end Triangle
end MouOrderPolytope
