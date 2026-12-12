/- GID: D5/S1/Digit/WeinsteinPartitions/ConvexHullRefutation
   generality: I
   mirror-B: D5/B/S1/Digit/WeinsteinPartitions/ConvexHullRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Data.Nat.Fib.Basic, mathlib/module/Mathlib.Analysis.Convex.Hull]
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Digit/WeinsteinPartitions/ConvexHullRefutation.claim; result=D5/S1/Digit/WeinsteinPartitions/ConvexHullRefutation.result; claim=D5/S1/Digit/WeinsteinPartitions/ConvexHullRefutation.claim
   digest: Weinstein's arXiv v13 convex hull equality fails at i = 9. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Commute
import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S1.Digit.WeinsteinPartitions.ConvexHullRefutation

private def f (i : ℕ) : ℕ := Nat.fib (i + 1)

private theorem index_le_f (j : ℕ) : j ≤ f j := by
  have h := Nat.le_fib_add_one (j + 1)
  change j + 1 ≤ f j + 1 at h
  omega

private def weight (s : Finset ℕ) : ℕ := ∑ j ∈ s, f j

private def IsPartition (n : ℕ) (s : Finset ℕ) : Prop :=
  (∀ j ∈ s, 1 ≤ j) ∧ weight s = n

private def eligible (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun j => f j ≤ n)

private def partitions (n : ℕ) : Finset (Finset ℕ) :=
  (eligible n).powerset.filter (fun s => weight s = n)

private theorem mem_partitions (n : ℕ) (s : Finset ℕ) :
    s ∈ partitions n ↔ IsPartition n s := by
  simp only [partitions, Finset.mem_filter, Finset.mem_powerset, eligible, IsPartition]
  constructor
  · rintro ⟨hs, hw⟩
    exact ⟨fun j hj => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hs hj)).1).1, hw⟩
  · rintro ⟨hs, hw⟩
    refine ⟨?_, hw⟩
    intro j hj
    have hpart : f j ≤ n := by
      rw [← hw]
      exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hs j hj, (index_le_f j).trans hpart⟩, hpart⟩

private noncomputable def partitionCount (n : ℕ) : ℕ :=
  Nat.card {s : Finset ℕ // IsPartition n s}

private theorem partitionCount_eq (n : ℕ) : partitionCount n = (partitions n).card :=
  Nat.subtype_card (partitions n) (mem_partitions n)

private def left (i : ℕ) : ℤ := (f i : ℤ) - 1
private def right (i : ℕ) : ℤ := (f (i + 1) : ℤ) - 1
private def interval (i : ℕ) : Set ℤ := Set.Icc (left i) (right i)

private def beta (i : ℕ) : ℕ := i % 2
private def qIndices (i : ℕ) : Finset ℕ := Finset.Icc 1 (i / 2 - 2)
private def reflect (i : ℕ) (n : ℤ) : ℤ := (f (i + 2) : ℤ) - 2 - n
private def b1 (i q : ℕ) : ℤ := left i + (f q : ℤ) ^ 2
private def b2 (i q : ℕ) : ℤ :=
  left i + (f q : ℤ) * (f (q + 1) : ℤ) + 2 * (-1 : ℤ) ^ (q + 1)

private def reflectedIndices (i : ℕ) (base : ℕ → ℤ) : Finset ℤ :=
  (qIndices i).image base ∪ (qIndices i).image (fun q => reflect i (base q))

private def B1 (i : ℕ) : Finset ℤ := reflectedIndices i (b1 i)
private def B2 (i : ℕ) : Finset ℤ := reflectedIndices i (b2 i)
private def endpoints (i : ℕ) : Finset ℤ := {left i, right i}

private def displayed (i : ℕ) : Finset ℤ :=
  if beta i = 0 then endpoints i ∪ B1 i ∪ B2 i else endpoints i ∪ B1 i

private noncomputable def point (n : ℤ) : ℝ × ℝ :=
  ((n : ℝ), (partitionCount n.toNat : ℝ))

/-- The convex hull equality in Conjecture 9.1 of arXiv:math/0307150v13. -/
def claim : Prop :=
  ∀ i : ℕ, 7 < i →
    convexHull ℝ (point '' interval i) = convexHull ℝ (point '' (displayed i : Set ℤ))

private theorem interval_width (i : ℕ) : right i = left i + (Nat.fib i : ℤ) := by
  have hrec : f (i + 1) = Nat.fib i + f i := Nat.fib_add_two (n := i)
  have hcast : (f (i + 1) : ℤ) = (Nat.fib i : ℤ) + (f i : ℤ) := by exact_mod_cast hrec
  unfold left right
  omega

private theorem reflect_mem_interval {i : ℕ} {n : ℤ} (hn : n ∈ interval i) :
    reflect i n ∈ interval i := by
  have hrec : f (i + 2) = f i + f (i + 1) := Nat.fib_add_two (n := i + 1)
  have hcast : (f (i + 2) : ℤ) = (f i : ℤ) + (f (i + 1) : ℤ) := by exact_mod_cast hrec
  have hreflect : reflect i n = left i + right i - n := by
    unfold reflect left right
    omega
  change left i ≤ n ∧ n ≤ right i at hn
  change left i ≤ reflect i n ∧ reflect i n ≤ right i
  rw [hreflect]
  omega

private theorem base_mem_interval {i q : ℕ} (hq : q ∈ qIndices i) :
    b1 i q ∈ interval i ∧ b2 i q ∈ interval i := by
  change q ∈ Finset.Icc 1 (i / 2 - 2) at hq
  have hq' : 1 ≤ q ∧ q ≤ i / 2 - 2 := Finset.mem_Icc.mp hq
  have hindex : q + 1 + (q + 2) + 1 ≤ i := by omega
  have hsum : f q * f (q + 1) + f (q + 1) * f (q + 2) ≤ Nat.fib i := by
    change Nat.fib (q + 1) * Nat.fib (q + 2) +
      Nat.fib (q + 2) * Nat.fib (q + 3) ≤ Nat.fib i
    rw [← Nat.fib_add (q + 1) (q + 2)]
    exact Nat.fib_mono hindex
  have hqnext : 2 ≤ f (q + 1) := (show 2 ≤ q + 1 by omega).trans (index_le_f (q + 1))
  have hqafter : 1 ≤ f (q + 2) := (show 1 ≤ q + 2 by omega).trans (index_le_f (q + 2))
  have hmin : 2 ≤ f q * f (q + 1) := calc
    2 = 1 * 2 := rfl
    _ ≤ _ := Nat.mul_le_mul (hq'.1.trans (index_le_f q)) hqnext
  have htail : 2 ≤ f (q + 1) * f (q + 2) := calc
    2 = 2 * 1 := rfl
    _ ≤ _ := Nat.mul_le_mul hqnext hqafter
  have hmax : f q * f (q + 1) + 2 ≤ Nat.fib i := by omega
  have hsq : f q * f q ≤ f q * f (q + 1) :=
    Nat.mul_le_mul_left _ (Nat.fib_le_fib_succ (n := q + 1))
  have hlow : (2 : ℤ) ≤ (f q : ℤ) * (f (q + 1) : ℤ) := by exact_mod_cast hmin
  have hhigh : (f q : ℤ) * (f (q + 1) : ℤ) + 2 ≤ (Nat.fib i : ℤ) := by exact_mod_cast hmax
  have hsquare : (f q : ℤ) * (f q : ℤ) ≤ (f q : ℤ) * (f (q + 1) : ℤ) := by
    exact_mod_cast hsq
  have hnonneg : 0 ≤ (f q : ℤ) * (f q : ℤ) := mul_self_nonneg _
  constructor
  · change left i ≤ b1 i q ∧ b1 i q ≤ right i
    rw [b1, pow_two, interval_width]
    omega
  · change left i ≤ b2 i q ∧ b2 i q ≤ right i
    rw [b2, interval_width]
    rcases neg_one_pow_eq_or ℤ (q + 1) with hsign | hsign <;> rw [hsign] <;> omega

private theorem displayed_mem_interval {i : ℕ} {n : ℤ} (hn : n ∈ displayed i) :
    n ∈ interval i := by
  have hend (z : ℤ) (hz : z ∈ endpoints i) : z ∈ interval i := by
    have hle : left i ≤ right i := by
      rw [interval_width]
      exact le_add_of_nonneg_right (Int.natCast_nonneg _)
    change z ∈ ({left i, right i} : Finset ℤ) at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨le_rfl, hle⟩
    · exact ⟨hle, le_rfl⟩
  have href (base : ℕ → ℤ) (hbase : ∀ q ∈ qIndices i, base q ∈ interval i)
      (h : n ∈ reflectedIndices i base) : n ∈ interval i := by
    rw [reflectedIndices, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      exact hbase q hq
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      exact reflect_mem_interval (hbase q hq)
  have hb1 (h : n ∈ B1 i) : n ∈ interval i :=
    href (b1 i) (fun _ hq => (base_mem_interval hq).1) h
  have hb2 (h : n ∈ B2 i) : n ∈ interval i :=
    href (b2 i) (fun _ hq => (base_mem_interval hq).2) h
  by_cases heven : beta i = 0
  · simp only [displayed, ite_eq_left heven, Finset.mem_union] at hn
    rcases hn with (h | h) | h
    · exact hend n h
    · exact hb1 h
    · exact hb2 h
  · simp only [displayed, ite_eq_right heven, Finset.mem_union] at hn
    exact hn.elim (hend n) hb1

private theorem interval_pos {i : ℕ} (hi : 7 < i) {n : ℤ} (hn : n ∈ interval i) :
    0 < n := by
  have hlo : left i ≤ n := hn.1
  have hindex := index_le_f i
  unfold left at hlo
  omega

private theorem interval_at_nine : interval 9 = Set.Icc (54 : ℤ) 88 := by
  have hlo : left 9 = 54 := by decide
  have hhi : right 9 = 88 := by decide
  rw [interval, hlo, hhi]

private theorem displayed_at_nine :
    displayed 9 = ({54, 55, 58, 84, 87, 88} : Finset ℤ) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem displayed_height_at_nine (n : ℕ) (hn : (n : ℤ) ∈ displayed 9) :
    partitionCount n ≤ 7 := by
  rw [displayed_at_nine] at hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rw [partitionCount_eq]
  rcases hn with h | h | h | h | h | h <;>
    have heq := congrArg Int.toNat h <;>
    simp only [Int.toNat_natCast] at heq <;>
    subst n <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem witness_height : partitionCount 63 = 8 := by
  rw [partitionCount_eq]
  decide +kernel

/-- At wave 9, the full graph contains a point above the displayed convex hull. -/
theorem result : ¬ claim := by
  intro hall
  have hi : 7 < (9 : ℕ) := by decide
  have hhulls := hall 9 hi
  have hsource : (63 : ℤ) ∈ interval 9 := by
    rw [interval_at_nine]
    change (54 : ℤ) ≤ 63 ∧ (63 : ℤ) ≤ 88
    decide
  have hpoint : point 63 ∈ convexHull ℝ (point '' interval 9) :=
    subset_convexHull ℝ _ ⟨63, hsource, rfl⟩
  rw [hhulls] at hpoint
  let halfPlane : Set (ℝ × ℝ) := {p | p.2 ≤ 7}
  have hconv : Convex ℝ halfPlane :=
    convex_halfSpace_le (LinearMap.snd ℝ ℝ ℝ).isLinear 7
  have hs : point '' (displayed 9 : Set ℤ) ⊆ halfPlane := by
    rintro _ ⟨n, hn, rfl⟩
    have hdisplayed : n ∈ displayed 9 := hn
    have hpos := interval_pos hi (displayed_mem_interval hdisplayed)
    have hn' : (n.toNat : ℤ) ∈ displayed 9 := by
      rw [Int.toNat_of_nonneg hpos.le]
      exact hdisplayed
    change (partitionCount n.toNat : ℝ) ≤ 7
    exact_mod_cast (displayed_height_at_nine n.toNat hn')
  have hbound : point 63 ∈ halfPlane := convexHull_min hs hconv hpoint
  change (partitionCount 63 : ℝ) ≤ 7 at hbound
  rw [witness_height] at hbound
  norm_num at hbound

end D5.S1.Digit.WeinsteinPartitions.ConvexHullRefutation
