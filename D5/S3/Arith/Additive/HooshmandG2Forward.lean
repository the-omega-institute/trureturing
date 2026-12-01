/- GID: D5/S3/Arith/Additive/HooshmandG2Forward
   generality: I
   mirror-B: D5/B/S3/Arith/Additive/HooshmandG2Forward
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exhaustive nonstabilizing left differences force all maximal right subfactors to be countably infinite. -/

import D5.S3.Arith.Additive.HooshmandG1Refutation
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Zorn

/-! The forward direction of Hooshmand §1.4(g2). -/

set_option autoImplicit false

namespace D5.S3.Arith.Additive.HooshmandG2Forward

open Set Cardinal D5.S3.Arith.Additive.HooshmandG1Refutation
open scoped Pointwise

universe u

variable {G : Type u} [Group G]

private theorem leftDiff_inv (S : Set G) : (leftDiff S)⁻¹ = leftDiff S := by
  rw [leftDiff, mul_inv_rev, inv_inv]

private theorem one_mem_leftDiff {S : Set G} (hS : S.Nonempty) :
    (1 : G) ∈ leftDiff S := by
  obtain ⟨s, hs⟩ := hS
  exact Set.mem_mul.mpr ⟨s⁻¹, Set.inv_mem_inv.mpr hs, s, hs, inv_mul_cancel s⟩

private theorem one_mem_positive_iterate {A : Set G} (hA : A.Nonempty) (n : ℕ) :
    (1 : G) ∈ iter A (n + 1) := by
  induction n with
  | zero => exact one_mem_leftDiff hA
  | succ n ih => exact one_mem_leftDiff ⟨1, ih⟩

private theorem positive_iterates_monotone {A : Set G} (hA : A.Nonempty) :
    Monotone (fun n : ℕ => iter A (n + 1)) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  change x ∈ leftDiff (iter A (n + 1))
  exact Set.mem_mul.mpr
    ⟨1, Set.mem_inv.mpr (by simpa using one_mem_positive_iterate hA n), x, hx, one_mul x⟩

private theorem rightSubfactor_iff_direct_and_cover {A B : Set G} (hA : A.Nonempty) :
    rightSubfactor A B ↔ direct A B ∧ leftDiff A * B = univ := by
  constructor
  · rintro ⟨hB, hMax⟩
    refine ⟨hB, eq_univ_of_forall fun x => ?_⟩
    by_contra hx
    have hxB : x ∉ B := fun h =>
      hx (Set.mem_mul.mpr ⟨1, one_mem_leftDiff hA, x, h, one_mul x⟩)
    have hxLeft {b : G} (hb : b ∈ B) (h : x * b⁻¹ ∈ leftDiff A) : False :=
      hx (Set.mem_mul.mpr ⟨x * b⁻¹, h, b, hb, by simp⟩)
    have hInsert : direct A (insert x B) := by
      apply (direct_iff_no_collision A _).mpr
      intro b hb c hc h
      rcases Set.mem_insert_iff.mp hb with hbx | hb
      · subst b
        rcases Set.mem_insert_iff.mp hc with hcx | hc
        · exact hcx.symm
        · exact (hxLeft hc h).elim
      · rcases Set.mem_insert_iff.mp hc with hcx | hc
        · subst c
          have hinv : (b * x⁻¹)⁻¹ ∈ leftDiff A := by
            rw [← leftDiff_inv A]
            exact Set.inv_mem_inv.mpr h
          exact (hxLeft hb (by simpa only [mul_inv_rev, inv_inv] using hinv)).elim
        · exact (direct_iff_no_collision A B).mp hB b hb c hc h
    exact hxB (hMax _ (Set.subset_insert x B) hInsert (Set.mem_insert x B))
  · rintro ⟨hB, hCover⟩
    refine ⟨hB, fun C hBC hC x hx => ?_⟩
    have hxCover : x ∈ leftDiff A * B := hCover ▸ Set.mem_univ x
    obtain ⟨d, hd, b, hb, rfl⟩ := Set.mem_mul.mp hxCover
    have hdb : (d * b) * b⁻¹ ∈ leftDiff A := by simpa
    have heq := (direct_iff_no_collision A C).mp hC (d * b) hx b (hBC hb) hdb
    rwa [heq]

private theorem exists_rightSubfactor (A : Set G) : ∃ B : Set G, rightSubfactor A B := by
  let S : Set (Set G) := {B | direct A B}
  obtain ⟨B, hB⟩ := zorn_subset S (fun chain hChain hComparable => by
    refine ⟨⋃₀ chain, ?_, fun C hC => Set.subset_sUnion_of_mem hC⟩
    change direct A (⋃₀ chain)
    apply (direct_iff_no_collision A _).mpr
    intro b hb c hc h
    obtain ⟨B, hB, hb⟩ := Set.mem_sUnion.mp hb
    obtain ⟨C, hC, hc⟩ := Set.mem_sUnion.mp hc
    rcases hComparable.total hB hC with hBC | hCB
    · exact (direct_iff_no_collision A C).mp (hChain hC) b (hBC hb) c hc h
    · exact (direct_iff_no_collision A B).mp (hChain hB) b hb c (hCB hc) h)
  exact ⟨B, hB.prop, fun C hBC hC => hB.le_of_ge hC hBC⟩

private theorem finite_rightSubfactor_forces_stabilization {A B : Set G}
    (hA : A.Nonempty) (hUnion : positiveUnion A = univ)
    (hB : rightSubfactor A B) (hFinite : B.Finite) :
    ∃ n : ℕ, iter A n = iter A (n + 1) := by
  have hMono := positive_iterates_monotone hA
  have hSubset : (hFinite.toFinset : Set G) ⊆ ⋃ i : ℕ, iter A (i + 1) := by
    intro b _
    have hb : b ∈ positiveUnion A := hUnion ▸ Set.mem_univ b
    obtain ⟨i, hi, hb⟩ := hb
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact Set.mem_iUnion.mpr ⟨j, hb⟩
  obtain ⟨i, hi⟩ := hMono.directed_le.exists_mem_subset_of_finset_subset_biUnion hSubset
  rw [hFinite.coe_toFinset] at hi
  have hFirst : leftDiff A ⊆ iter A (i + 1) := hMono (Nat.zero_le i)
  have hProduct : leftDiff A * B ⊆ iter A ((i + 1) + 1) := by
    change leftDiff A * B ⊆ (iter A (i + 1))⁻¹ * iter A (i + 1)
    change leftDiff A * B ⊆ (leftDiff (iter A i))⁻¹ * iter A (i + 1)
    rw [leftDiff_inv]
    exact Set.mul_subset_mul hFirst hi
  have hCover := ((rightSubfactor_iff_direct_and_cover hA).mp hB).2
  have hFull : iter A ((i + 1) + 1) = univ := by
    rw [hCover] at hProduct
    exact Set.eq_univ_of_univ_subset hProduct
  refine ⟨(i + 1) + 1, hFull.trans ?_⟩
  exact (Set.eq_univ_of_univ_subset (hFull ▸ hMono (Nat.le_succ (i + 1)))).symm

/-- An exhaustive, nonstabilizing positive tower has attained right subfactor
spectrum consisting of the countable cardinal. -/
private theorem cardinalSpectrum_eq_singleton (G : Type u) [Group G] [Countable G] [_infiniteG : Infinite G]
    (A : Set G) (hA : A.Nonempty) (hUnion : positiveUnion A = univ)
    (hNoEq : ∀ n : ℕ, iter A n ≠ iter A (n + 1)) :
    cardinalSpectrum A = {ℵ₀} := by
  have mk_subfactor (B : Set G) (hB : rightSubfactor A B) : Cardinal.mk B = ℵ₀ := by
    have hInfinite : Infinite B := not_finite_iff_infinite.mp (fun hFinite =>
      let ⟨n, hn⟩ := finite_rightSubfactor_forces_stabilization hA hUnion hB hFinite
      hNoEq n hn)
    exact Cardinal.mk_eq_aleph0 B
  apply Set.Subset.antisymm
  · rintro c ⟨B, hB, rfl⟩
    exact Set.mem_singleton_iff.mpr (mk_subfactor B hB)
  · intro c hc
    obtain rfl := Set.mem_singleton_iff.mp hc
    obtain ⟨B, hB⟩ := exists_rightSubfactor A
    exact ⟨B, hB, mk_subfactor B hB⟩

/-- In a countably infinite group, a nonempty subset whose positive left differences
exhaust the group without consecutive equality has an attained singleton right
subfactor spectrum and both right subindices equal to ℵ₀. -/
theorem result (G : Type u) [Group G] [Countable G] [_infiniteG : Infinite G]
    (A : Set G) (hA : A.Nonempty) (hUnion : positiveUnion A = univ)
    (hNoEq : ∀ n : ℕ, iter A n ≠ iter A (n + 1)) :
    cardinalSpectrum A = {ℵ₀} ∧ upperRight A = ℵ₀ ∧ lowerRight A = ℵ₀ := by
  have hSpectrum := cardinalSpectrum_eq_singleton G A hA hUnion hNoEq
  refine ⟨hSpectrum, ?_⟩
  unfold upperRight lowerRight
  rw [hSpectrum]
  exact ⟨csSup_singleton _, csInf_singleton _⟩

end D5.S3.Arith.Additive.HooshmandG2Forward
