/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Cycles/CycleIndex
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Cycle Index for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.PrincipalFactors
import Mathlib.GroupTheory.Perm.Centralizer

set_option autoImplicit false

namespace ThawinrakCycles

open Equiv Equiv.Perm Finset Polynomial
open scoped BigOperators

/- The partition cardinality argument is adapted in this scratch module from the private
lemmas of D5.S3.Combinatorics.Permutation.RiveraSignedPermutationRoots on dev. -/
private def countFactorials (m : Multiset ℕ) : ℕ :=
  ∏ i ∈ m.toFinset, (m.count i).factorial

private theorem countFactorials_add_ones (m : Multiset ℕ) (t : ℕ) (h1 : 1 ∉ m) :
    countFactorials (m + Multiset.replicate t 1) = t.factorial * countFactorials m := by
  classical
  have hm : 1 ∉ m.toFinset := fun h => h1 (Multiset.mem_toFinset.mp h)
  cases t with
  | zero => simp
  | succ t =>
    have hs : (Multiset.replicate (t + 1) 1).toFinset = {1} := by
      ext i
      simp only [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
      omega
    unfold countFactorials
    rw [Multiset.toFinset_add, hs, Finset.union_singleton, prod_insert hm]
    simp only [Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero_of_notMem h1, zero_add]
    congr 1
    exact prod_congr rfl fun i hi => by
      have hne : 1 ≠ i := fun h => hm (h.symm ▸ hi)
      rw [Multiset.count_replicate, ite_eq_right hne, add_zero]

private theorem partition_parts_split {c : ℕ} (p : Nat.Partition c) :
    let m := p.parts.filter (fun i => 2 ≤ i)
    m.sum ≤ c ∧ (∀ i ∈ m, 2 ≤ i) ∧
      p.parts = m + Multiset.replicate (c - m.sum) 1 := by
  dsimp only
  let m := p.parts.filter (fun i => 2 ≤ i)
  have hfilter : p.parts.filter (fun i => ¬ 2 ≤ i) = p.parts.filter (Eq 1) := by
    apply Multiset.filter_congr
    intro i hi
    have := p.parts_pos hi
    omega
  have hsplit : m + Multiset.replicate (p.parts.count 1) 1 = p.parts := by
    rw [← Multiset.filter_eq p.parts 1, ← hfilter]
    exact Multiset.filter_add_not _ _
  have hsum : m.sum + p.parts.count 1 = c := by
    simpa [Multiset.sum_add, Multiset.sum_replicate, p.parts_sum] using
      congrArg Multiset.sum hsplit
  change m.sum ≤ c ∧ (∀ i ∈ m, 2 ≤ i) ∧ _
  refine ⟨by omega, fun i hi => (Multiset.mem_filter.mp hi).2, ?_⟩
  rw [show c - m.sum = p.parts.count 1 by omega, hsplit]

private def fullCyclePartition {c : ℕ} (σ : Perm (Fin c)) : Nat.Partition c :=
  ⟨σ.partition.parts, σ.partition.parts_pos, σ.partition.parts_sum.trans (Fintype.card_fin c)⟩

private theorem fullCyclePartition_parts {c : ℕ} (σ : Perm (Fin c)) :
    (fullCyclePartition σ).parts =
      σ.cycleType + Multiset.replicate (c - σ.cycleType.sum) 1 := by
  change σ.partition.parts = _
  rw [Equiv.Perm.parts_partition, Fintype.card_fin, Equiv.Perm.sum_cycleType]

private theorem card_partition_mul {c : ℕ} (p : Nat.Partition c) :
    #((univ : Finset (Perm (Fin c))).filter
      (fun σ => fullCyclePartition σ = p)) *
        (p.parts.prod * countFactorials p.parts) = c.factorial := by
  classical
  let m := p.parts.filter (fun i => 2 ≤ i)
  obtain ⟨hm, hpos, hparts⟩ := partition_parts_split p
  change m.sum ≤ c at hm
  change ∀ i ∈ m, 2 ≤ i at hpos
  change p.parts = m + Multiset.replicate (c - m.sum) 1 at hparts
  have hcycle : ∀ σ : Perm (Fin c),
      (fullCyclePartition σ) = p ↔ σ.cycleType = m := by
    intro σ
    have hs := fullCyclePartition_parts σ
    constructor
    · intro h
      have ht := congrArg (fun p : Nat.Partition c => p.parts.filter (fun i => 2 ≤ i)) h
      rw [hs, Multiset.filter_add, Multiset.filter_eq_self.mpr
        (fun _ hi => Equiv.Perm.two_le_of_mem_cycleType hi),
        Multiset.filter_eq_nil.mpr (by simp [Multiset.mem_replicate]), add_zero] at ht
      exact ht
    · intro h
      exact Nat.Partition.ext (by rw [hs, h, hparts])
  have h1 : 1 ∉ m := fun h => by have := hpos 1 h; omega
  simp_rw [hcycle]
  have hcard := Equiv.Perm.card_of_cycleType_mul_eq (Fin c) m
  rw [Fintype.card_fin, ite_eq_left ⟨hm, hpos⟩] at hcard
  have hden : p.parts.prod * countFactorials p.parts =
      (c - m.sum).factorial * m.prod * countFactorials m := by
    rw [hparts, Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one,
      countFactorials_add_ones _ _ h1]
    ac_rfl
  rw [hden]
  exact hcard


private theorem fullCyclePartition_lengths {c : ℕ} (σ : Perm (Fin c)) :
    (fullCyclePartition σ).parts = cycleLengths σ := by
  rw [fullCyclePartition_parts, cycleLengths_eq]

/-- Weighted cycle enumeration grouped by full cycle partitions. The denominator includes
a factorial for the number of one-cycles. -/
theorem weighted_cycle_index (c : ℕ) (f : ℕ → ℚ[X]) :
    (∑ σ : Perm (Fin c), cycleWeight f (cycleLengths σ)) =
      C (c.factorial : ℚ) * ∑ p : Nat.Partition c,
        C (((p.parts.prod * countFactorials p.parts : ℕ) : ℚ)⁻¹) *
          cycleWeight f p.parts := by
  classical
  simp_rw [← fullCyclePartition_lengths]
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Perm (Fin c))))
    (t := (univ : Finset (Nat.Partition c))) (g := fullCyclePartition)
    (fun _ _ => mem_univ _), mul_sum]
  apply sum_congr rfl
  intro p _
  let d := p.parts.prod * countFactorials p.parts
  let N := (univ.filter (fun σ : Perm (Fin c) => fullCyclePartition σ = p)).card
  have hd : 0 < d := Nat.mul_pos
    (Multiset.prod_pos fun i hi => p.parts_pos hi)
    (prod_pos fun _ _ => Nat.factorial_pos _)
  have hN : N * d = c.factorial := card_partition_mul p
  have hQ : (N : ℚ) = (c.factorial : ℚ) * (d : ℚ)⁻¹ := by
    rw [← hN, Nat.cast_mul]
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  calc
    _ = ∑ σ ∈ univ.filter (fun σ => fullCyclePartition σ = p), cycleWeight f p.parts := by
      exact sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← map_mul, ← hQ]
      simp [N]

/-- Auxiliary cycles have v colors and contribute a choice of 1 through the cycle size. -/
noncomputable def auxiliaryWeight (v r : ℕ) : ℚ[X] :=
  C (v : ℚ) * ∑ j ∈ range r, X ^ (j + 1)

noncomputable def auxiliarySum (c v : ℕ) : ℚ[X] :=
  ∑ σ : Perm (Fin c), cycleWeight (auxiliaryWeight v) (cycleLengths σ)

theorem auxiliarySum_zero_size (v : ℕ) : auxiliarySum 0 v = 1 := by
  unfold auxiliarySum
  have h (σ : Perm (Fin 0)) : σ = 1 := Subsingleton.elim _ _
  simp [h, cycleWeight, cycleLengths_eq]

theorem auxiliarySum_zero_weight (c : ℕ) (hc : 0 < c) : auxiliarySum c 0 = 0 := by
  unfold auxiliarySum
  apply sum_eq_zero
  intro σ _
  have hlength : (cycleLengths σ).sum = c := by
    simpa only [cycleLengths, Fintype.card_fin] using σ.partition.parts_sum
  have hne : cycleLengths σ ≠ 0 := by
    intro h
    simp [h] at hlength
    omega
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨i, hi, by simp [auxiliaryWeight]⟩)


end ThawinrakCycles
