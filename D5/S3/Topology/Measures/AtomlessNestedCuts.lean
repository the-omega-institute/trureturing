/- GID: D5/S3/Topology/Measures/AtomlessNestedCuts
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/AtomlessNestedCuts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Measure.Real]
   utility: none
   digest: Compatible measurable cuts with exact masses and symmetric-difference distances -/

module

public import D5.S3.Topology.Measures.AtomlessMassPort
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# Compatible cuts in an atomless finite carrier

Successive halving produces compatible dyadic partitions. Ordered prefixes of the
partitions increase under refinement and approximate every prescribed proportion
of the carrier's measure.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open Omega.Topology.Measures.AtomlessMassPort

namespace Omega.Topology.Measures.AtomlessNestedCuts

variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ] (hA : IsAtomless μ)

private noncomputable def halfSet (u : Set X) : Set X := by
  classical
  exact if hu : MeasurableSet u then
    Classical.choose (isAtomless_exists_subset_measure_eq hA hu
      (t := μ u / 2) ENNReal.half_le_self)
  else ∅

private theorem halfSet_spec (u : Set X) (hu : MeasurableSet u) :
    halfSet μ hA u ⊆ u ∧ MeasurableSet (halfSet μ hA u) ∧
      μ (halfSet μ hA u) = μ u / 2 := by
  simpa only [halfSet, dite_eq_left hu] using
    (Classical.choose_spec (isAtomless_exists_subset_measure_eq hA hu
      (t := μ u / 2) ENNReal.half_le_self))

private theorem halfSet_real (u : Set X) (hu : MeasurableSet u) :
    μ.real (halfSet μ hA u) = μ.real u / 2 := by
  simp only [measureReal_def, (halfSet_spec μ hA u hu).2.2,
    ENNReal.toReal_div, ENNReal.toReal_ofNat]

private theorem remainder_real (u : Set X) (hu : MeasurableSet u) :
    μ.real (u \ halfSet μ hA u) = μ.real u / 2 := by
  rw [measureReal_sdiff (halfSet_spec μ hA u hu).1
      (halfSet_spec μ hA u hu).2.1, halfSet_real μ hA u hu]
  ring

private noncomputable def cell (s : Set X) : ℕ → ℕ → Set X
  | 0, _ => s
  | n + 1, k =>
      if k % 2 = 0 then halfSet μ hA (cell s n (k / 2))
      else cell s n (k / 2) \ halfSet μ hA (cell s n (k / 2))

private theorem cell_measurable (s : Set X) (hs : MeasurableSet s) (n k : ℕ) :
    MeasurableSet (cell μ hA s n k) := by
  induction n generalizing k with
  | zero => simpa only [cell] using hs
  | succ n ih =>
      simp only [cell]
      split_ifs
      · exact (halfSet_spec μ hA _ (ih (k / 2))).2.1
      · exact (ih (k / 2)).diff (halfSet_spec μ hA _ (ih (k / 2))).2.1

private theorem cell_succ_subset (s : Set X) (hs : MeasurableSet s) (n k : ℕ) :
    cell μ hA s (n + 1) k ⊆ cell μ hA s n (k / 2) := by
  simp only [cell]
  split_ifs
  · exact (halfSet_spec μ hA _ (cell_measurable μ hA s hs n (k / 2))).1
  · exact sdiff_subset

private theorem cell_subset (s : Set X) (hs : MeasurableSet s) (n k : ℕ) :
    cell μ hA s n k ⊆ s := by
  induction n generalizing k with
  | zero => exact Subset.rfl
  | succ n ih => exact (cell_succ_subset μ hA s hs n k).trans (ih (k / 2))

private theorem cell_real (s : Set X) (hs : MeasurableSet s) (n k : ℕ) :
    μ.real (cell μ hA s n k) = (1 / 2 : ℝ) ^ n * μ.real s := by
  induction n generalizing k with
  | zero => simp only [cell, pow_zero, one_mul]
  | succ n ih =>
      simp only [cell]
      split_ifs
      · rw [halfSet_real μ hA _ (cell_measurable μ hA s hs n (k / 2)), ih]
        rw [pow_succ]
        ring
      · rw [remainder_real μ hA _ (cell_measurable μ hA s hs n (k / 2)), ih]
        rw [pow_succ]
        ring

private theorem cells_disjoint (s : Set X) (hs : MeasurableSet s) (n : ℕ) :
    ∀ {i j : ℕ}, i < 2 ^ n → j < 2 ^ n → i ≠ j →
      Disjoint (cell μ hA s n i) (cell μ hA s n j) := by
  induction n with
  | zero =>
      intro i j hi hj hij
      simp only [pow_zero] at hi hj
      omega
  | succ n ih =>
      intro i j hi hj hij
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      by_cases heq : i / 2 = j / 2
      · have himod : i % 2 < 2 := Nat.mod_lt _ (by decide)
        have hjmod : j % 2 < 2 := Nat.mod_lt _ (by decide)
        simp only [cell, heq] at hxi hxj
        split_ifs at hxi hxj with hi0 hj0
        · omega
        · exact hxj.2 hxi
        · exact hxi.2 hxj
        · omega
      · have hip : i / 2 < 2 ^ n := by
          rw [pow_succ] at hi
          omega
        have hjp : j / 2 < 2 ^ n := by
          rw [pow_succ] at hj
          omega
        exact Set.disjoint_left.mp (ih hip hjp heq)
          (cell_succ_subset μ hA s hs n i hxi)
          (cell_succ_subset μ hA s hs n j hxj)

private def dyadicPrefix (s : Set X) (n m : ℕ) : Set X :=
  ⋃ k < m, cell μ hA s n k

private theorem prefix_measurable (s : Set X) (hs : MeasurableSet s) (n m : ℕ) :
    MeasurableSet (dyadicPrefix μ hA s n m) := by
  exact MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => cell_measurable μ hA s hs n k

private theorem prefix_subset (s : Set X) (hs : MeasurableSet s) (n m : ℕ) :
    dyadicPrefix μ hA s n m ⊆ s := by
  intro x hx
  simp only [dyadicPrefix, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨k, _, hxk⟩ := hx
  exact cell_subset μ hA s hs n k hxk

private theorem prefix_mono (s : Set X) (n : ℕ) {m l : ℕ} (hml : m ≤ l) :
    dyadicPrefix μ hA s n m ⊆ dyadicPrefix μ hA s n l := by
  intro x hx
  simp only [dyadicPrefix, Set.mem_iUnion, exists_prop] at hx ⊢
  obtain ⟨k, hk, hxk⟩ := hx
  exact ⟨k, lt_of_lt_of_le hk hml, hxk⟩

private theorem prefix_refine (s : Set X) (hs : MeasurableSet s) (n m : ℕ) :
    dyadicPrefix μ hA s n m = dyadicPrefix μ hA s (n + 1) (2 * m) := by
  ext x
  simp only [dyadicPrefix, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, hxk⟩
    by_cases hxl : x ∈ halfSet μ hA (cell μ hA s n k)
    · refine ⟨2 * k, by omega, ?_⟩
      have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      simpa only [cell, hmod, hdiv, ite_true] using hxl
    · refine ⟨2 * k + 1, by omega, ?_⟩
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simpa only [cell, hmod, hdiv, one_ne_zero, ite_false] using
        (show x ∈ cell μ hA s n k \ halfSet μ hA (cell μ hA s n k) from ⟨hxk, hxl⟩)
  · rintro ⟨k, hk, hxk⟩
    exact ⟨k / 2, by omega, cell_succ_subset μ hA s hs n k hxk⟩

private theorem prefix_real (s : Set X) (hs : MeasurableSet s) (n m : ℕ)
    (hm : m ≤ 2 ^ n) :
    μ.real (dyadicPrefix μ hA s n m) = (m : ℝ) * ((1 / 2 : ℝ) ^ n * μ.real s) := by
  have hd : Set.PairwiseDisjoint (↑(Finset.range m)) (cell μ hA s n) := by
    intro i hi j hj hij
    exact cells_disjoint μ hA s hs n
      (lt_of_lt_of_le (Finset.mem_range.mp hi) hm)
      (lt_of_lt_of_le (Finset.mem_range.mp hj) hm) hij
  calc
    μ.real (dyadicPrefix μ hA s n m) = ∑ k ∈ Finset.range m, μ.real (cell μ hA s n k) := by
      simpa only [dyadicPrefix, Finset.mem_range] using
        (measureReal_biUnion_finset (μ := μ) hd
          (fun k _ => cell_measurable μ hA s hs n k))
    _ = ∑ _k ∈ Finset.range m, (1 / 2 : ℝ) ^ n * μ.real s := by
      apply Finset.sum_congr rfl
      intro k _
      exact cell_real μ hA s hs n k
    _ = (m : ℝ) * ((1 / 2 : ℝ) ^ n * μ.real s) := by simp [nsmul_eq_mul]

end Omega.Topology.Measures.AtomlessNestedCuts
