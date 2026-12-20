/- GID: D5/S3/Geometry/Convex/ChainlinkCriterion
   generality: G
   mirror-B: D5/B/S3/Geometry/Convex/ChainlinkCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cyclic block bounds characterize nonempty chainlink polytopes and give their least point. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-!
# Chainlink polytope nonemptiness

The cyclic inequalities are those of Kantarcı Oğuz, Özel and Ravichandran,
*Chainlink Polytopes and Ehrhart-Equivalence*, Definition 3.1. The question
after Lemma 6.1 asks for an exact nonemptiness criterion.
The same inequalities apply here to arbitrary real capacities and link parameter.
https://arxiv.org/abs/2211.08382v1
-/

open scoped BigOperators

set_option autoImplicit false

namespace D5.S3.Geometry.Convex.ChainlinkCriterion

variable {s : ℕ} [NeZero s]

/-- The bounds and the link to the cyclic successor of each coordinate. -/
def polytope (a : Fin s → ℝ) (ℓ : ℝ) : Set (Fin s → ℝ) :=
  {x | ∀ i : Fin s, 0 ≤ x i ∧ x i ≤ a i ∧
    x i - x (i + Fin.ofNat s 1) ≤ a i - ℓ}

/-- The sum of the increments `ℓ - a j` along the `k` links ending at `i`. -/
private def pathValue (a : Fin s → ℝ) (ℓ : ℝ) (i : Fin s) (k : ℕ) : ℝ :=
  (k : ℝ) * ℓ - (∑ r ∈ Finset.range k, a (i - Fin.ofNat s (r + 1)))

/-- The maximum of the path values for lengths `0, …, s - 1` ending at `i`. -/
noncomputable def leastPoint (a : Fin s → ℝ) (ℓ : ℝ) (i : Fin s) : ℝ :=
  (Finset.range s).sup' (Finset.nonempty_range_iff.mpr (NeZero.ne s)) (pathValue a ℓ i)

private theorem ofNat_succ (r : ℕ) :
    Fin.ofNat s (r + 1) = Fin.ofNat s 1 + Fin.ofNat s r := by
  apply Fin.ext
  change (r + 1) % s = (1 % s + r % s) % s
  rw [Nat.add_comm r 1, Nat.add_mod 1 r s]

private theorem pathValue_zero (a : Fin s → ℝ) (ℓ : ℝ) (i : Fin s) :
    pathValue a ℓ i 0 = 0 := by
  simp [pathValue]

private theorem pathValue_succ (a : Fin s → ℝ) (ℓ : ℝ) (i : Fin s) (k : ℕ) :
    pathValue a ℓ (i + Fin.ofNat s 1) (k + 1) = pathValue a ℓ i k + ℓ - a i := by
  have hshift (r : ℕ) :
      (i + Fin.ofNat s 1) - Fin.ofNat s ((r + 1) + 1) =
        i - Fin.ofNat s (r + 1) := by
    rw [ofNat_succ (r + 1), ← sub_sub, add_sub_cancel_right]
  unfold pathValue
  rw [Finset.sum_range_succ', Nat.cast_add, Nat.cast_one]
  simp only [hshift, Nat.zero_add, add_sub_cancel_right]
  ring

private theorem block_sum_succ (a : Fin s → ℝ) (i : Fin s) (k : ℕ) :
    (∑ r ∈ Finset.range (k + 1), a (i - Fin.ofNat s r)) =
      (∑ r ∈ Finset.range k, a (i - Fin.ofNat s (r + 1))) + a i := by
  rw [Finset.sum_range_succ']
  simp only [Fin.ofNat_zero, sub_zero]

private theorem pathValue_full (a : Fin s → ℝ) (ℓ : ℝ) (i : Fin s) :
    pathValue a ℓ i s = (s : ℝ) * ℓ - (∑ j : Fin s, a j) := by
  have hsum : (∑ r ∈ Finset.range s, a (i - Fin.ofNat s (r + 1))) =
      ∑ j : Fin s, a j := by
    calc
      _ = ∑ j : Fin s, a (i - Fin.ofNat s (j.val + 1)) :=
        Finset.sum_range (fun r => a (i - Fin.ofNat s (r + 1)))
      _ = ∑ j : Fin s, a ((i - Fin.ofNat s 1) - j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [ofNat_succ, ← sub_sub, Fin.ofNat_val_eq_self]
      _ = ∑ j : Fin s, a j := (Equiv.subLeft (i - Fin.ofNat s 1)).sum_comp a
  simp only [pathValue, hsum]

private theorem cycle_bound_of_mem {a : Fin s → ℝ} {ℓ : ℝ} {x : Fin s → ℝ}
    (hx : x ∈ polytope a ℓ) : (s : ℝ) * ℓ ≤ ∑ i : Fin s, a i := by
  have hsum : (∑ i : Fin s, (x i - x (i + Fin.ofNat s 1))) ≤
      ∑ i : Fin s, (a i - ℓ) :=
    Finset.sum_le_sum fun i _ => (hx i).2.2
  have hshift : (∑ i : Fin s, x (i + Fin.ofNat s 1)) = ∑ i : Fin s, x i :=
    Equiv.sum_comp (Equiv.addRight (Fin.ofNat s 1)) x
  simp only [Finset.sum_sub_distrib, hshift, sub_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact sub_nonneg.mp hsum

private theorem pathValue_le_of_mem {a : Fin s → ℝ} {ℓ : ℝ} {x : Fin s → ℝ}
    (hx : x ∈ polytope a ℓ) (k : ℕ) : ∀ i : Fin s, pathValue a ℓ i k ≤ x i := by
  induction k with
  | zero =>
    intro i
    simpa only [pathValue_zero] using (hx i).1
  | succ k ih =>
    intro i
    let j := i - Fin.ofNat s 1
    have hj : j + Fin.ofNat s 1 = i := sub_add_cancel _ _
    have hstep := pathValue_succ a ℓ j k
    have hlink := (hx j).2.2
    rw [hj] at hstep hlink
    change pathValue a ℓ i (k + 1) ≤ x i
    rw [hstep]
    linarith only [ih j, hlink]

private theorem le_leastPoint (a : Fin s → ℝ) (ℓ : ℝ) (i : Fin s) (k : ℕ)
    (hk : k < s) : pathValue a ℓ i k ≤ leastPoint a ℓ i :=
  Finset.le_sup' (pathValue a ℓ i) (Finset.mem_range.mpr hk)

private theorem leastPoint_nonneg (a : Fin s → ℝ) (ℓ : ℝ) (i : Fin s) :
    0 ≤ leastPoint a ℓ i := by
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  simpa only [pathValue_zero] using le_leastPoint a ℓ i 0 hs

private theorem leastPoint_mem (a : Fin s → ℝ) (ℓ : ℝ)
    (hcycle : (s : ℝ) * ℓ ≤ ∑ i : Fin s, a i)
    (hblocks : ∀ (i : Fin s) (k : ℕ), k < s →
      (k : ℝ) * ℓ ≤ ∑ r ∈ Finset.range (k + 1), a (i - Fin.ofNat s r)) :
    leastPoint a ℓ ∈ polytope a ℓ := by
  intro i
  refine ⟨leastPoint_nonneg a ℓ i, ?_, ?_⟩
  · unfold leastPoint
    refine Finset.sup'_le _ _ ?_
    intro k hk
    have hb := hblocks i k (Finset.mem_range.mp hk)
    rw [block_sum_succ] at hb
    unfold pathValue
    linarith only [hb]
  · let next := i + Fin.ofNat s 1
    change leastPoint a ℓ i - leastPoint a ℓ next ≤ a i - ℓ
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup'
      (Finset.nonempty_range_iff.mpr (NeZero.ne s)) (pathValue a ℓ i)
    change leastPoint a ℓ i = pathValue a ℓ i k at hmax
    have hextend : pathValue a ℓ next (k + 1) = pathValue a ℓ i k + ℓ - a i :=
      pathValue_succ a ℓ i k
    have hbound : pathValue a ℓ next (k + 1) ≤ leastPoint a ℓ next := by
      by_cases hshort : k + 1 < s
      · exact le_leastPoint a ℓ next (k + 1) hshort
      · have hfull : k + 1 = s :=
          le_antisymm (Nat.succ_le_of_lt (Finset.mem_range.mp hk)) (Nat.le_of_not_lt hshort)
        rw [hfull, pathValue_full]
        exact (sub_nonpos.mpr hcycle).trans (leastPoint_nonneg a ℓ next)
    linarith only [hmax, hextend, hbound]

/-- Nonemptiness is equivalent to the full-cycle bound and the bounds for every block
of `k + 1` coordinates. Zero-link blocks express nonnegativity of the capacities.
For `s = 1`, these conditions are `0 ≤ a 0` and `ℓ ≤ a 0`. -/
theorem nonempty_iff (a : Fin s → ℝ) (ℓ : ℝ) :
    (polytope a ℓ).Nonempty ↔
      (s : ℝ) * ℓ ≤ (∑ i : Fin s, a i) ∧
      ∀ (i : Fin s) (k : ℕ), k < s →
        (k : ℝ) * ℓ ≤ (∑ r ∈ Finset.range (k + 1), a (i - Fin.ofNat s r)) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨cycle_bound_of_mem hx, ?_⟩
    intro i k _
    have h := (pathValue_le_of_mem hx k i).trans (hx i).2.1
    unfold pathValue at h
    rw [block_sum_succ]
    linarith only [h]
  · rintro ⟨hcycle, hblocks⟩
    exact ⟨leastPoint a ℓ, leastPoint_mem a ℓ hcycle hblocks⟩

/-- The finite path maximum is the coordinatewise least feasible point. -/
theorem isLeast_leastPoint (a : Fin s → ℝ) (ℓ : ℝ)
    (h : (polytope a ℓ).Nonempty) : IsLeast (polytope a ℓ) (leastPoint a ℓ) := by
  obtain ⟨hcycle, hblocks⟩ := (nonempty_iff a ℓ).mp h
  refine ⟨leastPoint_mem a ℓ hcycle hblocks, ?_⟩
  intro x hx i
  unfold leastPoint
  refine Finset.sup'_le _ _ ?_
  intro k _
  exact pathValue_le_of_mem hx k i

end D5.S3.Geometry.Convex.ChainlinkCriterion
