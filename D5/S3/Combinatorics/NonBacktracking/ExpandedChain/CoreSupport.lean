/- GID: D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreSupport
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Balance makes weak connectivity of the core support sufficient for irreducibility. -/

module

public import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Fundamental
import Mathlib.Tactic.Linarith

/-! # Irreducibility from connectivity and balance -/

public section

open Matrix Relation

namespace D5.S3.Combinatorics.NonBacktracking.ExpandedChain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A weakly connected positive support is strongly connected when the matrix
has equal incoming and outgoing mass at each state. -/
theorem irreducible_of_connected_support {Q : Matrix ι ι ℝ}
    (hrow : Q ∈ rowStochastic ℝ ι) (hcol : Q ∈ colStochastic ℝ ι)
    (hconn : ∀ a b, ReflTransGen (fun i j => 0 < Q i j ∨ 0 < Q j i) a b) :
    Irreducible Q := by
  classical
  intro a b
  let reach := fun j => ReflTransGen (fun i k => 0 < Q i k) a j
  let s := Finset.univ.filter reach
  let t := Finset.univ.filter (fun j => ¬ reach j)
  have hs (i : ι) : i ∈ s ↔ reach i := by simp [s]
  have ht (i : ι) : i ∈ t ↔ ¬ reach i := by simp [t]
  have hout {i j : ι} (hi : reach i) (hj : ¬ reach j) : Q i j = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => hj (hi.tail hp)) (hrow.1 i j)
  have hrows (i : ι) (hi : i ∈ s) : (∑ j ∈ s, Q i j) = 1 := by
    have hzero : (∑ j ∈ t, Q i j) = 0 :=
      Finset.sum_eq_zero (fun j hj => hout ((hs i).mp hi) ((ht j).mp hj))
    have hsplit : (∑ j ∈ s, Q i j) + (∑ j ∈ t, Q i j) = ∑ j, Q i j :=
      Finset.sum_filter_add_sum_filter_not Finset.univ reach (Q i)
    rw [hzero, add_zero, sum_row_of_mem_rowStochastic hrow] at hsplit
    exact hsplit
  have hbal : (∑ j ∈ s, ∑ i ∈ t, Q i j) = 0 := by
    have hsplit (j : ι) :
        (∑ i ∈ s, Q i j) + (∑ i ∈ t, Q i j) = 1 := by
      rw [show (∑ i ∈ s, Q i j) + (∑ i ∈ t, Q i j) = ∑ i, Q i j from
        Finset.sum_filter_add_sum_filter_not Finset.univ reach (fun i => Q i j),
        sum_col_of_mem_colStochastic hcol]
    have htotal := Finset.sum_congr rfl (fun j (_ : j ∈ s) => hsplit j)
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := s) (t := s)] at htotal
    rw [Finset.sum_congr rfl hrows] at htotal
    linarith
  have hin {i j : ι} (hi : ¬ reach i) (hj : reach j) : Q i j = 0 := by
    have hj' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ s) => Finset.sum_nonneg (fun i (_ : i ∈ t) => hrow.1 i j))).mp
      hbal j ((hs j).mpr hj)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ t) => hrow.1 i j)).mp
      hj' i ((ht i).mpr hi)
  change reach b
  induction hconn a b with
  | refl => exact .refl
  | @tail i j _ hij ih =>
    by_contra h
    rcases hij with hp | hp
    · exact hp.ne' (hout ih h)
    · exact hp.ne' (hin h ih)

end D5.S3.Combinatorics.NonBacktracking.ExpandedChain
