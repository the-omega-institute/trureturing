/- GID: D5/S3/Quantum/Information/GramGeometry/CenteredGramColumnBound
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/CenteredGramColumnBound
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: A diagonal contrast and both first-column orientations bound centered Hermitian Gram mass. -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Quantum.Information.GramGeometry.CenteredGramColumnBound

/-- The diagonal spread and the two orientations of the distinguished column
give a lower bound for the centered Frobenius norm of a Hermitian matrix. -/
theorem centered_first_column_bound {n : ℕ} (hn : 0 < n) (m : ℝ)
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hG : G.IsHermitian)
    (htrace : (∑ i, (G i i).re) = ((n + 1 : ℕ) : ℝ) * m) :
    (1 + 1 / (n : ℝ)) * ((G 0 0).re - m)^2 +
      2 * (∑ i : Fin n, Complex.normSq (G i.succ 0)) ≤
        ∑ i, ∑ j, Complex.normSq (G i j - if i = j then (m : ℂ) else 0) := by
  classical
  let q (i : Fin (n + 1)) := (G i i).re - m
  have hq : (∑ i : Fin (n + 1), q i) = 0 := by
    simp [q, Finset.sum_sub_distrib, htrace]
  have hqs : (∑ i : Fin n, q i.succ) = -q 0 := by
    rw [Fin.sum_univ_succ] at hq
    linarith
  have htail : (q 0)^2 / (n : ℝ) ≤ ∑ i : Fin n, (q i.succ)^2 := by
    have hnonzero : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    apply (div_le_iff₀ hnonzero).2
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n => q i.succ)
    simpa [hqs, mul_comm] using hcs
  have hscale : (1 + 1 / (n : ℝ)) * (q 0)^2 =
      (q 0)^2 + (q 0)^2 / (n : ℝ) := by ring
  have hnorm (i : Fin (n + 1)) : (q i)^2 ≤ Complex.normSq (G i i - (m : ℂ)) := by
    rw [Complex.normSq_apply]
    simp only [q, Complex.sub_re, Complex.ofReal_re]
    nlinarith [sq_nonneg ((G i i - (m : ℂ)).im)]
  have hcross (i : Fin n) : Complex.normSq (G 0 i.succ) = Complex.normSq (G i.succ 0) := by
    rw [← hG.apply 0 i.succ]
    exact Complex.normSq_conj _
  let f (i j : Fin (n + 1)) := Complex.normSq (G i j - if i = j then (m : ℂ) else 0)
  have hdecomp : (∑ i, ∑ j, f i j) =
      f 0 0 + (∑ i : Fin n, f 0 i.succ) +
      (∑ i : Fin n, f i.succ 0) + (∑ i : Fin n, ∑ j : Fin n, f i.succ j.succ) := by
    conv_lhs => rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ (f := f 0)]
    simp_rw [Fin.sum_univ_succ (f := fun j => f _ j)]
    rw [Finset.sum_add_distrib]
    ring
  have hfirst : (q 0)^2 ≤ f 0 0 := by simpa [f] using hnorm 0
  have hfour : (∑ i : Fin n, (q i.succ)^2) ≤ ∑ i : Fin n, ∑ j : Fin n, f i.succ j.succ := by
    apply Finset.sum_le_sum
    intro i _
    have hd : (q i.succ)^2 ≤ f i.succ i.succ := by simpa [f] using hnorm i.succ
    refine hd.trans ?_
    exact Finset.single_le_sum (f := fun j : Fin n => f i.succ j.succ)
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  have hrow : (∑ i : Fin n, f 0 i.succ) = ∑ i : Fin n, Complex.normSq (G i.succ 0) := by
    apply Finset.sum_congr rfl
    intro i _
    simpa [f, Ne.symm (Fin.succ_ne_zero i)] using hcross i
  have hcol : (∑ i : Fin n, f i.succ 0) = ∑ i : Fin n, Complex.normSq (G i.succ 0) := by
    simp [f, Fin.succ_ne_zero]
  change _ ≤ ∑ i, ∑ j, f i j
  rw [hdecomp, hrow, hcol]
  change (1 + 1 / (n : ℝ)) * (q 0)^2 + _ ≤ _
  rw [hscale]
  linarith only [htail, hfirst, hfour]


end D5.S3.Quantum.Information.GramGeometry.CenteredGramColumnBound
