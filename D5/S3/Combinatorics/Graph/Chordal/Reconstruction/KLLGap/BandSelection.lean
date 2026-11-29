/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/BandSelection
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A weighted band objective admits a clique-supported improvement. -/
import OmegaBuild.Commands
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic

/-! # Clique support for a weighted band -/

compile_only_with_mathlib

namespace KLLChordalGap

open Finset
open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- The finite set of strictly positive coordinates of a mass distribution. -/
noncomputable def positiveSupport (p : I → ℝ) : Finset I := by
  classical
  exact Finset.univ.filter fun i => 0 < p i

private noncomputable def move (p : I → ℝ) (i j : I) : I → ℝ := by
  classical
  exact fun k => p k + (if k = i then p j else 0) - (if k = j then p j else 0)

private theorem move_dot (p f : I → ℝ) (i j : I) :
    (∑ k, move p i j k * f k) = (∑ k, p k * f k) + p j * (f i - f j) := by
  classical
  simp only [move, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem move_simplex (p : I → ℝ) (hp : p ∈ stdSimplex ℝ I)
    {i j : I} (hij : i ≠ j) : move p i j ∈ stdSimplex ℝ I := by
  classical
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hi : k = i
    · subst k
      simpa [move, hij] using add_nonneg (hp.1 i) (hp.1 j)
    · by_cases hj : k = j
      · subst k
        simp [move, hij.symm]
      · simpa [move, hi, hj] using hp.1 k
  · simpa [hp.2] using move_dot p (fun _ => 1) i j

private theorem move_support (p : I → ℝ) {i j : I} (hij : i ≠ j)
    (hi : i ∈ positiveSupport p) (hj : j ∈ positiveSupport p) :
    positiveSupport (move p i j) ⊂ positiveSupport p := by
  classical
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro k hk
    by_cases hki : k = i
    · exact hki ▸ hi
    · by_cases hkj : k = j
      · subst k
        simp [positiveSupport, move, hij.symm] at hk
      · simpa [positiveSupport, move, hki, hkj] using hk
  · intro h
    have hm : j ∈ positiveSupport (move p i j) := h.symm ▸ hj
    simp [positiveSupport, move, hij.symm] at hm

/-- Energy for a symmetric band with zero diagonal and a linear penalty. -/
noncomputable def bandObjective (F : I → I → ℝ) (e p : I → ℝ) : ℝ :=
  1 - (∑ i, ∑ j, p i * p j * F i j) + ∑ i, p i * e i

private theorem move_objective (F : I → I → ℝ) (e p : I → ℝ)
    (hF : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0)
    {i j : I} (hij : F i j = 0) :
    bandObjective F e (move p i j) = bandObjective F e p +
      p j * (e i - e j - 2 * ∑ k, p k * (F i k - F j k)) := by
  have hji : F j i = 0 := (hF j i).trans hij
  let row (i : I) := ∑ j, p j * F i j
  let diff (k : I) := F i k - F j k
  have hrow (x : I) : ∑ k, move p i j k * F x k = row x + p j * diff x := by
    rw [move_dot, hF x i, hF x j]
  have hi : diff i = 0 := by simp [diff, hdiag i, hji]
  have hj : diff j = 0 := by simp [diff, hdiag j, hij]
  unfold bandObjective
  simp_rw [mul_assoc, ← mul_sum, hrow]
  rw [move_dot (f := fun k => row k + p j * diff k), move_dot (f := e)]
  have he : (∑ k, p k * (row k + p j * diff k)) =
      (∑ k, p k * row k) + p j * ∑ k, p k * diff k := by
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  rw [he, hi, hj]
  have hr : row i - row j = ∑ k, p k * diff k := by
    simp only [row, diff, mul_sub, sum_sub_distrib]
  linarith only [show
    p j * (row i - row j) = p j * (∑ k, p k * diff k) from congrArg (p j * ·) hr]

/-- For a band that vanishes on the diagonal, a probability vector can be
replaced by one whose distinct positive coordinates interact through nonzero band entries. -/
theorem band_objective_clique_support (F : I → I → ℝ) (e p : I → ℝ)
    (hF : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) (hp : p ∈ stdSimplex ℝ I) :
    ∃ w ∈ stdSimplex ℝ I, bandObjective F e w ≤ bandObjective F e p ∧
      ∀ i ∈ positiveSupport w, ∀ j ∈ positiveSupport w, i ≠ j → F i j ≠ 0 := by
  classical
  induction hn : (positiveSupport p).card using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hc : ∀ i ∈ positiveSupport p, ∀ j ∈ positiveSupport p, i ≠ j → F i j ≠ 0
    · exact ⟨p, hp, le_rfl, hc⟩
    push Not at hc
    obtain ⟨i, hi, j, hj, hij, hzero⟩ := hc
    let s := e i - e j - 2 * ∑ k, p k * (F i k - F j k)
    have improve (i j : I) (hij : i ≠ j)
        (hi : i ∈ positiveSupport p) (hj : j ∈ positiveSupport p)
        (hobj : bandObjective F e (move p i j) ≤ bandObjective F e p) :
        ∃ w ∈ stdSimplex ℝ I, bandObjective F e w ≤ bandObjective F e p ∧
          ∀ i ∈ positiveSupport w, ∀ j ∈ positiveSupport w, i ≠ j → F i j ≠ 0 := by
      obtain ⟨w, hw, hcost, hcl⟩ := ih _ (hn ▸ card_lt_card (move_support p hij hi hj)) _
        (move_simplex p hp hij) rfl
      exact ⟨w, hw, hcost.trans hobj, hcl⟩
    rcases le_total s 0 with hs | hs
    · apply improve i j hij hi hj
      rw [move_objective F e p hF hdiag hzero]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hp.1 j) hs)
    · apply improve j i hij.symm hj hi
      rw [move_objective F e p hF hdiag ((hF j i).trans hzero)]
      have hneg : e j - e i - 2 * ∑ k, p k * (F j k - F i k) = -s := by
        dsimp [s]
        simp_rw [mul_sub, sum_sub_distrib]
        ring
      rw [hneg]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hp.1 i) (neg_nonpos.mpr hs))

end KLLChordalGap
