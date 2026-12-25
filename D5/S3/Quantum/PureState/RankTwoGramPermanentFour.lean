/- GID: D5/S3/Quantum/PureState/RankTwoGramPermanentFour
   generality: G
   mirror-B: D5/B/S3/Quantum/PureState/RankTwoGramPermanentFour
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Least permanent of a rank-two complex correlation matrix of order four. -/
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Quantum.PureState.RankTwoGramPermanentFour

open Matrix
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper
  (plusSpinor innerTwo spinors_unit spinors_cross)
open scoped ComplexConjugate

/-- The Bloch vector of `u ∈ ℂ²`: the expectation values `⟨u, σ u⟩` of the three Pauli matrices. -/
noncomputable def bloch (u : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * (conj (u 0) * u 1).re, 2 * (conj (u 0) * u 1).im,
    Complex.normSq (u 0) - Complex.normSq (u 1)]

/-! ### Permanents of orders three and four, grouped by cycle type -/

private theorem permanent_three_cycles (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A.permanent = A 0 0 * A 1 1 * A 2 2
      + (A 2 2 * (A 0 1 * A 1 0) + A 1 1 * (A 0 2 * A 2 0) + A 0 0 * (A 1 2 * A 2 1))
      + (A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 2 1 * A 1 0) := by
  simp only [Matrix.permanent, Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type,
    Fin.sum_univ_succ, Fin.prod_univ_succ, Equiv.coe_toEmbedding,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp [Equiv.swap_apply_def]
  ring

private theorem permanent_four_cycles (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : ∀ i, A i i = 1) :
    A.permanent = 1
      + (A 0 1 * A 1 0 + A 0 2 * A 2 0 + A 0 3 * A 3 0
        + A 1 2 * A 2 1 + A 1 3 * A 3 1 + A 2 3 * A 3 2)
      + ((A 0 1 * A 1 0) * (A 2 3 * A 3 2) + (A 0 2 * A 2 0) * (A 1 3 * A 3 1)
        + (A 0 3 * A 3 0) * (A 1 2 * A 2 1))
      + ((A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 2 1 * A 1 0)
        + (A 0 1 * A 1 3 * A 3 0 + A 0 3 * A 3 1 * A 1 0)
        + (A 0 2 * A 2 3 * A 3 0 + A 0 3 * A 3 2 * A 2 0)
        + (A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 3 2 * A 2 1))
      + ((A 0 1 * A 1 2 * A 2 3 * A 3 0 + A 0 3 * A 3 2 * A 2 1 * A 1 0)
        + (A 0 1 * A 1 3 * A 3 2 * A 2 0 + A 0 2 * A 2 3 * A 3 1 * A 1 0)
        + (A 0 2 * A 2 1 * A 1 3 * A 3 0 + A 0 3 * A 3 1 * A 1 2 * A 2 0)) := by
  simp only [Matrix.permanent, Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type,
    Fin.sum_univ_succ, Fin.prod_univ_succ, Equiv.coe_toEmbedding,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp [Equiv.swap_apply_def, hA]
  ring

/-! ### Cyclic products of overlaps in terms of Bloch vectors

In coordinates `u i = (X i, Y i)`, with `X'`, `Y'` the conjugates and `c i` the third Bloch
coordinate, the rank-one projector of `u i` has entries `X i * X' i = (1 + c i) / 2`,
`Y i * Y' i = (1 - c i) / 2`, `X i * Y' i` and `X' i * Y i`. -/

section Cycles

variable {ι : Type*}

private def overlap (X Y X' Y' : ι → ℂ) (i j : ι) : ℂ := X' i * X j + Y' i * Y j

private def dot (X Y X' Y' c : ι → ℂ) (i j : ι) : ℂ :=
  c i * c j + 2 * (X' i * Y i * (X j * Y' j) + X i * Y' i * (X' j * Y j))

variable {X Y X' Y' c : ι → ℂ}

private theorem two_cycle (hX : ∀ i, X i * X' i = (1 + c i) / 2)
    (hY : ∀ i, Y i * Y' i = (1 - c i) / 2) (i j : ι) :
    overlap X Y X' Y' i j * overlap X Y X' Y' j i = (1 + dot X Y X' Y' c i j) / 2 := by
  have h : overlap X Y X' Y' i j * overlap X Y X' Y' j i =
      (X i * X' i) * (X j * X' j) + (Y i * Y' i) * (Y j * Y' j)
        + (X' i * Y i * (X j * Y' j) + X i * Y' i * (X' j * Y j)) := by
    unfold overlap; ring
  rw [h, hX, hX, hY, hY, dot]; ring

private theorem three_cycle (hX : ∀ i, X i * X' i = (1 + c i) / 2)
    (hY : ∀ i, Y i * Y' i = (1 - c i) / 2) (i j k : ι) :
    overlap X Y X' Y' i j * overlap X Y X' Y' j k * overlap X Y X' Y' k i
        + overlap X Y X' Y' i k * overlap X Y X' Y' k j * overlap X Y X' Y' j i =
      (1 + dot X Y X' Y' c i j + dot X Y X' Y' c j k + dot X Y X' Y' c i k) / 2 := by
  have h : overlap X Y X' Y' i j * overlap X Y X' Y' j k * overlap X Y X' Y' k i
        + overlap X Y X' Y' i k * overlap X Y X' Y' k j * overlap X Y X' Y' j i =
      2 * ((X i * X' i) * (X j * X' j) * (X k * X' k) + (Y i * Y' i) * (Y j * Y' j) * (Y k * Y' k))
      + (X i * X' i + Y i * Y' i) * (X' j * Y j * (X k * Y' k) + X j * Y' j * (X' k * Y k))
      + (X j * X' j + Y j * Y' j) * (X' i * Y i * (X k * Y' k) + X i * Y' i * (X' k * Y k))
      + (X k * X' k + Y k * Y' k) * (X' i * Y i * (X j * Y' j) + X i * Y' i * (X' j * Y j)) := by
    unfold overlap; ring
  rw [h]
  simp only [hX, hY, dot]
  ring

private theorem four_overlaps (hX : ∀ i, X i * X' i = (1 + c i) / 2)
    (hY : ∀ i, Y i * Y' i = (1 - c i) / 2) (i j k l : ι) :
    overlap X Y X' Y' i j * overlap X Y X' Y' j k * overlap X Y X' Y' k l * overlap X Y X' Y' l i =
      ((1 + c i) / 2 * ((1 + c j) / 2) + X i * Y' i * (X' j * Y j))
          * ((1 + c k) / 2 * ((1 + c l) / 2) + X k * Y' k * (X' l * Y l))
        + ((1 + c i) / 2 * (X j * Y' j) + X i * Y' i * ((1 - c j) / 2))
          * (X' k * Y k * ((1 + c l) / 2) + (1 - c k) / 2 * (X' l * Y l))
        + (X' i * Y i * ((1 + c j) / 2) + (1 - c i) / 2 * (X' j * Y j))
          * ((1 + c k) / 2 * (X l * Y' l) + X k * Y' k * ((1 - c l) / 2))
        + (X' i * Y i * (X j * Y' j) + (1 - c i) / 2 * ((1 - c j) / 2))
          * (X' k * Y k * (X l * Y' l) + (1 - c k) / 2 * ((1 - c l) / 2)) := by
  simp only [← hX, ← hY, overlap]
  ring

private theorem four_cycle (hX : ∀ i, X i * X' i = (1 + c i) / 2)
    (hY : ∀ i, Y i * Y' i = (1 - c i) / 2) (i j k l : ι) :
    overlap X Y X' Y' i j * overlap X Y X' Y' j k * overlap X Y X' Y' k l * overlap X Y X' Y' l i
        + overlap X Y X' Y' i l * overlap X Y X' Y' l k * overlap X Y X' Y' k j
          * overlap X Y X' Y' j i =
      (1 + dot X Y X' Y' c i j + dot X Y X' Y' c i k + dot X Y X' Y' c i l
        + dot X Y X' Y' c j k + dot X Y X' Y' c j l + dot X Y X' Y' c k l
        + dot X Y X' Y' c i j * dot X Y X' Y' c k l - dot X Y X' Y' c i k * dot X Y X' Y' c j l
        + dot X Y X' Y' c i l * dot X Y X' Y' c j k) / 4 := by
  rw [four_overlaps hX hY i j k l, four_overlaps hX hY i l k j]
  simp only [dot]
  ring

end Cycles

private theorem gram_eq_overlap {ι : Type*} (u : ι → EuclideanSpace ℂ (Fin 2)) (i j : ι) :
    gram ℂ u i j = overlap (fun i => u i 0) (fun i => u i 1) (fun i => conj (u i 0))
      (fun i => conj (u i 1)) i j := by
  simp [gram_apply, PiLp.inner_apply, Fin.sum_univ_two, overlap, mul_comm]

private theorem bloch_two (u : EuclideanSpace ℂ (Fin 2)) :
    bloch u 2 = Complex.normSq (u 0) - Complex.normSq (u 1) := rfl

section Bloch

variable {ι : Type*} (u : ι → EuclideanSpace ℂ (Fin 2))

private theorem bloch_inner_eq_dot (i j : ι) :
    ((inner ℝ (bloch (u i)) (bloch (u j)) : ℝ) : ℂ) =
      dot (fun i => u i 0) (fun i => u i 1) (fun i => conj (u i 0)) (fun i => conj (u i 1))
        (fun i => (bloch (u i) 2 : ℂ)) i j := by
  apply Complex.ext <;>
    simp [bloch, PiLp.inner_apply, Fin.sum_univ_three, dot, Complex.normSq_apply] <;> ring

private theorem entries (hu : ∀ i, ‖u i‖ = 1) (i : ι) :
    u i 0 * conj (u i 0) = (1 + (bloch (u i) 2 : ℂ)) / 2 ∧
      u i 1 * conj (u i 1) = (1 - (bloch (u i) 2 : ℂ)) / 2 := by
  have h := EuclideanSpace.norm_sq_eq (u i)
  rw [hu, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at h
  have h' := congrArg Complex.ofReal h
  push_cast at h'
  rw [Complex.mul_conj, Complex.mul_conj, bloch_two]
  push_cast
  constructor
  · linear_combination -h' / 2
  · linear_combination -h' / 2

variable (hu : ∀ i, ‖u i‖ = 1)
include hu

private theorem gram_two_cycle (i j : ι) :
    gram ℂ u i j * gram ℂ u j i = (1 + (inner ℝ (bloch (u i)) (bloch (u j)) : ℝ)) / 2 := by
  simpa only [gram_eq_overlap, bloch_inner_eq_dot] using
    two_cycle (fun i => (entries u hu i).1) (fun i => (entries u hu i).2) i j

private theorem gram_three_cycle (i j k : ι) :
    gram ℂ u i j * gram ℂ u j k * gram ℂ u k i + gram ℂ u i k * gram ℂ u k j * gram ℂ u j i =
      (1 + (inner ℝ (bloch (u i)) (bloch (u j)) : ℝ) + (inner ℝ (bloch (u j)) (bloch (u k)) : ℝ)
        + (inner ℝ (bloch (u i)) (bloch (u k)) : ℝ)) / 2 := by
  simpa only [gram_eq_overlap, bloch_inner_eq_dot] using
    three_cycle (fun i => (entries u hu i).1) (fun i => (entries u hu i).2) i j k

private theorem gram_four_cycle (i j k l : ι) :
    gram ℂ u i j * gram ℂ u j k * gram ℂ u k l * gram ℂ u l i
        + gram ℂ u i l * gram ℂ u l k * gram ℂ u k j * gram ℂ u j i =
      (1 + (inner ℝ (bloch (u i)) (bloch (u j)) : ℝ) + (inner ℝ (bloch (u i)) (bloch (u k)) : ℝ)
        + (inner ℝ (bloch (u i)) (bloch (u l)) : ℝ) + (inner ℝ (bloch (u j)) (bloch (u k)) : ℝ)
        + (inner ℝ (bloch (u j)) (bloch (u l)) : ℝ) + (inner ℝ (bloch (u k)) (bloch (u l)) : ℝ)
        + (inner ℝ (bloch (u i)) (bloch (u j)) : ℝ) * (inner ℝ (bloch (u k)) (bloch (u l)) : ℝ)
        - (inner ℝ (bloch (u i)) (bloch (u k)) : ℝ) * (inner ℝ (bloch (u j)) (bloch (u l)) : ℝ)
        + (inner ℝ (bloch (u i)) (bloch (u l)) : ℝ) * (inner ℝ (bloch (u j)) (bloch (u k)) : ℝ))
        / 4 := by
  simpa only [gram_eq_overlap, bloch_inner_eq_dot] using
    four_cycle (fun i => (entries u hu i).1) (fun i => (entries u hu i).2) i j k l

private theorem gram_self (i : ι) : gram ℂ u i i = 1 := by simp [gram_apply, hu]

private theorem normSq_inner (i j : ι) :
    ‖inner ℂ (u i) (u j)‖ ^ 2 = (1 + inner ℝ (bloch (u i)) (bloch (u j))) / 2 := by
  have h := gram_two_cycle u hu i j
  rw [gram_apply, gram_apply, ← inner_conj_symm (u j) (u i), Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

private theorem norm_bloch (i : ι) : ‖bloch (u i)‖ = 1 := by
  have h := gram_two_cycle u hu i i
  rw [gram_self u hu, real_inner_self_eq_norm_sq] at h
  have h' : (1 : ℝ) * 1 = (1 + ‖bloch (u i)‖ ^ 2) / 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (bloch (u i))]

end Bloch

/-- The permanent of the Gram matrix of three unit vectors of `ℂ²` depends only on the length of
the sum of their Bloch vectors. -/
theorem permanent_gram_three (u : Fin 3 → EuclideanSpace ℂ (Fin 2)) (hu : ∀ i, ‖u i‖ = 1) :
    (gram ℂ u).permanent / 6 = ((1 / 4 + ‖∑ i, bloch (u i)‖ ^ 2 / 12 : ℝ) : ℂ) := by
  have hb (i) : inner ℝ (bloch (u i)) (bloch (u i)) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_bloch u hu i]; norm_num
  have hs : ‖∑ i, bloch (u i)‖ ^ 2 = 3 + 2 * (inner ℝ (bloch (u 0)) (bloch (u 1))
      + inner ℝ (bloch (u 1)) (bloch (u 2)) + inner ℝ (bloch (u 0)) (bloch (u 2))) := by
    rw [← real_inner_self_eq_norm_sq, Fin.sum_univ_three]
    simp only [inner_add_left, inner_add_right, hb]
    rw [real_inner_comm (bloch (u 0)) (bloch (u 1)), real_inner_comm (bloch (u 0)) (bloch (u 2)),
      real_inner_comm (bloch (u 1)) (bloch (u 2))]
    ring
  rw [permanent_three_cycles, hs]
  simp only [gram_self u hu, gram_two_cycle u hu, gram_three_cycle u hu]
  push_cast
  ring

/-- **Permanent of a rank-two correlation matrix of order four.** For unit vectors of `ℂ²` the
permanent of the Gram matrix is a polynomial in the inner products of the Bloch vectors: the sum
over the six pairs and the sum over the three perfect matchings. In particular it is real. -/
theorem permanent_gram_four (u : Fin 4 → EuclideanSpace ℂ (Fin 2)) (hu : ∀ i, ‖u i‖ = 1) :
    (gram ℂ u).permanent / 24 = ((5 / 16 * (1
      + (inner ℝ (bloch (u 0)) (bloch (u 1)) + inner ℝ (bloch (u 0)) (bloch (u 2))
        + inner ℝ (bloch (u 0)) (bloch (u 3)) + inner ℝ (bloch (u 1)) (bloch (u 2))
        + inner ℝ (bloch (u 1)) (bloch (u 3)) + inner ℝ (bloch (u 2)) (bloch (u 3))) / 3
      + (inner ℝ (bloch (u 0)) (bloch (u 1)) * inner ℝ (bloch (u 2)) (bloch (u 3))
        + inner ℝ (bloch (u 0)) (bloch (u 2)) * inner ℝ (bloch (u 1)) (bloch (u 3))
        + inner ℝ (bloch (u 0)) (bloch (u 3)) * inner ℝ (bloch (u 1)) (bloch (u 2))) / 15)
      : ℝ) : ℂ) := by
  rw [permanent_four_cycles _ (gram_self u hu)]
  simp only [gram_two_cycle u hu, gram_three_cycle u hu, gram_four_cycle u hu]
  rw [real_inner_comm (bloch (u 2)) (bloch (u 3)), real_inner_comm (bloch (u 1)) (bloch (u 2))]
  push_cast
  ring

/-! ### The real inequality -/

section Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_sum_sq (a b c d : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) :
    ‖a + b + c + d‖ ^ 2 = 4 + 2 * (inner ℝ a b + inner ℝ a c + inner ℝ a d
      + inner ℝ b c + inner ℝ b d + inner ℝ c d) := by
  simp only [norm_add_sq_real, inner_add_left, ha, hb, hc, hd]
  ring

/-- Cauchy–Schwarz for the total `a + b + c + d` and the signed sum `a + b - c - d`. -/
private theorem pairing_sq_le (a b c d : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) :
    4 * (inner ℝ a b - inner ℝ c d) ^ 2 ≤ ‖a + b + c + d‖ ^ 2 *
      (4 + 2 * (inner ℝ a b + inner ℝ c d - inner ℝ a c - inner ℝ b d - inner ℝ a d
        - inner ℝ b c)) := by
  have h (x : E) (hx : ‖x‖ = 1) : inner ℝ x x = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have key := real_inner_mul_inner_self_le (a + b + c + d) (a + b - c - d)
  have e1 : inner ℝ (a + b + c + d) (a + b - c - d) = 2 * (inner ℝ a b - inner ℝ c d) := by
    simp only [inner_add_left, inner_add_right, inner_sub_right, h a ha, h b hb, h c hc, h d hd]
    rw [real_inner_comm a b, real_inner_comm a c, real_inner_comm a d,
      real_inner_comm b c, real_inner_comm b d, real_inner_comm c d]
    ring
  have e2 : inner ℝ (a + b - c - d) (a + b - c - d) =
      4 + 2 * (inner ℝ a b + inner ℝ c d - inner ℝ a c - inner ℝ b d - inner ℝ a d
        - inner ℝ b c) := by
    simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      h a ha, h b hb, h c hc, h d hd]
    rw [real_inner_comm a b, real_inner_comm a c, real_inner_comm a d,
      real_inner_comm b c, real_inner_comm b d, real_inner_comm c d]
    ring
  rw [e1, e2, real_inner_self_eq_norm_sq] at key
  linarith

/-- The quadratic refinement for four unit vectors of a real inner product space, together with
the remaining sum of squares over the three perfect matchings. -/
private theorem matching_bound (a b c d : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) :
    1 / 9 + ‖a + b + c + d‖ ^ 2 / 36 + (‖a + b + c + d‖ ^ 2) ^ 2 / 576
      + (((inner ℝ a b + inner ℝ c d) - (inner ℝ a c + inner ℝ b d)) ^ 2
        + ((inner ℝ a b + inner ℝ c d) - (inner ℝ a d + inner ℝ b c)) ^ 2
        + ((inner ℝ a c + inner ℝ b d) - (inner ℝ a d + inner ℝ b c)) ^ 2) / 576
      ≤ 5 / 16 * (1 + (inner ℝ a b + inner ℝ a c + inner ℝ a d
          + inner ℝ b c + inner ℝ b d + inner ℝ c d) / 3
        + (inner ℝ a b * inner ℝ c d + inner ℝ a c * inner ℝ b d
          + inner ℝ a d * inner ℝ b c) / 15) := by
  have k1 := pairing_sq_le a b c d ha hb hc hd
  have k2 := pairing_sq_le a c b d ha hc hb hd
  have k3 := pairing_sq_le a d b c ha hd hb hc
  rw [show a + c + b + d = a + b + c + d by abel, real_inner_comm b c] at k2
  rw [show a + d + b + c = a + b + c + d by abel, real_inner_comm b d, real_inner_comm c d] at k3
  rw [norm_sum_sq a b c d ha hb hc hd] at *
  linarith

private theorem matching_eq_iff (a b c d : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) :
    5 / 16 * (1 + (inner ℝ a b + inner ℝ a c + inner ℝ a d
          + inner ℝ b c + inner ℝ b d + inner ℝ c d) / 3
        + (inner ℝ a b * inner ℝ c d + inner ℝ a c * inner ℝ b d
          + inner ℝ a d * inner ℝ b c) / 15) = 1 / 9 ↔
      (inner ℝ a b = (-(1 / 3) : ℝ) ∧ inner ℝ a c = (-(1 / 3) : ℝ) ∧ inner ℝ a d = (-(1 / 3) : ℝ) ∧
        inner ℝ b c = (-(1 / 3) : ℝ) ∧ inner ℝ b d = (-(1 / 3) : ℝ) ∧
        inner ℝ c d = (-(1 / 3) : ℝ)) := by
  constructor
  · intro h
    have key := matching_bound a b c d ha hb hc hd
    rw [h] at key
    have hs0 : ‖a + b + c + d‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      linarith [sq_nonneg (‖a + b + c + d‖ ^ 2),
        sq_nonneg ((inner ℝ a b + inner ℝ c d) - (inner ℝ a c + inner ℝ b d)),
        sq_nonneg ((inner ℝ a b + inner ℝ c d) - (inner ℝ a d + inner ℝ b c)),
        sq_nonneg ((inner ℝ a c + inner ℝ b d) - (inner ℝ a d + inner ℝ b c))]
    have k1 := pairing_sq_le a b c d ha hb hc hd
    have k2 := pairing_sq_le a c b d ha hc hb hd
    have k3 := pairing_sq_le a d b c ha hd hb hc
    rw [show a + c + b + d = a + b + c + d by abel] at k2
    rw [show a + d + b + c = a + b + c + d by abel] at k3
    have hS := norm_sum_sq a b c d ha hb hc hd
    rw [hs0] at key k1 k2 k3 hS
    have z {x : ℝ} (hx : x ^ 2 ≤ 0) : x = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm hx (sq_nonneg x))
    have e1 := z (x := inner ℝ a b - inner ℝ c d) (by linarith)
    have e2 := z (x := inner ℝ a c - inner ℝ b d) (by linarith)
    have e3 := z (x := inner ℝ a d - inner ℝ b c) (by linarith)
    have f1 := z (x := (inner ℝ a b + inner ℝ c d) - (inner ℝ a c + inner ℝ b d)) (by
      linarith [sq_nonneg ((inner ℝ a b + inner ℝ c d) - (inner ℝ a d + inner ℝ b c)),
        sq_nonneg ((inner ℝ a c + inner ℝ b d) - (inner ℝ a d + inner ℝ b c))])
    have f2 := z (x := (inner ℝ a b + inner ℝ c d) - (inner ℝ a d + inner ℝ b c)) (by
      linarith [sq_nonneg ((inner ℝ a b + inner ℝ c d) - (inner ℝ a c + inner ℝ b d)),
        sq_nonneg ((inner ℝ a c + inner ℝ b d) - (inner ℝ a d + inner ℝ b c))])
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]
    norm_num

end Real

/-- **Lower bound for the permanent of a rank-two complex correlation matrix of order four.**
For unit vectors `u₀, …, u₃ ∈ ℂ²` with Gram matrix `G`, the permanent of `G` is real and at least
`8 / 3`, with equality exactly when all six squared overlaps are `1 / 3`. The excess is controlled
by the squared length of the sum of the Bloch vectors. -/
theorem permanent_gram_four_ge (u : Fin 4 → EuclideanSpace ℂ (Fin 2)) (hu : ∀ i, ‖u i‖ = 1) :
    (gram ℂ u).permanent.im = 0 ∧
      8 / 3 ≤ (gram ℂ u).permanent.re ∧
      1 / 9 + ‖∑ i, bloch (u i)‖ ^ 2 / 36 + (‖∑ i, bloch (u i)‖ ^ 2) ^ 2 / 576 ≤
        (gram ℂ u).permanent.re / 24 ∧
      ((gram ℂ u).permanent.re = 8 / 3 ↔
        ∀ i j, i ≠ j → ‖inner ℂ (u i) (u j)‖ ^ 2 = 1 / 3) := by
  have hp := permanent_gram_four u hu
  have hb (i) := norm_bloch u hu i
  have key := matching_bound _ _ _ _ (hb 0) (hb 1) (hb 2) (hb 3)
  have hiff := matching_eq_iff _ _ _ _ (hb 0) (hb 1) (hb 2) (hb 3)
  have hre := congrArg Complex.re hp
  have him := congrArg Complex.im hp
  rw [Complex.div_ofNat_re, Complex.ofReal_re] at hre
  rw [Complex.div_ofNat_im, Complex.ofReal_im] at him
  rw [← hre] at key hiff
  have href : 1 / 9 + ‖∑ i, bloch (u i)‖ ^ 2 / 36 + (‖∑ i, bloch (u i)‖ ^ 2) ^ 2 / 576 ≤
      (gram ℂ u).permanent.re / 24 := by
    rw [Fin.sum_univ_four]
    refine le_trans (le_add_of_nonneg_right ?_) key
    positivity
  refine ⟨by linarith, ?_, href, ?_⟩
  · have : 0 ≤ ‖∑ i, bloch (u i)‖ ^ 2 / 36 + (‖∑ i, bloch (u i)‖ ^ 2) ^ 2 / 576 := by positivity
    linarith
  · have h24 : (gram ℂ u).permanent.re = 8 / 3 ↔ (gram ℂ u).permanent.re / 24 = 1 / 9 := by
      constructor <;> intro h <;> linarith
    have hpair (i j) : ‖inner ℂ (u i) (u j)‖ ^ 2 = 1 / 3 ↔
        inner ℝ (bloch (u i)) (bloch (u j)) = (-(1 / 3) : ℝ) := by
      rw [normSq_inner u hu]
      constructor <;> intro h <;> linarith
    rw [h24, hiff]
    simp only [hpair]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩ i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | assumption
        | rwa [real_inner_comm]
    · intro h
      exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide), h 1 2 (by decide),
        h 1 3 (by decide), h 2 3 (by decide)⟩

/-- The least permanent of a Gram matrix of four unit vectors of `ℂ²` is `8 / 3`. It is attained
at the tetrahedral quadruple `plusSpinor (√3)`. -/
theorem isLeast_permanent_gram_four :
    IsLeast {r : ℝ | ∃ u : Fin 4 → EuclideanSpace ℂ (Fin 2),
      (∀ i, ‖u i‖ = 1) ∧ (gram ℂ u).permanent = (r : ℂ)} (8 / 3) := by
  constructor
  · have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let u : Fin 4 → EuclideanSpace ℂ (Fin 2) := fun i => WithLp.toLp 2 (plusSpinor (√3) i)
    have hin (i j) : inner ℂ (u i) (u j) = innerTwo (plusSpinor (√3) i) (plusSpinor (√3) j) := by
      simp [u, innerTwo, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have hu (i) : ‖u i‖ = 1 := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u i)
      rw [hin, spinors_unit _ h3] at h
      have h' : (1 : ℝ) = ‖u i‖ ^ 2 := Complex.ofReal_injective (by simpa using h)
      nlinarith [norm_nonneg (u i)]
    have ho : ∀ i j, i ≠ j → ‖inner ℂ (u i) (u j)‖ ^ 2 = 1 / 3 := fun i j hij => by
      rw [← Complex.normSq_eq_norm_sq, hin, spinors_cross _ h3 i j hij]
    refine ⟨u, hu, ?_⟩
    obtain ⟨him, -, -, hiff⟩ := permanent_gram_four_ge u hu
    exact Complex.ext (by simpa using hiff.2 ho) (by simpa using him)
  · rintro r ⟨u, hu, hr⟩
    have h := (permanent_gram_four_ge u hu).2.1
    rwa [hr, Complex.ofReal_re] at h

end D5.S3.Quantum.PureState.RankTwoGramPermanentFour
