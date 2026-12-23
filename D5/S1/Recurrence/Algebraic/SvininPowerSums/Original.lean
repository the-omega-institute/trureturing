/- GID: D5/S1/Recurrence/Algebraic/SvininPowerSums/Original
   generality: G
   mirror-B: D5/B/S1/Recurrence/Algebraic/SvininPowerSums/Original
   mirror-E: none(waiver:symbolic-marked-subset-identity)
   anchors: []
   utility: none
   digest: Svinin’s original coefficient-defined odd-power identity holds for all positive n and j and natural k. -/

import D5.S1.Recurrence.Algebraic.SvininPowerSums.Marked
import D5.S1.Recurrence.Algebraic.SvininPowerSums.Laurent

/-!
# Svinin's Conjecture 3.1

A. K. Svinin, *Conjectures involving a generalization of the sums of powers of integers*,
arXiv:1610.05387v2, Sections 2 and 3.
The tuple positions in `Fin j` start at zero, so `i.val` is the paper's `i - 1`.
The integers in the shifted bases are signed, including when a tuple entry lies below its shift.
-/

set_option autoImplicit false

open scoped BigOperators
open Finset (Icc range)
open LaurentPolynomial (T invert)

namespace D5.S1.Recurrence.Algebraic.SvininPowerSums

noncomputable section

/-- The coefficient of degree `r + q` is `C_{r,q}(n)` in (2.1). -/
def sourceC (n r q : ℕ) : ℕ :=
  (orderedGenerator n ^ r).coeff (r + q)

/-- The single-entry polynomial has the paper's original index `q = 0, …, n - 1`. -/
private theorem orderedGenerator_eq_range (n : ℕ) :
    orderedGenerator n = ∑ q ∈ range n, (Polynomial.X : Polynomial ℕ) ^ (q + 1) := by
  exact Fin.sum_univ_eq_sum_range (fun q => (Polynomial.X : Polynomial ℕ) ^ (q + 1)) n

/-- Equation (2.1), with the given coefficient range and degree offset. -/
private theorem source_eq_two_one (n r : ℕ) :
    (∑ a ∈ range n, (Polynomial.X : Polynomial ℕ) ^ (a + 1)) ^ r =
      ∑ q ∈ range (r * (n - 1) + 1), (sourceC n r q : Polynomial ℕ) *
        Polynomial.X ^ (r + q) := by
  rw [← orderedGenerator_eq_range]
  simpa only [sourceC, coeff_orderedGenerator_pow] using
    orderedGenerator_pow_eq_sum_coefficients n r

/-- Section 2's coefficient-defined sum `s_{k,r}(n)` with `x_a = a^(2k+1)`. -/
def sourceLittleS (n r k : ℕ) : ℤ :=
  ∑ q ∈ range (r * (n - 1) + 1), (sourceC n r q : ℤ) * ((r + q : ℕ) : ℤ) ^ (2 * k + 1)

/-- Section 3's weak tuple sum over `1 ≤ λ₁ ≤ ⋯ ≤ λⱼ ≤ jn`. -/
def sourceTildeS (n j k : ℕ) : ℤ :=
  ∑ tuple : WeakTuples (j * n) j, ∑ i : Fin j,
    (((tuple.val i).val : ℤ) - (i.val : ℤ) * n) ^ (2 * k + 1)

/-- Equation (3.1), whose inner sums have length `j - q`. -/
def sourceS (n j k : ℕ) : ℤ :=
  ∑ q ∈ range j, ((j * (n + 1)).choose q : ℤ) * sourceLittleS n (j - q) k

/-- The odd moment of a finite Laurent sum, evaluated on its coefficient support. -/
private def oddMoment (k : ℕ) : Laurent →+ ℤ where
  toFun f := f.coeff.sum fun t c => c * t ^ (2 * k + 1)
  map_zero' := by simp
  map_add' f g := by
    change (f.coeff + g.coeff).sum _ = f.coeff.sum _ + g.coeff.sum _
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private theorem oddMoment_T (k : ℕ) (t : ℤ) :
    oddMoment k (T t) = t ^ (2 * k + 1) := by
  change (Finsupp.single t (1 : ℤ)).sum (fun e c => c * e ^ (2 * k + 1)) = _
  rw [Finsupp.sum_single_index (zero_mul _), one_mul]

private theorem oddMoment_natCast_mul (k a : ℕ) (f : Laurent) :
    oddMoment k ((a : Laurent) * f) = (a : ℤ) * oddMoment k f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- Inverting the variable negates the odd moment on the entire Laurent ring. -/
private theorem oddMoment_invert (k : ℕ) (f : Laurent) :
    oddMoment k (invert f) = -oddMoment k f := by
  induction f using AddMonoidAlgebra.induction_on with
  | of t =>
      change oddMoment k (invert (T t)) = -oddMoment k (T t)
      rw [LaurentPolynomial.invert_T, oddMoment_T, oddMoment_T]
      have hOdd : Odd (2 * k + 1) := ⟨k, by omega⟩
      exact hOdd.neg_pow t
  | add f g hf hg =>
      rw [map_add, map_add, map_add, hf, hg, neg_add]
  | smul c f hf =>
      change oddMoment k (invert (c • f)) = -oddMoment k (c • f)
      rw [map_zsmul, map_zsmul, map_zsmul, hf, zsmul_neg]

/-- The marked tuple monomials evaluate term for term to the original weak tuple sum. -/
private theorem oddMoment_markedLaurent (n j k : ℕ) :
    oddMoment k (markedLaurent n j) = sourceTildeS n j k := by
  simp only [markedLaurent, map_sum, oddMoment_T, Fintype.sum_prod_type, sourceTildeS,
    markedExponent]

/-- Match the marked-tuple count to the marked Laurent sum of the telescope.
The exponent uses the one-based position `b.val + 1` and the zero-based rank `a.val`. -/
private theorem markedLaurent_eq_marked (n j : ℕ) (hj : 0 < j) :
    markedLaurent n j = marked n (lastPoint n j) (j - 1) := by
  rw [markedLaurent_eq_sum, marked_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine ((orderedEntryEquiv (lastPoint n j)).sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show j - 1 + 1 = j by omega, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [orderedEntryEquiv, Equiv.coe_fn_mk, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  rw [show lastPoint n j - (b.val + 1) = lastPoint n j - 1 - b.val by omega]

private def toIntegerLaurent : Polynomial ℕ →+* Laurent :=
  Polynomial.toLaurent.comp (Polynomial.mapRingHom (Nat.castRingHom ℤ))

private theorem toIntegerLaurent_X_pow (d : ℕ) :
    toIntegerLaurent (Polynomial.X ^ d) = T d := by
  simp [toIntegerLaurent]

private theorem toIntegerLaurent_orderedGenerator (n : ℕ) :
    toIntegerLaurent (orderedGenerator n) = Q n := by
  rw [orderedGenerator_eq_range, Q, map_sum]
  simp only [toIntegerLaurent_X_pow, Nat.cast_add, Nat.cast_one]

/-- The ordered Laurent power uses the same coefficients as (2.1). -/
private theorem Q_pow_eq_source (n r : ℕ) :
    Q n ^ r =
      ∑ q ∈ range (r * (n - 1) + 1),
        (sourceC n r q : Laurent) * T ((r + q : ℕ) : ℤ) := by
  have h := congrArg toIntegerLaurent (source_eq_two_one n r)
  rw [← orderedGenerator_eq_range, map_pow, toIntegerLaurent_orderedGenerator, map_sum] at h
  simpa only [map_mul, map_natCast, toIntegerLaurent_X_pow] using h

/-- Evaluating an ordered Laurent power gives Section 2's coefficient-defined sum. -/
private theorem oddMoment_Q_pow (n r k : ℕ) :
    oddMoment k (Q n ^ r) = sourceLittleS n r k := by
  simp only [Q_pow_eq_source, map_sum, oddMoment_natCast_mul, oddMoment_T, sourceLittleS]

private theorem oddMoment_H (n m k : ℕ) :
    oddMoment k (H ((m + 1) * (n + 1)) m (Q n)) = sourceS n (m + 1) k := by
  simp only [H, sourceS, map_sum, oddMoment_natCast_mul, oddMoment_Q_pow]

private theorem invert_H (n N m : ℕ) :
    invert (H N m (Q n)) = H N m (R n) := by
  simp only [H, R, map_sum, map_mul, map_natCast, map_pow]

/-- Svinin's Conjecture 3.1, equation (3.2), for every `n, j ≥ 1` and `k ≥ 0`. -/
theorem conjecture_3_1 (n j k : ℕ) (_hn : 1 ≤ n) (hj : 1 ≤ j) :
    sourceTildeS n j k = sourceS n j k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨j - 1, by omega⟩
  have hLast : lastPoint n (m + 1) = (m + 1) * n + m := by
    simp [lastPoint, Nat.mul_add]
  have hSize : (m + 1) * n + m + 1 = (m + 1) * (n + 1) := by ring
  have hCarrier := markedLaurent_eq_marked n (m + 1) (by omega)
  rw [hLast, Nat.add_sub_cancel] at hCarrier
  have h := signed_marked n m
  rw [← hCarrier, hSize, ← invert_H] at h
  have hMoment := congrArg (oddMoment k) h
  rw [map_sub, map_sub, oddMoment_invert, oddMoment_invert,
    oddMoment_markedLaurent, oddMoment_H] at hMoment
  omega

end

end D5.S1.Recurrence.Algebraic.SvininPowerSums
