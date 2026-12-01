/- GID: D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/GenusFive/WardSectorSubtraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Inclusion-exclusion isolates a threshold monomial and its directional coefficient. -/

module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Subtraction of overlapping Ward sectors

Each seam restriction keeps the monomials below a coordinate threshold.
Inclusion-exclusion removes their union. Reindexing the surviving terms
extracts the threshold monomial before substitution into one variable.
-/

public section

namespace D5.S3.VertexAlgebra.GenusFive

open scoped BigOperators Polynomial
open MvPolynomial

set_option autoImplicit false

variable {σ R : Type*} [CommRing R]

/-- Keep a monomial when its exponent is below the threshold on every selected seam. -/
noncomputable def restrictLowExponents (f : MvPolynomial σ R) (k : σ →₀ ℕ) (S : Finset σ) :
    MvPolynomial σ R :=
  ∑ d ∈ f.support.filter (fun d => ∀ i ∈ S, d i < k i), monomial d (f.coeff d)

variable [Fintype σ]

/-- The alternating sum of the intersections of the low-exponent sectors. -/
noncomputable def lowExponentSum (f : MvPolynomial σ R) (k : σ →₀ ℕ) : MvPolynomial σ R :=
  ∑ S ∈ (Finset.univ : Finset σ).powerset.filter Finset.Nonempty,
    (-1 : ℤ) ^ (S.card + 1) • restrictLowExponents f k S

/-- The alternating sum keeps precisely the terms below threshold on at least one seam. -/
theorem lowExponentSum_eq (f : MvPolynomial σ R) (k : σ →₀ ℕ) :
    lowExponentSum f k =
      ∑ d ∈ @Finset.filter _ (fun d => ∃ i, d i < k i) (Classical.decPred _) f.support,
        monomial d (f.coeff d) := by
  classical
  let cut (i : σ) := f.support.filter (fun d => d i < k i)
  have hunion : Finset.univ.biUnion cut =
      @Finset.filter _ (fun d => ∃ i, d i < k i) (Classical.decPred _) f.support := by
    ext d
    simp only [cut, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨i, hd, hi⟩ => ⟨hd, i, hi⟩, fun ⟨hd, i, hi⟩ => ⟨i, hd, hi⟩⟩
  rw [← hunion, Finset.inclusion_exclusion_sum_biUnion, lowExponentSum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  apply Finset.sum_congr _ fun _ _ => rfl
  ext d
  have hS := (Finset.mem_filter.mp S.property).2
  simp only [Finset.mem_inf', cut, Finset.mem_filter]
  exact ⟨fun ⟨hd, h⟩ i hi => ⟨hd, h i hi⟩,
    fun h => ⟨hS.elim (fun i hi => (h i hi).1), fun i hi => (h i hi).2⟩⟩

/-- Reindexing the retained monomials by subtracting the threshold constructs the quotient.
Its constant term is the original coefficient at the threshold. -/
theorem sub_lowExponentSum_factorization (f : MvPolynomial σ R) (k : σ →₀ ℕ) :
    ∃ g : MvPolynomial σ R,
      f - lowExponentSum f k = monomial k 1 * g ∧ g.coeff 0 = f.coeff k := by
  classical
  let low (d : σ →₀ ℕ) := ∃ i, d i < k i
  let _ : DecidablePred low := Classical.decPred low
  let retained := f.support.filter (fun d => ¬ low d)
  let g := ∑ d ∈ retained, monomial (d - k) (f.coeff d)
  have hrem : f - lowExponentSum f k = ∑ d ∈ retained, monomial d (f.coeff d) := by
    apply sub_eq_iff_eq_add.mpr
    rw [lowExponentSum_eq, add_comm]
    exact f.as_sum.trans (Finset.sum_filter_add_sum_filter_not
      f.support low (fun d => monomial d (f.coeff d))).symm
  have hfactor : f - lowExponentSum f k = monomial k 1 * g := by
    rw [hrem]
    dsimp only [g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hkd : k ≤ d := fun i => Nat.le_of_not_gt fun hi =>
      (Finset.mem_filter.mp hd).2 ⟨i, hi⟩
    rw [monomial_mul_monomial, one_mul, add_comm, tsub_add_cancel_of_le hkd]
  refine ⟨g, hfactor, ?_⟩
  have hcoeff := congrArg (fun p : MvPolynomial σ R => p.coeff (k + 0)) hfactor
  rw [coeff_monomial_mul, one_mul, add_zero, hrem, coeff_sum] at hcoeff
  rw [← hcoeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', retained, low, Finset.mem_filter,
    lt_irrefl, exists_false, not_false_eq_true, and_true]
  exact ite_eq_left_iff.mpr fun hk => (notMem_support_iff.mp hk).symm

/-- Substituting polynomials with zero constant terms gives zero below the sum of the thresholds.
The coefficient at that degree uses the linear substitution terms and the frame constant. -/
theorem coeff_substituted_remainder (f : MvPolynomial σ R) (k : σ →₀ ℕ)
    (q : σ → R[X]) (hq : ∀ i, (q i).coeff 0 = 0) (u : R[X]) :
    let N := ∑ i, k i
    let p := u * (f - lowExponentSum f k).eval₂ Polynomial.C q
    p.coeff N = u.coeff 0 * (∏ i, (q i).coeff 1 ^ k i) * f.coeff k ∧
      ∀ n < N, p.coeff n = 0 := by
  classical
  obtain ⟨g, hfactor, hg⟩ := sub_lowExponentSum_factorization f k
  choose v hv using fun i => Polynomial.X_dvd_iff.mpr (hq i)
  have hv₀ (i : σ) : (v i).coeff 0 = (q i).coeff 1 := by
    rw [hv i]
    exact (Polynomial.coeff_X_mul (v i) 0).symm
  let N := ∑ i, k i
  let b := u * (∏ i, v i ^ k i) * g.eval₂ Polynomial.C q
  have heval : u * (f - lowExponentSum f k).eval₂ Polynomial.C q =
      (Polynomial.X : R[X]) ^ N * b := by
    rw [hfactor, eval₂_mul, eval₂_monomial, map_one, one_mul, Finsupp.prod_pow]
    simp_rw [hv, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    dsimp only [N, b]
    ac_rfl
  have hconst : Polynomial.constantCoeff (g.eval₂ Polynomial.C q) = g.coeff 0 := by
    rw [eval₂_comp_left]
    have hC : (Polynomial.constantCoeff : R[X] →+* R).comp Polynomial.C = RingHom.id R :=
      RingHom.ext fun r => by simp
    have hzero : (Polynomial.constantCoeff : R[X] →+* R) ∘ q = 0 :=
      funext fun i => hq i
    rw [hC, hzero, eval₂_zero_apply, RingHom.id_apply, MvPolynomial.constantCoeff_eq]
  dsimp only
  rw [heval]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [show ((Polynomial.X : R[X]) ^ N * b).coeff N = b.coeff 0 by
      simpa only [zero_add] using Polynomial.coeff_X_pow_mul b N 0]
    change Polynomial.constantCoeff b = _
    dsimp only [b]
    rw [map_mul, map_mul, map_prod, hconst, hg]
    simp only [map_pow, Polynomial.constantCoeff_apply, hv₀]
  · rw [Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hn)]

end D5.S3.VertexAlgebra.GenusFive
