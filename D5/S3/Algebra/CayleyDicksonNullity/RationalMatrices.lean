/- GID: D5/S3/Algebra/CayleyDicksonNullity/RationalMatrices
   generality: G
   mirror-B: D5/B/S3/Algebra/CayleyDicksonNullity/RationalMatrices
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ranks of all rational two-term left multiplication matrices at every level. -/

/-
admission_basis: escape-witness
left_rank_add_nu: content.  escape_witness: the nullity integer of `TwoTermRank` applied to the
  matrix of left multiplication in the ordered basis, and injectivity of multiplication by
  `2 • e a` for equal indices.
card_nonsingular_blocks: content.  escape_witness: comparison of that rank with the block formula
  `leftSum_rank` after reindexing the two halves.
Frozen neighbours: `octonion_rank` and `sedenion_rank` of `D5.S3.Algebra.CayleyDicksonLeftRank` are
  the instances `n = 3` and `n = 4` for indices in opposite halves.  `leftSum_rank` of
  `D5.S3.Algebra.CayleyDicksonCrossHalfRank` expresses the rank through the number of nonsingular
  blocks, which is evaluated here.
Direct frozen dependencies: D5.S3.Algebra.CayleyDicksonLeftRank,
  D5.S3.Algebra.CayleyDicksonCrossHalfRank.
-/

import D5.S3.Algebra.CayleyDicksonCrossHalfRank
import D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank

/-!
# Rational matrices of two-term left multiplications

`CayleyDicksonRank.left a b` is the rational matrix of left multiplication by `e a + e b` in the
ordered basis of the standard algebra with `2^n` basis vectors.  For indices in opposite halves,
`CayleyDicksonCrossHalfRank.leftSum i j` is the same matrix with rows and columns split into halves,
and its rank is known up to the number of nonsingular two-by-two blocks.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.CayleyDicksonNullity.RationalMatrices

open D5.S3.Algebra
open PairNullity DoublingAlgebra PlaneSigns TwoTermRank

private theorem toMatrix_eq {n : ℕ} (a b : CayleyDicksonRank.Index n) :
    LinearMap.toMatrix (basis (std ℚ) n) (basis (std ℚ) n)
      (LinearMap.mulLeft ℚ (e (std ℚ) n a + (1 : ℚ) • e (std ℚ) n b)) =
        CayleyDicksonRank.left a b := by
  have hb := (basis_products (g := std ℚ) n).1
  have hm := (basis_products (g := std ℚ) n).2.1
  have hC : ∀ x y, coeff (std ℚ) n x y = CayleyDicksonRank.sign n x y := fun x y => by
    simp [coeff, std]
  have hx : ∀ x y : CayleyDicksonRank.Index n,
      (CayleyDicksonRank.xor x y).val = x.val ^^^ y.val := fun x y => by
    change (BitVec.xor _ _).toNat = _
    exact BitVec.toNat_xor ..
  have entry : ∀ x r k : CayleyDicksonRank.Index n,
      (basis (std ℚ) n).repr (e (std ℚ) n x * e (std ℚ) n k) r =
        (CayleyDicksonRank.basisCoeff x k r : ℚ) := fun x r k => by
    have h := hb (CayleyDicksonRank.xor x k)
    rw [hx] at h
    rw [hm x x.2 k k.2, ← h, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, hC, CayleyDicksonRank.basisCoeff, smul_eq_mul]
    by_cases h1 : r = CayleyDicksonRank.xor x k
    · rw [ite_eq_left h1, ite_eq_left h1.symm, mul_one]
    · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1), mul_zero, Int.cast_zero]
  ext r k
  rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, hb, one_smul, add_mul, map_add,
    Finsupp.add_apply, entry, entry, CayleyDicksonRank.left, CayleyDicksonRank.entry]
  push_cast
  rfl

/-- For all indices `a, b < 2^n`, equal or not, the rational matrix of left multiplication by
`e a + e b` in the standard algebra with `2^n` basis vectors has rank `2^n - nu n a b`. -/
theorem left_rank_add_nu {n : ℕ} (a b : CayleyDicksonRank.Index n) :
    (CayleyDicksonRank.left a b).rank + nu n a b = 2 ^ n := by
  have hker : Module.finrank ℚ (LinearMap.ker
      (LinearMap.mulLeft ℚ (e (std ℚ) n a + (1 : ℚ) • e (std ℚ) n b))) = nu n a b := by
    by_cases hab : a = b
    · subst hab
      rw [nu_closed_form.1 fun h => h.2.2 rfl, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot']
      intro x hx
      rw [LinearMap.mulLeft_apply, one_smul, ← two_smul ℚ, smul_mul_assoc, smul_eq_zero] at hx
      rw [← (basis (std ℚ) n).repr.map_eq_zero_iff]
      ext k
      have h := (basis_products (g := std ℚ) n).2.2 a ⟨a ^^^ k, Nat.xor_lt_two_pow a.2 k.2⟩ x
      rw [hx.resolve_left two_ne_zero, map_zero, Finsupp.zero_apply] at h
      simp only [Nat.xor_xor_cancel_left] at h
      refine (mul_eq_zero.1 h.symm).resolve_left ?_
      rcases sign_cases n a k with h | h <;> simp [coeff, std, h]
    · exact (finrank_ker_standard two_ne_zero a.2 b.2 (Fin.val_ne_of_ne hab) (.inl rfl)).1
  rw [← toMatrix_eq, Matrix.rank_eq_finrank_range_toLin _ (basis (std ℚ) n) (basis (std ℚ) n),
    Matrix.toLin_toMatrix, ← hker, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_eq_card_basis (basis (std ℚ) n), Fintype.card_fin]

private theorem sign_eq (n p q : ℕ) :
    CayleyDicksonCrossHalfRank.sign n p q = (CayleyDicksonRank.sign n p q : ℚ) := by
  induction n generalizing p q with
  | zero => simp [CayleyDicksonCrossHalfRank.sign, CayleyDicksonRank.sign]
  | succ n ih =>
    rw [CayleyDicksonCrossHalfRank.sign, CayleyDicksonRank.sign]
    simp only [ih, CayleyDicksonCrossHalfRank.conjSign]
    by_cases hp : p < 2 ^ n <;> by_cases hq : q < 2 ^ n
    · simp only [hp, hq, ↓reduceIte]
    · simp only [hp, hq, ↓reduceIte]
    · simp only [hp, hq, ↓reduceIte]; push_cast; split_ifs <;> simp
    · have h : q - 2 ^ n = 0 ↔ q = 2 ^ n := by omega
      simp only [hp, hq, ↓reduceIte, h]; push_cast; split_ifs <;> simp

/-- For indices `i, j < 2^n` in opposite halves, the block decomposition of left multiplication by
`e i + e (2^n + j)` has `2^n` two-by-two blocks.  Exactly `2^n - nu (n+1) i (2^n + j)` of them have
nonzero determinant. -/
theorem card_nonsingular_blocks {n : ℕ} (i j : CayleyDicksonCrossHalfRank.Half n) :
    (Finset.univ.filter fun p : CayleyDicksonCrossHalfRank.Half n =>
      CayleyDicksonCrossHalfRank.pivot i p * CayleyDicksonCrossHalfRank.lowerRight i j p ≠
        CayleyDicksonCrossHalfRank.upperRight i j p *
          CayleyDicksonCrossHalfRank.lowerLeft j p).card + nu (n + 1) i (2 ^ n + j) = 2 ^ n := by
  let E : CayleyDicksonCrossHalfRank.Index n ≃ CayleyDicksonRank.Index (n + 1) :=
    finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))
  have hE : ∀ p, (E p).val = CayleyDicksonCrossHalfRank.index p := by
    rintro (p | p) <;> simp [E, CayleyDicksonCrossHalfRank.index, add_comm]
  have hx : ∀ x y : CayleyDicksonRank.Index (n + 1),
      (CayleyDicksonRank.xor x y).val = x.val ^^^ y.val := fun x y => by
    change (BitVec.xor _ _).toNat = _
    exact BitVec.toNat_xor ..
  have hbasis : ∀ x r p, CayleyDicksonCrossHalfRank.leftBasis x r p =
      (CayleyDicksonRank.basisCoeff (E x) (E p) (E r) : ℚ) := fun x r p => by
    have hiff : E r = CayleyDicksonRank.xor (E x) (E p) ↔ CayleyDicksonCrossHalfRank.index r =
        CayleyDicksonCrossHalfRank.index x ^^^ CayleyDicksonCrossHalfRank.index p := by
      rw [Fin.ext_iff, hx, hE, hE, hE]
    rw [CayleyDicksonCrossHalfRank.leftBasis, CayleyDicksonRank.basisCoeff, sign_eq, hE, hE]
    by_cases h : CayleyDicksonCrossHalfRank.index r =
        CayleyDicksonCrossHalfRank.index x ^^^ CayleyDicksonCrossHalfRank.index p
    · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.1 h), Int.cast_zero]
  have hmat : CayleyDicksonCrossHalfRank.leftSum i j =
      (CayleyDicksonRank.left (E (.inl i)) (E (.inr j))).submatrix E E := by
    ext r p
    rw [CayleyDicksonCrossHalfRank.leftSum, Matrix.add_apply, hbasis, hbasis,
      Matrix.submatrix_apply, CayleyDicksonRank.left, CayleyDicksonRank.entry]
    push_cast
    rfl
  have h1 := CayleyDicksonCrossHalfRank.leftSum_rank i j
  have h2 := left_rank_add_nu (E (.inl i)) (E (.inr j))
  rw [hmat, Matrix.rank_submatrix] at h1
  rw [h1, hE, hE] at h2
  have h3 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have h4 : nu (n + 1)
      (CayleyDicksonCrossHalfRank.index (.inl i : CayleyDicksonCrossHalfRank.Index n))
      (CayleyDicksonCrossHalfRank.index (.inr j : CayleyDicksonCrossHalfRank.Index n)) =
        nu (n + 1) i (2 ^ n + j) := rfl
  rw [h4, h3] at h2
  omega

end D5.S3.Algebra.CayleyDicksonNullity.RationalMatrices
