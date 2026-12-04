/- GID: D5/S3/Geometry/Orthogonality/RationalHalfFidelityPowers
   generality: G
   mirror-B: D5/B/S3/Geometry/Orthogonality/RationalHalfFidelityPowers
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Derive exact powers and the even-dimensional existence criterion for rational half-fidelity gates. -/

import D5.S3.Geometry.Orthogonality.RationalHalfFidelity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fin.Basic

open Matrix
open scoped Matrix
namespace D5.S3.Geometry.Orthogonality.RationalHalfFidelityPowers

open RationalHalfFidelity

/-- A finite rational matrix together with an ordinary rational input vector. -/
abbrev ProbeState := Σ n : ℕ, Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ)

/-- Both quadratic observations of the actual matrix and input. -/
def probe (s : ProbeState) : ℚ × ℚ :=
  quadraticProbe s.2.1 s.2.2

/-- The powers of every invertible uniform-half gate and existence in each dimension. -/
def PowersLaw (read : ProbeState → ℚ × ℚ) : Prop :=
  (∀ (n : ℕ) (_origin : Fin n) (A : Matrix (Fin n) (Fin n) ℚ), IsUnit A →
    (∀ x : Fin n → ℚ, HalfAt (fun v => read ⟨n, A, v⟩) x) →
    ∃ (l : ℚ) (J : Matrix (Fin n) (Fin n) ℚ),
      l ≠ 0 ∧ A = l • (1 + J) ∧ J.transpose = -J ∧ J * J = -1 ∧
      A^2 = (2*l^2) • J ∧ (A^2).transpose = -(A^2) ∧
      (∀ x : Fin n → ℚ, (read ⟨n, A^2, x⟩).1 = 0) ∧
      A^4 = (-4*l^4) • (1 : Matrix (Fin n) (Fin n) ℚ)) ∧
  (∀ n : ℕ, 2 ≤ n →
    ((∃ A : Matrix (Fin n) (Fin n) ℚ,
      IsUnit A ∧ ∀ x : Fin n → ℚ, HalfAt (fun v => read ⟨n, A, v⟩) x) ↔ Even n))


private theorem even_of_complex_structure {n : ℕ} (J : Matrix (Fin n) (Fin n) ℚ)
    (hJ : J * J = -1) : Even n := by
  by_contra hn
  have ho : Odd n := Nat.not_even_iff_odd.mp hn
  have hdet := congrArg Matrix.det hJ
  rw [det_mul, det_neg, det_one, Fintype.card_fin, ho.neg_one_pow, mul_one] at hdet
  nlinarith only [sq_nonneg J.det, hdet]

private def standard (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
  fromBlocks 0 (-1) 1 0

private theorem standard_skew (k : ℕ) : (standard k).transpose = -(standard k) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [standard, transpose_apply, Matrix.one_apply, eq_comm]

private theorem standard_square (k : ℕ) : standard k * standard k = -1 := by
  rw [standard, fromBlocks_multiply]
  simp only [zero_mul, zero_add, neg_mul, one_mul, add_zero, mul_zero, mul_neg]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.one_apply]

private theorem transported_structure (k : ℕ) :
    ∃ J : Matrix (Fin (k + k)) (Fin (k + k)) ℚ,
      J.transpose = -J ∧ J * J = -1 := by
  let e : Fin k ⊕ Fin k ≃ Fin (k + k) := finSumFinEquiv
  let J := (standard k).reindex e e
  refine ⟨J, ?_, ?_⟩
  · change ((standard k).submatrix e.symm e.symm).transpose = _
    rw [transpose_submatrix, standard_skew, submatrix_neg]
    rfl
  · change (standard k).submatrix e.symm e.symm * (standard k).submatrix e.symm e.symm = _
    rw [submatrix_mul_equiv _ _ _ e.symm _, standard_square, submatrix_neg]
    change -((1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ).submatrix e.symm e.symm) = -1
    rw [submatrix_one_equiv]

private theorem unit_gate {n : ℕ} (J : Matrix (Fin n) (Fin n) ℚ)
    (hJ : J * J = -1) : IsUnit (1 + J) := by
  have hmul : (1 + J) * ((1/2 : ℚ) • (1 - J)) = 1 := by
    rw [Matrix.mul_smul]
    have h : (1 + J) * (1 - J) = 1 + 1 := by
      calc
        (1 + J) * (1 - J) = 1 - J * J := by noncomm_ring
        _ = 1 + 1 := by rw [hJ, sub_neg_eq_add]
    rw [h, smul_add]
    ext i j
    simp [Matrix.one_apply]
    split <;> norm_num
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact IsUnit.of_mul_eq_one _ (by simpa only [det_mul, det_one] using congrArg det hmul)

private theorem square_fourth {n : ℕ} (l : ℚ) (J : Matrix (Fin n) (Fin n) ℚ)
    (hT : J.transpose = -J) (hJ : J * J = -1) (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : A = l • (1 + J)) :
    A^2 = (2*l^2) • J ∧ (A^2).transpose = -(A^2) ∧
      A^4 = (-4*l^4) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  have twice : (2:ℚ) • J = J + J := by
    ext i j
    change 2 * J i j = J i j + J i j
    ring
  have hnorm : (1 + J)^2 = (2:ℚ) • J := by
    rw [twice, pow_two, add_mul, one_mul, mul_add, mul_one, hJ]
    abel
  have hsquare : A^2 = (2*l^2) • J := by
    rw [hA, smul_pow, hnorm, smul_smul, mul_comm]
  refine ⟨hsquare, ?_, ?_⟩
  · rw [hsquare, transpose_smul, hT, smul_neg]
  · rw [show (4:ℕ) = 2*2 by decide, pow_mul, hsquare, smul_pow, pow_two J, hJ,
      smul_neg, ← neg_smul]
    congr 1
    ring

/-- Uniform half fidelity forces skew square and negative scalar fourth power.
    Such rational invertible gates exist in exactly the even dimensions (n ≥ 2). -/
theorem realization : PowersLaw probe := by
  constructor
  · intro n origin A hu h
    change ∀ x, HalfAt (quadraticProbe A) x at h
    obtain ⟨l, J, hl, hA, hT, hJ⟩ := (characterization.1 A origin hu).mp h
    obtain ⟨h2, hskew, h4⟩ := square_fourth l J hT hJ A hA
    refine ⟨l, J, hl, hA, hT, hJ, h2, hskew, ?_, h4⟩
    intro x
    change x ⬝ᵥ (A^2 *ᵥ x) = 0
    have heq := dotProduct_transpose_mulVec (A^2) x x
    rw [hskew, neg_mulVec, dotProduct_neg] at heq
    linarith only [heq]
  · intro n hn
    let origin : Fin n := ⟨0, by omega⟩
    constructor
    · rintro ⟨A, hu, h⟩
      change ∀ x, HalfAt (quadraticProbe A) x at h
      obtain ⟨l, J, hl, hA, hT, hJ⟩ := (characterization.1 A origin hu).mp h
      exact even_of_complex_structure J hJ
    · rintro ⟨k, rfl⟩
      obtain ⟨J, hT, hJ⟩ := transported_structure k
      have hu := unit_gate J hJ
      refine ⟨1 + J, hu, ?_⟩
      change ∀ x, HalfAt (quadraticProbe (1 + J)) x
      exact (characterization.1 (1 + J) origin hu).mpr
        ⟨1, J, one_ne_zero, by simp, hT, hJ⟩

end D5.S3.Geometry.Orthogonality.RationalHalfFidelityPowers
