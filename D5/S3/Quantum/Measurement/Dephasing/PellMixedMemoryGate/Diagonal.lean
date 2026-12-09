/- GID: D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Diagonal
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Diagonal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classify reusable rational diagonal memory by the parity of its positive eigenspaces. -/

import D5.S3.Geometry.Orthogonality.RationalHalfFidelity
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

open Matrix
open scoped BigOperators Kronecker

namespace D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Diagonal

private theorem even_of_twice_gram_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℚ) (h : (2 : ℚ) • (Cᵀ * C) = 1) : Even (Fintype.card ι) := by
  let m := Fintype.card ι
  have detEq : (2 : ℚ)^m * C.det^2 = 1 := by
    simpa only [Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, pow_two, m]
      using congrArg Matrix.det h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have powNe : (2 : ℚ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  have detNe : C.det^2 ≠ 0 := by
    intro zero
    simp [zero] at detEq
  have valuation := congrArg (padicValRat 2) detEq
  rw [padicValRat.mul powNe detNe, padicValRat.pow, padicValRat.pow, padicValRat.one] at valuation
  have twoVal : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < (2 : ℕ))
  rw [twoVal, mul_one] at valuation
  rw [Nat.even_iff]
  omega

private theorem supported_on_ray {I K : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℚ) (nonneg : ∀ j, 0 ≤ p j)
    (x : (I × K) → I → ℚ) (v : K → ℚ) (e : K) (pivot : v e = 1)
    (covariance : ∀ i a b,
      (∑ j, p j * x (i, a) j * x (i, b) j) = p i * v a * v b / 2)
    (i : I) (a : K) (j : I) (positive : 0 < p j) :
    x (i, a) j = v a * x (i, e) j := by
  have hsum : ∑ k, p k * (x (i, a) k - v a * x (i, e) k)^2 = 0 := by
    calc
      _ = (∑ k, p k * x (i, a) k * x (i, a) k)
          - (2 * v a) * (∑ k, p k * x (i, a) k * x (i, e) k)
          + (v a)^2 * (∑ k, p k * x (i, e) k * x (i, e) k) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := by rw [covariance i a a, covariance i a e, covariance i e e, pivot]; ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (nonneg k) (sq_nonneg _))).mp hsum j (Finset.mem_univ _)
  have square := (mul_eq_zero.mp hz).resolve_left positive.ne'
  by_contra different
  exact pow_ne_zero 2 (sub_ne_zero.mpr different) square

private theorem restricted_gram {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (p : I → ℚ) (nonneg : ∀ j, 0 ≤ p j)
    (x : (I × K) → I → ℚ) (v : K → ℚ) (e : K)
    (pivot : v e = 1) (mass : (∑ a, (v a)^2) = 2)
    (covariance : ∀ i a b,
      (∑ j, p j * x (i, a) j * x (i, b) j) = p i * v a * v b / 2)
    (byWeight : ∀ i a j, p i ≠ p j → x (i, a) j = 0)
    (isometry : ∀ j k,
      (∑ ia, x ia j * x ia k) = if j = k then 1 else 0)
    (q : ℚ) (positive : 0 < q) :
    let C : Matrix {i : I // p i = q} {i : I // p i = q} ℚ :=
      fun i j => x (i, e) j
    (2 : ℚ) • (Cᵀ * C) = 1 := by
  classical
  intro C
  ext j k
  have hOrth := isometry (j : I) (k : I)
  rw [Fintype.sum_prod_type] at hOrth
  have xprod (i : I) : (∑ a, x (i, a) j * x (i, a) k)
      = if p i = q then 2 * (x (i, e) j * x (i, e) k) else 0 := by
    by_cases fiber : p i = q
    · rw [ite_eq_left fiber]
      have pj : 0 < p j := j.property.symm ▸ positive
      have pk : 0 < p k := k.property.symm ▸ positive
      calc
        _ = (∑ a, (v a)^2) * (x (i, e) j * x (i, e) k) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          rw [supported_on_ray p nonneg x v e pivot covariance i a j pj,
            supported_on_ray p nonneg x v e pivot covariance i a k pk]
          ring
        _ = _ := by rw [mass]
    · rw [ite_eq_right fiber]
      simp [byWeight i _ j (fun same => fiber (same.trans j.property))]
  simp_rw [xprod] at hOrth
  rw [← Finset.sum_filter] at hOrth
  rw [Finset.sum_subtype (p := fun i => p i = q) _ (fun i => by simp)] at hOrth
  rw [← Finset.mul_sum] at hOrth
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul]
  change 2 * (∑ i : {i : I // p i = q}, x (i, e) j * x (i, e) k) =
    (if j = k then 1 else 0)
  simpa only [Subtype.ext_iff] using hOrth

private theorem restricted_gram_of_returns {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (p : I → ℚ) (nonneg : ∀ j, 0 ≤ p j) (v : K → ℚ) (e : K)
    (pivot : v e = 1) (mass : (∑ a, (v a)^2) = 2)
    (U : Matrix (I × K) (I × K) ℚ) (orthogonal : Uᵀ * U = 1)
    (mixed : U * diagonal (fun i : I × K => p i.1) * Uᵀ =
      diagonal (fun i : I × K => p i.1))
    (ray : U * diagonal (fun i : I × K => if i.2 = e then p i.1 else 0) * Uᵀ =
      (diagonal p) ⊗ₖ Matrix.of (fun (a b : K) => v a * v b / 2))
    (q : ℚ) (positive : 0 < q) :
    let C : Matrix {i : I // p i = q} {i : I // p i = q} ℚ :=
      fun i j => U (i, e) (j, e)
    (2 : ℚ) • (Cᵀ * C) = 1 := by
  let D : Matrix (I × K) (I × K) ℚ := diagonal (fun i : I × K => p i.1)
  have commute : U * D = D * U := by
    simpa only [Matrix.mul_assoc, orthogonal, Matrix.mul_one]
      using congrArg (· * U) mixed
  refine restricted_gram p nonneg (fun ia j => U ia (j,e)) v e pivot mass ?_ ?_ ?_ q positive
  · intro i a b
    have entry : (U * diagonal (fun i : I × K => if i.2 = e then p i.1 else 0) * Uᵀ)
        (i,a) (i,b) = p i * (v a * v b / 2) := by
      rw [ray]
      change (diagonal p) i i * (v a * v b / 2) = _
      rw [Matrix.diagonal_apply_eq]
    simp only [Matrix.mul_apply (M := U * _), Matrix.mul_diagonal, Matrix.transpose_apply] at entry
    rw [Fintype.sum_prod_type] at entry
    simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at entry
    calc
      _ = ∑ j, U (i, a) (j, e) * p j * U (i, b) (j, e) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [entry]; ring
  · intro i a j different
    have entry : (U * diagonal (fun k : I × K => p k.1)) (i,a) (j,e) =
        (diagonal (fun k : I × K => p k.1) * U) (i,a) (j,e) :=
      congrArg (fun M : Matrix (I × K) (I × K) ℚ => M (i,a) (j,e)) commute
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at entry
    have prodZero : U (i,a) (j,e) * (p i - p j) = 0 := by
      linear_combination -entry
    exact (mul_eq_zero.mp prodZero).resolve_right (sub_ne_zero.mpr different)
  · intro j k
    have entry := congrArg (fun M : Matrix (I × K) (I × K) ℚ => M (j,e) (k,e)) orthogonal
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Prod.mk.injEq,
      and_true, eq_self] using entry

private abbrev coordinateProjection {K : Type*} [DecidableEq K] (e : K) :
    Matrix K K ℚ :=
  diagonal (fun a => if a = e then 1 else 0)

private abbrev returnLaw {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    (p : I → ℚ) (A : Matrix K K ℚ) (U : Matrix (I × K) (I × K) ℚ)
    (ρ : Matrix K K ℚ) : Prop :=
  U * (diagonal p ⊗ₖ ρ) * Uᵀ =
    diagonal p ⊗ₖ ((1/2 : ℚ) • (A * ρ * Aᵀ))

theorem half_turn_norms {K : Type*} [Fintype K] [DecidableEq K]
    (J : Matrix K K ℚ) (skew : Jᵀ = -J) (square : J * J = -1) :
    let A : Matrix K K ℚ := 1 + J
    Aᵀ * A = (2 : ℚ) • (1 : Matrix K K ℚ) ∧ A * Aᵀ = (2 : ℚ) • (1 : Matrix K K ℚ) := by
  dsimp
  rw [Matrix.transpose_add, Matrix.transpose_one, skew]
  constructor <;>
    simp only [add_mul, mul_add, one_mul, mul_one, neg_mul, mul_neg, square, neg_neg, two_smul] <;>
    abel

private theorem diagonal_half_turn {K : Type*} [DecidableEq K]
    (J : Matrix K K ℚ) (skew : Jᵀ = -J) (e : K) :
    (1 + J) e e = 1 := by
  have eqNeg : J e e = -(J e e) := by
    exact congrArg (fun M : Matrix K K ℚ => M e e) skew
  have zero : J e e = 0 := by linarith
  simp [zero]

/-- Preserving the diagonal memory on the identity and one coordinate ray
already forces even multiplicity for each positive memory eigenvalue. -/
private theorem diagonal_memory_even {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (p : I → ℚ) (nonnegative : ∀ i, 0 ≤ p i)
    (J : Matrix K K ℚ) (skew : Jᵀ = -J) (square : J * J = -1)
    (U : Matrix (I × K) (I × K) ℚ) (orthogonal : Uᵀ * U = 1)
    (e : K)
    (returnsMixed : returnLaw p (1 + J) U 1)
    (returnsRay : returnLaw p (1 + J) U (coordinateProjection e))
    (q : ℚ) (positive : 0 < q) : Even (Fintype.card {i : I // p i = q}) := by
  let A : Matrix K K ℚ := 1 + J
  let v : K → ℚ := fun i => A i e
  let P : Matrix K K ℚ := coordinateProjection e
  obtain ⟨ata, aat⟩ := half_turn_norms J skew square
  have pivot : v e = 1 := diagonal_half_turn J skew e
  have normSq : (∑ a, (v a)^2) = 2 := by
    have entry : (Aᵀ * A) e e = ((2 : ℚ) • (1 : Matrix K K ℚ)) e e :=
      congrArg (fun M : Matrix K K ℚ => M e e) ata
    simpa only [v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, ite_true, mul_one, pow_two] using entry
  have mixed : U * diagonal (fun i : I × K => p i.1) * Uᵀ =
      diagonal (fun i : I × K => p i.1) := by
    have h : U * (diagonal p ⊗ₖ (1 : Matrix K K ℚ)) * Uᵀ =
        diagonal p ⊗ₖ ((1/2 : ℚ) • (A * 1 * Aᵀ)) := returnsMixed
    have gram : (1/2 : ℚ) • (A * 1 * Aᵀ) = 1 := by
      rw [Matrix.mul_one, aat, smul_smul]
      norm_num
    rw [gram] at h
    change U * (diagonal p ⊗ₖ diagonal (fun _ : K => (1 : ℚ))) * Uᵀ =
      diagonal p ⊗ₖ diagonal (fun _ : K => (1 : ℚ)) at h
    simpa only [Matrix.diagonal_kronecker_diagonal, mul_one] using h
  have ray : U * diagonal (fun i : I × K => if i.2 = e then p i.1 else 0) * Uᵀ =
      (diagonal p) ⊗ₖ Matrix.of (fun (a b : K) => v a * v b / 2) := by
    have h : U * (diagonal p ⊗ₖ P) * Uᵀ =
        diagonal p ⊗ₖ ((1/2 : ℚ) • (A * P * Aᵀ)) := returnsRay
    have input : diagonal p ⊗ₖ P = diagonal (fun i : I × K => if i.2 = e then p i.1 else 0) := by
      simp only [P, Matrix.diagonal_kronecker_diagonal, mul_ite, mul_one, mul_zero]
    have output : (1/2 : ℚ) • (A * P * Aᵀ) =
        Matrix.of (fun (a b : K) => v a * v b / 2) := by
      ext a b
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.mul_apply (M := A * P),
        P, Matrix.mul_diagonal, Matrix.transpose_apply, mul_ite, ite_mul, mul_one, mul_zero,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, v]
      ring
    simpa only [input, output] using h
  exact even_of_twice_gram_identity _ (restricted_gram_of_returns
    p nonnegative v e pivot normSq U orthogonal mixed ray q positive)

private theorem diagonal_memory_density_necessity {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Nonempty K]
    (p : I → ℚ) (nonnegative : ∀ i, 0 ≤ p i)
    (J : Matrix K K ℚ) (skew : Jᵀ = -J) (square : J * J = -1)
    (U : Matrix (I × K) (I × K) ℚ) (orthogonal : Uᵀ * U = 1)
    (returns : ∀ ρ : Matrix K K ℚ, ρ.PosSemidef → ρ.trace = 1 →
      returnLaw p (1 + J) U ρ)
    (q : ℚ) (positive : 0 < q) : Even (Fintype.card {i : I // p i = q}) := by
  classical
  let e : K := Classical.choice inferInstance
  let s : ℚ := (Fintype.card K : ℚ)⁻¹
  have cardPos : (0 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have sPos : 0 < s := inv_pos.mpr cardPos
  have mixed := returns (s • (1 : Matrix K K ℚ)) (Matrix.PosSemidef.one.smul sPos.le) (by
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    exact inv_mul_cancel₀ cardPos.ne')
  have returnsMixed : returnLaw p (1 + J) U 1 := by
    unfold returnLaw
    apply smul_right_injective (Matrix (I × K) (I × K) ℚ) sPos.ne'
    simpa only [returnLaw, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_comm (1/2 : ℚ) s] using mixed
  have returnsRay : returnLaw p (1 + J) U (coordinateProjection e) := by
    apply returns
    · exact Matrix.posSemidef_diagonal_iff.mpr (fun i => by split <;> norm_num)
    · simp [coordinateProjection]
  exact diagonal_memory_even p nonnegative J skew square U orthogonal e returnsMixed returnsRay q positive

private theorem twice_identity_kronecker {I K : Type*} [DecidableEq I]
    (N : Matrix K K ℚ) :
    ((2 : ℚ) • (1 : Matrix I I ℚ)) ⊗ₖ N = (2 : ℚ) • ((1 : Matrix I I ℚ) ⊗ₖ N) :=
  Matrix.smul_kronecker _ _ _

private theorem block_dilation {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (W : Matrix I I ℚ) (A : Matrix K K ℚ)
    (wLeft : Wᵀ * W = (2 : ℚ) • (1 : Matrix I I ℚ))
    (wRight : W * Wᵀ = (2 : ℚ) • (1 : Matrix I I ℚ))
    (aLeft : Aᵀ * A = (2 : ℚ) • (1 : Matrix K K ℚ)) :
    let U : Matrix (I × K) (I × K) ℚ := (1/2 : ℚ) • (W ⊗ₖ A)
    Uᵀ * U = 1 ∧ (∀ ρ : Matrix K K ℚ,
      U * ((1 : Matrix I I ℚ) ⊗ₖ ρ) * Uᵀ =
        (1 : Matrix I I ℚ) ⊗ₖ ((1/2 : ℚ) • (A * ρ * Aᵀ))) := by
  intro U
  have tr : Uᵀ = (1/2 : ℚ) • (Wᵀ ⊗ₖ Aᵀ) :=
    (Matrix.transpose_smul _ _).trans (congrArg ((1/2 : ℚ) • ·) (Matrix.kroneckerMap_transpose _ _ _).symm)
  constructor
  · rw [tr]
    change ((1/2 : ℚ) • (Wᵀ ⊗ₖ Aᵀ)) * ((1/2 : ℚ) • (W ⊗ₖ A)) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, wLeft, aLeft,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]
    simp only [smul_smul]
    norm_num
  · intro ρ
    rw [tr]
    change ((1/2 : ℚ) • (W ⊗ₖ A)) * ((1 : Matrix I I ℚ) ⊗ₖ ρ) *
      ((1/2 : ℚ) • (Wᵀ ⊗ₖ Aᵀ)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, ← Matrix.mul_kronecker_mul, wRight,
      twice_identity_kronecker, Matrix.kronecker_smul]
    simp only [smul_smul]
    congr 1
    norm_num

private theorem gram_pairing {I : Type} [Fintype I] [DecidableEq I]
    (even : Even (Fintype.card I)) :
    ∃ W : Matrix I I ℚ, Wᵀ * W = (2 : ℚ) • (1 : Matrix I I ℚ) ∧
      W * Wᵀ = (2 : ℚ) • (1 : Matrix I I ℚ) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl empty =>
    let _ := empty
    refine ⟨0, ?_, ?_⟩ <;> ext i <;> exact isEmptyElim i
  | inr nonempty =>
    let e : I := Classical.choice nonempty
    let law := D5.S3.Geometry.Orthogonality.RationalHalfFidelity.characterization (ι := I)
    obtain ⟨M, unit, full⟩ := (law.2.2.2 e).mpr even
    obtain ⟨_, J, _, _, skew, square⟩ := (law.1 M e unit).mp full
    exact ⟨1 + J, half_turn_norms J skew square⟩

private abbrev WeightFiber {I : Type} (p : I → ℚ) (q : Set.range p) :=
  {i : I // p i = q.val}

private def weightDecomposition {I K : Type} (p : I → ℚ) :
    (Σ q : Set.range p, WeightFiber p q × K) ≃ I × K where
  toFun x := (x.2.1.val, x.2.2)
  invFun x := ⟨⟨p x.1, ⟨x.1, rfl⟩⟩, ⟨x.1, rfl⟩, x.2⟩
  left_inv := by
    rintro ⟨⟨q, hq⟩, ⟨i, hi⟩, a⟩
    dsimp at hi
    cases hi
    rfl
  right_inv := fun _ => rfl

private theorem reindex_weighted_diagonal {I K : Type} [DecidableEq I] (p : I → ℚ)
    [DecidableEq (Set.range p)] (N : Matrix K K ℚ) :
    let e := weightDecomposition (K := K) p
    reindex e e (blockDiagonal' fun q : Set.range p =>
      q.val • ((1 : Matrix (WeightFiber p q) (WeightFiber p q) ℚ) ⊗ₖ N)) =
        diagonal p ⊗ₖ N := by
  intro e
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases same : p i = p j
  · let q : Set.range p := ⟨p i, ⟨i, rfl⟩⟩
    let ii : WeightFiber p q := ⟨i, rfl⟩
    let jj : WeightFiber p q := ⟨j, same.symm⟩
    have atI : e.symm (i,a) = ⟨q, ii, a⟩ := rfl
    have atJ : e.symm (j,b) = ⟨q, jj, b⟩ := by
      apply e.injective
      simp [e, weightDecomposition, jj]
    rw [atI, atJ, Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply]
    change q.val * ((1 : Matrix (WeightFiber p q) (WeightFiber p q) ℚ) ii jj * N a b) =
      diagonal p i j * N a b
    simp only [Matrix.one_apply, Matrix.diagonal_apply, Subtype.ext_iff]
    change (p i * ((if i = j then 1 else 0) * N a b)) =
      (if i = j then p i else 0) * N a b
    split_ifs <;> ring
  · have unequal : i ≠ j := fun eq => same (congrArg p eq)
    dsimp only [e, weightDecomposition]
    rw [Matrix.blockDiagonal'_apply_ne]
    · change 0 = diagonal p i j * N a b
      simp [Matrix.diagonal_apply_ne _ unequal]
    · exact fun eq => same (congrArg Subtype.val eq)

private theorem reusable_block {I K : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (q : ℚ) (A : Matrix K K ℚ)
    (ata : Aᵀ * A = (2 : ℚ) • (1 : Matrix K K ℚ))
    (even : q ≠ 0 → Even (Fintype.card I)) :
    ∃ U : Matrix (I × K) (I × K) ℚ, Uᵀ * U = 1 ∧
      ∀ ρ : Matrix K K ℚ,
        U * (q • ((1 : Matrix I I ℚ) ⊗ₖ ρ)) * Uᵀ =
          q • ((1 : Matrix I I ℚ) ⊗ₖ ((1/2 : ℚ) • (A * ρ * Aᵀ))) := by
  by_cases zero : q = 0
  · subst q
    exact ⟨1, by simp, fun ρ => by simp⟩
  · obtain ⟨W, wl, wr⟩ := gram_pairing (even zero)
    obtain ⟨orth, h⟩ := block_dilation W A wl wr ata
    refine ⟨(1/2 : ℚ) • (W ⊗ₖ A), orth, fun ρ => ?_⟩
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using congrArg (q • ·) (h ρ)

private theorem diagonal_memory_sufficiency {I K : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (p : I → ℚ) (nonnegative : ∀ i, 0 ≤ p i)
    (J : Matrix K K ℚ) (skew : Jᵀ = -J) (square : J * J = -1)
    (even : ∀ q : ℚ, 0 < q → Even (Fintype.card {i : I // p i = q})) :
    ∃ U : Matrix (I × K) (I × K) ℚ, Uᵀ * U = 1 ∧
      ∀ ρ : Matrix K K ℚ, U * (diagonal p ⊗ₖ ρ) * Uᵀ =
        diagonal p ⊗ₖ ((1/2 : ℚ) • ((1 + J) * ρ * (1 + J)ᵀ)) := by
  classical
  let A : Matrix K K ℚ := 1 + J
  let Q := Set.range p
  let _ : Fintype Q := Fintype.ofFinite Q
  let S : Q → Type := fun q => WeightFiber p q × K
  have wit (q : Q) := reusable_block (I := WeightFiber p q) q.val A
    (half_turn_norms J skew square).1 (fun ne => by
      obtain ⟨i, hi⟩ := q.property
      have nn : 0 ≤ q.val := hi ▸ nonnegative i
      exact even q.val (lt_of_le_of_ne nn (Ne.symm ne)))
  choose B orth returnB using wit
  let e := weightDecomposition (K := K) p
  let re := Matrix.reindexAlgEquiv ℚ ℚ e
  let W : Matrix (Σ q, S q) (Σ q, S q) ℚ := blockDiagonal' B
  have transpose : (re W)ᵀ = re Wᵀ := by
    change (reindex e e W)ᵀ = reindex e e Wᵀ
    exact Matrix.transpose_reindex _ _ _
  have Worth : Wᵀ * W = 1 := by
    dsimp only [W]
    rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul]
    simp only [orth]
    exact Matrix.blockDiagonal'_one
  refine ⟨re W, ?_, fun ρ => ?_⟩
  · rw [transpose, ← map_mul, Worth, map_one]
  · let D (N : Matrix K K ℚ) : Matrix (Σ q, S q) (Σ q, S q) ℚ :=
      blockDiagonal' (fun q : Q => q.val • ((1 : Matrix (WeightFiber p q) (WeightFiber p q) ℚ) ⊗ₖ N))
    have d (N : Matrix K K ℚ) : re (D N) = diagonal p ⊗ₖ N :=
      reindex_weighted_diagonal p N
    change re W * (diagonal p ⊗ₖ ρ) * (re W)ᵀ =
      diagonal p ⊗ₖ ((1/2 : ℚ) • (A * ρ * Aᵀ))
    rw [← d, ← d, transpose, ← map_mul, ← map_mul]
    congr 1
    dsimp only [W, D]
    rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    apply congrArg Matrix.blockDiagonal'
    funext q
    exact returnB q ρ

/-- A diagonal memory returns in product with every transformed rational data density
exactly when each of its positive eigenvalues has even multiplicity. -/
theorem diagonal_memory_return_iff {I K : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Nonempty K] (p : I → ℚ) (nonnegative : ∀ i, 0 ≤ p i)
    (J : Matrix K K ℚ) (skew : Jᵀ = -J) (square : J * J = -1) :
    (∃ U : Matrix (I × K) (I × K) ℚ, Uᵀ * U = 1 ∧
      ∀ ρ : Matrix K K ℚ, ρ.PosSemidef → ρ.trace = 1 →
        U * (diagonal p ⊗ₖ ρ) * Uᵀ =
          diagonal p ⊗ₖ ((1/2 : ℚ) • ((1 + J) * ρ * (1 + J)ᵀ))) ↔
      ∀ q : ℚ, 0 < q → Even (Fintype.card {i : I // p i = q}) := by
  constructor
  · rintro ⟨U, orth, returns⟩
    exact diagonal_memory_density_necessity p nonnegative J skew square U orth returns
  · intro even
    obtain ⟨U, orth, returns⟩ := diagonal_memory_sufficiency p nonnegative J skew square even
    exact ⟨U, orth, fun ρ _ _ => returns ρ⟩

/-- The linear entropy of an exactly reusable diagonal memory is at least one half. -/
theorem diagonal_linear_entropy_lower {I : Type} [Fintype I] [DecidableEq I]
    (p : I → ℚ) (nonnegative : ∀ i, 0 ≤ p i) (mass : (∑ i, p i) = 1)
    (even : ∀ q : ℚ, 0 < q → Even (Fintype.card {i : I // p i = q})) :
    1/2 ≤ 1 - (∑ i, (p i)^2) := by
  classical
  have half (i : I) : p i ≤ 1/2 := by
    by_cases pos : 0 < p i
    · let root : {j : I // p j = p i} := ⟨i, rfl⟩
      let _ : Nonempty {j : I // p j = p i} := ⟨root⟩
      have cardPos : 0 < Fintype.card {j : I // p j = p i} := Fintype.card_pos
      have cardTwo : 1 < Fintype.card {j : I // p j = p i} := by
        obtain ⟨n, hn⟩ := even (p i) pos
        omega
      let _ := Fintype.one_lt_card_iff_nontrivial.mp cardTwo
      obtain ⟨other, diff⟩ := exists_ne root
      have ne : (other : I) ≠ i := by
        intro h
        exact diff (Subtype.ext h)
      have pairMass : p i + p i ≤ 1 := by
        calc
          p i + p i = ∑ j ∈ ({other.val, i} : Finset I), p j := by
            simp [ne, other.property]
          _ ≤ ∑ j : I, p j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => nonnegative j
          _ = 1 := mass
      linarith
    · linarith
  have squareMass : ∑ i, (p i)^2 ≤ (1/2 : ℚ) := by
    calc
      _ ≤ ∑ i, (1/2 : ℚ) * p i :=
        Finset.sum_le_sum fun i _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_right (half i) (nonnegative i)
      _ = _ := by rw [← Finset.mul_sum, mass, mul_one]
  linarith

/-- Uniform two-slot memory attains the diagonal entropy bound. -/
theorem diagonal_entropy_attainment {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    (J : Matrix K K ℚ) (skew : Jᵀ = -J) (square : J*J = -1) :
    let p : Fin 2 → ℚ := fun _ => 1/2
    (∑ i, p i) = 1 ∧ 1 - (∑ i, (p i)^2) = 1/2 ∧
    ∃ U : Matrix (Fin 2 × K) (Fin 2 × K) ℚ, Uᵀ * U = 1 ∧
      ∀ ρ : Matrix K K ℚ, ρ.PosSemidef → ρ.trace = 1 →
        U * (diagonal p ⊗ₖ ρ) * Uᵀ =
          diagonal p ⊗ₖ ((1/2 : ℚ) • ((1 + J) * ρ * (1 + J)ᵀ)) := by
  intro p
  refine ⟨by norm_num [p, Fin.sum_univ_two], by norm_num [p, Fin.sum_univ_two], ?_⟩
  classical
  apply (diagonal_memory_return_iff p (fun _ => by norm_num [p]) J skew square).mpr
  intro q _
  by_cases eq : q = (1/2 : ℚ)
  · subst q
    let e : {i : Fin 2 // p i = (1/2 : ℚ)} ≃ Fin 2 := {
      toFun := Subtype.val
      invFun := fun i => ⟨i, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
    decide
  · let _ : IsEmpty {i : Fin 2 // p i = q} := ⟨fun i => eq i.property.symm⟩
    simp

end D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Diagonal
