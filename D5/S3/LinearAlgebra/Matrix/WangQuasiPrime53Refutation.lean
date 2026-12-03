/- GID: D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.claim; result=D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.result; claim=D5/S3/LinearAlgebra/Matrix/WangQuasiPrime53Refutation.claim
   digest: A rank-one matrix refutes Wang's orthogonal quasi-prime decomposition over the reals and complexes. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Prime.Basic

/-! The rectangular inverse identities in Section 5 of arXiv:2408.00627v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.LinearAlgebra.Matrix.WangQuasiPrime53Refutation

open _root_.Matrix

abbrev Mat (K : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) K

/-- In the allowed shapes this is [I_m | 0] or [I_n; 0], respectively. -/
def paddedIdentity (K : Type*) [Zero K] [One K] (m n : ℕ) : Mat K m n :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

def HasLeftInverse {K : Type*} [Field K] {m n : ℕ} (A : Mat K m n) : Prop :=
  m ≤ n ∧ ∃ B : Mat K m m, B * A = paddedIdentity K m n

def HasRightInverse {K : Type*} [Field K] {m n : ℕ} (A : Mat K m n) : Prop :=
  n ≤ m ∧ ∃ C : Mat K n n, A * C = paddedIdentity K m n

def QuasiInvertible {K : Type*} [Field K] {m n : ℕ} (A : Mat K m n) : Prop :=
  (HasLeftInverse A ∧ ¬ HasRightInverse A) ∨ (HasRightInverse A ∧ ¬ HasLeftInverse A)

def SemiPrime (m n : ℕ) : Prop :=
  Nat.Prime (min m n)

def QuasiPrime {K : Type*} [Field K] {m n : ℕ} (A : Mat K m n) : Prop :=
  ∃ (k : ℕ) (X : Mat K m k) (Y : Mat K k n),
    SemiPrime m k ∧ QuasiInvertible X ∧ SemiPrime k n ∧ QuasiInvertible Y ∧ A = X * Y

def Orthogonal {K : Type*} [Field K] [Star K] {n : ℕ} (A B : Mat K n n) : Prop :=
  A * Bᴴ = 0 ∧ Aᴴ * B = 0

def Conjecture53 (K : Type*) [Field K] [Star K] : Prop :=
  ∀ (n : ℕ), Even n → 2 < n → ∀ A : Mat K n n,
    ∃ X Y : Mat K n n, QuasiPrime X ∧ QuasiPrime Y ∧ Orthogonal X Y ∧ A = X + Y

private theorem rank_ge_rows_of_left_inverse {K : Type*} [Field K] {m n : ℕ}
    {A : Mat K m n} (h : HasLeftInverse A) : m ≤ A.rank := by
  obtain ⟨hmn, B, hB⟩ := h
  have hblock : (B * A).submatrix id (Fin.castLE hmn) = (1 : Mat K m m) := by
    ext i j
    simp [hB, paddedIdentity, one_apply, Fin.ext_iff]
  have hr := rank_submatrix_le (B * A) (id : Fin m → Fin m) (Fin.castLE hmn)
  rw [hblock, rank_one, Fintype.card_fin] at hr
  exact hr.trans (rank_mul_le_right B A)

private theorem rank_ge_cols_of_right_inverse {K : Type*} [Field K] {m n : ℕ}
    {A : Mat K m n} (h : HasRightInverse A) : n ≤ A.rank := by
  obtain ⟨hnm, C, hC⟩ := h
  have hblock : (A * C).submatrix (Fin.castLE hnm) id = (1 : Mat K n n) := by
    ext i j
    simp [hC, paddedIdentity, one_apply, Fin.ext_iff]
  have hr := rank_submatrix_le (A * C) (Fin.castLE hnm) (id : Fin n → Fin n)
  rw [hblock, rank_one, Fintype.card_fin] at hr
  exact hr.trans (rank_mul_le_left A C)

/-- The factorization of a quasi-prime matrix at order four forces prime rank. -/
private theorem prime_rank_of_quasiPrime_four {K : Type*} [Field K] {A : Mat K 4 4}
    (hA : QuasiPrime A) : A.rank.Prime := by
  obtain ⟨k, X, Y, hsemi, hX, _, hY, rfl⟩ := hA
  have hnot : ¬ Nat.Prime 4 := by decide
  have hk : k < 4 := lt_of_not_ge fun hle => hnot (by
    simpa only [SemiPrime, min_eq_left hle] using hsemi)
  have hprime : k.Prime := by
    simpa only [SemiPrime, min_eq_right hk.le] using hsemi
  unfold QuasiInvertible at hX hY
  have hright : HasRightInverse X :=
    (hX.resolve_left (fun h => (not_le_of_gt hk) h.1.1)).1
  have hleft : HasLeftInverse Y :=
    (hY.resolve_right (fun h => (not_le_of_gt hk) h.1.1)).1
  have hx : k ≤ X.rank := rank_ge_cols_of_right_inverse hright
  have hy : k ≤ Y.rank := rank_ge_rows_of_left_inverse hleft
  have hge := rank_mul_ge X Y
  rw [Fintype.card_fin] at hge
  have hle : (X * Y).rank ≤ k := (rank_mul_le_left X Y).trans (rank_le_width X)
  have hrank : (X * Y).rank = k := by omega
  rwa [hrank]

/-- The order-four diagonal witness (1,0,0,0). -/
def witness (K : Type*) [Field K] : Mat K 4 4 :=
  diagonal (Pi.single (0 : Fin 4) (1 : K))

/-- If the actual adjoint product vanishes, the sum constraint confines
the first summand to the first column. -/
theorem rank_le_one_of_witness_sum {K : Type} [Field K] [StarRing K]
    [PartialOrder K] [StarOrderedRing K] {A B : Mat K 4 4}
    (horth : Aᴴ * B = 0) (hsum : witness K = A + B) : A.rank ≤ 1 := by
  letI : IsProperStar K := ⟨fun {_} ha => (mul_eq_zero.mp ha).elim (fun h => star_eq_zero.mp h) id⟩
  have hcols (j : Fin 4) (hj : j ≠ 0) : A.col j = 0 := by
    have hneg : B.col j = -A.col j := by
      funext i
      have hentry := congrArg (fun M : Mat K 4 4 => M i j) hsum
      have hw : witness K i j = 0 := by
        by_cases hij : i = j
        · subst i
          simp [witness, hj]
        · simp [witness, diagonal_apply_ne _ hij]
      rw [hw, Matrix.add_apply] at hentry
      exact eq_neg_of_add_eq_zero_right hentry.symm
    have hdiag : (Aᴴ * B) j j = 0 := by rw [horth, Matrix.zero_apply]
    change (star (A.col j) ⬝ᵥ B.col j) = 0 at hdiag
    rw [hneg, dotProduct_neg, neg_eq_zero] at hdiag
    exact dotProduct_star_self_eq_zero.mp hdiag
  have hfactor : A = vecMulVec (A.col 0) (Pi.single (0 : Fin 4) (1 : K)) := by
    ext i j
    by_cases hj : j = 0
    · subst j
      simp [vecMulVec_apply, Matrix.col]
    · have hentry : A i j = 0 := congrFun (hcols j hj) i
      simp [vecMulVec_apply, hj, hentry]
  rw [hfactor]
  exact rank_vecMulVec_le _ _

private theorem witness_not_decomposable {K : Type} [Field K] [StarRing K]
    [PartialOrder K] [StarOrderedRing K] :
    ¬ ∃ A B : Mat K 4 4, QuasiPrime A ∧ QuasiPrime B ∧ Orthogonal A B ∧
      witness K = A + B := by
  rintro ⟨A, B, hA, _, horth, hsum⟩
  have hp := (prime_rank_of_quasiPrime_four hA).two_le
  have hle := rank_le_one_of_witness_sum horth.2 hsum
  omega

private theorem conjecture53_false {K : Type} [Field K] [StarRing K]
    [PartialOrder K] [StarOrderedRing K] : ¬ Conjecture53 K := by
  intro h
  exact witness_not_decomposable (h 4 ⟨2, by decide⟩ (by decide) (witness K))

/-- The two scalar readings of Conjecture 5.3 tested by the same witness. -/
def claim : Prop :=
  Conjecture53 ℝ ∨ Conjecture53 ℂ

open scoped ComplexOrder in
/-- Even allowing either scalar field, Conjecture 5.3 fails at order four. -/
theorem result : ¬ claim := by
  intro h
  exact h.elim (conjecture53_false (K := ℝ)) (conjecture53_false (K := ℂ))

end D5.S3.LinearAlgebra.Matrix.WangQuasiPrime53Refutation
