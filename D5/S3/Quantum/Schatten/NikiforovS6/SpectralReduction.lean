/- GID: D5/S3/Quantum/Schatten/NikiforovS6/SpectralReduction
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/SpectralReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The squared Frobenius norm and integral trace control flat symmetric sign spectra. -/

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Sqrt

/-! Spectral identities for real symmetric sign matrices with flat singular values. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

open Matrix Unitary
open scoped BigOperators

/-- An entry of a real sign matrix is either one or minus one. -/
def IsSignMatrix {m n : Type*} (A : Matrix m n ℝ) : Prop :=
  ∀ i j, A i j = 1 ∨ A i j = -1

/-- The square roots of the eigenvalues of the Gram matrix, with multiplicity. -/
noncomputable def gramSingularValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i)

/-- Existence of an arbitrary-order real symmetric sign matrix with six equal
nonzero singular values, as in Nikiforov's Questions 2.20 and 3.12. -/
def claim : Prop :=
  ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    A.IsSymm ∧ IsSignMatrix A ∧ A.rank = 6 ∧
    ∃ s : ℝ, 0 < s ∧ ∀ i, gramSingularValue A i = 0 ∨ gramSingularValue A i = s

private theorem sign_sq {z : ℝ} (h : z = 1 ∨ z = -1) : z * z = 1 := by
  rcases h with rfl | rfl <;> norm_num

/-- The trace of the squared Gram operator of a square sign matrix is the square
of its order. -/
private theorem trace_gram_of_sign {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSignMatrix A) : (Aᴴ * A).trace = (n : ℝ)^2 := by
  have he (i j : Fin n) : A j i * A j i = 1 := sign_sq (h j i)
  simp [Matrix.trace, Matrix.mul_apply, he, pow_two]

private theorem trace_is_integral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSignMatrix A) : ∃ z : ℤ, A.trace = z := by
  refine ⟨∑ i, if A i i = 1 then 1 else -1, ?_⟩
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases h i i with hi | hi <;> simp [hi]

private theorem diag_spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsHermitian) :
    A = conjStarAlgAut ℝ _ h.eigenvectorUnitary (diagonal h.eigenvalues) := by
  simpa using h.spectral_theorem

private theorem gram_eigenvalue_alternatives {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hf : ∀ i, gramSingularValue A i = 0 ∨ gramSingularValue A i = s) (i : Fin n) :
    let hG := Matrix.posSemidef_conjTranspose_mul_self A
    hG.isHermitian.eigenvalues i = 0 ∨ hG.isHermitian.eigenvalues i = s^2 := by
  let hG := Matrix.posSemidef_conjTranspose_mul_self A
  have hsquare := Real.sq_sqrt (hG.eigenvalues_nonneg i)
  rcases hf i with hz | hz
  · change Real.sqrt (hG.isHermitian.eigenvalues i) = 0 at hz
    rw [hz] at hsquare
    exact Or.inl (by linarith)
  · change Real.sqrt (hG.isHermitian.eigenvalues i) = s at hz
    rw [hz] at hsquare
    exact Or.inr hsquare.symm

/-- The common singular value is the order divided by the square root of the
rank. This identity uses the trace of the actual Gram matrix. -/
private theorem flat_sign_singular_value {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSignMatrix A) (hr : A.rank = r) {s : ℝ}
    (hf : ∀ i, gramSingularValue A i = 0 ∨ gramSingularValue A i = s) :
    (r : ℝ) * s^2 = (n : ℝ)^2 := by
  let hG := Matrix.posSemidef_conjTranspose_mul_self A
  let I := Finset.univ.filter (fun i => hG.isHermitian.eigenvalues i ≠ 0)
  have hcard : I.card = r := by
    rw [← hr, ← Matrix.rank_conjTranspose_mul_self A, hG.isHermitian.rank_eq_card_non_zero_eigs]
    exact (Fintype.card_subtype _).symm
  have hsum : (∑ i, hG.isHermitian.eigenvalues i) = (I.card : ℝ) * s^2 := by
    rw [← Finset.sum_filter_ne_zero, Finset.sum_congr rfl (g := fun _ => s^2)]
    · simp [I]
    · intro i hi
      exact (gram_eigenvalue_alternatives hf i).resolve_left (Finset.mem_filter.mp hi).2
  have ht : (Aᴴ * A).trace = ∑ i, hG.isHermitian.eigenvalues i := by
    simpa using hG.isHermitian.trace_eq_sum_eigenvalues
  rw [← trace_gram_of_sign h, ht, hsum, hcard]

private theorem gram_polynomial {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hf : ∀ i, gramSingularValue A i = 0 ∨ gramSingularValue A i = s) :
    (Aᴴ * A) * (Aᴴ * A) = s^2 • (Aᴴ * A) := by
  let hG := Matrix.posSemidef_conjTranspose_mul_self A
  have hD : diagonal hG.isHermitian.eigenvalues * diagonal hG.isHermitian.eigenvalues =
      s^2 • diagonal hG.isHermitian.eigenvalues := by
    rw [diagonal_mul_diagonal, ← diagonal_smul]
    congr 1
    funext i
    have hi : hG.isHermitian.eigenvalues i = 0 ∨
        hG.isHermitian.eigenvalues i = s^2 := gram_eigenvalue_alternatives hf i
    change hG.isHermitian.eigenvalues i * hG.isHermitian.eigenvalues i =
      s^2 * hG.isHermitian.eigenvalues i
    rcases hi with hi | hi
    · rw [hi]
      ring
    · rw [hi]
  rw [diag_spectral hG.isHermitian, ← map_mul, ← map_smul, hD]

/-- A real symmetric matrix with one nonzero singular value magnitude has
eigenvalues in the corresponding signed three-point set. -/
private theorem eigenvalues_of_flat_singular_values {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {s : ℝ}
    (hf : ∀ i, gramSingularValue A i = 0 ∨ gramSingularValue A i = s) (i : Fin n) :
    hA.eigenvalues i = 0 ∨ hA.eigenvalues i = s ∨ hA.eigenvalues i = -s := by
  have h := gram_polynomial hf
  rw [hA.eq] at h
  let T := conjStarAlgAut ℝ _ hA.eigenvectorUnitary
  let D := diagonal hA.eigenvalues
  have hD : (D * D) * (D * D) = s^2 • (D * D) := by
    rw [diag_spectral hA, ← map_mul, ← map_mul, ← map_smul] at h
    exact T.injective h
  have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hD
  simp only [D, diagonal_mul_diagonal, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul] at hi
  have hp : hA.eigenvalues i * hA.eigenvalues i *
      ((hA.eigenvalues i - s) * (hA.eigenvalues i + s)) = 0 := by
    nlinarith only [hi]
  rcases mul_eq_zero.mp hp with hh | hh
  · exact Or.inl ((mul_eq_zero.mp hh).elim id id)
  · rcases mul_eq_zero.mp hh with hh | hh
    · exact Or.inr (Or.inl (sub_eq_zero.mp hh))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hh))

/-- The spectral restriction on the three eigenvalues yields the cubic identity. -/
private theorem cube_of_signed_spectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {s : ℝ}
    (h : ∀ i, hA.eigenvalues i = 0 ∨ hA.eigenvalues i = s ∨ hA.eigenvalues i = -s) :
    A * A * A = s^2 • A := by
  let D := diagonal hA.eigenvalues
  have hD : D * D * D = s^2 • D := by
    simp only [D, diagonal_mul_diagonal, ← diagonal_smul]
    congr 1
    funext i
    rcases h i with hi | hi | hi <;> simp [hi, Pi.smul_apply, smul_eq_mul, pow_two]
  rw [diag_spectral hA, ← map_mul, ← map_mul, ← map_smul, hD]

/-- A normalized spectral description valid at every order, including trace
balance and the exact cubic coefficient. -/
theorem rank_six_spectral_reduction {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (h : IsSignMatrix A) (hr : A.rank = 6) {s : ℝ} (hs : 0 < s)
    (hf : ∀ i, gramSingularValue A i = 0 ∨ gramSingularValue A i = s) :
    s = (n : ℝ) / Real.sqrt 6 ∧ A.trace = 0 ∧
    A * A * A = ((n : ℝ)^2 / 6) • A := by
  have hn : 0 < (n : ℝ) := by
    have hw := A.rank_le_card_width
    rw [hr, Fintype.card_fin] at hw
    exact_mod_cast (show 0 < n by omega)
  have hsq : 6 * s^2 = (n : ℝ)^2 := by
    simpa using flat_sign_singular_value h hr hf
  have h6 : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hs' : s = (n : ℝ) / Real.sqrt 6 := by
    apply (eq_div_iff hp.ne').2
    have hq : (s * Real.sqrt 6)^2 = (n : ℝ)^2 := by rw [mul_pow, h6, mul_comm, hsq]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hq).resolve_right (by nlinarith [mul_pos hs hp])
  have he := eigenvalues_of_flat_singular_values hA hf
  have htr : A.trace = 0 := by
    let k : Fin n → ℤ := fun i =>
      if hA.eigenvalues i = s then 1 else if hA.eigenvalues i = -s then -1 else 0
    let z := ∑ i, k i
    have hk (i : Fin n) : hA.eigenvalues i = (k i : ℝ) * s := by
      rcases he i with hi | hi | hi
      · simp [k, hi, hs.ne', hs.ne]
      · simp [k, hi]
      · have hh : -s ≠ s := by linarith
        simp [k, hi, hh]
    have hsum : A.trace = (z : ℝ) * s := by
      have ht : A.trace = ∑ i, hA.eigenvalues i := by
        simpa using hA.trace_eq_sum_eigenvalues
      simp_rw [ht, hk]
      rw [← Finset.sum_mul]
      simp [z]
    obtain ⟨t, ht⟩ := trace_is_integral h
    by_contra hne
    have ht' : t ≠ 0 := by
      intro ht0
      exact hne (by simp [ht, ht0])
    have htc : (t : ℝ) ≠ 0 := by exact_mod_cast ht'
    have hirr : Irrational (Real.sqrt 6) := by
      apply irrational_sqrt_ofNat_iff.mpr
      change ¬ ∃ m : ℕ, 6 = m * m
      simp_rw [eq_comm (a := (6 : ℕ))]
      rw [Nat.exists_mul_self]
      have h2 : 2 = Nat.sqrt 6 := Nat.eq_sqrt.mpr (by decide)
      rw [← h2]
      decide
    apply hirr
    refine ⟨(z : ℚ) * n / t, ?_⟩
    push_cast
    apply (div_eq_iff htc).2
    rw [ht, hs'] at hsum
    have hh := (eq_div_iff hp.ne').mp (by
      calc
        (t : ℝ) = (z : ℝ) * ((n : ℝ) / Real.sqrt 6) := hsum
        _ = (z : ℝ) * n / Real.sqrt 6 := by ring)
    linarith only [hh, mul_comm (Real.sqrt 6) (t : ℝ)]
  refine ⟨hs', htr, ?_⟩
  rw [cube_of_signed_spectrum hA he, show s^2 = (n : ℝ)^2 / 6 by linarith]

/-- A spectral projection is bounded by the identity. The same three-point
spectrum gives the two quadratic inequalities for the compressed Gram matrix. -/
theorem flat_spectrum_psd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {s : ℝ} (hs : 0 < s)
    (hf : ∀ i, gramSingularValue A i = 0 ∨ gramSingularValue A i = s) :
    (1 - (s^2)⁻¹ • (A * A)).PosSemidef ∧
      ∀ (c r : ℝ), |r| ≤ c * s → (c • (A * A) + r • A).PosSemidef := by
  let U := hA.eigenvectorUnitary
  let T := conjStarAlgAut ℝ _ U
  let E := hA.eigenvalues
  have hspectral : A = T (diagonal E) := diag_spectral hA
  have hpos {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) : (T (diagonal d)).PosSemidef := by
    change (conjStarAlgAut ℝ _ U (diagonal d)).PosSemidef
    rw [conjStarAlgAut_apply]
    exact (Matrix.PosSemidef.diagonal hd).mul_mul_conjTranspose_same (U : Matrix (Fin n) (Fin n) ℝ)
  have he := eigenvalues_of_flat_singular_values hA hf
  constructor
  · have hmat : 1 - (s^2)⁻¹ • (A * A) =
        T (diagonal (fun i => 1 - (s^2)⁻¹ * (E i * E i))) := by
      rw [← diagonal_sub (fun _ => (1 : ℝ)) (fun i => (s^2)⁻¹ * (E i * E i)),
        diagonal_one]
      change _ = T (1 - diagonal ((s^2)⁻¹ • (fun i => E i * E i)))
      rw [diagonal_smul, ← diagonal_mul_diagonal, map_sub, map_one, map_smul,
        map_mul, ← hspectral]
    rw [hmat]
    apply hpos
    intro i
    have hi := he i
    change E i = 0 ∨ E i = s ∨ E i = -s at hi
    rcases hi with hi | hi | hi <;> rw [hi] <;>
      simp [← sq, hs.ne']
  · intro c r h
    have hmat : c • (A * A) + r • A =
        T (diagonal (fun i => c * (E i * E i) + r * E i)) := by
      rw [← diagonal_add (fun i => c * (E i * E i)) (fun i => r * E i)]
      change _ = T (diagonal (c • (fun i => E i * E i)) + diagonal (r • E))
      rw [diagonal_smul, diagonal_smul, ← diagonal_mul_diagonal, map_add, map_smul,
        map_smul, map_mul, ← hspectral]
    rw [hmat]
    apply hpos
    intro i
    have hi := he i
    change E i = 0 ∨ E i = s ∨ E i = -s at hi
    have h' := abs_le.mp h
    rcases hi with hi | hi | hi <;> rw [hi]
    · ring_nf
      exact le_rfl
    · nlinarith [mul_nonneg hs.le (show 0 ≤ c*s+r by linarith)]
    · nlinarith [mul_nonneg hs.le (show 0 ≤ c*s-r by linarith)]

end D5.S3.Quantum.Schatten.NikiforovS6
