/- GID: D5/S3/Geometry/UnitQuaternions/HurwitzClosedTransferTraces
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/HurwitzClosedTransferTraces
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Positive powers and real eigenvalue multiplicities of native Hurwitz transfers. -/

import D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
The native endpoint and tangent transfers satisfy a cubic at their integer scales.
Multiplication by arbitrary powers and a two-step induction give the weighted closed-path
traces at every positive length. Real diagonalization also determines the multiplicities.
-/

namespace D5.S3.Geometry.UnitQuaternions.HurwitzClosedTransferTraces

open Matrix Unitary HurwitzTransferKernel

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem trace_recurrence (B : Matrix ι ι ℚ)
    (hc : B ^ 3 = (20 : ℚ) • B ^ 2 - (64 : ℚ) • B) (n : ℕ) :
    trace (B ^ (n + 3)) = 20 * trace (B ^ (n + 2)) - 64 * trace (B ^ (n + 1)) := by
  rw [pow_add B n 3, hc, mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    ← pow_add, ← pow_succ, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]

private theorem scaled_trace (B : Matrix ι ι ℚ) (m : ℚ)
    (hc : B ^ 3 = (20 : ℚ) • B ^ 2 - (64 : ℚ) • B)
    (h₁ : trace B = 24 * m) (h₂ : trace (B ^ 2) = 288 * m) (n : ℕ) (hn : 1 ≤ n) :
    trace (B ^ n) = m * (16 ^ n + 2 * 4 ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k using Nat.twoStepInduction with
  | zero => simp only [Nat.zero_add, pow_one]; linarith only [h₁]
  | one => norm_num at h₂ ⊢; linarith only [h₂]
  | more k hk hk' =>
    rw [show k + 2 + 1 = k + 3 by omega, trace_recurrence B hc k,
      show k + 2 = k + 1 + 1 by omega, hk', hk]
    simp only [pow_add, pow_one]
    ring

private theorem unscale_trace (B : Matrix ι ι ℚ) (c : ℚ) (hc : c ≠ 0) (n : ℕ) :
    trace (B ^ n) = trace ((c • B) ^ n) / c ^ n := by
  rw [smul_pow, trace_smul, smul_eq_mul]
  field_simp

private theorem transfer_traces_of_certificate (P : Matrix ι ι ℚ) (K : Matrix κ κ ℚ)
    (hcP : ((16 : ℚ) • P) ^ 3 =
      (20 : ℚ) • ((16 : ℚ) • P) ^ 2 - (64 : ℚ) • ((16 : ℚ) • P))
    (hcK : ((32 : ℚ) • K) ^ 3 =
      (20 : ℚ) • ((32 : ℚ) • K) ^ 2 - (64 : ℚ) • ((32 : ℚ) • K))
    (hP₁ : trace ((16 : ℚ) • P) = 24) (hP₂ : trace (((16 : ℚ) • P) ^ 2) = 288)
    (hK₁ : trace ((32 : ℚ) • K) = 144) (hK₂ : trace (((32 : ℚ) • K) ^ 2) = 1728)
    (n : ℕ) (hn : 1 ≤ n) :
    trace (((16 : ℚ) • P) ^ n) = 16 ^ n + 2 * 4 ^ n ∧
    trace (((32 : ℚ) • K) ^ n) = 6 * (16 ^ n + 2 * 4 ^ n) ∧
    trace (P ^ n) = 1 + 2 / 4 ^ n ∧
    0 < trace (P ^ n) ∧
    trace (K ^ n) = (6 / 2 ^ n) * trace (P ^ n) ∧
    trace (K ^ n) / trace (P ^ n) = 6 / 2 ^ n ∧
    trace (P ^ n) / 12 = (1 + 2 / 4 ^ n) / 12 := by
  have hP := scaled_trace ((16 : ℚ) • P) 1 hcP (by simpa only [mul_one] using hP₁) (by simpa only [mul_one] using hP₂) n hn
  rw [one_mul] at hP
  have hK := scaled_trace ((32 : ℚ) • K) 6 hcK
    (by rw [hK₁]; norm_num) (by rw [hK₂]; norm_num) n hn
  have eP : trace (P ^ n) = 1 + 2 / 4 ^ n := by
    rw [unscale_trace P 16 (by norm_num) n, hP, add_div, div_self (by positivity)]
    rw [show (16 : ℚ) = 4 * 4 by norm_num, mul_pow]
    have h4 : (4 : ℚ) ^ n ≠ 0 := by positivity
    field_simp
  have hp : 0 < trace (P ^ n) := by rw [eP]; positivity
  have eK : trace (K ^ n) = (6 / 2 ^ n) * trace (P ^ n) := by
    rw [unscale_trace K 32 (by norm_num) n, hK, unscale_trace P 16 (by norm_num) n, hP]
    rw [show (32 : ℚ) = 2 * 16 by norm_num, mul_pow]
    ring
  refine ⟨hP, hK, eP, hp, eK, ?_, by rw [eP]⟩
  rw [eK, mul_div_cancel_right₀ _ hp.ne']


private theorem real_eigenvalue_counts (A : Matrix ι ι ℝ) (hs : A.IsHermitian)
    (hc : A ^ 3 = (20 : ℝ) • A ^ 2 - (64 : ℝ) • A)
    (k m : ℕ) (hd : Fintype.card ι = k + 2 * m + m)
    (h₁ : trace A = 24 * (m : ℝ)) (h₂ : trace (A ^ 2) = 288 * (m : ℝ)) :
    ((Finset.univ.filter fun i => hs.eigenvalues i = 0).card = k) ∧
    ((Finset.univ.filter fun i => hs.eigenvalues i = 4).card = 2 * m) ∧
    ((Finset.univ.filter fun i => hs.eigenvalues i = 16).card = m) := by
  classical
  let D := Matrix.diagonal hs.eigenvalues
  let E := conjStarAlgAut ℝ (Matrix ι ι ℝ) (star hs.eigenvectorUnitary)
  have he : E A = D := by simpa [E, D, Function.comp_def] using
    hs.conjStarAlgAut_star_eigenvectorUnitary
  have dtrace (N : Matrix ι ι ℝ) : trace (E N) = trace N := by
    dsimp only [E]
    rw [conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc]
    simp
  have hd₁ : trace D = 24 * m := by rw [← he, dtrace, h₁]
  have hd₂ : trace (D ^ 2) = 288 * (m : ℝ) := by rw [← he, ← map_pow, dtrace, h₂]
  have hdc : D ^ 3 = (20 : ℝ) • D ^ 2 - (64 : ℝ) • D := by
    simpa only [map_pow, map_sub, map_smul, he] using congrArg E hc
  have root (i : ι) : hs.eigenvalues i = 0 ∨ hs.eigenvalues i = 4 ∨ hs.eigenvalues i = 16 := by
    have hh := congrFun (congrFun hdc i) i
    simp only [D, diagonal_pow, diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Pi.pow_apply] at hh
    have factored : hs.eigenvalues i * (hs.eigenvalues i - 4) * (hs.eigenvalues i - 16) = 0 := by
      linear_combination hh
    rcases mul_eq_zero.mp factored with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))
  let count (r : ℝ) := (Finset.univ.filter fun i => hs.eigenvalues i = r).card
  have sum_powers (n : ℕ) (hn : n ≠ 0) :
      trace (D ^ n) = (4 : ℝ)^n * count 4 + (16 : ℝ)^n * count 16 := by
    dsimp only [D]
    rw [diagonal_pow, trace_diagonal]
    have counts (r : ℝ) :
        ∑ i : ι, (if hs.eigenvalues i = r then (1 : ℝ) else 0) = count r :=
      Finset.sum_boole _ _
    rw [← counts 4, ← counts 16, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases root i with h | h | h <;> simp [h, hn]
  have total : Fintype.card ι = count 0 + count 4 + count 16 := by
    have counts (r : ℝ) : (∑ i : ι, if hs.eigenvalues i = r then 1 else 0) = count r :=
      Finset.sum_boole (R := ℕ) _ _
    rw [← counts 0, ← counts 4, ← counts 16, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcard : (∑ _i : ι, (1 : ℕ)) = Fintype.card ι := by simp
    rw [← hcard]
    apply Finset.sum_congr rfl
    intro i _
    rcases root i with h | h | h <;> norm_num [h]
  have first := sum_powers 1 (by decide)
  rw [pow_one, pow_one, pow_one, hd₁] at first
  have second := sum_powers 2 (by decide)
  rw [hd₂] at second
  have c16 : (count 16 : ℝ) = m := by norm_num at second; linarith only [first, second]
  have c4 : (count 4 : ℝ) = (2 * m : ℕ) := by
    push_cast
    linarith only [first, c16]
  have hc16 : count 16 = m := by exact_mod_cast c16
  have hc4 : count 4 = 2 * m := by exact_mod_cast c4
  have hc0 : count 0 = k := by omega
  exact ⟨hc0, hc4, hc16⟩

private noncomputable def realMatrix (B : Matrix ι ι ℚ) : Matrix ι ι ℝ := B.map (Rat.castHom ℝ)

private theorem rational_eigenvalue_counts (B : Matrix ι ι ℚ)
    (hs : B.transpose = B)
    (hc : B ^ 3 = (20 : ℚ) • B ^ 2 - (64 : ℚ) • B)
    (k m : ℕ) (hd : Fintype.card ι = k + 2 * m + m)
    (h₁ : trace B = 24 * (m : ℚ)) (h₂ : trace (B ^ 2) = 288 * (m : ℚ)) :
    ∃ h : (realMatrix B).IsHermitian,
      (Finset.univ.filter fun i => h.eigenvalues i = 0).card = k ∧
      (Finset.univ.filter fun i => h.eigenvalues i = 4).card = 2 * m ∧
      (Finset.univ.filter fun i => h.eigenvalues i = 16).card = m := by
  have h : (realMatrix B).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    exact congrArg realMatrix hs
  have hpow (n : ℕ) : realMatrix (B ^ n) = realMatrix B ^ n :=
    map_pow ((Rat.castHom ℝ).mapMatrix) B n
  have htrace (M : Matrix ι ι ℚ) : trace (realMatrix M) = ((trace M : ℚ) : ℝ) := by
    simp [trace, realMatrix, Matrix.map_apply]
  have hsmul (c : ℚ) (M : Matrix ι ι ℚ) :
      realMatrix (c • M) = (c : ℝ) • realMatrix M := by ext; simp [realMatrix, smul_eq_mul]
  have hc' : realMatrix B ^ 3 = (20 : ℝ) • realMatrix B ^ 2 - (64 : ℝ) • realMatrix B := by
    have hh : realMatrix (B ^ 3) =
        realMatrix ((20 : ℚ) • B ^ 2) - realMatrix ((64 : ℚ) • B) := by
      change (Rat.castHom ℝ).mapMatrix (B ^ 3) =
        (Rat.castHom ℝ).mapMatrix ((20 : ℚ) • B ^ 2) -
        (Rat.castHom ℝ).mapMatrix ((64 : ℚ) • B)
      rw [← map_sub, hc]
    simp only [hsmul, hpow, Rat.cast_ofNat] at hh
    exact hh
  refine ⟨h, real_eigenvalue_counts _ h hc' k m hd ?_ ?_⟩
  · rw [htrace, h₁]
    push_cast
    rfl
  · rw [← hpow, htrace, h₂]
    push_cast
    rfl


/-- Traces of the scaled endpoint, scaled tangent, endpoint, and tangent powers. -/
noncomputable def closedTrace (n : ℕ) : ℚ × ℚ × ℚ × ℚ :=
  (trace (endpointScaled ^ n), trace (tangentScaled ^ n), trace (P ^ n), trace (K ^ n))

/-- The positive-length weighted trace identities, including the return denominator. -/
def ClosedTraceLaw (readout : ℕ → ℚ × ℚ × ℚ × ℚ) : Prop :=
  ∀ n, 1 ≤ n →
    (readout n).1 = 16 ^ n + 2 * 4 ^ n ∧
    (readout n).2.1 = 6 * (16 ^ n + 2 * 4 ^ n) ∧
    (readout n).2.2.1 = 1 + 2 / 4 ^ n ∧
    0 < (readout n).2.2.1 ∧
    (readout n).2.2.2 = (6 / 2 ^ n) * (readout n).2.2.1 ∧
    (readout n).2.2.2 / (readout n).2.2.1 = 6 / 2 ^ n ∧
    (readout n).2.2.1 / 12 = (1 + 2 / 4 ^ n) / 12

/-- Exact traces and normalized return quantities for the native gate law. -/
theorem closed_transfer_traces : ClosedTraceLaw closedTrace := by
  intro n hn
  exact transfer_traces_of_certificate P K
    endpoint_certificate.2.1 tangent_certificate.2.1
    endpoint_certificate.2.2.1 endpoint_certificate.2.2.2
    tangent_certificate.2.2.1 tangent_certificate.2.2.2 n hn

omit [Fintype ι] [DecidableEq ι] in
private theorem real_hermitian (B : Matrix ι ι ℚ) (h : B.transpose = B) :
    (realMatrix B).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  exact congrArg realMatrix h

private noncomputable def eigenvalueMultiplicity (B : Matrix ι ι ℚ)
    (h : B.transpose = B) : ℕ × ℕ × ℕ :=
  let count (r : ℝ) := (Finset.univ.filter fun i => (real_hermitian B h).eigenvalues i = r).card
  (count 0, count 4, count 16)

/-- Eigenvalue counts at 0, 4 and 16 in a real orthonormal diagonalization.
Pass false for the endpoint transfer and true for the tangent transfer. -/
noncomputable def scaledEigenvalueMultiplicity (tangent : Bool) : ℕ × ℕ × ℕ :=
  if tangent then eigenvalueMultiplicity tangentScaled tangent_certificate.1
  else eigenvalueMultiplicity endpointScaled endpoint_certificate.1

/-- The triple of counts in each of the two scaled transfers. -/
def MultiplicityLaw (readout : Bool → ℕ × ℕ × ℕ) : Prop :=
  readout false = (9, 2, 1) ∧ readout true = (18, 12, 6)

/-- Multiplicities in the native real diagonalizations, exhausting their respective dimensions. -/
theorem scaled_transfer_multiplicities : MultiplicityLaw scaledEigenvalueMultiplicity := by
  obtain ⟨_, hP₀, hP₄, hP₁₆⟩ := rational_eigenvalue_counts endpointScaled
    endpoint_certificate.1 endpoint_certificate.2.1 9 1 (by decide)
    (by norm_num only [Nat.cast_one, mul_one]; exact endpoint_certificate.2.2.1)
    (by norm_num only [Nat.cast_one, mul_one]; exact endpoint_certificate.2.2.2)
  obtain ⟨_, hK₀, hK₄, hK₁₆⟩ := rational_eigenvalue_counts tangentScaled
    tangent_certificate.1 tangent_certificate.2.1 18 6 (by decide)
    (by rw [tangent_certificate.2.2.1]; norm_num)
    (by rw [tangent_certificate.2.2.2]; norm_num)
  exact ⟨Prod.ext hP₀ (Prod.ext hP₄ hP₁₆), Prod.ext hK₀ (Prod.ext hK₄ hK₁₆)⟩

end D5.S3.Geometry.UnitQuaternions.HurwitzClosedTransferTraces
