/- GID: D5/S3/Quantum/Recovery/TwirledThreshold/RotatedPetzProjection
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/TwirledThreshold/RotatedPetzProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complementary projection yields f_t ≤ 1 and 1 - f_t ≤ (1 + t²)(1 - f_0) uniformly. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel

/-!
# Complementary Hilbert-Schmidt projection residuals and quadratic infidelity bound

For any finite-dimensional noise channel given by a trace-preserving Kraus
family `K` and any possibly singular input density state `σ`, the complementary
Stinespring state `τ_RE = X Xᴴ` satisfies `Xᴴ X = τᵀ`. Rectangular Gram power
transport identifies the rotated Petz fidelity `f_t` with the squared
Hilbert-Schmidt norm of the orthogonal projection of `τ_RE^(conj(α(t)))` onto
the product subspace `(Rᵀ)^(conj(α(t))) ⊗ Y`. At `t = 0` this projection `K₀`
is positive semidefinite and `1 - f_0 = ‖√τ_RE - K₀‖_HS² ≥ 0`, giving both
`f_t ≤ 1` and, via the spectral Hilbert-Schmidt Lipschitz bound for
`x ↦ x^(1 - i t)`, `1 - f_t ≤ (1 + t²) (1 - f_0)` uniformly in all dimensions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower
open D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel

open private hsNormSq_nonneg hsNormSq_eq_trace_re hsNormSq_eq_conjTranspose_trace_re
  hsNormSq_sub_pythagoras posPower_mul posPower_conjTranspose posPower_one posPower_half
  posPower_congr_matrix posPower_real_posSemidef posPower_sqrt_comp
  posPower_transpose posPower_kronecker
  from D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower
open private star_rotExp rotExp_add_star one_sub_rotExp rotExp_zero channelOutput_posSemidef
  from D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel

namespace D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection

variable {d n s : Type*} [Fintype d] [DecidableEq d]
  [Fintype n] [DecidableEq n] [Fintype s]

omit [DecidableEq d] [Fintype s] in
private lemma partialTraceLeft_kron_eq (M1 : Matrix d d ℂ) (M2 : Matrix s s ℂ) :
    partialTraceLeft (M1 ⊗ₖ M2) = M1.trace • M2 := by
  ext a b
  simp only [partialTraceLeft, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul]

private lemma partialTraceLeft_right_mul [DecidableEq s] (A : Matrix d d ℂ) (W : Matrix s s ℂ)
    (M : Matrix (d × s) (d × s) ℂ) :
    partialTraceLeft
      (((1 : Matrix d d ℂ) ⊗ₖ W) * ((A ⊗ₖ (1 : Matrix s s ℂ)) * M)) =
    W * partialTraceLeft ((A ⊗ₖ (1 : Matrix s s ℂ)) * M) := by
  ext a b
  simp only [partialTraceLeft, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hcol (x : d) :
      (∑ y : d, ∑ c : s,
        (if x = y then 1 else 0) * W a c *
          ∑ r' : d, ∑ c' : s, (A y r' * if c = c' then 1 else 0) * M (r', c') (x, b)) =
      ∑ c : s, W a c *
        ∑ r' : d, ∑ c' : s, (A x r' * if c = c' then 1 else 0) * M (r', c') (x, b) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hne; simp [Ne.symm hne]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  simp_rw [hcol]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  rw [← Finset.mul_sum]

omit [DecidableEq n] in
private lemma stinespring_gram_and_trace (K : s → Matrix n d ℂ)
    (hK : (∑ a : s, (K a)ᴴ * K a) = 1) (σ : DensityState d) :
    let R := CStarMatrix.ofMatrix.symm σ.1
    let S := cfc Real.sqrt R
    let X : Matrix (d × s) n ℂ := fun p b => (K p.2 * S) b p.1
    Xᴴ * X = (channelOutput K R)ᵀ ∧ Matrix.trace (X * Xᴴ) = 1 := by
  dsimp only
  classical
  let R := CStarMatrix.ofMatrix.symm σ.1
  let hR := density_posSemidef σ
  let S := cfc Real.sqrt R
  let X : Matrix (d × s) n ℂ := fun p b => (K p.2 * S) b p.1
  have hSadj : Sᴴ = S := (cfc_predicate Real.sqrt R : IsSelfAdjoint S).star_eq
  have hSS : S * S = R := by
    dsimp only [S]
    rw [← posPower_half R hR, posPower_mul,
      show ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring, posPower_one]
  have hXgram : Xᴴ * X = (channelOutput K R)ᵀ := by
    ext b1 b2
    simp only [Matrix.transpose_apply, channelOutput, Matrix.sum_apply]
    have hLHS : (Xᴴ * X) b1 b2 =
        ∑ a : s, ∑ r : d, star ((K a * S) b1 r) * (K a * S) b2 r := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [X]
      exact Finset.sum_comm
    rw [hLHS]
    apply Finset.sum_congr rfl; intro a _
    have hstep : K a * R * (K a)ᴴ = (K a * S) * (K a * S)ᴴ := by
      calc
        K a * R * (K a)ᴴ = K a * (S * S) * (K a)ᴴ := by rw [hSS]
        _ = (K a * S) * (K a * S)ᴴ := by
          rw [Matrix.conjTranspose_mul, hSadj]; simp only [Matrix.mul_assoc]
    rw [hstep, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro r _
    simp only [Matrix.conjTranspose_apply]; ring
  refine ⟨hXgram, ?_⟩
  rw [Matrix.trace_mul_comm X Xᴴ, hXgram, Matrix.trace_transpose]
  unfold channelOutput
  rw [Matrix.trace_sum]
  have hsum : (∑ a : s, Matrix.trace (K a * R * (K a)ᴴ)) =
      Matrix.trace ((∑ a : s, (K a)ᴴ * K a) * R) := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Matrix.trace_mul_comm (K a * R) (K a)ᴴ, Matrix.mul_assoc]
  rw [hsum, hK, Matrix.one_mul]
  exact σ.2.2

private lemma stinespring_partialTrace_eq_trace [DecidableEq s] (K : s → Matrix n d ℂ)
    (σ : DensityState d) (u : ℝ) (a b : s) :
    let R := CStarMatrix.ofMatrix.symm σ.1
    let hR := density_posSemidef σ
    let S := cfc Real.sqrt R
    let τ := channelOutput K R
    let hτ := channelOutput_posSemidef K hR
    let X : Matrix (d × s) n ℂ := fun p c => (K p.2 * S) c p.1
    partialTraceLeft
      ((posPower Rᵀ hR.transpose (rotExp u) ⊗ₖ (1 : Matrix s s ℂ)) *
        posPower (X * Xᴴ) (Matrix.posSemidef_self_mul_conjTranspose X) (star (rotExp u))) a b =
    Matrix.trace (posPower R hR (1 + rotExp u) * (K b)ᴴ * posPower τ hτ (-rotExp u) * K a) := by
  dsimp only
  let R := CStarMatrix.ofMatrix.symm σ.1
  let hR := density_posSemidef σ
  let S := cfc Real.sqrt R
  let τ := channelOutput K R
  let hτ := channelOutput_posSemidef K hR
  let X : Matrix (d × s) n ℂ := fun p c => (K p.2 * S) c p.1
  have hSadj : Sᴴ = S := (cfc_predicate Real.sqrt R : IsSelfAdjoint S).star_eq
  have hSS : S * S = R := by
    dsimp only [S]
    rw [← posPower_half R hR, posPower_mul,
      show ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring, posPower_one]
  have hXgram : Xᴴ * X = τᵀ := by
    ext b1 b2
    simp only [Matrix.transpose_apply, τ, channelOutput, Matrix.sum_apply]
    have hLHS : (Xᴴ * X) b1 b2 =
        ∑ a' : s, ∑ r : d, star ((K a' * S) b1 r) * (K a' * S) b2 r := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [X]
      exact Finset.sum_comm
    rw [hLHS]
    apply Finset.sum_congr rfl; intro a' _
    have hstep : K a' * R * (K a')ᴴ = (K a' * S) * (K a' * S)ᴴ := by
      calc
        K a' * R * (K a')ᴴ = K a' * (S * S) * (K a')ᴴ := by rw [hSS]
        _ = (K a' * S) * (K a' * S)ᴴ := by
          rw [Matrix.conjTranspose_mul, hSadj]; simp only [Matrix.mul_assoc]
    rw [hstep, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro r _
    simp only [Matrix.conjTranspose_apply]; ring
  have htrans := gram_power_transport X (rotExp u)
  rw [one_sub_rotExp] at htrans
  have hQeq : posPower (Xᴴ * X) (Matrix.posSemidef_conjTranspose_mul_self X) (-rotExp u) =
      (posPower τ hτ (-rotExp u))ᵀ := by
    rw [posPower_transpose τ hτ (-rotExp u)]
    exact posPower_congr_matrix (Matrix.posSemidef_conjTranspose_mul_self X)
      hτ.transpose hXgram (-rotExp u)
  have hZeq : posPower (X * Xᴴ) (Matrix.posSemidef_self_mul_conjTranspose X) (star (rotExp u)) =
      X * (posPower τ hτ (-rotExp u))ᵀ * Xᴴ := by
    rw [← htrans, hQeq]
  rw [hZeq, ← posPower_transpose R hR (rotExp u)]
  dsimp only [partialTraceLeft]
  have hLHS :
      (∑ r : d, (((posPower R hR (rotExp u))ᵀ ⊗ₖ (1 : Matrix s s ℂ)) *
        (X * (posPower τ hτ (-rotExp u))ᵀ * Xᴴ)) (r, a) (r, b)) =
      Matrix.trace (S * posPower R hR (rotExp u) * S * (K b)ᴴ *
        posPower τ hτ (-rotExp u) * K a) := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.transpose_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    dsimp only [X]
    have hsimp (r : d) :
        (∑ r' : d, ∑ a' : s,
          (posPower R hR (rotExp u) r' r * (if a = a' then 1 else 0)) *
          (∑ c2 : n, (∑ c1 : n, (K a' * S) c1 r' * posPower τ hτ (-rotExp u) c2 c1) *
            star ((K b * S) c2 r))) =
        ∑ r' : d, posPower R hR (rotExp u) r' r *
          (∑ c2 : n, (∑ c1 : n, (K a * S) c1 r' * posPower τ hτ (-rotExp u) c2 c1) *
            star ((K b * S) c2 r)) := by
      apply Finset.sum_congr rfl; intro r' _
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ hne; simp [Ne.symm hne]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hsimp]
    let KaS : Matrix n d ℂ := K a * S
    let KbS : Matrix n d ℂ := K b * S
    have hcyc :
        Matrix.trace (S * posPower R hR (rotExp u) * S * (K b)ᴴ *
          posPower τ hτ (-rotExp u) * K a) =
        Matrix.trace (KaS * posPower R hR (rotExp u) * KbSᴴ *
          posPower τ hτ (-rotExp u)) := by
      have h1 : S * posPower R hR (rotExp u) * S * (K b)ᴴ * posPower τ hτ (-rotExp u) * K a =
          S * (posPower R hR (rotExp u) * KbSᴴ * posPower τ hτ (-rotExp u) * K a) := by
        dsimp only [KbS]; rw [Matrix.conjTranspose_mul, hSadj]; simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm S _]
      have h2 : posPower R hR (rotExp u) * KbSᴴ * posPower τ hτ (-rotExp u) * K a * S =
          (posPower R hR (rotExp u) * KbSᴴ * posPower τ hτ (-rotExp u)) * KaS := by
        dsimp only [KaS]; simp only [Matrix.mul_assoc]
      rw [h2, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [hcyc]
    change (∑ r : d, ∑ r' : d, posPower R hR (rotExp u) r' r *
      (∑ c2 : n, (∑ c1 : n, KaS c1 r' * posPower τ hτ (-rotExp u) c2 c1) *
        star (KbS c2 r))) = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.mul_sum, Finset.sum_mul]
    trans (∑ r : d, ∑ r' : d, ∑ c1 : n, ∑ c2 : n,
      posPower R hR (rotExp u) r' r * (KaS c1 r' * posPower τ hτ (-rotExp u) c2 c1 *
        star (KbS c2 r)))
    · apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro r' _
      rw [Finset.sum_comm]
    · have hswap :
          (∑ p : d × d, ∑ q : n × n,
            posPower R hR (rotExp u) p.2 p.1 * (KaS q.1 p.2 * posPower τ hτ (-rotExp u) q.2 q.1 *
              star (KbS q.2 p.1))) =
          ∑ q : n × n, ∑ p : d × d,
            posPower R hR (rotExp u) p.2 p.1 * (KaS q.1 p.2 * posPower τ hτ (-rotExp u) q.2 q.1 *
              star (KbS q.2 p.1)) :=
        Finset.sum_comm
      simp only [Fintype.sum_prod_type] at hswap
      rw [hswap]
      apply Finset.sum_congr rfl; intro c1 _
      apply Finset.sum_congr rfl; intro c2 _
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro r' _; ring
  rw [hLHS]
  have hSR : S * posPower R hR (rotExp u) * S = posPower R hR (1 + rotExp u) := by
    dsimp only [S]
    rw [← posPower_half R hR, posPower_mul, posPower_mul]; congr 1; push_cast; ring
  rw [hSR]

private lemma kronecker_proj_pythagoras [DecidableEq s] (RT : Matrix d d ℂ) (hRT : RT.PosSemidef)
    (hRT_tr : RT.trace = 1) (u : ℝ) (Z : Matrix (d × s) (d × s) ℂ) (hZ : hsNormSq Z = 1)
    (Y : Matrix s s ℂ) :
    let TuZ := partialTraceLeft ((posPower RT hRT (rotExp u) ⊗ₖ (1 : Matrix s s ℂ)) * Z)
    let P := posPower RT hRT (star (rotExp u)) ⊗ₖ TuZ
    hsNormSq (Z - P) = 1 - hsNormSq TuZ ∧
      1 - hsNormSq TuZ ≤ hsNormSq (Z - (posPower RT hRT (star (rotExp u)) ⊗ₖ Y)) := by
  dsimp only
  let Tu : Matrix (d × s) (d × s) ℂ → Matrix s s ℂ := fun M =>
    partialTraceLeft ((posPower RT hRT (rotExp u) ⊗ₖ (1 : Matrix s s ℂ)) * M)
  let P := posPower RT hRT (star (rotExp u)) ⊗ₖ Tu Z
  let Q := posPower RT hRT (star (rotExp u)) ⊗ₖ Y
  have hPnorm : hsNormSq P = hsNormSq (Tu Z) := by
    rw [hsNormSq_eq_conjTranspose_trace_re, hsNormSq_eq_conjTranspose_trace_re]
    dsimp only [P]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      posPower_conjTranspose, star_star, posPower_mul, rotExp_add_star, posPower_one,
      hRT_tr, one_mul]
  have horth (W : Matrix s s ℂ) :
      ((posPower RT hRT (star (rotExp u)) ⊗ₖ W)ᴴ * (Z - P)).trace = 0 := by
    have hterm (M : Matrix (d × s) (d × s) ℂ) :
        ((posPower RT hRT (star (rotExp u)) ⊗ₖ W)ᴴ * M).trace = (Wᴴ * Tu M).trace := by
      rw [Matrix.conjTranspose_kronecker]
      have hfact : (posPower RT hRT (star (rotExp u)))ᴴ ⊗ₖ Wᴴ =
          ((1 : Matrix d d ℂ) ⊗ₖ Wᴴ) * (posPower RT hRT (rotExp u) ⊗ₖ (1 : Matrix s s ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          posPower_conjTranspose, star_star]
      rw [hfact, Matrix.mul_assoc, ← trace_partialTraceLeft, partialTraceLeft_right_mul]
    have hTP : Tu P = Tu Z := by
      dsimp only [Tu, P]
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, posPower_mul, rotExp_add_star,
        posPower_one, partialTraceLeft_kron_eq, hRT_tr, one_smul]
    rw [Matrix.mul_sub, Matrix.trace_sub, hterm Z, hterm P, hTP, sub_self]
  have hpyth1 := hsNormSq_sub_pythagoras Z P (horth (Tu Z))
  have hres : hsNormSq (Z - P) = 1 - hsNormSq (Tu Z) := by
    rw [hZ, hPnorm] at hpyth1; linarith
  have hpyth2 : hsNormSq (Z - Q) = hsNormSq (Z - P) + hsNormSq (P - Q) := by
    have horth2 : ((P - Q)ᴴ * ((Z - Q) - (P - Q))).trace = 0 := by
      have hrem : (Z - Q) - (P - Q) = Z - P := by abel
      have hPQ : P - Q = posPower RT hRT (star (rotExp u)) ⊗ₖ (Tu Z - Y) := by
        dsimp only [P, Q]; ext ⟨i1, j1⟩ ⟨i2, j2⟩
        simp [Matrix.kroneckerMap_apply, mul_sub]
      rw [hrem, hPQ]; exact horth (Tu Z - Y)
    have hp := hsNormSq_sub_pythagoras (Z - Q) (P - Q) horth2
    have hrem : (Z - Q) - (P - Q) = Z - P := by abel
    rw [hrem, add_comm] at hp; exact hp
  exact ⟨hres, by linarith [hsNormSq_nonneg (P - Q)]⟩

private lemma partialTraceLeft_rot0_posSemidef [DecidableEq s] (RT : Matrix d d ℂ)
    (hRT : RT.PosSemidef) (A : Matrix (d × s) (d × s) ℂ) (hA : A.PosSemidef) :
    (partialTraceLeft ((posPower RT hRT (rotExp 0) ⊗ₖ (1 : Matrix s s ℂ)) * A)).PosSemidef := by
  let Q4 := posPower RT hRT ((1 / 4 : ℝ) : ℂ) ⊗ₖ (1 : Matrix s s ℂ)
  have hQ4adj : Q4ᴴ = Q4 := by
    dsimp only [Q4]
    rw [Matrix.conjTranspose_kronecker, posPower_conjTranspose, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_one]
  have hQ4sq : Q4 * Q4 = posPower RT hRT (rotExp 0) ⊗ₖ (1 : Matrix s s ℂ) := by
    dsimp only [Q4]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, posPower_mul, rotExp_zero]
    congr 2; push_cast; ring
  have hcomm (M : Matrix (d × s) (d × s) ℂ) :
      partialTraceLeft (Q4 * M) = partialTraceLeft (M * Q4) := by
    ext a' b'
    simp only [partialTraceLeft, Q4, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    have hL (r : d) :
        (∑ r' : d, ∑ c : s,
          (posPower RT hRT ((1 / 4 : ℝ) : ℂ) r r' * (if a' = c then 1 else 0)) *
            M (r', c) (r, b')) =
        ∑ r' : d, posPower RT hRT ((1 / 4 : ℝ) : ℂ) r r' * M (r', a') (r, b') := by
      apply Finset.sum_congr rfl; intro r' _
      rw [Finset.sum_eq_single a']
      · simp
      · intro c _ hne; simp [Ne.symm hne]
      · intro hc; exact absurd (Finset.mem_univ a') hc
    have hR (r : d) :
        (∑ r' : d, ∑ c : s,
          M (r, a') (r', c) *
            (posPower RT hRT ((1 / 4 : ℝ) : ℂ) r' r * (if c = b' then 1 else 0))) =
        ∑ r' : d, M (r, a') (r', b') * posPower RT hRT ((1 / 4 : ℝ) : ℂ) r' r := by
      apply Finset.sum_congr rfl; intro r' _
      rw [Finset.sum_eq_single b']
      · simp
      · intro c _ hne; simp [hne]
      · intro hc; exact absurd (Finset.mem_univ b') hc
    simp_rw [hL, hR]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r' _
    apply Finset.sum_congr rfl; intro r _; ring
  have heq : partialTraceLeft ((posPower RT hRT (rotExp 0) ⊗ₖ (1 : Matrix s s ℂ)) * A) =
      partialTraceLeft (Q4 * A * Q4ᴴ) := by
    rw [hQ4adj, ← hQ4sq]
    simpa only [Matrix.mul_assoc] using hcomm (Q4 * A)
  rw [heq]
  exact partialTraceLeft_posSemidef (hA.mul_mul_conjTranspose_same Q4)

/-- Joint complementary-projection theorem proving both `f_0 ≤ 1` and
`1 - f_t ≤ (1 + t²) (1 - f_0)` from the Stinespring projection residual. -/
private theorem complementary_projection_bounds (K : s → Matrix n d ℂ)
    (hK : (∑ a : s, (K a)ᴴ * K a) = 1) (σ : DensityState d) (t : ℝ) :
    let R := CStarMatrix.ofMatrix.symm σ.1
    let hR := density_posSemidef σ
    let τ := channelOutput K R
    let hτ := channelOutput_posSemidef K hR
    let ft := fun u : ℝ => ∑ a : s, ∑ b : s, Complex.normSq
      (Matrix.trace (posPower R hR (1 + rotExp u) * (K a)ᴴ * posPower τ hτ (-rotExp u) * K b))
    ft 0 ≤ 1 ∧ 1 - ft t ≤ (1 + t ^ 2) * (1 - ft 0) := by
  dsimp only
  classical
  let R := CStarMatrix.ofMatrix.symm σ.1
  let hR := density_posSemidef σ
  let S := cfc Real.sqrt R
  let τ := channelOutput K R
  let hτ := channelOutput_posSemidef K hR
  let RT := Rᵀ
  have hRT : RT.PosSemidef := hR.transpose
  have hRT_tr : RT.trace = 1 := by rw [Matrix.trace_transpose]; exact σ.2.2
  let X : Matrix (d × s) n ℂ := fun p c => (K p.2 * S) c p.1
  let τRE : Matrix (d × s) (d × s) ℂ := X * Xᴴ
  have hτRE : τRE.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose X
  have hτRE_trace : τRE.trace = 1 := (stinespring_gram_and_trace K hK σ).2
  let Zpow : ℝ → Matrix (d × s) (d × s) ℂ := fun u => posPower τRE hτRE (star (rotExp u))
  let T : ℝ → Matrix s s ℂ := fun u =>
    partialTraceLeft ((posPower RT hRT (rotExp u) ⊗ₖ (1 : Matrix s s ℂ)) * Zpow u)
  have hTnorm (u : ℝ) :
      hsNormSq (T u) = ∑ a : s, ∑ b : s, Complex.normSq
        (Matrix.trace
          (posPower R hR (1 + rotExp u) * (K a)ᴴ * posPower τ hτ (-rotExp u) * K b)) := by
    unfold hsNormSq
    have hpt (a b : s) : T u a b =
        Matrix.trace (posPower R hR (1 + rotExp u) * (K b)ᴴ * posPower τ hτ (-rotExp u) * K a) :=
      stinespring_partialTrace_eq_trace K σ u a b
    simp_rw [hpt]; exact Finset.sum_comm
  have hZnorm (u : ℝ) : hsNormSq (Zpow u) = 1 := by
    rw [hsNormSq_eq_trace_re]; dsimp only [Zpow]
    rw [posPower_conjTranspose, star_star, posPower_mul, add_comm, rotExp_add_star,
      posPower_one, hτRE_trace, Complex.one_re]
  let A : Matrix (d × s) (d × s) ℂ := cfc Real.sqrt τRE
  have hA : A.PosSemidef := by
    dsimp only [A]; rw [← posPower_half τRE hτRE]; exact posPower_real_posSemidef τRE hτRE (1 / 2)
  have hAZ0 : Zpow 0 = A := by
    dsimp only [Zpow, A]
    rw [rotExp_zero, Complex.star_def, Complex.conj_ofReal, posPower_half]
  let Y0 : Matrix s s ℂ := T 0
  have hY0 : Y0.PosSemidef := by
    dsimp only [Y0, T]; rw [hAZ0]
    exact partialTraceLeft_rot0_posSemidef RT hRT A hA
  let K0 : Matrix (d × s) (d × s) ℂ := cfc Real.sqrt RT ⊗ₖ Y0
  have hRTsqrt : (cfc Real.sqrt RT).PosSemidef := by
    rw [← posPower_half RT hRT]; exact posPower_real_posSemidef RT hRT (1 / 2)
  have hK0 : K0.PosSemidef := hRTsqrt.kronecker hY0
  have hK0_eq : K0 = posPower RT hRT (star (rotExp 0)) ⊗ₖ Y0 := by
    dsimp only [K0]
    rw [rotExp_zero, Complex.star_def, Complex.conj_ofReal, posPower_half]
  have hK0_res : hsNormSq (A - K0) = 1 - hsNormSq (T 0) := by
    rw [← hAZ0, hK0_eq]
    exact (kronecker_proj_pythagoras RT hRT hRT_tr 0 (Zpow 0) (hZnorm 0) Y0).1
  let z1 : ℂ := (1 : ℂ) - (t : ℂ) * Complex.I
  have hApow : posPower A hA z1 = Zpow t := by
    dsimp only [A, Zpow, z1]
    rw [posPower_sqrt_comp τRE hτRE, star_rotExp]
  have hK0pow : posPower K0 hK0 z1 =
      posPower RT hRT (star (rotExp t)) ⊗ₖ posPower Y0 hY0 z1 := by
    dsimp only [K0, z1]
    rw [posPower_kronecker (cfc Real.sqrt RT) hRTsqrt Y0 hY0, posPower_sqrt_comp RT hRT,
      star_rotExp]
  rw [← hTnorm t, ← hTnorm 0]
  refine ⟨by linarith [hsNormSq_nonneg (A - K0), hK0_res], ?_⟩
  calc
    1 - hsNormSq (T t)
      ≤ hsNormSq (Zpow t - (posPower RT hRT (star (rotExp t)) ⊗ₖ posPower Y0 hY0 z1)) :=
        (kronecker_proj_pythagoras RT hRT hRT_tr t (Zpow t) (hZnorm t) (posPower Y0 hY0 z1)).2
    _ = hsNormSq (posPower A hA z1 - posPower K0 hK0 z1) := by rw [hApow, hK0pow]
    _ ≤ (1 + t ^ 2) * hsNormSq (A - K0) := hsNormSq_posPower_one_sub_I_le A K0 hA hK0 t
    _ = (1 + t ^ 2) * (1 - hsNormSq (T 0)) := by rw [hK0_res]

/-- Rotated Petz squared entanglement fidelity is universally bounded above by `1`. -/
theorem rotatedPetz_fidelity_le_one (K : s → Matrix n d ℂ)
    (hK : (∑ a : s, (K a)ᴴ * K a) = 1) (σ : DensityState d) (t : ℝ) :
    let R := CStarMatrix.ofMatrix.symm σ.1
    let hR := density_posSemidef σ
    let τ := channelOutput K R
    let hτ := channelOutput_posSemidef K hR
    let ft := fun u : ℝ => ∑ a : s, ∑ b : s, Complex.normSq
      (Matrix.trace (posPower R hR (1 + rotExp u) * (K a)ᴴ * posPower τ hτ (-rotExp u) * K b))
    ft t ≤ 1 :=
  (rotatedPetz_fidelity_le_ordinary K σ t).trans (complementary_projection_bounds K hK σ 0).1

/-- Universal fixed-rotation infidelity inequality `1 - f_t ≤ (1 + t²) (1 - f_0)`. -/
theorem one_sub_rotatedPetz_le_one_add_sq (K : s → Matrix n d ℂ)
    (hK : (∑ a : s, (K a)ᴴ * K a) = 1) (σ : DensityState d) (t : ℝ) :
    let R := CStarMatrix.ofMatrix.symm σ.1
    let hR := density_posSemidef σ
    let τ := channelOutput K R
    let hτ := channelOutput_posSemidef K hR
    let ft := fun u : ℝ => ∑ a : s, ∑ b : s, Complex.normSq
      (Matrix.trace (posPower R hR (1 + rotExp u) * (K a)ᴴ * posPower τ hτ (-rotExp u) * K b))
    1 - ft t ≤ (1 + t ^ 2) * (1 - ft 0) :=
  (complementary_projection_bounds K hK σ t).2

#print axioms rotatedPetz_fidelity_le_one
#print axioms one_sub_rotatedPetz_le_one_add_sq

end D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection
