/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/LocalMarginalGeometry
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Analysis.Matrix.Spectrum, mathlib/module/Mathlib.Data.Matrix.Block]
   utility: none
   digest: Native complex-matrix commutator mass, conjugate Hilbert-Schmidt cancellation, and exact graph-projection attenuation for contextual unbiased marginal witnesses. -/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace D5.S3.Quantum.Measurement.HigherUnbiased.LocalMarginalGeometry

/-- The trace of the overlap of two literal projection matrices follows
from their mutual-unbiasedness sandwich and unit trace. -/
theorem trace_projection_overlap {ι : Type} [Fintype ι]
    (Q R : Matrix ι ι ℂ) (t : ℝ)
    (hQ : Q*Q=Q) (hQR : Q*R*Q=t • Q) (htrQ : Q.trace=1) :
    (Q*R).trace=(t:ℂ) := by
  calc
    (Q*R).trace = (Q*(Q*R)).trace := by rw [←mul_assoc,hQ]
    _ = ((Q*R)*Q).trace := Matrix.trace_mul_comm _ _
    _ = (t:ℂ) := by rw [hQR,Matrix.trace_smul,htrQ]; simp

/-- Exact normalized squared commutator mass before the half and dimension
normalizations, using the actual MUM pair relations. -/
theorem commutator_gram_trace {ι : Type} [Fintype ι]
    (Q R : Matrix ι ι ℂ) (t : ℝ)
    (hQh : Q.IsHermitian) (hRh : R.IsHermitian)
    (hQ : Q*Q=Q) (hR : R*R=R)
    (hQR : Q*R*Q=t • Q) (hRQ : R*Q*R=t • R)
    (htrQ : Q.trace=1) (htrR : R.trace=1) :
    ((Q*R-R*Q)ᴴ*(Q*R-R*Q)).trace = ((2*t-2*t^2 : ℝ):ℂ) := by
  have h₁ : (R*Q)*(Q*R)=t • R := by
    calc
      _ = R*(Q*Q)*R := by noncomm_ring
      _ = _ := by rw [hQ,hRQ]
  have h₂ : (R*Q)*(R*Q)=t • (R*Q) := by
    rw [←mul_assoc, hRQ, Matrix.smul_mul]
  have h₃ : (Q*R)*(Q*R)=t • (Q*R) := by
    rw [←mul_assoc,hQR,Matrix.smul_mul]
  have h₄ : (Q*R)*(R*Q)=t • Q := by
    calc
      _ = Q*(R*R)*Q := by noncomm_ring
      _ = _ := by rw [hR,hQR]
  have htQR := trace_projection_overlap Q R t hQ hQR htrQ
  have htRQ := trace_projection_overlap R Q t hR hRQ htrR
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hQh.eq,hRh.eq,sub_mul,mul_sub,mul_sub,h₁,h₂,h₃,h₄]
  simp only [Matrix.trace_sub,Matrix.trace_smul,htrQ,htrR,htQR,htRQ]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Normalized squared Hilbert-Schmidt mass of the literal half-commutator. -/
def halfCommutatorMass {n : ℕ} (Q R : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  let A := (1/2 : ℝ) • (Q*R-R*Q)
  (Aᴴ*A).trace.re / n

theorem halfCommutatorMass_mum {n : ℕ} (hn : 0<n)
    (Q R : Matrix (Fin n) (Fin n) ℂ)
    (hQh : Q.IsHermitian) (hRh : R.IsHermitian)
    (hQ : Q*Q=Q) (hR : R*R=R)
    (hQR : Q*R*Q=(1/(n:ℝ)) • Q) (hRQ : R*Q*R=(1/(n:ℝ)) • R)
    (htrQ : Q.trace=1) (htrR : R.trace=1) :
    halfCommutatorMass Q R = ((n:ℝ)-1)/(2*(n:ℝ)^3) := by
  unfold halfCommutatorMass
  dsimp only
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.trace_smul,
    commutator_gram_trace Q R _ hQh hRh hQ hR hQR hRQ htrQ htrR]
  simp
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp
  simp [pow_two,Complex.mul_re]
  ring

/-- The literal conjugate-pair Hilbert-Schmidt inner product of a Hermitian
and a skew-Hermitian matrix vanishes: the two complex traces cancel. -/
theorem conjugate_pair_inner_zero {ι : Type} [Fintype ι]
    (H S : Matrix ι ι ℂ) (hH : H.IsHermitian) (hS : Sᴴ=-S) :
    (Hᴴ*S).trace + star (Hᴴ*S).trace = 0 := by
  have h : star (Hᴴ*S).trace = -(Hᴴ*S).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hS,
      Matrix.conjTranspose_conjTranspose, neg_mul, Matrix.trace_neg, hH.eq,
      Matrix.trace_mul_comm S H]
  rw [h,add_neg_cancel]

/-- Actual doubled graph-projection matrix, with real attenuation t and
cross coefficient s satisfying s²=t(1-t). Both summands retain the same
orthogonal matrix projection K. -/
def graphProjection {ι : Type} (K : Matrix ι ι ℂ) (t s : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks (t • K) (s • K) (s • K) ((1-t) • K)

theorem graphProjection_hermitian {ι : Type} (K : Matrix ι ι ℂ)
    (t s : ℝ) (hK : K.IsHermitian) :
    (graphProjection K t s).IsHermitian := by
  unfold Matrix.IsHermitian graphProjection
  rw [Matrix.fromBlocks_conjTranspose]
  simp [Matrix.conjTranspose_smul,hK.eq]

theorem graphProjection_idempotent {ι : Type} [Fintype ι]
    (K : Matrix ι ι ℂ) (t s : ℝ) (hK : K*K=K)
    (hs : s*s=t*(1-t)) :
    graphProjection K t s * graphProjection K t s = graphProjection K t s := by
  unfold graphProjection
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hK,← add_smul]
  have h₁ : t*t+s*s=t := by rw [hs]; ring
  have h₂ : t*s+s*(1-t)=s := by ring
  have h₃ : s*t+(1-t)*s=s := by ring
  have h₄ : s*s+(1-t)*(1-t)=1-t := by rw [hs]; ring
  rw [h₁,h₂,h₃,h₄]

/-- The top-copy compression of the graph projection's actual Gram matrix. -/
theorem graphProjection_gram_compression {ι : Type} [Fintype ι]
    (K : Matrix ι ι ℂ) (t s : ℝ)
    (hKh : K.IsHermitian) (hK : K*K=K) (hs : s*s=t*(1-t)) :
    ((graphProjection K t s)ᴴ * graphProjection K t s).toBlocks₁₁=t • K := by
  rw [(graphProjection_hermitian K t s hKh).eq,
    graphProjection_idempotent K t s hK hs]
  simp [graphProjection]

/-- For every actual matrix of vectors in the first-copy supported
subspace, the compression of their Gram is exactly multiplied by t. -/
theorem graphProjection_supported_gram {ι κ : Type} [Fintype ι]
    (K : Matrix ι ι ℂ) (V : Matrix ι κ ℂ) (t s : ℝ)
    (hKh : K.IsHermitian) (hK : K*K=K) (hs : s*s=t*(1-t)) (hV : K*V=V) :
    Vᴴ * ((graphProjection K t s)ᴴ * graphProjection K t s).toBlocks₁₁ * V =
      t • (Vᴴ*V) := by
  rw [graphProjection_gram_compression K t s hKh hK hs, Matrix.mul_smul,
    Matrix.smul_mul]
  have he : (Vᴴ*K)*V = Vᴴ*V := by rw [Matrix.mul_assoc,hV]
  rw [he]

/-- The exact attenuation factor 2/n turns the MUM half-commutator mass
into the imaginary-square constant of the reference selected triple. -/
theorem attenuated_mum_mass {n : ℕ} (hn : 0<n)
    (Q R : Matrix (Fin n) (Fin n) ℂ)
    (hQh : Q.IsHermitian) (hRh : R.IsHermitian)
    (hQ : Q*Q=Q) (hR : R*R=R)
    (hQR : Q*R*Q=(1/(n:ℝ)) • Q) (hRQ : R*Q*R=(1/(n:ℝ)) • R)
    (htrQ : Q.trace=1) (htrR : R.trace=1) :
    (2/(n:ℝ))*halfCommutatorMass Q R = ((n:ℝ)-1)/(n:ℝ)^4 := by
  rw [halfCommutatorMass_mum hn Q R hQh hRh hQ hR hQR hRQ htrQ htrR]
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp

/-- The actual graph coefficient chosen for an n-outcome local witness. -/
def outcomeGraphProjection {ι : Type} (K : Matrix ι ι ℂ) (n : ℕ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  let t : ℝ := 2/n
  graphProjection K t (Real.sqrt (t*(1-t)))

theorem outcomeGraphProjection_exact {ι : Type} [Fintype ι]
    (K : Matrix ι ι ℂ) (n : ℕ) (hn : 2≤n)
    (hKh : K.IsHermitian) (hK : K*K=K) :
    (outcomeGraphProjection K n).IsHermitian ∧
    outcomeGraphProjection K n * outcomeGraphProjection K n = outcomeGraphProjection K n ∧
    ((outcomeGraphProjection K n)ᴴ * outcomeGraphProjection K n).toBlocks₁₁ =
      (2/(n:ℝ)) • K := by
  let t : ℝ := 2/n
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0<(n:ℝ) := by linarith
  have ht : 0≤t := by dsimp [t]; positivity
  have ht1 : t≤1 := by dsimp [t]; exact (div_le_one hp).2 hnR
  have hs : Real.sqrt (t*(1-t))*Real.sqrt (t*(1-t))=t*(1-t) := by
    rw [←pow_two,Real.sq_sqrt (mul_nonneg ht (sub_nonneg.mpr ht1))]
  exact ⟨graphProjection_hermitian K _ _ hKh,
    graphProjection_idempotent K _ _ hK hs,
    graphProjection_gram_compression K _ _ hKh hK hs⟩

/-- The real and imaginary coordinates of the selected reference
rank-one triple's oriented cyclic overlap. -/
def referenceBargmann (n : ℕ) : ℂ :=
  ⟨1/(n:ℝ)^2, Real.sqrt ((n:ℝ)-1)/(n:ℝ)^2⟩

theorem referenceBargmann_im_sq {n : ℕ} (hn : 0<n) :
    (referenceBargmann n).im^2 = ((n:ℝ)-1)/(n:ℝ)^4 := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp [referenceBargmann,div_pow,Real.sq_sqrt (sub_nonneg.mpr hnR)]
  ring

/-- The actual normalized pair commutator mass, after graph attenuation,
matches the imaginary-square of the literal reference cyclic overlap. -/
theorem attenuated_mum_matches_reference {n : ℕ} (hn : 0<n)
    (Q R : Matrix (Fin n) (Fin n) ℂ)
    (hQh : Q.IsHermitian) (hRh : R.IsHermitian)
    (hQ : Q*Q=Q) (hR : R*R=R)
    (hQR : Q*R*Q=(1/(n:ℝ)) • Q) (hRQ : R*Q*R=(1/(n:ℝ)) • R)
    (htrQ : Q.trace=1) (htrR : R.trace=1) :
    (2/(n:ℝ))*halfCommutatorMass Q R = (referenceBargmann n).im^2 := by
  rw [referenceBargmann_im_sq hn]
  exact attenuated_mum_mass hn Q R hQh hRh hQ hR hQR hRQ htrQ htrR

end D5.S3.Quantum.Measurement.HigherUnbiased.LocalMarginalGeometry
