/- GID: D5/S3/Quantum/Recovery/TwirledThreshold/RotatedPetzChannel
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/TwirledThreshold/RotatedPetzChannel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Completed rotated Petz channels have exact fidelity, cosine sum, and Petz dominance. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.Recovery.CanonicalEntanglementFidelity
import D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower

/-!
# Support-completed rotated Petz channels and Bohr-frequency cosine expansion

For any finite Kraus noise family and any possibly singular input density state,
completing the supported rotated Petz Kraus operators on the kernel of the
output state yields an actual finite-dimensional quantum channel. Its
canonical entanglement fidelity receives zero contribution from the completion
term and expands as a finite nonnegative cosine sum over modular Bohr
frequencies, proving universal ordinary-Petz dominance `f_t ≤ f_0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Foundation.FiniteKrausChannel
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Recovery.SpectralTransposeRecovery
open D5.S3.Quantum.Recovery.ReferencePetzChannel
open D5.S3.Quantum.Recovery.CanonicalEntanglementFidelity
open D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower

open private scalarPosPower_of_pos scalarPosPower_of_nonpos scalarPosPower_star
  mulVec_vecMulVec posFunc posPower_mul posPower_conjTranspose posPower_zero posPower_one
  posPower_half posPower_neg_half
  from D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower

namespace D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel

variable {d n s : Type*} [Fintype d] [DecidableEq d]
  [Fintype n] [DecidableEq n] [Fintype s]

/-- Complex rotation exponent `α(t) = (1 + i t) / 2`. -/
def rotExp (t : ℝ) : ℂ := ((1 : ℂ) + (t : ℂ) * Complex.I) / 2

private lemma star_rotExp (t : ℝ) : star (rotExp t) = ((1 : ℂ) - (t : ℂ) * Complex.I) / 2 := by
  unfold rotExp
  simp [sub_eq_add_neg]

private lemma rotExp_add_star (t : ℝ) : rotExp t + star (rotExp t) = 1 := by
  rw [star_rotExp, rotExp]; ring

private lemma one_sub_rotExp (t : ℝ) : 1 - rotExp t = star (rotExp t) := by
  rw [star_rotExp, rotExp]; ring

private lemma rotExp_zero : rotExp 0 = ((1 / 2 : ℝ) : ℂ) := by
  simp [rotExp]

/-- Output density matrix `τ = ∑_a K_a R K_aᴴ`. -/
def channelOutput (K : s → Matrix n d ℂ) (R : Matrix d d ℂ) : Matrix n n ℂ :=
  ∑ a : s, K a * R * (K a)ᴴ

omit [DecidableEq d] [Fintype n] [DecidableEq n] in
private lemma channelOutput_posSemidef [Finite n] (K : s → Matrix n d ℂ) {R : Matrix d d ℂ}
    (hR : R.PosSemidef) : (channelOutput K R).PosSemidef := by
  classical
  have hS : (cfc Real.sqrt R)ᴴ = cfc Real.sqrt R :=
    (cfc_predicate Real.sqrt R : IsSelfAdjoint (cfc Real.sqrt R)).star_eq
  have hSS : cfc Real.sqrt R * cfc Real.sqrt R = R := by
    rw [← posPower_half R hR, posPower_mul, show ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 by
      push_cast; ring, posPower_one]
  have heq : channelOutput K R =
      ∑ a : s, (K a * cfc Real.sqrt R) * (K a * cfc Real.sqrt R)ᴴ := by
    unfold channelOutput
    apply Finset.sum_congr rfl; intro a _
    calc
      K a * R * (K a)ᴴ = K a * (cfc Real.sqrt R * cfc Real.sqrt R) * (K a)ᴴ := by rw [hSS]
      _ = (K a * cfc Real.sqrt R) * (K a * cfc Real.sqrt R)ᴴ := by
        rw [Matrix.conjTranspose_mul, hS]; simp only [Matrix.mul_assoc]
  rw [heq]
  exact Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_self_mul_conjTranspose _

/-- Supported Kraus operators of the rotated Petz map: `R^(α(t)) K_aᴴ τ^(-α(t))`. -/
def rotatedPetzKraus (K : s → Matrix n d ℂ) (R : Matrix d d ℂ) (hR : R.PosSemidef)
    (t : ℝ) (a : s) : Matrix d n ℂ :=
  posPower R hR (rotExp t) * (K a)ᴴ *
    posPower (channelOutput K R) (channelOutput_posSemidef K hR) (-rotExp t)

/-- At rotation `t = 0`, the supported rotated Petz Kraus operator equals the
ordinary Petz Kraus operator `√R K_aᴴ W_τ` from `ReferencePetzChannel`. -/
theorem rotatedPetzKraus_zero (K : s → Matrix n d ℂ) (R : Matrix d d ℂ) (hR : R.PosSemidef)
    (a : s) :
    rotatedPetzKraus K R hR 0 a =
      cfc Real.sqrt R * (K a)ᴴ * spectralInverseSqrt (channelOutput K R) := by
  unfold rotatedPetzKraus
  rw [rotExp_zero, posPower_half, posPower_neg_half]

private lemma rotatedPetzKraus_gram (K : s → Matrix n d ℂ) (R : Matrix d d ℂ) (hR : R.PosSemidef)
    (t : ℝ) :
    (∑ a : s, (rotatedPetzKraus K R hR t a)ᴴ * rotatedPetzKraus K R hR t a) =
      spectralSupport (channelOutput K R) := by
  let τ := channelOutput K R
  let hτ := channelOutput_posSemidef K hR
  calc
    (∑ a : s, (rotatedPetzKraus K R hR t a)ᴴ * rotatedPetzKraus K R hR t a)
      = posPower τ hτ (-star (rotExp t)) *
          (∑ a : s, K a * (posPower R hR (star (rotExp t)) * posPower R hR (rotExp t)) * (K a)ᴴ) *
          posPower τ hτ (-rotExp t) := by
        simp only [rotatedPetzKraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          posPower_conjTranspose, star_neg, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        rfl
    _ = posPower τ hτ (-star (rotExp t)) * τ * posPower τ hτ (-rotExp t) := by
        rw [posPower_mul, add_comm, rotExp_add_star, posPower_one]; rfl
    _ = spectralSupport τ := by
        have hτ1 : posPower τ hτ (-star (rotExp t)) * τ * posPower τ hτ (-rotExp t) =
            posPower τ hτ (-star (rotExp t)) * posPower τ hτ 1 * posPower τ hτ (-rotExp t) := by
          rw [posPower_one]
        rw [hτ1, posPower_mul, posPower_mul]
        have h0 : -star (rotExp t) + 1 + -rotExp t = 0 := by
          linear_combination -(rotExp_add_star t)
        rw [h0, posPower_zero]

/-- Support-completed rotated Petz recovery channel (an actual finite-dimensional CPTP map). -/
theorem exists_rotatedPetzChannel (K : s → Matrix n d ℂ)
    (σ : DensityState d) (t : ℝ) :
    let R := CStarMatrix.ofMatrix.symm σ.1
    let hR := density_posSemidef σ
    let τ := channelOutput K R
    let P := spectralSupport τ
    ∃ recovery : QuantumChannel n d, ∀ X : Matrix n n ℂ,
      CStarMatrix.ofMatrix.symm
        (recovery.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) =
        (∑ a : s, rotatedPetzKraus K R hR t a * X * (rotatedPetzKraus K R hR t a)ᴴ) +
          Matrix.trace ((1 - P) * X) • R := by
  dsimp only
  let R := CStarMatrix.ofMatrix.symm σ.1
  let hR := density_posSemidef σ
  let S := cfc Real.sqrt R
  let τ := channelOutput K R
  let P := spectralSupport τ
  have hSadj : Sᴴ = S :=
    (cfc_predicate Real.sqrt R : IsSelfAdjoint S).star_eq
  have hSsq : S * S = R := by
    dsimp only [S]
    rw [← posPower_half R hR, posPower_mul,
      show ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring, posPower_one]
  have hSS : S * Sᴴ = R := by rw [hSadj, hSsq]
  have hS_tr : Matrix.trace (S * Sᴴ) = 1 := by rw [hSS]; exact σ.2.2
  have hPdata := spectral_decoder_normalization (fun a => K a * S)
  have hEout : (∑ a : s, (K a * S) * (K a * S)ᴴ) = τ := by
    unfold τ channelOutput
    apply Finset.sum_congr rfl; intro a _
    calc
      (K a * S) * (K a * S)ᴴ = K a * (S * S) * (K a)ᴴ := by
        rw [Matrix.conjTranspose_mul, hSadj]; simp only [Matrix.mul_assoc]
      _ = K a * R * (K a)ᴴ := by rw [hSsq]
  rw [hEout] at hPdata
  obtain ⟨_, hPadj, hPP, _⟩ := hPdata
  obtain ⟨recovery, hr⟩ := complete_quantum_channel_with_reference
    (rotatedPetzKraus K R hR t) P S hPadj hPP (rotatedPetzKraus_gram K R hR t) hS_tr
  refine ⟨recovery, fun X => ?_⟩
  simpa only [hSS] using hr X

/-- Actual entanglement fidelity of any Kraus-represented channel on `Matrix d d ℂ`. -/
theorem fidelity_eq_sum_normSq_trace {ι : Type*} [Fintype ι]
    (R : Matrix d d ℂ) (hR : R.PosSemidef)
    (ch : QuantumChannel d d) (M : ι → Matrix d d ℂ)
    (hch : ∀ X : Matrix d d ℂ,
      CStarMatrix.ofMatrix.symm (ch.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) =
        ∑ a : ι, M a * X * (M a)ᴴ) :
    CanonicalEntanglementFidelity.fidelity R ch =
      ∑ a : ι, Complex.normSq (Matrix.trace (R * M a)) := by
  let S := cfc Real.sqrt R
  have hSadj : Sᴴ = S := (cfc_predicate Real.sqrt R : IsSelfAdjoint S).star_eq
  have hSS : S * S = R := by
    dsimp only [S]
    rw [← posPower_half R hR, posPower_mul,
      show ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring, posPower_one]
  have hext : referenceExtension ch (CanonicalEntanglementFidelity.pure R) =
      ∑ a : ι, vecMulVec (fun p : d × d => (M a * S) p.2 p.1)
        (star (fun p : d × d => (M a * S) p.2 p.1)) := by
    ext ⟨r1, i1⟩ ⟨r2, i2⟩
    dsimp only [referenceExtension]
    rw [hch (fun i j => CanonicalEntanglementFidelity.pure R (r1, i) (r2, j))]
    simp only [CanonicalEntanglementFidelity.pure, vector, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, S]
    apply Finset.sum_congr rfl; intro a _
    calc
      (∑ k : d, (∑ j : d, M a i1 j * (cfc Real.sqrt R j r1 * star (cfc Real.sqrt R k r2))) *
          star (M a i2 k))
        = (∑ j : d, M a i1 j * cfc Real.sqrt R j r1) *
            (∑ k : d, star (M a i2 k) * star (cfc Real.sqrt R k r2)) := by
          rw [Finset.sum_mul]
          conv_rhs => arg 2; ext j; rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _; ring
      _ = (∑ j : d, M a i1 j * cfc Real.sqrt R j r1) *
            star (∑ k : d, M a i2 k * cfc Real.sqrt R k r2) := by
          simp only [star_sum, star_mul']
  have hover (a : ι) :
      star (vector R) ⬝ᵥ (fun p : d × d => (M a * S) p.2 p.1) =
        Matrix.trace (R * M a) := by
    calc
      star (vector R) ⬝ᵥ (fun p : d × d => (M a * S) p.2 p.1)
        = ∑ r : d, ∑ i : d, star (S i r) * (M a * S) i r := by
          simp [dotProduct, vector, Pi.star_apply, Fintype.sum_prod_type, S]
      _ = Matrix.trace (Sᴴ * (M a * S)) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = Matrix.trace (R * M a) := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Sᴴ * M a) S, ← Matrix.mul_assoc,
            hSadj, hSS]
  unfold CanonicalEntanglementFidelity.fidelity
  rw [hext, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [mulVec_vecMulVec, dotProduct_smul, smul_eq_mul]
  have hc : star (fun p : d × d => (M a * S) p.2 p.1) ⬝ᵥ vector R =
      star (star (vector R) ⬝ᵥ (fun p : d × d => (M a * S) p.2 p.1)) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    apply Finset.sum_congr rfl; intro p _; ring
  rw [hc, hover a, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

/-- Exact actual entanglement fidelity of the support-completed rotated Petz decoder:
the completion term on `(1 - P)` contributes identically zero. -/
theorem rotatedPetz_fidelity_eq_sum (K : s → Matrix n d ℂ)
    (σ : DensityState d) (t : ℝ)
    (noise : QuantumChannel d n)
    (hnoise : ∀ X : Matrix d d ℂ,
      CStarMatrix.ofMatrix.symm (noise.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) =
        ∑ b : s, K b * X * (K b)ᴴ)
    (rec : QuantumChannel n d)
    (hrec : ∀ Y : Matrix n n ℂ,
      let R := CStarMatrix.ofMatrix.symm σ.1
      let hR := density_posSemidef σ
      CStarMatrix.ofMatrix.symm (rec.toCompletelyPositiveMap (CStarMatrix.ofMatrix Y)) =
        (∑ a : s, rotatedPetzKraus K R hR t a * Y * (rotatedPetzKraus K R hR t a)ᴴ) +
          Matrix.trace ((1 - spectralSupport (channelOutput K R)) * Y) • R) :
    let R := CStarMatrix.ofMatrix.symm σ.1
    let hR := density_posSemidef σ
    let τ := channelOutput K R
    let hτ := channelOutput_posSemidef K hR
    CanonicalEntanglementFidelity.fidelity R (rec.comp noise) =
      ∑ a : s, ∑ b : s, Complex.normSq
        (Matrix.trace
          (posPower R hR (1 + rotExp t) * (K a)ᴴ * posPower τ hτ (-rotExp t) * K b)) := by
  dsimp only
  let R := CStarMatrix.ofMatrix.symm σ.1
  let hR := density_posSemidef σ
  let S := cfc Real.sqrt R
  let τ := channelOutput K R
  let hτ := channelOutput_posSemidef K hR
  let P := spectralSupport τ
  have hSadj : Sᴴ = S := (cfc_predicate Real.sqrt R : IsSelfAdjoint S).star_eq
  have hSS : S * S = R := by
    dsimp only [S]
    rw [← posPower_half R hR, posPower_mul,
      show ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring, posPower_one]
  have hEout : (∑ b : s, (K b * S) * (K b * S)ᴴ) = τ := by
    unfold τ channelOutput
    apply Finset.sum_congr rfl; intro b _
    calc
      (K b * S) * (K b * S)ᴴ = K b * (S * S) * (K b)ᴴ := by
        rw [Matrix.conjTranspose_mul, hSadj]; simp only [Matrix.mul_assoc]
      _ = K b * R * (K b)ᴴ := by rw [hSS]
  have hPK (b : s) : (1 - P) * (K b * S) = 0 := by
    have h1 := spectral_support_on_kraus (fun b => K b * S) b
    rw [hEout] at h1
    rw [Matrix.sub_mul, Matrix.one_mul, h1, sub_self]
  let M : (s × s) ⊕ ((d × n) × s) → Matrix d d ℂ := Sum.elim
    (fun ab => rotatedPetzKraus K R hR t ab.1 * K ab.2)
    (fun ijb => densityResetKraus S (1 - P) ijb.1 * K ijb.2)
  have hcomp (X : Matrix d d ℂ) :
      CStarMatrix.ofMatrix.symm
        ((rec.comp noise).toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) =
        ∑ idx, M idx * X * (M idx)ᴴ := by
    have h1 : noise.toCompletelyPositiveMap (CStarMatrix.ofMatrix X) =
        CStarMatrix.ofMatrix (∑ b : s, K b * X * (K b)ᴴ) :=
      congrArg CStarMatrix.ofMatrix (hnoise X)
    change CStarMatrix.ofMatrix.symm
      (rec.toCompletelyPositiveMap (noise.toCompletelyPositiveMap (CStarMatrix.ofMatrix X))) = _
    rw [h1, hrec]
    simp only [M, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    congr 1
    · simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rfl
    · have hPadj : Pᴴ = P := (cfc_predicate _ τ : IsSelfAdjoint P).star_eq
      have hPdata := spectral_decoder_normalization (fun b => K b * S)
      rw [hEout] at hPdata
      obtain ⟨_, _, hPP, _⟩ := hPdata
      have hcompP : (1 - P)ᴴ * (1 - P) = 1 - P := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPadj,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        rw [hPP]; abel
      have hreset (Y : Matrix n n ℂ) :
          (∑ ij : d × n, densityResetKraus S (1 - P) ij * Y *
            (densityResetKraus S (1 - P) ij)ᴴ) =
            Matrix.trace ((1 - P) * Y) • R := by
        have hrow (i : d) :
            (∑ j : n, S * KrausCompletion.rowReset i (1 - P) j * Y *
              ((KrausCompletion.rowReset i (1 - P) j)ᴴ * Sᴴ)) =
              S * (Matrix.trace ((1 - P) * Y * (1 - P)ᴴ) • Matrix.single i i 1) * Sᴴ := by
          rw [← KrausCompletion.row_reset_action i (1 - P) Y]
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        simp only [densityResetKraus, Fintype.sum_prod_type, Matrix.conjTranspose_mul]
        simp_rw [hrow]
        simp only [Matrix.mul_smul, Matrix.smul_mul]
        rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one,
          Matrix.mul_one, hSadj, hSS, Matrix.trace_mul_comm ((1 - P) * Y) (1 - P)ᴴ,
          ← Matrix.mul_assoc, hcompP]
      rw [← hreset (∑ b : s, K b * X * (K b)ᴴ)]
      simp only [Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [fidelity_eq_sum_normSq_trace R hR (rec.comp noise) M hcomp]
  simp only [M, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
  have hzero : (∑ i : d, ∑ j : n, ∑ b : s,
      Complex.normSq (Matrix.trace (R * (densityResetKraus S (1 - P) (i, j) * K b)))) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    apply Finset.sum_eq_zero; intro b _
    have htr : Matrix.trace (R * (densityResetKraus S (1 - P) (i, j) * K b)) = 0 := by
      calc
        Matrix.trace (R * (densityResetKraus S (1 - P) (i, j) * K b))
          = Matrix.trace (S * (S * (densityResetKraus S (1 - P) (i, j) * K b))) := by
            rw [← hSS, Matrix.mul_assoc]
        _ = Matrix.trace (S * (densityResetKraus S (1 - P) (i, j) * K b) * S) :=
            Matrix.trace_mul_comm S _
        _ = Matrix.trace (S * S * KrausCompletion.rowReset i (1 - P) j * (K b * S)) := by
            simp only [densityResetKraus, Matrix.mul_assoc]
        _ = 0 := by
            have hrow_zero : KrausCompletion.rowReset i (1 - P) j * (K b * S) = 0 := by
              unfold KrausCompletion.rowReset
              rw [Matrix.mul_assoc, hPK b, Matrix.mul_zero]
            rw [Matrix.mul_assoc (S * S), hrow_zero, Matrix.mul_zero, Matrix.trace_zero]
    rw [htr, map_zero]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  congr 1
  simp only [rotatedPetzKraus, ← Matrix.mul_assoc]
  have hR1 : R * posPower R hR (rotExp t) = posPower R hR (1 + rotExp t) := by
    rw [← posPower_mul, posPower_one]
  rw [hR1]

/-- Modular Bohr-frequency Bochner cosine expansion of the rotated Petz fidelity. -/
theorem rotatedPetz_fidelity_eq_cosine_sum (K : s → Matrix n d ℂ)
    (σ : DensityState d) (t : ℝ) :
    let R := CStarMatrix.ofMatrix.symm σ.1
    let hR := density_posSemidef σ
    let τ := channelOutput K R
    let hτ := channelOutput_posSemidef K hR
    let ft := ∑ a : s, ∑ b : s, Complex.normSq
      (Matrix.trace (posPower R hR (1 + rotExp t) * (K a)ᴴ * posPower τ hτ (-rotExp t) * K b))
    ft = ∑ i : {i : d // 0 < hR.1.eigenvalues i},
         ∑ j : {j : d // 0 < hR.1.eigenvalues j},
         ∑ μ : {μ : n // 0 < hτ.1.eigenvalues μ},
         ∑ ν : {ν : n // 0 < hτ.1.eigenvalues ν},
           ((hR.1.eigenvalues i.1) ^ (3 / 2 : ℝ) * (hτ.1.eigenvalues μ.1) ^ (-(1 / 2 : ℝ)) *
            (hR.1.eigenvalues j.1) ^ (3 / 2 : ℝ) * (hτ.1.eigenvalues ν.1) ^ (-(1 / 2 : ℝ)) *
            Complex.normSq (∑ b : s,
              (star (fun x => hτ.1.eigenvectorBasis μ.1 x) ⬝ᵥ
                (K b *ᵥ (fun x => hR.1.eigenvectorBasis i.1 x))) *
              star (star (fun x => hτ.1.eigenvectorBasis ν.1 x) ⬝ᵥ
                (K b *ᵥ (fun x => hR.1.eigenvectorBasis j.1 x))))) *
           Real.cos (t * ((Real.log (hR.1.eigenvalues i.1) - Real.log (hR.1.eigenvalues j.1) +
             Real.log (hτ.1.eigenvalues ν.1) - Real.log (hτ.1.eigenvalues μ.1)) / 2)) := by
  dsimp only
  let R := CStarMatrix.ofMatrix.symm σ.1
  let hR := density_posSemidef σ
  let τ := channelOutput K R
  let hτ := channelOutput_posSemidef K hR
  let Id := {i : d // 0 < hR.1.eigenvalues i}
  let In := {μ : n // 0 < hτ.1.eigenvalues μ}
  let eR : Id → d → ℂ := fun i x => hR.1.eigenvectorBasis i.1 x
  let eτ : In → n → ℂ := fun μ x => hτ.1.eigenvectorBasis μ.1 x
  let amp : s → In → Id → ℂ := fun b μ i => star (eτ μ) ⬝ᵥ (K b *ᵥ eR i)
  have htr_exp (a b : s) :
      Matrix.trace (posPower R hR (1 + rotExp t) * (K a)ᴴ * posPower τ hτ (-rotExp t) * K b) =
        ∑ i : Id, ∑ μ : In,
          scalarPosPower (1 + rotExp t) (hR.1.eigenvalues i.1) *
          scalarPosPower (-rotExp t) (hτ.1.eigenvalues μ.1) *
          star (amp a μ i) * amp b μ i := by
    have hRsum : posPower R hR (1 + rotExp t) =
        ∑ i : Id, scalarPosPower (1 + rotExp t) (hR.1.eigenvalues i.1) •
          vecMulVec (eR i) (star (eR i)) := by
      unfold posPower posFunc; ext x y; rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, eR,
        hR.1.eigenvectorUnitary_apply]
      have hsp := Fintype.sum_subtype_add_sum_subtype (fun i : d => 0 < hR.1.eigenvalues i)
        (fun i => hR.1.eigenvectorBasis i x * scalarPosPower (1 + rotExp t) (hR.1.eigenvalues i) *
          star (hR.1.eigenvectorBasis i y))
      rw [← hsp]
      have hz : (∑ i : {i : d // ¬ 0 < hR.1.eigenvalues i},
          hR.1.eigenvectorBasis i.1 x * scalarPosPower (1 + rotExp t) (hR.1.eigenvalues i.1) *
            star (hR.1.eigenvectorBasis i.1 y)) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rw [scalarPosPower_of_nonpos (le_of_not_gt i.2), mul_zero, zero_mul]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl; intro i _; ring
    have hτsum : posPower τ hτ (-rotExp t) =
        ∑ μ : In, scalarPosPower (-rotExp t) (hτ.1.eigenvalues μ.1) •
          vecMulVec (eτ μ) (star (eτ μ)) := by
      unfold posPower posFunc; ext x y; rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, eτ,
        hτ.1.eigenvectorUnitary_apply]
      have hsp := Fintype.sum_subtype_add_sum_subtype (fun μ : n => 0 < hτ.1.eigenvalues μ)
        (fun μ => hτ.1.eigenvectorBasis μ x * scalarPosPower (-rotExp t) (hτ.1.eigenvalues μ) *
          star (hτ.1.eigenvectorBasis μ y))
      rw [← hsp]
      have hz : (∑ μ : {μ : n // ¬ 0 < hτ.1.eigenvalues μ},
          hτ.1.eigenvectorBasis μ.1 x * scalarPosPower (-rotExp t) (hτ.1.eigenvalues μ.1) *
            star (hτ.1.eigenvectorBasis μ.1 y)) = 0 := by
        apply Finset.sum_eq_zero; intro μ _
        rw [scalarPosPower_of_nonpos (le_of_not_gt μ.2), mul_zero, zero_mul]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl; intro μ _; ring
    rw [hRsum, hτsum]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro μ _
    have hrank : Matrix.trace (vecMulVec (eR i) (star (eR i)) * (K a)ᴴ *
        vecMulVec (eτ μ) (star (eτ μ)) * K b) = star (amp a μ i) * amp b μ i := by
      have h1 : vecMulVec (eR i) (star (eR i)) * (K a)ᴴ *
          vecMulVec (eτ μ) (star (eτ μ)) * K b =
          (star (eR i) ⬝ᵥ ((K a)ᴴ *ᵥ eτ μ)) •
            vecMulVec (eR i) (star (eτ μ) ᵥ* K b) := by
        ext x y
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec, Matrix.vecMul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro w _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        apply Finset.sum_congr rfl; intro u _; ring
      rw [h1, Matrix.trace_smul, smul_eq_mul]
      have htr2 : Matrix.trace (vecMulVec (eR i) (star (eτ μ) ᵥ* K b)) = amp b μ i := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
          Matrix.vecMul, dotProduct, amp, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro x _; ring
      have hst : star (eR i) ⬝ᵥ ((K a)ᴴ *ᵥ eτ μ) = star (amp a μ i) := by
        simp only [amp, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          Finset.mul_sum, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro x _; ring
      rw [htr2, hst]
    rw [hrank]; ring
  have hcomplex :
      (∑ a : s, ∑ b : s, Complex.normSq
        (Matrix.trace (posPower R hR (1 + rotExp t) * (K a)ᴴ * posPower τ hτ (-rotExp t) * K b))) =
      (∑ i : Id, ∑ j : Id, ∑ μ : In, ∑ ν : In,
        (scalarPosPower (1 + rotExp t) (hR.1.eigenvalues i.1) *
         scalarPosPower (-rotExp t) (hτ.1.eigenvalues μ.1) *
         star (scalarPosPower (1 + rotExp t) (hR.1.eigenvalues j.1)) *
         star (scalarPosPower (-rotExp t) (hτ.1.eigenvalues ν.1)) *
         (Complex.normSq (∑ b : s, amp b μ i * star (amp b ν j)) : ℂ))).re := by
    have hnormSq_re (z : ℂ) : Complex.normSq z = (z * star z).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hL :
        (∑ a : s, ∑ b : s, Complex.normSq
          (Matrix.trace (posPower R hR (1 + rotExp t) * (K a)ᴴ *
            posPower τ hτ (-rotExp t) * K b))) =
        (∑ a : s, ∑ b : s,
          Matrix.trace (posPower R hR (1 + rotExp t) * (K a)ᴴ *
            posPower τ hτ (-rotExp t) * K b) *
          star (Matrix.trace (posPower R hR (1 + rotExp t) * (K a)ᴴ *
            posPower τ hτ (-rotExp t) * K b))).re := by
      simp_rw [hnormSq_re, Complex.re_sum]
    rw [hL]
    congr 1; simp_rw [htr_exp]
    trans (∑ a : s, ∑ b : s, ∑ i : Id, ∑ j : Id, ∑ μ : In, ∑ ν : In,
      scalarPosPower (1 + rotExp t) (hR.1.eigenvalues i.1) *
      scalarPosPower (-rotExp t) (hτ.1.eigenvalues μ.1) *
      star (scalarPosPower (1 + rotExp t) (hR.1.eigenvalues j.1)) *
      star (scalarPosPower (-rotExp t) (hτ.1.eigenvalues ν.1)) *
      (star (amp a μ i) * amp a ν j) * (amp b μ i * star (amp b ν j)))
    · apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul]
      simp only [star_sum, star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro μ _
      apply Finset.sum_congr rfl; intro ν _; ring
    · have hprod :
          (∑ ab : s × s, ∑ ijμν : (Id × Id) × (In × In),
            scalarPosPower (1 + rotExp t) (hR.1.eigenvalues ijμν.1.1.1) *
            scalarPosPower (-rotExp t) (hτ.1.eigenvalues ijμν.2.1.1) *
            star (scalarPosPower (1 + rotExp t) (hR.1.eigenvalues ijμν.1.2.1)) *
            star (scalarPosPower (-rotExp t) (hτ.1.eigenvalues ijμν.2.2.1)) *
            (star (amp ab.1 ijμν.2.1 ijμν.1.1) * amp ab.1 ijμν.2.2 ijμν.1.2) *
            (amp ab.2 ijμν.2.1 ijμν.1.1 * star (amp ab.2 ijμν.2.2 ijμν.1.2))) =
          ∑ ijμν : (Id × Id) × (In × In), ∑ ab : s × s,
            scalarPosPower (1 + rotExp t) (hR.1.eigenvalues ijμν.1.1.1) *
            scalarPosPower (-rotExp t) (hτ.1.eigenvalues ijμν.2.1.1) *
            star (scalarPosPower (1 + rotExp t) (hR.1.eigenvalues ijμν.1.2.1)) *
            star (scalarPosPower (-rotExp t) (hτ.1.eigenvalues ijμν.2.2.1)) *
            (star (amp ab.1 ijμν.2.1 ijμν.1.1) * amp ab.1 ijμν.2.2 ijμν.1.2) *
            (amp ab.2 ijμν.2.1 ijμν.1.1 * star (amp ab.2 ijμν.2.2 ijμν.1.2)) :=
        Finset.sum_comm
      simp only [Fintype.sum_prod_type] at hprod
      rw [hprod]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro μ _
      apply Finset.sum_congr rfl; intro ν _
      rw [← Complex.mul_conj, ← Complex.star_def, star_sum,
        mul_comm (∑ b : s, amp b μ i * star (amp b ν j)), Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      simp only [star_mul', star_star]; ring
  rw [hcomplex]; simp only [Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro μ _
  apply Finset.sum_congr rfl; intro ν _
  have hpow :
      scalarPosPower (1 + rotExp t) (hR.1.eigenvalues i.1) *
      scalarPosPower (-rotExp t) (hτ.1.eigenvalues μ.1) *
      star (scalarPosPower (1 + rotExp t) (hR.1.eigenvalues j.1)) *
      star (scalarPosPower (-rotExp t) (hτ.1.eigenvalues ν.1)) =
      (((hR.1.eigenvalues i.1) ^ (3 / 2 : ℝ) * (hτ.1.eigenvalues μ.1) ^ (-(1 / 2 : ℝ)) *
        (hR.1.eigenvalues j.1) ^ (3 / 2 : ℝ) * (hτ.1.eigenvalues ν.1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (((t * ((Real.log (hR.1.eigenvalues i.1) - Real.log (hR.1.eigenvalues j.1) +
        Real.log (hτ.1.eigenvalues ν.1) - Real.log (hτ.1.eigenvalues μ.1)) / 2) : ℝ) : ℂ) *
        Complex.I) := by
    rw [scalarPosPower_of_pos i.2, scalarPosPower_of_pos μ.2,
      scalarPosPower_star, scalarPosPower_star,
      scalarPosPower_of_pos j.2, scalarPosPower_of_pos ν.2,
      Real.rpow_def_of_pos i.2, Real.rpow_def_of_pos μ.2,
      Real.rpow_def_of_pos j.2, Real.rpow_def_of_pos ν.2]
    push_cast
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [star_add, star_one, star_neg]
    rw [star_rotExp, rotExp]
    push_cast; ring
  rw [hpow, mul_assoc, mul_comm (Complex.exp _), ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Universal ordinary-Petz dominance: `f_t ≤ f_0` for every rotation `t : ℝ`. -/
theorem rotatedPetz_fidelity_le_ordinary (K : s → Matrix n d ℂ)
    (σ : DensityState d) (t : ℝ) :
    let R := CStarMatrix.ofMatrix.symm σ.1
    let hR := density_posSemidef σ
    let τ := channelOutput K R
    let hτ := channelOutput_posSemidef K hR
    let ft := fun u : ℝ => ∑ a : s, ∑ b : s, Complex.normSq
      (Matrix.trace (posPower R hR (1 + rotExp u) * (K a)ᴴ * posPower τ hτ (-rotExp u) * K b))
    ft t ≤ ft 0 := by
  dsimp only
  rw [rotatedPetz_fidelity_eq_cosine_sum K σ t, rotatedPetz_fidelity_eq_cosine_sum K σ 0]
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  apply Finset.sum_le_sum; intro μ _
  apply Finset.sum_le_sum; intro ν _
  rw [zero_mul, Real.cos_zero, mul_one]
  exact mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg i.2.le _) (Real.rpow_nonneg μ.2.le _))
      (Real.rpow_nonneg j.2.le _)) (Real.rpow_nonneg ν.2.le _)) (Complex.normSq_nonneg _))
    (Real.cos_le_one _)

#print axioms rotatedPetzKraus_zero
#print axioms exists_rotatedPetzChannel
#print axioms fidelity_eq_sum_normSq_trace
#print axioms rotatedPetz_fidelity_eq_sum
#print axioms rotatedPetz_fidelity_eq_cosine_sum
#print axioms rotatedPetz_fidelity_le_ordinary

end D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel
