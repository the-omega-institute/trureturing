/- GID: D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/TwirledThreshold/CanonicalTwirledPetzThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Canonical twirled Petz satisfies 4/3 infidelity bound and exact threshold equality. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments
import D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection

/-!
# Canonical twirled-Petz recovery channel and QEC threshold equality

Integrating the support-completed rotated Petz channel against the canonical
probability density `β₀(t) = π / (2 (cosh(π t) + 1))` defines an actual
finite-dimensional CPTP recovery channel whose canonical squared entanglement
fidelity `f_tw` equals `∫ t, β₀(t) f_t dt`. Combining `f_t ≤ f_0`,
`1 - f_t ≤ (1 + t²) (1 - f_0)`, `∫ β₀ = 1`, and `∫ t² β₀(t) dt = 1 / 3` yields
`1 - f_0 ≤ 1 - f_tw ≤ (4 / 3) (1 - f_0)` uniformly in all finite dimensions,
implying identical recoverable regions and thresholds for canonical twirled,
fixed rotated, and ordinary Petz recovery (Kim, arXiv:2603.06520v1, p. 3).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder MatrixOrder Topology
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Foundation.FiniteKrausChannel
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Recovery.SpectralTransposeRecovery
open D5.S3.Quantum.Recovery.CanonicalEntanglementFidelity
open D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower
open D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel
open D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzProjection
open D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments

open private scalarPosPower_of_pos scalarPosPower_of_nonpos posFunc
  from D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower
open private channelOutput_posSemidef
  from D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel
open private beta0_pos continuous_beta0 integrable_beta0 integrable_sq_mul_beta0
  from D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments

namespace D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold

section CanonicalTwirledChannel

variable {d n s : Type*} [Fintype d] [DecidableEq d]
  [Fintype n] [DecidableEq n] [Fintype s]

/-- Matrix action of the support-completed rotated Petz map at parameter `t`. -/
def rotatedPetzAction (K : s → Matrix n d ℂ) (σ : DensityState d) (t : ℝ)
    (X : Matrix n n ℂ) : Matrix d d ℂ :=
  let R := CStarMatrix.ofMatrix.symm σ.1
  let hR := density_posSemidef σ
  let P := spectralSupport (channelOutput K R)
  (∑ a : s, rotatedPetzKraus K R hR t a * X * (rotatedPetzKraus K R hR t a)ᴴ) +
    Matrix.trace ((1 - P) * X) • R

/-- Squared entanglement fidelity of the rotated Petz decoder at rotation `t`. -/
def rotatedFidelity (K : s → Matrix n d ℂ) (σ : DensityState d) (t : ℝ) : ℝ :=
  let R := CStarMatrix.ofMatrix.symm σ.1
  let hR := density_posSemidef σ
  let τ := channelOutput K R
  let hτ := channelOutput_posSemidef K hR
  ∑ a : s, ∑ b : s, Complex.normSq
    (Matrix.trace (posPower R hR (1 + rotExp t) * (K a)ᴴ * posPower τ hτ (-rotExp t) * K b))

/-- Canonical twirled-Petz squared entanglement fidelity `∫ t, β₀(t) f_t dt`. -/
def twirledFidelity (K : s → Matrix n d ℂ) (σ : DensityState d) : ℝ :=
  ∫ t : ℝ, beta0 t * rotatedFidelity K σ t

private lemma continuous_rotatedFidelity (K : s → Matrix n d ℂ) (σ : DensityState d) :
    Continuous (rotatedFidelity K σ) := by
  have heq : rotatedFidelity K σ = fun t =>
      ∑ i : {i : d // 0 < (density_posSemidef σ).1.eigenvalues i},
      ∑ j : {j : d // 0 < (density_posSemidef σ).1.eigenvalues j},
      ∑ μ : {μ : n // 0 < (channelOutput_posSemidef K (density_posSemidef σ)).1.eigenvalues μ},
      ∑ ν : {ν : n // 0 < (channelOutput_posSemidef K (density_posSemidef σ)).1.eigenvalues ν},
        (((density_posSemidef σ).1.eigenvalues i.1) ^ (3 / 2 : ℝ) *
         ((channelOutput_posSemidef K (density_posSemidef σ)).1.eigenvalues μ.1) ^ (-(1 / 2 : ℝ)) *
         ((density_posSemidef σ).1.eigenvalues j.1) ^ (3 / 2 : ℝ) *
         ((channelOutput_posSemidef K (density_posSemidef σ)).1.eigenvalues ν.1) ^ (-(1 / 2 : ℝ)) *
         Complex.normSq (∑ b : s,
           (star (fun x =>
               (channelOutput_posSemidef K (density_posSemidef σ)).1.eigenvectorBasis μ.1 x) ⬝ᵥ
             (K b *ᵥ (fun x => (density_posSemidef σ).1.eigenvectorBasis i.1 x))) *
           star (star (fun x =>
               (channelOutput_posSemidef K (density_posSemidef σ)).1.eigenvectorBasis ν.1 x) ⬝ᵥ
             (K b *ᵥ (fun x => (density_posSemidef σ).1.eigenvectorBasis j.1 x))))) *
        Real.cos (t * ((Real.log ((density_posSemidef σ).1.eigenvalues i.1) -
          Real.log ((density_posSemidef σ).1.eigenvalues j.1) +
          Real.log ((channelOutput_posSemidef K (density_posSemidef σ)).1.eigenvalues ν.1) -
          Real.log ((channelOutput_posSemidef K (density_posSemidef σ)).1.eigenvalues μ.1)) / 2)) :=
    funext fun t => rotatedPetz_fidelity_eq_cosine_sum K σ t
  rw [heq]
  fun_prop

private lemma rotatedFidelity_nonneg (K : s → Matrix n d ℂ) (σ : DensityState d) (t : ℝ) :
    0 ≤ rotatedFidelity K σ t :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma posPower_entry_uniform_bound {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (hM : M.PosSemidef) (r sign : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∀ i j : m,
      ‖posPower M hM ((r : ℂ) + (sign : ℂ) * ((t : ℂ) * Complex.I / 2)) i j‖ ≤ C := by
  let U : Matrix m m ℂ := hM.1.eigenvectorUnitary
  let C : ℝ := ∑ k : m, (if 0 < hM.1.eigenvalues k then (hM.1.eigenvalues k) ^ r else 0) *
    (∑ x : m, ‖U x k‖) * (∑ y : m, ‖U y k‖)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => by
    have h0 : 0 ≤ (if 0 < hM.1.eigenvalues k then (hM.1.eigenvalues k) ^ r else 0) := by
      split_ifs with hk <;> [exact Real.rpow_nonneg hk.le _; exact le_rfl]
    exact mul_nonneg (mul_nonneg h0 (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨C, hC0, fun t i j => ?_⟩
  unfold posPower posFunc; rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul, norm_star]
  have hsp : ‖scalarPosPower ((r : ℂ) + (sign : ℂ) * ((t : ℂ) * Complex.I / 2))
      (hM.1.eigenvalues k)‖ =
      if 0 < hM.1.eigenvalues k then (hM.1.eigenvalues k) ^ r else 0 := by
    by_cases hk : 0 < hM.1.eigenvalues k
    · simp only [hk, ↓reduceIte]; rw [scalarPosPower_of_pos hk, Complex.norm_exp,
        Real.rpow_def_of_pos hk]; congr 1; simp [Complex.mul_re]
    · simp only [hk, ↓reduceIte]; rw [scalarPosPower_of_nonpos (le_of_not_gt hk), norm_zero]
  rw [hsp]
  have hi : ‖U i k‖ ≤ ∑ x : m, ‖U x k‖ :=
    Finset.single_le_sum (f := fun x => ‖U x k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hj : ‖U j k‖ ≤ ∑ y : m, ‖U y k‖ :=
    Finset.single_le_sum (f := fun y => ‖U y k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h0 : 0 ≤ (if 0 < hM.1.eigenvalues k then (hM.1.eigenvalues k) ^ r else 0) := by
    split_ifs with hk <;> [exact Real.rpow_nonneg hk.le _; exact le_rfl]
  have hmul := mul_le_mul hi hj (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  nlinarith

/-- Explicit identification with the frozen ordinary completed Petz decoder of
`ReferencePetzChannel`: any channel acting by `√R K_aᴴ W_τ` plus the output-kernel
reference reset has actual canonical entanglement fidelity equal to `rotatedFidelity K σ 0`. -/
theorem ordinaryPetz_fidelity_eq_rotatedFidelity_zero (K : s → Matrix n d ℂ)
    (σ : DensityState d) (noise : QuantumChannel d n)
    (hnoise : ∀ X : Matrix d d ℂ,
      CStarMatrix.ofMatrix.symm (noise.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) =
        ∑ b : s, K b * X * (K b)ᴴ)
    (petz : QuantumChannel n d)
    (hpetz : ∀ Y : Matrix n n ℂ,
      let R := CStarMatrix.ofMatrix.symm σ.1
      let S := cfc Real.sqrt R
      let τ := channelOutput K R
      let W := spectralInverseSqrt τ
      let P := spectralSupport τ
      CStarMatrix.ofMatrix.symm (petz.toCompletelyPositiveMap (CStarMatrix.ofMatrix Y)) =
        (∑ a : s, (S * (K a)ᴴ * W) * Y * (S * (K a)ᴴ * W)ᴴ) +
          Matrix.trace ((1 - P) * Y) • R) :
    CanonicalEntanglementFidelity.fidelity (CStarMatrix.ofMatrix.symm σ.1) (petz.comp noise) =
      rotatedFidelity K σ 0 := by
  have hrec : ∀ Y : Matrix n n ℂ,
      let R := CStarMatrix.ofMatrix.symm σ.1
      let hR := density_posSemidef σ
      CStarMatrix.ofMatrix.symm (petz.toCompletelyPositiveMap (CStarMatrix.ofMatrix Y)) =
        (∑ a : s, rotatedPetzKraus K R hR 0 a * Y * (rotatedPetzKraus K R hR 0 a)ᴴ) +
          Matrix.trace ((1 - spectralSupport (channelOutput K R)) * Y) • R := by
    intro Y; simpa only [rotatedPetzKraus_zero] using hpetz Y
  exact rotatedPetz_fidelity_eq_sum K σ 0 noise hnoise petz hrec

/-- Uniform two-sided canonical twirled-Petz infidelity bounds:
`1 - f_0 ≤ 1 - f_tw ≤ (4 / 3) (1 - f_0)` across all finite dimensions. -/
theorem canonical_twirledPetz_infidelity_bounds (K : s → Matrix n d ℂ)
    (hK : (∑ a : s, (K a)ᴴ * K a) = 1) (σ : DensityState d) :
    1 - rotatedFidelity K σ 0 ≤ 1 - twirledFidelity K σ ∧
      1 - twirledFidelity K σ ≤ (4 / 3 : ℝ) * (1 - rotatedFidelity K σ 0) := by
  have hint_ft : Integrable (fun t : ℝ => beta0 t * rotatedFidelity K σ t) := by
    refine (integrable_beta0.const_mul (rotatedFidelity K σ 0)).mono'
      (continuous_beta0.mul (continuous_rotatedFidelity K σ)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (beta0_pos t).le (rotatedFidelity_nonneg K σ t))]
    exact (mul_le_mul_of_nonneg_left
      (rotatedPetz_fidelity_le_ordinary K σ t) (beta0_pos t).le).trans_eq (mul_comm _ _)
  have hint_sub : Integrable (fun t : ℝ => beta0 t * (1 - rotatedFidelity K σ t)) := by
    have heq : (fun t : ℝ => beta0 t * (1 - rotatedFidelity K σ t)) =
        fun t => beta0 t - beta0 t * rotatedFidelity K σ t := by funext t; ring
    rw [heq]; exact integrable_beta0.sub hint_ft
  have h1sub : 1 - twirledFidelity K σ = ∫ t : ℝ, beta0 t * (1 - rotatedFidelity K σ t) := by
    unfold twirledFidelity
    have heq : (fun t : ℝ => beta0 t * (1 - rotatedFidelity K σ t)) =
        fun t => beta0 t - beta0 t * rotatedFidelity K σ t := by funext t; ring
    rw [heq, integral_sub integrable_beta0 hint_ft, integral_beta0]
  constructor
  · have hle : twirledFidelity K σ ≤ rotatedFidelity K σ 0 := by
      unfold twirledFidelity
      calc
        (∫ t : ℝ, beta0 t * rotatedFidelity K σ t)
          ≤ ∫ t : ℝ, beta0 t * rotatedFidelity K σ 0 :=
            integral_mono hint_ft (integrable_beta0.mul_const _) fun t =>
              mul_le_mul_of_nonneg_left (rotatedPetz_fidelity_le_ordinary K σ t) (beta0_pos t).le
        _ = rotatedFidelity K σ 0 := by rw [integral_mul_const, integral_beta0, one_mul]
    linarith
  · rw [h1sub]
    have hint_rhs : Integrable (fun t : ℝ =>
        (beta0 t + t ^ 2 * beta0 t) * (1 - rotatedFidelity K σ 0)) :=
      (integrable_beta0.add integrable_sq_mul_beta0).mul_const _
    calc
      (∫ t : ℝ, beta0 t * (1 - rotatedFidelity K σ t))
        ≤ ∫ t : ℝ, (beta0 t + t ^ 2 * beta0 t) * (1 - rotatedFidelity K σ 0) := by
          apply integral_mono hint_sub hint_rhs; intro t
          have h : 1 - rotatedFidelity K σ t ≤ (1 + t ^ 2) * (1 - rotatedFidelity K σ 0) :=
            one_sub_rotatedPetz_le_one_add_sq K hK σ t
          have hmul := mul_le_mul_of_nonneg_left h (beta0_pos t).le
          dsimp only; linarith
      _ = ((∫ t : ℝ, beta0 t) + (∫ t : ℝ, t ^ 2 * beta0 t)) * (1 - rotatedFidelity K σ 0) := by
          rw [integral_mul_const, integral_add integrable_beta0 integrable_sq_mul_beta0]
      _ = (4 / 3 : ℝ) * (1 - rotatedFidelity K σ 0) := by
          rw [integral_beta0, integral_sq_mul_beta0]; ring

/-- Exact entrywise Bochner integral of the support-completed rotated Petz map defines an actual
CPTP `QuantumChannel n d` whose entanglement fidelity equals `twirledFidelity K σ` and satisfies
the two-sided `4 / 3` infidelity comparison against every completed ordinary Petz channel. -/
theorem exists_canonicalTwirledPetzChannel (K : s → Matrix n d ℂ)
    (σ : DensityState d) (noise : QuantumChannel d n)
    (hnoise : ∀ X : Matrix d d ℂ,
      CStarMatrix.ofMatrix.symm (noise.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) =
        ∑ b : s, K b * X * (K b)ᴴ) :
    ∃ twirled : QuantumChannel n d,
      (∀ (X : Matrix n n ℂ) (i j : d),
        CStarMatrix.ofMatrix.symm (twirled.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) i j =
          ∫ t : ℝ, (beta0 t : ℂ) * rotatedPetzAction K σ t X i j) ∧
      CanonicalEntanglementFidelity.fidelity (CStarMatrix.ofMatrix.symm σ.1) (twirled.comp noise) =
        twirledFidelity K σ ∧
      (∀ petz : QuantumChannel n d,
        (∀ Y : Matrix n n ℂ,
          let R := CStarMatrix.ofMatrix.symm σ.1
          let S := cfc Real.sqrt R
          let τ := channelOutput K R
          let W := spectralInverseSqrt τ
          let P := spectralSupport τ
          CStarMatrix.ofMatrix.symm (petz.toCompletelyPositiveMap (CStarMatrix.ofMatrix Y)) =
            (∑ a : s, (S * (K a)ᴴ * W) * Y * (S * (K a)ᴴ * W)ᴴ) +
              Matrix.trace ((1 - P) * Y) • R) →
        1 - CanonicalEntanglementFidelity.fidelity (CStarMatrix.ofMatrix.symm σ.1)
            (petz.comp noise) ≤
          1 - CanonicalEntanglementFidelity.fidelity (CStarMatrix.ofMatrix.symm σ.1)
            (twirled.comp noise) ∧
        1 - CanonicalEntanglementFidelity.fidelity (CStarMatrix.ofMatrix.symm σ.1)
            (twirled.comp noise) ≤
          (4 / 3 : ℝ) * (1 - CanonicalEntanglementFidelity.fidelity
            (CStarMatrix.ofMatrix.symm σ.1) (petz.comp noise))) := by
  let R := CStarMatrix.ofMatrix.symm σ.1
  let hR := density_posSemidef σ
  let τ := channelOutput K R
  let hτ := channelOutput_posSemidef K hR
  have hcont_act (X : Matrix n n ℂ) (i j : d) :
      Continuous (fun t : ℝ => rotatedPetzAction K σ t X i j) := by
    have hcont_R (x y : d) : Continuous (fun t : ℝ => posPower R hR (rotExp t) x y) := by
      have heq : (fun t : ℝ => posPower R hR (rotExp t) x y) =
          fun t => ∑ k : d, (hR.1.eigenvectorUnitary : Matrix d d ℂ) x k *
            scalarPosPower (rotExp t) (hR.1.eigenvalues k) *
            star ((hR.1.eigenvectorUnitary : Matrix d d ℂ) y k) := by
        funext t; unfold posPower posFunc; rw [Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      rw [heq]
      apply continuous_finsetSum; intro k _
      by_cases hk : 0 < hR.1.eigenvalues k
      · simp only [scalarPosPower, hk, ↓reduceIte, rotExp]; fun_prop
      · simp only [scalarPosPower, hk, ↓reduceIte, mul_zero, zero_mul]; exact continuous_const
    have hcont_τ (x y : n) : Continuous (fun t : ℝ => posPower τ hτ (-rotExp t) x y) := by
      have heq : (fun t : ℝ => posPower τ hτ (-rotExp t) x y) =
          fun t => ∑ k : n, (hτ.1.eigenvectorUnitary : Matrix n n ℂ) x k *
            scalarPosPower (-rotExp t) (hτ.1.eigenvalues k) *
            star ((hτ.1.eigenvectorUnitary : Matrix n n ℂ) y k) := by
        funext t; unfold posPower posFunc; rw [Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      rw [heq]
      apply continuous_finsetSum; intro k _
      by_cases hk : 0 < hτ.1.eigenvalues k
      · simp only [scalarPosPower, hk, ↓reduceIte, rotExp]; fun_prop
      · simp only [scalarPosPower, hk, ↓reduceIte, mul_zero, zero_mul]; exact continuous_const
    have hcont_L (a : s) (x : d) (y : n) :
        Continuous (fun t : ℝ => rotatedPetzKraus K R hR t a x y) := by
      unfold rotatedPetzKraus
      simp only [Matrix.mul_apply]
      apply continuous_finsetSum; intro u _
      apply Continuous.mul _ (hcont_τ u y)
      apply continuous_finsetSum; intro v _
      exact (hcont_R x v).mul continuous_const
    unfold rotatedPetzAction
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply]
    apply Continuous.add _ continuous_const
    apply continuous_finsetSum; intro a _
    apply continuous_finsetSum; intro u _
    apply Continuous.mul
    · apply continuous_finsetSum; intro v _
      exact (hcont_L a i v).mul continuous_const
    · exact Complex.continuous_conj.comp (hcont_L a j u)
  have hbound_act (X : Matrix n n ℂ) (i j : d) :
      ∃ M : ℝ, ∀ t : ℝ, ‖rotatedPetzAction K σ t X i j‖ ≤ M := by
    obtain ⟨CR, hCR0, hCR⟩ := posPower_entry_uniform_bound R hR (1 / 2) 1
    obtain ⟨Cτ, hCτ0, hCτ⟩ := posPower_entry_uniform_bound τ hτ (-(1 / 2)) (-1)
    have hCR' (t : ℝ) (x y : d) : ‖posPower R hR (rotExp t) x y‖ ≤ CR := by
      have heq : rotExp t = (((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * ((t : ℂ) * Complex.I / 2)) := by
        unfold rotExp; push_cast; ring
      rw [heq]; exact hCR t x y
    have hCτ' (t : ℝ) (x y : n) : ‖posPower τ hτ (-rotExp t) x y‖ ≤ Cτ := by
      have heq : -rotExp t =
          ((((-(1 / 2) : ℝ) : ℂ)) + (((-1 : ℝ) : ℂ) * ((t : ℂ) * Complex.I / 2))) := by
        unfold rotExp; push_cast; ring
      rw [heq]; simpa only [Complex.ofReal_neg] using hCτ t x y
    let Kmax : ℝ := ∑ a : s, ∑ x : n, ∑ y : d, ‖K a x y‖
    let Xmax : ℝ := ∑ x : n, ∑ y : n, ‖X x y‖
    let CL : ℝ := (Fintype.card n : ℝ) * ((Fintype.card d : ℝ) * (CR * Kmax)) * Cτ
    have hK0 : 0 ≤ Kmax :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hCL0 : 0 ≤ CL := by dsimp only [CL]; positivity
    have hCL (a : s) (t : ℝ) (x : d) (y : n) : ‖rotatedPetzKraus K R hR t a x y‖ ≤ CL := by
      unfold rotatedPetzKraus
      simp only [Matrix.mul_apply]
      have hK_le (u : n) (v : d) : ‖(K a)ᴴ v u‖ ≤ Kmax := by
        rw [Matrix.conjTranspose_apply, norm_star]
        calc
          ‖K a u v‖ ≤ ∑ y : d, ‖K a u y‖ :=
            Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
          _ ≤ ∑ x : n, ∑ y : d, ‖K a x y‖ :=
            Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (Finset.mem_univ u)
          _ ≤ Kmax :=
            Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ u : n, ‖(∑ v : d, posPower R hR (rotExp t) x v * (K a)ᴴ v u) *
            posPower τ hτ (-rotExp t) u y‖
          ≤ ∑ u : n, ((Fintype.card d : ℝ) * (CR * Kmax)) * Cτ := by
            apply Finset.sum_le_sum; intro u _
            rw [norm_mul]
            refine mul_le_mul ?_ (hCτ' t u y) (norm_nonneg _) (by positivity)
            refine (norm_sum_le _ _).trans ?_
            calc
              ∑ v : d, ‖posPower R hR (rotExp t) x v * (K a)ᴴ v u‖
                ≤ ∑ v : d, CR * Kmax := by
                  apply Finset.sum_le_sum; intro v _
                  rw [norm_mul]
                  exact mul_le_mul (hCR' t x v) (hK_le u v) (norm_nonneg _) hCR0
              _ = (Fintype.card d : ℝ) * (CR * Kmax) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
        _ = CL := by simp [CL, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    let M : ℝ :=
      (Fintype.card s : ℝ) *
        ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) * (CL * Xmax)) * CL) +
      ‖(Matrix.trace ((1 - spectralSupport τ) * X) • R) i j‖
    refine ⟨M, fun t => ?_⟩
    unfold rotatedPetzAction
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sum_le _ _).trans ?_
    have hX_le (v u : n) : ‖X v u‖ ≤ Xmax :=
      (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ u)).trans
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ v))
    have hX0 : 0 ≤ Xmax :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc
      ∑ a : s, ‖∑ u : n, (∑ v : n, rotatedPetzKraus K R hR t a i v * X v u) *
          star (rotatedPetzKraus K R hR t a j u)‖
        ≤ ∑ a : s, (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) * (CL * Xmax)) * CL := by
          apply Finset.sum_le_sum; intro a _
          refine (norm_sum_le _ _).trans ?_
          calc
            ∑ u : n, ‖(∑ v : n, rotatedPetzKraus K R hR t a i v * X v u) *
                star (rotatedPetzKraus K R hR t a j u)‖
              ≤ ∑ u : n, ((Fintype.card n : ℝ) * (CL * Xmax)) * CL := by
                apply Finset.sum_le_sum; intro u _
                rw [norm_mul, norm_star]
                refine mul_le_mul ?_ (hCL a t j u) (norm_nonneg _) (by positivity)
                refine (norm_sum_le _ _).trans ?_
                calc
                  ∑ v : n, ‖rotatedPetzKraus K R hR t a i v * X v u‖
                    ≤ ∑ v : n, CL * Xmax := by
                      apply Finset.sum_le_sum; intro v _
                      rw [norm_mul]
                      exact mul_le_mul (hCL a t i v) (hX_le v u) (norm_nonneg _) hCL0
                  _ = (Fintype.card n : ℝ) * (CL * Xmax) := by
                      simp [Finset.sum_const, nsmul_eq_mul]
            _ = (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) * (CL * Xmax)) * CL := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = (Fintype.card s : ℝ) *
            ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) * (CL * Xmax)) * CL) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hint_act (X : Matrix n n ℂ) (i j : d) :
      Integrable (fun t : ℝ => (beta0 t : ℂ) * rotatedPetzAction K σ t X i j) := by
    obtain ⟨M, hM⟩ := hbound_act X i j
    refine (integrable_beta0.const_mul M).mono'
      ((Complex.continuous_ofReal.comp continuous_beta0).mul (hcont_act X i j)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (beta0_pos t).le]
    exact (mul_le_mul_of_nonneg_left (hM t) (beta0_pos t).le).trans_eq (mul_comm _ _)
  let twirlMat : Matrix n n ℂ → Matrix d d ℂ := fun X i j =>
    ∫ t : ℝ, (beta0 t : ℂ) * rotatedPetzAction K σ t X i j
  have htwirl_add (X Y : Matrix n n ℂ) : twirlMat (X + Y) = twirlMat X + twirlMat Y := by
    ext i j; dsimp only [twirlMat, Matrix.add_apply]
    have hpt (t : ℝ) :
        (beta0 t : ℂ) * rotatedPetzAction K σ t (X + Y) i j =
          (beta0 t : ℂ) * rotatedPetzAction K σ t X i j +
          (beta0 t : ℂ) * rotatedPetzAction K σ t Y i j := by
      unfold rotatedPetzAction
      simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, Matrix.trace_add,
        add_smul, Matrix.add_apply, mul_add]; ring
    simp_rw [hpt]; exact integral_add (hint_act X i j) (hint_act Y i j)
  have htwirl_smul (c : ℂ) (X : Matrix n n ℂ) : twirlMat (c • X) = c • twirlMat X := by
    ext i j; dsimp only [twirlMat, Matrix.smul_apply, smul_eq_mul]
    have hpt (t : ℝ) :
        (beta0 t : ℂ) * rotatedPetzAction K σ t (c • X) i j =
          c * ((beta0 t : ℂ) * rotatedPetzAction K σ t X i j) := by
      unfold rotatedPetzAction
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, Matrix.trace_smul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [hpt]; exact integral_const_mul c _
  let lin : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix d d ℂ :=
    { toFun := fun X => CStarMatrix.ofMatrix (twirlMat (CStarMatrix.ofMatrix.symm X))
      map_add' := fun X Y => by
        change CStarMatrix.ofMatrix (twirlMat (CStarMatrix.ofMatrix.symm X +
          CStarMatrix.ofMatrix.symm Y)) = _
        rw [htwirl_add]; rfl
      map_smul' := fun c X => by
        change CStarMatrix.ofMatrix (twirlMat (c • CStarMatrix.ofMatrix.symm X)) = _
        rw [htwirl_smul]; rfl }
  have hrot_ch (t : ℝ) := exists_rotatedPetzChannel K σ t
  have hcp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)),
      0 ≤ M → 0 ≤ M.map lin := by
    intro k M hM
    have hflat_pos (t : ℝ) :
        let ch := (hrot_ch t).choose
        (CStarMatrix.ofMatrix.symm
          (flattenCStar k (M.map ch.toCompletelyPositiveMap))).PosSemidef := by
      dsimp only
      exact Matrix.nonneg_iff_posSemidef.mp
        (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm
          (map_nonneg (flattenCStar k)
            ((hrot_ch t).choose.toCompletelyPositiveMap.map_cstarMatrix_nonneg M hM)))
    have hflat_eq :
        CStarMatrix.ofMatrix.symm (flattenCStar k (M.map lin)) =
          fun p q : d × Fin k =>
            ∫ t : ℝ, (beta0 t : ℂ) *
              CStarMatrix.ofMatrix.symm
                (flattenCStar k (M.map (hrot_ch t).choose.toCompletelyPositiveMap)) p q := by
      ext ⟨i, r⟩ ⟨j, c⟩
      change twirlMat (CStarMatrix.ofMatrix.symm (M r c)) i j = _
      dsimp only [twirlMat]
      apply integral_congr_ae
      refine Eventually.of_forall fun t => ?_
      dsimp only; congr 1
      have hsp := (hrot_ch t).choose_spec (CStarMatrix.ofMatrix.symm (M r c))
      rw [CStarMatrix.ofMatrix.apply_symm_apply] at hsp
      exact (congrFun (congrFun hsp i) j).symm
    have hflat_int (p q : d × Fin k) :
        Integrable (fun t : ℝ => (beta0 t : ℂ) *
          CStarMatrix.ofMatrix.symm
            (flattenCStar k (M.map (hrot_ch t).choose.toCompletelyPositiveMap)) p q) := by
      have heq : (fun t : ℝ => (beta0 t : ℂ) *
          CStarMatrix.ofMatrix.symm
            (flattenCStar k (M.map (hrot_ch t).choose.toCompletelyPositiveMap)) p q) =
          fun t => (beta0 t : ℂ) *
            rotatedPetzAction K σ t (CStarMatrix.ofMatrix.symm (M p.2 q.2)) p.1 q.1 := by
        funext t; congr 1
        exact congrFun (congrFun ((hrot_ch t).choose_spec
          (CStarMatrix.ofMatrix.symm (M p.2 q.2))) p.1) q.1
      rw [heq]; exact hint_act (CStarMatrix.ofMatrix.symm (M p.2 q.2)) p.1 q.1
    have hpsd : (CStarMatrix.ofMatrix.symm (flattenCStar k (M.map lin))).PosSemidef := by
      rw [hflat_eq]
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
      · ext p q
        change star (∫ t : ℝ, (beta0 t : ℂ) *
          CStarMatrix.ofMatrix.symm
            (flattenCStar k (M.map (hrot_ch t).choose.toCompletelyPositiveMap)) q p) = _
        rw [Complex.star_def, ← integral_conj]
        apply integral_congr_ae
        refine Eventually.of_forall fun t => ?_
        dsimp only
        rw [map_mul, Complex.conj_ofReal]
        congr 1
        exact congrFun (congrFun (hflat_pos t).1.eq p) q
      · have hform :
            star v ⬝ᵥ ((fun p q => ∫ t : ℝ, (beta0 t : ℂ) *
              CStarMatrix.ofMatrix.symm
                (flattenCStar k (M.map (hrot_ch t).choose.toCompletelyPositiveMap)) p q) *ᵥ v) =
            ∫ t : ℝ, (beta0 t : ℂ) * (star v ⬝ᵥ
              (CStarMatrix.ofMatrix.symm
                (flattenCStar k (M.map (hrot_ch t).choose.toCompletelyPositiveMap)) *ᵥ v)) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          have hstep (p : d × Fin k) :
              star (v p) * ∑ q : d × Fin k, (∫ t : ℝ, (beta0 t : ℂ) *
                CStarMatrix.ofMatrix.symm
                  (flattenCStar k (M.map (hrot_ch t).choose.toCompletelyPositiveMap)) p q) * v q =
              ∫ t : ℝ, ∑ q : d × Fin k, (star (v p) * v q) * ((beta0 t : ℂ) *
                CStarMatrix.ofMatrix.symm
                  (flattenCStar k (M.map (hrot_ch t).choose.toCompletelyPositiveMap)) p q) := by
            rw [integral_finsetSum _ fun q _ => (hflat_int p q).const_mul _, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q _
            rw [← integral_mul_const, ← integral_const_mul]
            congr 1; funext t; ring
          simp_rw [hstep]
          rw [← integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
            (hflat_int p q).const_mul _]
          congr 1; funext t
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _; ring
        rw [hform]
        have hreal (t : ℝ) :
            (beta0 t : ℂ) * (star v ⬝ᵥ
              (CStarMatrix.ofMatrix.symm
                (flattenCStar k (M.map (hrot_ch t).choose.toCompletelyPositiveMap)) *ᵥ v)) =
            (((beta0 t * (star v ⬝ᵥ
              (CStarMatrix.ofMatrix.symm
                (flattenCStar k (M.map (hrot_ch t).choose.toCompletelyPositiveMap)) *ᵥ v)).re) :
              ℝ) : ℂ) := by
          have hv0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hflat_pos t)).2 v
          rw [Complex.nonneg_iff] at hv0
          apply Complex.ext
          · simp [Complex.mul_re]
          · simp [Complex.mul_im, ← hv0.2]
        simp_rw [hreal]
        have hint_ofR :
            (∫ t : ℝ, (((beta0 t * (star v ⬝ᵥ
              (CStarMatrix.ofMatrix.symm
                (flattenCStar k (M.map (hrot_ch t).choose.toCompletelyPositiveMap)) *ᵥ v)).re) :
              ℝ) : ℂ)) =
            ((∫ t : ℝ, beta0 t * (star v ⬝ᵥ
              (CStarMatrix.ofMatrix.symm
                (flattenCStar k (M.map (hrot_ch t).choose.toCompletelyPositiveMap)) *ᵥ v)).re :
              ℝ) : ℂ) := integral_ofReal
        rw [hint_ofR, Complex.nonneg_iff]
        refine ⟨?_, rfl⟩
        apply integral_nonneg; intro t
        exact mul_nonneg (beta0_pos t).le
          (Complex.nonneg_iff.mp
            ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hflat_pos t)).2 v)).1
    exact map_nonneg (flattenCStar k).symm (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv hpsd.nonneg)
  have htp : ∀ X : CStarMatrix n n ℂ, Matrix.trace (lin X) = Matrix.trace X := by
    intro X
    change Matrix.trace (twirlMat (CStarMatrix.ofMatrix.symm X)) =
      Matrix.trace (CStarMatrix.ofMatrix.symm X)
    unfold Matrix.trace Matrix.diag twirlMat
    rw [← integral_finsetSum _ fun i _ => hint_act (CStarMatrix.ofMatrix.symm X) i i]
    have htr_pt (t : ℝ) :
        (∑ i : d, (beta0 t : ℂ) * rotatedPetzAction K σ t (CStarMatrix.ofMatrix.symm X) i i) =
          (beta0 t : ℂ) * Matrix.trace (CStarMatrix.ofMatrix.symm X) := by
      rw [← Finset.mul_sum]; congr 1
      have hspec := (hrot_ch t).choose_spec (CStarMatrix.ofMatrix.symm X)
      rw [CStarMatrix.ofMatrix.apply_symm_apply] at hspec
      have htp_t := (hrot_ch t).choose.trace_preserving X
      change Matrix.trace (rotatedPetzAction K σ t (CStarMatrix.ofMatrix.symm X)) = _
      unfold rotatedPetzAction; rw [← hspec]; exact htp_t
    simp_rw [htr_pt]
    have hint_b : (∫ t : ℝ, (beta0 t : ℂ)) = ((∫ t : ℝ, beta0 t : ℝ) : ℂ) := integral_ofReal
    rw [integral_mul_const, hint_b, integral_beta0, Complex.ofReal_one, one_mul]
    rfl
  let twirled : QuantumChannel n d :=
    { toCompletelyPositiveMap := { toLinearMap := lin, map_cstarMatrix_nonneg' := hcp }
      trace_preserving := htp }
  have hfid_eq :
      CanonicalEntanglementFidelity.fidelity R (twirled.comp noise) = twirledFidelity K σ := by
    have hfid_int :
        CanonicalEntanglementFidelity.fidelity R (twirled.comp noise) =
          ∫ t : ℝ, beta0 t *
            CanonicalEntanglementFidelity.fidelity R ((hrot_ch t).choose.comp noise) := by
      let ρR := CanonicalEntanglementFidelity.pure R
      have hblock (p q : d × d) :
          referenceExtension (twirled.comp noise) ρR p q =
            ∫ t : ℝ, (beta0 t : ℂ) *
              referenceExtension ((hrot_ch t).choose.comp noise) ρR p q := by
        dsimp only [referenceExtension]
        change twirlMat (CStarMatrix.ofMatrix.symm (noise.toCompletelyPositiveMap
          (CStarMatrix.ofMatrix (fun i j => ρR (p.1, i) (q.1, j))))) p.2 q.2 = _
        dsimp only [twirlMat]; apply integral_congr_ae; refine Eventually.of_forall fun t => ?_
        dsimp only; congr 1
        have hsp := (hrot_ch t).choose_spec
          (CStarMatrix.ofMatrix.symm (noise.toCompletelyPositiveMap
            (CStarMatrix.ofMatrix (fun i j => ρR (p.1, i) (q.1, j)))))
        rw [CStarMatrix.ofMatrix.apply_symm_apply] at hsp
        exact (congrFun (congrFun hsp p.2) q.2).symm
      have hblock_int (p q : d × d) :
          Integrable (fun t : ℝ => (beta0 t : ℂ) *
            referenceExtension ((hrot_ch t).choose.comp noise) ρR p q) := by
        have heq : (fun t : ℝ => (beta0 t : ℂ) *
            referenceExtension ((hrot_ch t).choose.comp noise) ρR p q) =
            fun t => (beta0 t : ℂ) * rotatedPetzAction K σ t
              (CStarMatrix.ofMatrix.symm (noise.toCompletelyPositiveMap
                (CStarMatrix.ofMatrix (fun i j => ρR (p.1, i) (q.1, j))))) p.2 q.2 := by
          funext t; congr 1; exact congrFun (congrFun ((hrot_ch t).choose_spec _) p.2) q.2
        rw [heq]; exact hint_act _ p.2 q.2
      unfold CanonicalEntanglementFidelity.fidelity
      change (star (vector R) ⬝ᵥ (referenceExtension (twirled.comp noise) ρR *ᵥ vector R)).re =
        ∫ t : ℝ, beta0 t *
          (star (vector R) ⬝ᵥ
            (referenceExtension ((hrot_ch t).choose.comp noise) ρR *ᵥ vector R)).re
      have hsum_eq :
          star (vector R) ⬝ᵥ (referenceExtension (twirled.comp noise) ρR *ᵥ vector R) =
            ∫ t : ℝ, (beta0 t : ℂ) *
              (star (vector R) ⬝ᵥ
                (referenceExtension ((hrot_ch t).choose.comp noise) ρR *ᵥ vector R)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hblock]
        have hstep (p : d × d) :
            star (vector R p) * ∑ q : d × d,
              (∫ t : ℝ, (beta0 t : ℂ) *
                referenceExtension ((hrot_ch t).choose.comp noise) ρR p q) * vector R q =
            ∫ t : ℝ, ∑ q : d × d, (star (vector R p) * vector R q) * ((beta0 t : ℂ) *
              referenceExtension ((hrot_ch t).choose.comp noise) ρR p q) := by
          rw [integral_finsetSum _ fun q _ => (hblock_int p q).const_mul _, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro q _
          rw [← integral_mul_const, ← integral_const_mul]; congr 1; funext t; ring
        simp_rw [hstep]
        rw [← integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
          (hblock_int p q).const_mul _]
        congr 1; funext t; simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _; ring
      rw [hsum_eq]
      have hint_all : Integrable (fun t : ℝ => (beta0 t : ℂ) *
          (star (vector R) ⬝ᵥ
            (referenceExtension ((hrot_ch t).choose.comp noise) ρR *ᵥ vector R))) := by
        have hrew : (fun t : ℝ => (beta0 t : ℂ) *
            (star (vector R) ⬝ᵥ
              (referenceExtension ((hrot_ch t).choose.comp noise) ρR *ᵥ vector R))) =
            fun t => ∑ p : d × d, ∑ q : d × d, (star (vector R p) * vector R q) *
              ((beta0 t : ℂ) * referenceExtension ((hrot_ch t).choose.comp noise) ρR p q) := by
          funext t; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _; ring
        rw [hrew]
        exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
          (hblock_int p q).const_mul _
      have hre : (∫ t : ℝ, (beta0 t : ℂ) *
            (star (vector R) ⬝ᵥ
              (referenceExtension ((hrot_ch t).choose.comp noise) ρR *ᵥ vector R))).re =
          ∫ t : ℝ, ((beta0 t : ℂ) *
            (star (vector R) ⬝ᵥ
              (referenceExtension ((hrot_ch t).choose.comp noise) ρR *ᵥ vector R))).re :=
        (Complex.reCLM.integral_comp_comm hint_all).symm
      rw [hre]
      apply integral_congr_ae; refine Eventually.of_forall fun t => ?_
      dsimp only; rw [Complex.re_ofReal_mul]
    rw [hfid_int]; unfold twirledFidelity
    apply integral_congr_ae; refine Eventually.of_forall fun t => ?_
    dsimp only; congr 1
    exact rotatedPetz_fidelity_eq_sum K σ t noise hnoise (hrot_ch t).choose (hrot_ch t).choose_spec
  have hK : (∑ b : s, (K b)ᴴ * K b) = 1 := by
    ext i j
    have htr := noise.trace_preserving (CStarMatrix.ofMatrix (Matrix.single j i (1 : ℂ)))
    change Matrix.trace (CStarMatrix.ofMatrix.symm
      (noise.toCompletelyPositiveMap (CStarMatrix.ofMatrix (Matrix.single j i (1 : ℂ))))) =
      Matrix.trace (Matrix.single j i (1 : ℂ)) at htr
    rw [hnoise, Matrix.trace_sum] at htr
    have hlhs : (∑ b : s, Matrix.trace (K b * Matrix.single j i (1 : ℂ) * (K b)ᴴ)) =
        (∑ b : s, (K b)ᴴ * K b) i j := by
      rw [Matrix.sum_apply]; apply Finset.sum_congr rfl; intro b _
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace, Finset.sum_eq_single i]
      · simp [Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
      · intro k _ hki; simp [Matrix.diag, Matrix.mul_apply, Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hrhs : Matrix.trace (Matrix.single j i (1 : ℂ)) = (1 : Matrix d d ℂ) i j := by
      rw [Matrix.trace]; by_cases hij : i = j
      · subst hij; simp [Matrix.diag, Matrix.single_apply]
      · rw [Matrix.one_apply_ne hij]
        exact Finset.sum_eq_zero fun k _ =>
          Matrix.single_apply_of_ne j i (1 : ℂ) k k (fun h => hij (h.2.trans h.1.symm))
    rw [hlhs, hrhs] at htr; exact htr
  refine ⟨twirled, fun X i j => rfl, hfid_eq, fun petz hpetz => ?_⟩
  rw [hfid_eq, ordinaryPetz_fidelity_eq_rotatedFidelity_zero K σ noise hnoise petz hpetz]
  exact canonical_twirledPetz_infidelity_bounds K hK σ

end CanonicalTwirledChannel

section ThresholdEquality

/-- Kim (2026) threshold & recoverable-region equivalence (arXiv:2603.06520v1, p. 3):
for any family of finite-dimensional states and noise channels along any filter `l`,
canonical twirled-Petz entanglement fidelity tends to `1` if and only if ordinary
Petz entanglement fidelity tends to `1`, and the same holds for every fixed
rotation `t : ℝ`. -/
theorem kim_twirled_petz_threshold_equivalence
    {ι : Type*} (l : Filter ι)
    (d n s : ι → Type*)
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (s k)]
    (K : ∀ k, s k → Matrix (n k) (d k) ℂ)
    (hK : ∀ k, (∑ a : s k, (K k a)ᴴ * K k a) = 1)
    (σ : ∀ k, DensityState (d k)) :
    (Tendsto (fun k => twirledFidelity (K k) (σ k)) l (𝓝 1) ↔
      Tendsto (fun k => rotatedFidelity (K k) (σ k) 0) l (𝓝 1)) ∧
    (∀ t : ℝ, Tendsto (fun k => rotatedFidelity (K k) (σ k) t) l (𝓝 1) ↔
      Tendsto (fun k => rotatedFidelity (K k) (σ k) 0) l (𝓝 1)) := by
  have htw_iff :
      Tendsto (fun k => twirledFidelity (K k) (σ k)) l (𝓝 1) ↔
        Tendsto (fun k => rotatedFidelity (K k) (σ k) 0) l (𝓝 1) := by
    constructor
    · intro htw
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le htw tendsto_const_nhds
        (fun k => by linarith [(canonical_twirledPetz_infidelity_bounds (K k) (hK k) (σ k)).1])
        (fun k => rotatedPetz_fidelity_le_one (K k) (hK k) (σ k) 0)
    · intro h0
      have hlo :
          Tendsto (fun k => 1 - (4 / 3 : ℝ) * (1 - rotatedFidelity (K k) (σ k) 0)) l (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (4 / 3 : ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo h0
        (fun k => by linarith [(canonical_twirledPetz_infidelity_bounds (K k) (hK k) (σ k)).2])
        (fun k => by linarith [(canonical_twirledPetz_infidelity_bounds (K k) (hK k) (σ k)).1])
  refine ⟨htw_iff, fun t => ?_⟩
  constructor
  · intro ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun k => rotatedPetz_fidelity_le_ordinary (K k) (σ k) t)
      (fun k => rotatedPetz_fidelity_le_one (K k) (hK k) (σ k) 0)
  · intro h0
    have hlo :
        Tendsto (fun k => 1 - (1 + t ^ 2) * (1 - rotatedFidelity (K k) (σ k) 0)) l (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (1 + t ^ 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo h0
      (fun k => by
        have h1 : 1 - rotatedFidelity (K k) (σ k) t ≤
            (1 + t ^ 2) * (1 - rotatedFidelity (K k) (σ k) 0) :=
          one_sub_rotatedPetz_le_one_add_sq (K k) (hK k) (σ k) t
        linarith)
      (fun k => rotatedPetz_fidelity_le_ordinary (K k) (σ k) t)

/-- Corollary: for any real-parameterized family of codes and noise channels, the
canonical twirled-Petz, fixed rotated-Petz, and ordinary Petz recoverable regions
are identical sets, and hence share the exact same threshold `sSup`. -/
theorem kim_recoverable_region_and_threshold_eq
    (d n s : ℝ → ℕ → Type*)
    [∀ p k, Fintype (d p k)] [∀ p k, DecidableEq (d p k)]
    [∀ p k, Fintype (n p k)] [∀ p k, DecidableEq (n p k)]
    [∀ p k, Fintype (s p k)]
    (K : ∀ p k, s p k → Matrix (n p k) (d p k) ℂ)
    (hK : ∀ p k, (∑ a : s p k, (K p k a)ᴴ * K p k a) = 1)
    (σ : ∀ p k, DensityState (d p k)) :
    ({p : ℝ | Tendsto (fun k => twirledFidelity (K p k) (σ p k)) atTop (𝓝 1)} =
      {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) 0) atTop (𝓝 1)}) ∧
    (sSup {p : ℝ | Tendsto (fun k => twirledFidelity (K p k) (σ p k)) atTop (𝓝 1)} =
      sSup {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) 0) atTop (𝓝 1)}) ∧
    (∀ t : ℝ,
      {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) t) atTop (𝓝 1)} =
        {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) 0) atTop (𝓝 1)} ∧
      sSup {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) t) atTop (𝓝 1)} =
        sSup {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) 0) atTop (𝓝 1)}) := by
  have htw : {p : ℝ | Tendsto (fun k => twirledFidelity (K p k) (σ p k)) atTop (𝓝 1)} =
      {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) 0) atTop (𝓝 1)} := by
    ext p
    exact (kim_twirled_petz_threshold_equivalence atTop (d p) (n p) (s p)
      (K p) (hK p) (σ p)).1
  refine ⟨htw, congrArg sSup htw, fun t => ?_⟩
  have ht : {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) t) atTop (𝓝 1)} =
      {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) 0) atTop (𝓝 1)} := by
    ext p
    exact (kim_twirled_petz_threshold_equivalence atTop (d p) (n p) (s p)
      (K p) (hK p) (σ p)).2 t
  exact ⟨ht, congrArg sSup ht⟩

/-- Checked hypothesis-satisfiability and domain-inhabitance witness on `Fin 1`. -/
example :
    let K : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 1
    let σ : DensityState (Fin 1) :=
      ⟨1, zero_le_one, by change Matrix.trace (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1; simp⟩
    1 - rotatedFidelity K σ 0 ≤ 1 - twirledFidelity K σ ∧
      1 - twirledFidelity K σ ≤ (4 / 3 : ℝ) * (1 - rotatedFidelity K σ 0) :=
  canonical_twirledPetz_infidelity_bounds (fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (by simp) ⟨1, zero_le_one, by change Matrix.trace (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1; simp⟩

#print axioms ordinaryPetz_fidelity_eq_rotatedFidelity_zero
#print axioms exists_canonicalTwirledPetzChannel
#print axioms canonical_twirledPetz_infidelity_bounds
#print axioms kim_twirled_petz_threshold_equivalence
#print axioms kim_recoverable_region_and_threshold_eq

end ThresholdEquality

end D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold
