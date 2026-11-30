/- GID: D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuConjugateExponentEnergy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Physical paired modular Gibbs generator traces at conjugate exponents. -/

import D5.S3.Quantum.Semigroups.WuModularEdgeSpectral

/-!
# Conjugate-exponent invariance of the paired Gibbs generator energy

The two observables are reconstructed from the same powered density by
undoing the Gibbs sandwich at their respective exponents. The canonical
cosh trace formula then compares them in one spectral frame of that density.
This is the energy identity in the note
“Conjugate-exponent transfer and its physical relative-radius obstruction.”
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open _root_.Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace D5.S3.Quantum.Semigroups.WuConjugateExponentEnergy

open D5.S3.Quantum.Matrix.SpectralPower (mpow mpow_one)
open WuModularEdgeSpectral (coshEdgeKernel pairedGenerator)

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- The observable with powered density `ρ` at exponent `s` for the Gibbs state `D`. -/
def gibbsObservable (s : ℝ) (D ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  let H := mpow D (-(1 / (2 * s)))
  H * mpow ρ (1 / s) * H

private theorem mpow_eq_rpow {A : Matrix n n ℂ} (hA : A.PosSemidef) (r : ℝ) :
    mpow A r = CFC.rpow A r := (CFC.rpow_eq_cfc_real hA.nonneg).symm

private theorem mpow_psd {A : Matrix n n ℂ} (hA : A.PosSemidef) (r : ℝ) :
    (mpow A r).PosSemidef := by
  rw [mpow_eq_rpow hA]
  exact Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg

private theorem gibbsPowers_cancel {D : Matrix n n ℂ} (hD : D.PosDef) (g : ℝ) :
    mpow D g * mpow D (-g) = 1 := by
  rw [mpow_eq_rpow hD.posSemidef g, mpow_eq_rpow hD.posSemidef (-g)]
  exact CFC.rpow_mul_rpow_neg g hD.isStrictlyPositive

private theorem sandwich_cancel (A B X : Matrix n n ℂ) (hAB : A * B = 1)
    (hBA : B * A = 1) : A * (B * X * B) * A = X := by
  rw [← Matrix.mul_assoc A (B * X) B, ← Matrix.mul_assoc A B X, hAB,
    Matrix.one_mul, Matrix.mul_assoc X B A, hBA, Matrix.mul_one]

private theorem inv_gibbsPowers_cancel {D : Matrix n n ℂ} (hD : D.PosDef) (g : ℝ) :
    mpow D (-g) * mpow D g = 1 := by
  simpa only [neg_neg] using gibbsPowers_cancel hD (-g)

private theorem gibbsObservable_embed {D : Matrix n n ℂ} (hD : D.PosDef)
    (s : ℝ) (ρ : Matrix n n ℂ) :
    mpow D (1 / (2 * s)) * gibbsObservable s D ρ * mpow D (1 / (2 * s)) =
      mpow ρ (1 / s) :=
  sandwich_cancel _ _ _ (gibbsPowers_cancel hD _) (inv_gibbsPowers_cancel hD _)

private theorem mpow_mpow {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    mpow (mpow A r) s = mpow A (r * s) := by
  rw [mpow_eq_rpow (mpow_psd hA r) s, mpow_eq_rpow hA r, mpow_eq_rpow hA (r * s)]
  exact CFC.rpow_rpow_of_exponent_nonneg A r s hr hs hA.nonneg

/-- The powered Gibbs sandwich recovers the input density, including on its kernel. -/
theorem gibbsObservable_poweredDensity {D ρ : Matrix n n ℂ} (hD : D.PosDef)
    (hρ : ρ.PosSemidef) {s : ℝ} (hs : 0 < s) :
    let G := mpow D (1 / (2 * s))
    mpow (G * gibbsObservable s D ρ * G) s = ρ := by
  dsimp only
  rw [gibbsObservable_embed hD, mpow_mpow hρ (one_div_pos.mpr hs).le hs.le,
    div_mul_cancel₀ _ hs.ne', mpow_one hρ.isHermitian]

private theorem gibbsObservable_of_poweredSandwich {D X : Matrix n n ℂ}
    (hD : D.PosDef) (hX : X.PosSemidef) {s : ℝ} (hs : 0 < s) :
    let G := mpow D (1 / (2 * s))
    gibbsObservable s D (mpow (G * X * G) s) = X := by
  let g : ℝ := 1 / (2 * s)
  let G := mpow D g
  let H := mpow D (-g)
  have hG : G.IsHermitian := (mpow_psd hD.posSemidef g).isHermitian
  have hM : (G * X * G).PosSemidef := by
    simpa only [hG.eq] using hX.conjTranspose_mul_mul_same G
  change H * mpow (mpow (G * X * G) s) (1 / s) * H = X
  rw [mpow_mpow hM hs.le (one_div_pos.mpr hs).le,
    one_div, mul_inv_cancel₀ hs.ne', mpow_one hM.isHermitian]
  exact sandwich_cancel H G X (inv_gibbsPowers_cancel hD g) (gibbsPowers_cancel hD g)

/-- The real trace of a physical observable embedded at exponent `s`. -/
def observableTrace (s : ℝ) (D X : Matrix n n ℂ)
    (a b : ι → ℝ) (J : ι → Matrix n n ℂ) : ℝ :=
  let G := mpow D (1 / (2 * s))
  (mpow (G * X * G) (s - 1) *
    (G * (∑ k, pairedGenerator (a k) (b k) (J k) X) * G)).trace.re

/-- The real embedded trace of the observable reconstructed at fixed powered density. -/
def generatorTrace (s : ℝ) (D ρ : Matrix n n ℂ)
    (a b : ι → ℝ) (J : ι → Matrix n n ℂ) : ℝ :=
  observableTrace s D (gibbsObservable s D ρ) a b J

/-- The real paired generator traces agree at conjugate exponents for the same
powered density, Gibbs state, modular jumps and physical rates. -/
theorem generatorTrace_eq_conjugate {D ρ : Matrix n n ℂ} (hD : D.PosDef)
    (hρ : ρ.PosSemidef) (a b : ι → ℝ) (J : ι → Matrix n n ℂ) {s : ℝ}
    (hs : 1 < s) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hJ : ∀ k, D * J k * D⁻¹ = (a k / b k) • J k) :
    generatorTrace s D ρ a b J = generatorTrace (s / (s - 1)) D ρ a b J := by
  let t := s / (s - 1)
  change generatorTrace s D ρ a b J = generatorTrace t D ρ a b J
  have hs₀ : 0 < s := lt_trans zero_lt_one hs
  have ht : 1 < t := (lt_div_iff₀ (sub_pos.mpr hs)).2 (by linarith)
  have hneg : 2 * (1 / t) - 1 = -(2 * (1 / s) - 1) := by
    dsimp only [t]
    rw [one_div_div]
    field_simp [hs₀.ne']
    ring
  have hkernel (u v : ℝ) : coshEdgeKernel (1 / t) u v = coshEdgeKernel (1 / s) u v := by
    simp only [coshEdgeKernel, hneg, abs_neg]
  have htraceS := WuModularEdgeSpectral.generatorTrace_eq_cosh hD hρ a b J (s := s) hs ha hb hJ
  have htraceT := WuModularEdgeSpectral.generatorTrace_eq_cosh hD hρ a b J (s := t) ht ha hb hJ
  simp only [hkernel] at htraceT
  apply mul_left_cancel₀ (by norm_num : (1 / 4 : ℝ) ≠ 0)
  simp only [generatorTrace, observableTrace, gibbsObservable_embed hD]
  simpa only [gibbsObservable] using htraceS.trans htraceT.symm

/-- Wu's paired generator energy with the normalization `s * (s / (s - 1)) / 4`. -/
def generatorEnergy (s : ℝ) (D ρ : Matrix n n ℂ)
    (a b : ι → ℝ) (J : ι → Matrix n n ℂ) : ℝ :=
  (s * (s / (s - 1)) / 4) * generatorTrace s D ρ a b J

/-- The physical Gibbs-sandwiched generator energy is invariant under
conjugating the exponent at fixed powered density. -/
theorem generatorEnergy_eq_conjugate {D ρ : Matrix n n ℂ} (hD : D.PosDef)
    (hρ : ρ.PosSemidef) (a b : ι → ℝ) (J : ι → Matrix n n ℂ) {s : ℝ}
    (hs : 1 < s) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hJ : ∀ k, D * J k * D⁻¹ = (a k / b k) • J k) :
    generatorEnergy s D ρ a b J = generatorEnergy (s / (s - 1)) D ρ a b J := by
  have hden : s - 1 ≠ 0 := (sub_pos.mpr hs).ne'
  have ht_sub : s / (s - 1) - 1 = 1 / (s - 1) := by
    field_simp [hden]
    ring
  have ht_conj : (s / (s - 1)) / (s / (s - 1) - 1) = s := by
    rw [ht_sub, div_div_eq_mul_div, div_one, div_mul_cancel₀ s hden]
  unfold generatorEnergy
  rw [generatorTrace_eq_conjugate hD hρ a b J hs ha hb hJ, ht_conj,
    mul_comm s (s / (s - 1))]

set_option maxHeartbeats 600000 in
-- Elaborating the dependent matrix powers across the unique-witness proof needs extra reductions.
/-- Every positive observable transports to a unique positive observable at the
conjugate exponent with the same powered Gibbs density and physical generator trace. -/
theorem existsUnique_conjugateObservable {D X : Matrix n n ℂ}
    (hD : D.PosDef) (hX : X.PosSemidef) (a b : ι → ℝ) (J : ι → Matrix n n ℂ)
    {s : ℝ} (hs : 1 < s) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hJ : ∀ k, D * J k * D⁻¹ = (a k / b k) • J k) :
    let t := s / (s - 1)
    let G := mpow D (1 / (2 * s))
    let G' := mpow D (1 / (2 * t))
    ∃! Y : Matrix n n ℂ, Y.PosSemidef ∧
      mpow (G' * Y * G') t = mpow (G * X * G) s ∧
      observableTrace t D Y a b J = observableTrace s D X a b J ∧
      generatorEnergy t D (mpow (G' * Y * G') t) a b J =
        generatorEnergy s D (mpow (G * X * G) s) a b J := by
  dsimp only
  let t := s / (s - 1)
  let G := mpow D (1 / (2 * s))
  let G' := mpow D (1 / (2 * t))
  let ρ := mpow (G * X * G) s
  let H := mpow D (-(1 / (2 * t)))
  let Y := gibbsObservable t D ρ
  have hs₀ : 0 < s := lt_trans zero_lt_one hs
  have ht : 0 < t := div_pos hs₀ (sub_pos.mpr hs)
  have hG : G.IsHermitian := (mpow_psd hD.posSemidef (1 / (2 * s))).isHermitian
  have hM : (G * X * G).PosSemidef := by
    simpa only [hG.eq] using hX.conjTranspose_mul_mul_same G
  have hρ : ρ.PosSemidef := mpow_psd hM s
  have hH : H.IsHermitian := (mpow_psd hD.posSemidef _).isHermitian
  have hY : Y.PosSemidef := by
    change (H * mpow ρ (1 / t) * H).PosSemidef
    simpa only [hH.eq] using (mpow_psd hρ (1 / t)).conjTranspose_mul_mul_same H
  have hYdensity : mpow (G' * Y * G') t = ρ := gibbsObservable_poweredDensity hD hρ ht
  have hXeq : gibbsObservable s D ρ = X := gibbsObservable_of_poweredSandwich hD hX hs₀
  refine ⟨Y, ⟨hY, hYdensity, ?_, ?_⟩, ?_⟩
  · have htrace := (generatorTrace_eq_conjugate hD hρ a b J hs ha hb hJ).symm
    simpa only [generatorTrace, hXeq] using htrace
  · change generatorEnergy t D (mpow (G' * Y * G') t) a b J = generatorEnergy s D ρ a b J
    rw [hYdensity]
    exact (generatorEnergy_eq_conjugate hD hρ a b J hs ha hb hJ).symm
  · intro X' ⟨hX', hdensity, _, _⟩
    change mpow (G' * X' * G') t = ρ at hdensity
    have heq : gibbsObservable t D (mpow (G' * X' * G') t) = X' :=
      gibbsObservable_of_poweredSandwich hD hX' ht
    rw [hdensity] at heq
    exact heq.symm

end D5.S3.Quantum.Semigroups.WuConjugateExponentEnergy
