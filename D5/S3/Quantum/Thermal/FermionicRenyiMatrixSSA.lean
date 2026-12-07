/- GID: D5/S3/Quantum/Thermal/FermionicRenyiMatrixSSA
   generality: I
   mirror-B: D5/B/S3/Quantum/Thermal/FermionicRenyiMatrixSSA
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Spectral Renyi strong subadditivity for finite Hermitian contractions. -/

import D5.S3.Quantum.Analysis.FermionicRenyiStieltjes.PositiveKernel
import D5.S3.Quantum.Subentropy.DensityKernel
import D5.S3.Quantum.Thermal.GaussianRenyiStrongSubadditivity

/-! The spectral entropy is half the sum of the binary mode entropies over
the entire Hermitian spectrum. No spectral pairing or commutativity is assumed.
Positive semidefiniteness of `I ± H` allows eigenvalues at both endpoints. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder
open D5.S3.Quantum.Analysis.FermionicRenyiStieltjes.PositiveKernel

namespace D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA

open private det_spectral from D5.S3.Quantum.Subentropy.DensityKernel
open private log_koteljanskii from D5.S3.Quantum.Thermal.GaussianRenyiStrongSubadditivity

/-- The matrix order interval `-I ≤ H ≤ I`, including its boundary. -/
def IsContraction {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℂ) : Prop :=
  H.IsHermitian ∧ (1 + H).PosSemidef ∧ (1 - H).PosSemidef

/-- Half the sum over all covariance eigenvalues. For a paired Majorana
spectrum this normalization counts one binary entropy per pair. -/
def spectralEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (H : Matrix ι ι ℂ) : ℝ :=
  if h : H.IsHermitian then (1 / 2 : ℝ) * ∑ i, renyiFunction α (h.eigenvalues i)
  else 0

/-- The two common positive determinant pencils. -/
def logPencil {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (x : ℝ) : ℝ :=
  Real.log (1 + x • H).det.re + Real.log (1 - x • H).det.re

private lemma contraction_submatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {H : Matrix ι ι ℂ} (hH : IsContraction H) (e : κ → ι) (he : Function.Injective e) :
    IsContraction (H.submatrix e e) := by
  refine ⟨hH.1.submatrix e, ?_, ?_⟩
  · simpa only [submatrix_add, Pi.add_apply, submatrix_one e he] using hH.2.1.submatrix e
  · simpa only [submatrix_sub, Pi.sub_apply, submatrix_one e he] using hH.2.2.submatrix e

private lemma eigenvalues_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : IsContraction H) (i : ι) :
    |hH.1.eigenvalues i| ≤ 1 := by
  let z : ι → ℂ := ⇑(hH.1.eigenvectorBasis i)
  have hz : star z ⬝ᵥ z = (1 : ℂ) := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hH.1.eigenvectorBasis.orthonormal.1 i]
    norm_num
  have he : H *ᵥ z = hH.1.eigenvalues i • z := hH.1.mulVec_eigenvectorBasis i
  have hp := hH.2.1.re_dotProduct_nonneg z
  have hm := hH.2.2.re_dotProduct_nonneg z
  simp only [add_mulVec, sub_mulVec, one_mulVec, he, dotProduct_add, dotProduct_sub,
    dotProduct_smul, hz, Complex.real_smul, mul_one] at hp hm
  change 0 ≤ 1 + hH.1.eigenvalues i at hp
  change 0 ≤ 1 - hH.1.eigenvalues i at hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma shifted_posDef {ι : Type*} [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : (1 + H).PosSemidef) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) : (1 + x • H).PosDef := by
  have hp := ((Matrix.PosDef.one : (1 : Matrix ι ι ℂ).PosDef).smul
    (sub_pos.mpr hx1)).add_posSemidef (hH.smul hx0)
  convert hp using 1
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private lemma log_pencil_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : IsContraction H) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    logPencil H x = ∑ i, Real.log (1 - hH.1.eigenvalues i ^ 2 * x ^ 2) := by
  have hp (i : ι) : 0 < 1 + x * hH.1.eigenvalues i := by
    have hb := (abs_le.mp (eigenvalues_bound hH i)).1
    nlinarith [mul_le_mul_of_nonneg_left hb hx0]
  have hm (i : ι) : 0 < 1 - x * hH.1.eigenvalues i := by
    have hb := (abs_le.mp (eigenvalues_bound hH i)).2
    nlinarith [mul_le_mul_of_nonneg_left hb hx0]
  have hneg : (1 : Matrix ι ι ℂ) - x • H = 1 + (-x) • H := by
    simp only [neg_smul, sub_eq_add_neg]
  rw [logPencil, det_spectral hH.1 x,
    ← Complex.ofReal_prod, Complex.ofReal_re,
    hneg, det_spectral hH.1 (-x),
    ← Complex.ofReal_prod, Complex.ofReal_re,
    Real.log_prod (fun i _ => (hp i).ne'),
    Real.log_prod (fun i _ => by simpa only [neg_mul, ← sub_eq_add_neg] using (hm i).ne'),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Real.log_mul (hp i).ne' (by simpa only [neg_mul, ← sub_eq_add_neg] using (hm i).ne')]
  congr 1
  ring

/-- The entropy is a positive mixture of half the sum of the two log determinants.
The integral is finite even when `H` has eigenvalues `-1` or `1`. -/
theorem entropy_mixture {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : IsContraction H) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun x => renyiWeight α x * logPencil H x) (Set.Ioo 0 1) ∧
      spectralEntropy α H = (Fintype.card ι : ℝ) / 2 * Real.log 2 +
        (1 / 2 : ℝ) * ∫ x in Set.Ioo (0 : ℝ) 1, renyiWeight α x * logPencil H x := by
  have hs (i : ι) := stieltjes_representation hα0 hα1 (eigenvalues_bound hH i)
  have heq (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      renyiWeight α x * logPencil H x =
        ∑ i, renyiWeight α x * Real.log (1 - hH.1.eigenvalues i ^ 2 * x ^ 2) := by
    rw [log_pencil_spectral hH hx.1.le hx.2, Finset.mul_sum]
  have hint := integrable_finsetSum Finset.univ (fun i _ => (hs i).1)
  refine ⟨IntegrableOn.congr_fun hint (fun x hx => (heq x hx).symm) measurableSet_Ioo, ?_⟩
  have hInt : (∫ x in Set.Ioo (0 : ℝ) 1, renyiWeight α x * logPencil H x) =
      ∑ i, ∫ x in Set.Ioo (0 : ℝ) 1,
        renyiWeight α x * Real.log (1 - hH.1.eigenvalues i ^ 2 * x ^ 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioo heq,
      integral_finsetSum Finset.univ (fun i _ => (hs i).1)]
  have hsum : (∑ i, renyiFunction α (hH.1.eigenvalues i)) =
      (Fintype.card ι : ℝ) * Real.log 2 +
        ∑ i, ∫ x in Set.Ioo (0 : ℝ) 1,
          renyiWeight α x * Real.log (1 - hH.1.eigenvalues i ^ 2 * x ^ 2) := by
    calc
      _ = ∑ i, (Real.log 2 + ∫ x in Set.Ioo (0 : ℝ) 1,
          renyiWeight α x * Real.log (1 - hH.1.eigenvalues i ^ 2 * x ^ 2)) :=
        Finset.sum_congr rfl (fun i _ => (hs i).2)
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  rw [spectralEntropy, dite_eq_left hH.1, hsum, hInt]
  ring

/-- Strong subadditivity for arbitrary finite principal blocks of a Hermitian
contraction, at every order strictly between zero and one. Empty sets and
boundary eigenvalues are included; no blocks are required to commute. -/
theorem strong_subadditivity {ι : Type*} [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : IsContraction H) (A B C : Finset ι)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    spectralEntropy α (H.submatrix (Subtype.val : ↥(A ∪ B ∪ C) → ι) Subtype.val) +
        spectralEntropy α (H.submatrix (Subtype.val : ↥B → ι) Subtype.val) ≤
      spectralEntropy α (H.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val) +
        spectralEntropy α (H.submatrix (Subtype.val : ↥(B ∪ C) → ι) Subtype.val) := by
  let L := fun (X : Finset ι) (x : ℝ) =>
    logPencil (H.submatrix (Subtype.val : ↥X → ι) Subtype.val) x
  have hr (X : Finset ι) := contraction_submatrix hH (Subtype.val : ↥X → ι) Subtype.val_injective
  have hm (X : Finset ι) := entropy_mixture (hr X) hα0 hα1
  have hk (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
      L (A ∪ B ∪ C) x + L B x ≤ L (A ∪ B) x + L (B ∪ C) x := by
    have hp := log_koteljanskii (1 + x • H)
      (shifted_posDef hH.2.1 hx0 hx1) A B C hAB hAC hBC
    have hn : (1 + (-H)).PosSemidef := by simpa only [sub_eq_add_neg] using hH.2.2
    have hm := log_koteljanskii (1 + x • (-H))
      (shifted_posDef hn hx0 hx1) A B C hAB hAC hBC
    simp only [submatrix_add, submatrix_sub, submatrix_smul, submatrix_neg,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
      submatrix_one _ Subtype.val_injective, smul_neg, ← sub_eq_add_neg] at hp hm
    dsimp only [L, logPencil]
    linarith only [hp, hm]
  have hpoint : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      renyiWeight α x * L (A ∪ B ∪ C) x + renyiWeight α x * L B x ≤
        renyiWeight α x * L (A ∪ B) x + renyiWeight α x * L (B ∪ C) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (hk x hx.1.le hx.2)
      (weight_pos hα0 hα1 hx.1.le hx.2).le
  have hi := integral_mono_ae ((hm (A ∪ B ∪ C)).1.add (hm B).1)
    ((hm (A ∪ B)).1.add (hm (B ∪ C)).1) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add (hm (A ∪ B ∪ C)).1 (hm B).1,
    integral_add (hm (A ∪ B)).1 (hm (B ∪ C)).1] at hi
  have hUC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hc : (A ∪ B).card + (B ∪ C).card = (A ∪ B ∪ C).card + B.card := by
    rw [Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hBC,
      Finset.card_union_of_disjoint hUC, Finset.card_union_of_disjoint hAB]
    omega
  have hcr : ((A ∪ B).card : ℝ) + (B ∪ C).card = (A ∪ B ∪ C).card + B.card := by
    exact_mod_cast hc
  have hconst := congrArg (fun t : ℝ => t / 2 * Real.log 2) hcr
  rw [(hm (A ∪ B ∪ C)).2, (hm B).2, (hm (A ∪ B)).2, (hm (B ∪ C)).2]
  simp only [Fintype.card_coe] at *
  linarith only [hi, hconst]

#print axioms entropy_mixture
#print axioms strong_subadditivity

end D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA
