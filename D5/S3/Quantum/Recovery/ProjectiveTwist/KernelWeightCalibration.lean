/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/KernelWeightCalibration
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/KernelWeightCalibration
   mirror-E: none(waiver:strict-fixed-source-kernel-weight-calibration)
   anchors: []
   utility: none
   digest: Coordinatewise contraction of the physical product Gram null vector makes the stationary norming rows equivalent to normalized signed kernel masses. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

namespace RTKernelWeightCalibration
local notation "𝒞" => starRingEnd ℂ
open scoped BigOperators

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Contract the actual physical product Gram null vector at a single row.
The masked diagonal restores the term omitted by the signed slack. -/
private theorem kernel_row_pairing (B H G K : ι → ι → ℂ) (a : ι → ℂ)
    (hB : ∀ i, B i i=0)
    (hSigned : ∀ i j, i≠j → B i j*𝒞 (H i j)=-(a i*𝒞 (a j)))
    (hDiag : ∀ i, G i i=1)
    (hK : ∀ i j, i≠j → K i j=2*H i j*G i j)
    (hNull : ∀ i, (∑ j, G i j*a j)=0) (i : ι) :
    ∑ j, B i j*𝒞 (K i j) = 2*(a i*𝒞 (a i)) := by
  have he (j : ι) :
      B i j*𝒞 (K i j) =
        -2*(a i*𝒞 (G i j*a j))+(if i=j then 2*(a i*𝒞 (a i)) else 0) := by
    by_cases hij : i=j
    · subst j
      simp [hB,hDiag]
    · simp only [hK i j hij,map_mul,map_ofNat,hij,ite_false,add_zero]
      calc
        _ = 2*(B i j*𝒞 (H i j))*𝒞 (G i j) := by ring
        _ = _ := by rw [hSigned i j hij]; ring
  have he' : (∑ j, -2*(a i*𝒞 (G i j*a j))) = 0 := by
    simp only [← Finset.mul_sum, ← map_sum, hNull, map_zero, mul_zero]
  simp_rw [he]
  rw [Finset.sum_add_distrib,he']
  simp

omit [DecidableEq ι] in
private theorem coherent_row_pairing (B K : ι → ι → ℂ) (q : ι → ℂ) (δ : ℂ) (i : ι)
    (hδr : 𝒞 δ=δ)
    (h : ∀ j, B i j * 𝒞 (K i j) =
       B i j * 𝒞 ((1-δ)+δ*q i*𝒞 (q j))) :
    ∑ j, B i j*𝒞 (K i j) =
      (1-δ)*(∑ j, B i j)+δ*𝒞 (q i)*(∑ j, B i j*q j) := by
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [h]
  simp only [map_add,map_sub,map_one,map_mul,Complex.conj_conj,hδr]
  ring

/-- In the physical product Gram and coherent gauges, contraction converts
each complex norming equation to an exact affine signed kernel mass equation. -/
theorem physical_calibrated_row_iff (B H G K : ι → ι → ℂ) (a q p : ι → ℂ)
    (δ : ℝ) (L : ℂ) (hδ : δ≠0)
    (hB : ∀ i, B i i=0)
    (hSigned : ∀ i j, i≠j → B i j*𝒞 (H i j)=-(a i*𝒞 (a j)))
    (hDiag : ∀ i, G i i=1)
    (hK : ∀ i j, i≠j → K i j=2*H i j*G i j)
    (hC : ∀ i j, i≠j → K i j=(1-(δ:ℂ))+(δ:ℂ)*q i*𝒞 (q j))
    (hNull : ∀ i, (∑ j, G i j*a j)=0)
    (hq : ∀ i, 𝒞 (q i)*q i=1) :
    (∀ i, L*(p i*q i)=(∑ j, B i j)*q i-(∑ j, B i j*q j)) ↔
    (∀ i, (∑ j, B i j)=(δ:ℂ)*L*p i+2*(a i*𝒞 (a i))) := by
  have hMass (i : ι) :
      2*(a i*𝒞 (a i)) =
        (1-(δ:ℂ))*(∑ j, B i j)+(δ:ℂ)*𝒞 (q i)*(∑ j, B i j*q j) := by
    rw [←kernel_row_pairing B H G K a hB hSigned hDiag hK hNull i]
    apply coherent_row_pairing B K q (δ:ℂ) i (Complex.conj_ofReal δ)
    intro j
    by_cases h : i=j
    · subst j
      simp [hB]
    · rw [hC i j h]
  constructor
  · intro hr i
    have ht : 𝒞 (q i)*(∑ j, B i j*q j)=(∑ j, B i j)-L*p i := calc
      _ = ((∑ j, B i j)-L*p i)*(𝒞 (q i)*q i) := by
        linear_combination (𝒞 (q i))*hr i
      _ = _ := by rw [hq i,mul_one]
    have h := hMass i
    rw [mul_assoc (δ:ℂ),ht] at h
    linear_combination -h
  · intro hr i
    have ht : 𝒞 (q i)*(∑ j, B i j*q j)=(∑ j, B i j)-L*p i := by
      apply mul_left_cancel₀ (show (δ:ℂ)≠0 by exact_mod_cast hδ)
      linear_combination -hMass i-hr i
    have hqi : 𝒞 (q i)≠0 := by
      intro h
      simpa [h] using hq i
    apply mul_left_cancel₀ hqi
    calc
      _ = L*p i*(𝒞 (q i)*q i) := by ring
      _ = 𝒞 (q i)*((∑ j, B i j)*q i-(∑ j, B i j*q j)) := by
        rw [mul_sub,mul_left_comm (𝒞 (q i)) (∑ j, B i j),hq i,ht]
        ring

omit [DecidableEq ι] in
private theorem mass_normalization (b n p : ι → ℂ)
    (δ L : ℂ) (hδ : δ≠0) (hL : L≠0) (hp : ∑ i,p i=1) :
    (∀ i,b i=δ*L*p i+2*n i) ↔
    L=(∑ j,(b j-2*n j))/δ ∧ ∀ i,p i=(b i-2*n i)/(∑ j,(b j-2*n j)) := by
  constructor
  · intro h
    have he (i : ι) : b i-2*n i=δ*L*p i := by
      rw [h i]
      ring
    have hsum : ∑ j,(b j-2*n j)=δ*L := by simp only [he,←Finset.mul_sum,hp,mul_one]
    rw [hsum]
    constructor
    · exact (eq_div_iff hδ).mpr (mul_comm L δ)
    · intro i
      exact (eq_div_iff (mul_ne_zero hδ hL)).mpr (by rw [he]; ring)
  · rintro ⟨hs,h⟩ i
    have hsum := (eq_div_iff hδ).mp hs
    have hne : (∑ j,(b j-2*n j))≠0 := by rw [←hsum]; exact mul_ne_zero hL hδ
    have he := (eq_div_iff hne).mp (h i)
    rw [←hsum] at he
    linear_combination -he

/-- Exact stationary row calibration without explicit phase variables in
the closing test: both the scalar and every weight are uniquely fixed by
the same signed mass vector. The coherent gauge hypotheses are still used
to identify the physical input (and are not reconstruction conclusions). -/
theorem physical_kernel_mass_calibration (B H G K : ι → ι → ℂ) (a q p : ι → ℂ)
    (δ : ℝ) (L : ℂ) (hδ : δ≠0) (hL : L≠0)
    (hB : ∀ i, B i i=0)
    (hSigned : ∀ i j, i≠j → B i j*𝒞 (H i j)=-(a i*𝒞 (a j)))
    (hDiag : ∀ i, G i i=1)
    (hK : ∀ i j, i≠j → K i j=2*H i j*G i j)
    (hC : ∀ i j, i≠j → K i j=(1-(δ:ℂ))+(δ:ℂ)*q i*𝒞 (q j))
    (hNull : ∀ i, (∑ j, G i j*a j)=0)
    (hq : ∀ i, 𝒞 (q i)*q i=1) (hp : ∑ i, p i=1) :
    let r (i : ι) := (∑ j, B i j)-2*(a i*𝒞 (a i))
    (∀ i, L*(p i*q i)=(∑ j, B i j)*q i-(∑ j, B i j*q j)) ↔
    L=(∑ j, r j)/(δ:ℂ) ∧ ∀ i, p i=r i/(∑ j, r j) := by
  exact (physical_calibrated_row_iff B H G K a q p δ L hδ hB hSigned hDiag hK hC hNull hq).trans
    (mass_normalization (fun i => ∑ j, B i j) (fun i => a i*𝒞 (a i)) p δ L
      (by exact_mod_cast hδ) hL hp)

end

end RTKernelWeightCalibration
