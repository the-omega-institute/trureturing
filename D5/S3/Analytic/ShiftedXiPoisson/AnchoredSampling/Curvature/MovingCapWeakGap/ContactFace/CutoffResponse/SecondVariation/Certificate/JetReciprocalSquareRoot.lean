/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/JetReciprocalSquareRoot
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Jet Reciprocal Square Root for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetBoundsExpression
import Mathlib.RingTheory.PowerSeries.Binomial

open Finset Finsupp MvPowerSeries

namespace NymanTaylor

variable {ι : Type*}

private theorem binomialFormalSeries_eq (a : ℝ) :
    binomialFormalSeries a = PowerSeries.binomialSeries ℝ a := by
  ext j
  simp [binomialFormalSeries]

private theorem normalizedBinomial_add (a b : ℝ) (p : MvPowerSeries ι ℝ) :
    normalizedBinomial p.constantCoeff (a+b) p =
      normalizedBinomial p.constantCoeff a p * normalizedBinomial p.constantCoeff b p := by
  let q := (p-C p.constantCoeff)*C p.constantCoeff⁻¹
  have hq : q.constantCoeff = 0 := by simp [q]
  have hs := hasSubst_of_constantCoeff_zero (a := fun _ : Unit => q) (fun _ => hq)
  unfold normalizedBinomial
  simp only [binomialFormalSeries_eq]
  rw [PowerSeries.binomialSeries_add]
  let B (x : ℝ) : MvPowerSeries Unit ℝ := PowerSeries.binomialSeries ℝ x
  change (B a * B b).subst (fun _ => q) = (B a).subst (fun _ => q) * (B b).subst (fun _ => q)
  simp only [← substAlgHom_apply hs, map_mul]

private theorem normalizedBinomial_one (p : MvPowerSeries ι ℝ) :
    normalizedBinomial p.constantCoeff 1 p = 1+(p-C p.constantCoeff)*C p.constantCoeff⁻¹ := by
  let q := (p-C p.constantCoeff)*C p.constantCoeff⁻¹
  have hq : q.constantCoeff = 0 := by simp [q]
  have hs := hasSubst_of_constantCoeff_zero (a := fun _ : Unit => q) (fun _ => hq)
  unfold normalizedBinomial
  rw [binomialFormalSeries_eq, ← Nat.cast_one (R := ℝ), PowerSeries.binomialSeries_nat, pow_one]
  change (1 + (X () : MvPowerSeries Unit ℝ)).subst (fun _ => q) = 1+q
  rw [← substAlgHom_apply hs, map_add, map_one, substAlgHom_apply, subst_X hs]

private theorem normalizedBinomial_zero (p : MvPowerSeries ι ℝ) :
    normalizedBinomial p.constantCoeff 0 p = 1 := by
  let q := (p-C p.constantCoeff)*C p.constantCoeff⁻¹
  have hq : q.constantCoeff = 0 := by simp [q]
  have hs := hasSubst_of_constantCoeff_zero (a := fun _ : Unit => q) (fun _ => hq)
  unfold normalizedBinomial
  rw [binomialFormalSeries_eq, PowerSeries.binomialSeries_zero]
  rw [← substAlgHom_apply hs, map_one]

private theorem scaled_normalizedBinomial_one (p : MvPowerSeries ι ℝ)
    (hp : p.constantCoeff ≠ 0) : C p.constantCoeff * normalizedBinomial p.constantCoeff 1 p = p := by
  rw [normalizedBinomial_one, mul_add, mul_one, mul_comm (C p.constantCoeff),
      mul_assoc, ← map_mul, inv_mul_cancel₀ hp, map_one, mul_one, add_sub_cancel]

theorem inverseBinomial_eq_inv (p : MvPowerSeries ι ℝ) (hp : p.constantCoeff ≠ 0) :
    C p.constantCoeff⁻¹ * normalizedBinomial p.constantCoeff (-1) p = p⁻¹ := by
  symm
  apply (MvPowerSeries.inv_eq_iff_mul_eq_one hp).mpr
  have h := normalizedBinomial_add (-1) 1 p
  rw [neg_add_cancel, normalizedBinomial_zero] at h
  calc
    (C p.constantCoeff⁻¹ * normalizedBinomial p.constantCoeff (-1) p) * p =
        normalizedBinomial p.constantCoeff (-1) p * normalizedBinomial p.constantCoeff 1 p := by
      have hp' := scaled_normalizedBinomial_one p hp
      conv_lhs =>
        arg 2
        rw [← hp']
      calc
        _ = (C p.constantCoeff⁻¹ * C p.constantCoeff) *
            (normalizedBinomial p.constantCoeff (-1) p * normalizedBinomial p.constantCoeff 1 p) := by ring
        _ = _ := by rw [← map_mul, inv_mul_cancel₀ hp, map_one, one_mul]
    _ = 1 := h.symm

theorem sqrtBinomial_mul_self (p : MvPowerSeries ι ℝ) (hp : 0 < p.constantCoeff) :
    let q := C √p.constantCoeff * normalizedBinomial p.constantCoeff (1/2) p
    q*q = p := by
  intro q
  have h := normalizedBinomial_add (1/2) (1/2) p
  rw [show (1/2:ℝ)+(1/2)=1 by norm_num] at h
  calc
    q*q = (C √p.constantCoeff * C √p.constantCoeff) *
        (normalizedBinomial p.constantCoeff (1/2) p * normalizedBinomial p.constantCoeff (1/2) p) := by
      dsimp only [q]
      ac_rfl
    _ = p := by
      rw [← h, ← map_mul, Real.mul_self_sqrt hp.le, scaled_normalizedBinomial_one p hp.ne']


end NymanTaylor
