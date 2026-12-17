/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/JetTableCheck
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Jet Table Check for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetRecursiveBounds

open Finsupp MvPowerSeries
namespace NymanTaylor

def jetTableRefines {d : ℕ} (order : ℕ) (computed candidate : JetBounds (Fin d)) : Bool :=
  (monomialWindow d order).all fun m => (computed m).refines (candidate m)

theorem jetTableRefines_sound {d n : ℕ} {computed candidate : JetBounds (Fin d)}
    {p : MvPowerSeries (Fin d) ℝ} (h : computed.Encloses p n)
    (check : jetTableRefines n computed candidate = true) : candidate.Encloses p n := by
  intro m hm
  exact Bounds.of_refines (h m hm) ((List.all_eq_true.mp check) m ((mem_monomialWindow m).mpr hm))

def replayMul {d : ℕ} (n : ℕ) (lhs rhs candidate : JetBounds (Fin d)) : Bool :=
  jetTableRefines n (lhs.mul rhs) candidate

theorem replayMul_sound {d n : ℕ} {lhs rhs candidate : JetBounds (Fin d)}
    {p q : MvPowerSeries (Fin d) ℝ} (hp : lhs.Encloses p n) (hq : rhs.Encloses q n)
    (check : replayMul n lhs rhs candidate = true) : candidate.Encloses (p*q) n :=
  jetTableRefines_sound (JetBounds.mul_sound hp hq) check

def replayReciprocal {d : ℕ} (n : ℕ) (input candidate : JetBounds (Fin d)) : Bool :=
  (input 0).avoidsZero && (monomialWindow d n).all fun m =>
    let computed := if m = 0 then (input 0).inv
      else
        let residual := boundedSum (reciprocalResidualIndices m) fun pair =>
          (input pair.1).mul (candidate pair.2)
        ((constantBounds 0).sub residual).mul (input 0).inv
    computed.refines (candidate m)

open NymanTaylor (boundedSum_sound)

theorem replayReciprocal_sound {d n : ℕ} {input candidate : JetBounds (Fin d)}
    {p : MvPowerSeries (Fin d) ℝ} (hp : input.Encloses p n) (hn : 0 < n)
    (hCheck : replayReciprocal n input candidate = true) : candidate.Encloses p⁻¹ n := by
  rw [replayReciprocal, Bool.and_eq_true_iff] at hCheck
  obtain ⟨hAvoid, hAll⟩ := hCheck
  have hConst : (input 0).Holds p.constantCoeff := by
    simpa [coeff_zero_eq_constantCoeff] using hp 0 (by simpa using hn)
  have hInv := Bounds.inv_sound hConst hAvoid
  have hNonzero : p.constantCoeff ≠ 0 := by
    rcases of_decide_eq_true hAvoid with hPos | hNeg
    · exact ((show (0:ℝ) < (input 0).lo by exact_mod_cast hPos).trans_le hConst.1).ne'
    · exact (hConst.2.trans_lt (show ((input 0).hi:ℝ) < 0 by exact_mod_cast hNeg)).ne
  suffices h : ∀ degree m, Finsupp.degree m = degree → degree < n →
      (candidate m).Holds (p⁻¹.coeff m) by
    intro m hm
    exact h _ m rfl hm
  intro degree
  induction degree using Nat.strong_induction_on with
  | h degree ih =>
    intro m hmD hmN
    have hm : m.degree < n := hmD ▸ hmN
    have hTest := (List.all_eq_true.mp hAll) m ((mem_monomialWindow m).mpr hm)
    by_cases hm0 : m = 0
    · subst m
      simp only [eq_self, ite_true] at hTest
      rw [coeff_zero_eq_constantCoeff, constantCoeff_inv]
      exact Bounds.of_refines hInv hTest
    · simp only [ite_eq_right hm0] at hTest
      have hRes := boundedSum_sound (s := reciprocalResidualIndices m) fun pair hh => by
        have hLess := reciprocalResidual_degree hh
        have hEq : pair.1+pair.2 = m :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp (coefficientSplits_eq_antidiagonal m ▸ Finset.mem_of_mem_erase hh)
        have hLe : pair.1 ≤ m := by rw [← hEq]; exact le_add_of_nonneg_right (by simp)
        exact Bounds.mul_sound (hp _ ((degree_mono hLe).trans_lt hm))
          (ih _ (hmD ▸ hLess) _ rfl (hLess.trans hm))
      rw [reciprocalCoefficient hNonzero hm0, div_eq_mul_inv]
      simpa only [Rat.cast_zero, zero_sub] using
        Bounds.of_refines (Bounds.mul_sound (Bounds.sub_sound (constantBounds_sound 0) hRes) hInv) hTest

def replaySquareRoot {d : ℕ} (n : ℕ) (input candidate : JetBounds (Fin d)) : Bool :=
  let head := candidate 0
  let den := (constantBounds 2).mul head
  ((input 0).sqrtCheck head && den.avoidsZero) &&
    (monomialWindow d n).all fun m =>
      if m = 0 then true
      else
        let tail := boundedSum (squareRootResidualIndices m) fun pair =>
          (candidate pair.1).mul (candidate pair.2)
        (((input m).sub tail).mul den.inv).refines (candidate m)

theorem replaySquareRoot_sound {d n : ℕ} {input candidate : JetBounds (Fin d)}
    {p q : MvPowerSeries (Fin d) ℝ} (hp : input.Encloses p n) (hn : 0 < n)
    (hSquare : q*q = p) (hQ : q.constantCoeff = Real.sqrt p.constantCoeff)
    (hCheck : replaySquareRoot n input candidate = true) : candidate.Encloses q n := by
  simp only [replaySquareRoot, Bool.and_eq_true_iff] at hCheck
  obtain ⟨⟨hSqrt, hAvoid⟩, hAll⟩ := hCheck
  have hConst : (input 0).Holds p.constantCoeff := by
    simpa [coeff_zero_eq_constantCoeff] using hp 0 (by simpa using hn)
  have hRoot : (candidate 0).Holds q.constantCoeff := hQ.symm ▸ Bounds.sqrt_sound hConst hSqrt
  have hDen := Bounds.mul_sound (constantBounds_sound 2) hRoot
  have hInv := Bounds.inv_sound hDen hAvoid
  have hNonzero : q.constantCoeff ≠ 0 := by
    have h : (2:ℝ)*q.constantCoeff ≠ 0 := by
      rcases of_decide_eq_true hAvoid with hPos | hNeg
      · exact ((show (0:ℝ) < ((constantBounds 2).mul (candidate 0)).lo by exact_mod_cast hPos).trans_le hDen.1).ne'
      · exact (hDen.2.trans_lt (show (((constantBounds 2).mul (candidate 0)).hi:ℝ) < 0 by exact_mod_cast hNeg)).ne
    exact (mul_ne_zero_iff.mp h).2
  suffices h : ∀ degree m, Finsupp.degree m = degree → degree < n →
      (candidate m).Holds (q.coeff m) by
    intro m hm
    exact h _ m rfl hm
  intro degree
  induction degree using Nat.strong_induction_on with
  | h degree ih =>
    intro m hmD hmN
    have hm : m.degree < n := hmD ▸ hmN
    by_cases hm0 : m = 0
    · subst m
      simpa only [coeff_zero_eq_constantCoeff] using hRoot
    · have hTest := (List.all_eq_true.mp hAll) m ((mem_monomialWindow m).mpr hm)
      simp only [ite_eq_right hm0] at hTest
      have hRes := boundedSum_sound (s := squareRootResidualIndices m) fun pair hh => by
        obtain ⟨hOne,hTwo⟩ := squareRootResidual_degrees hh
        exact Bounds.mul_sound (ih _ (hmD ▸ hOne) _ rfl (hOne.trans hm))
          (ih _ (hmD ▸ hTwo) _ rfl (hTwo.trans hm))
      rw [squareRootCoefficient hSquare hNonzero hm0, div_eq_mul_inv]
      simpa only [Rat.cast_ofNat] using
        Bounds.of_refines (Bounds.mul_sound (Bounds.sub_sound (hp m hm) hRes) hInv) hTest


end NymanTaylor
