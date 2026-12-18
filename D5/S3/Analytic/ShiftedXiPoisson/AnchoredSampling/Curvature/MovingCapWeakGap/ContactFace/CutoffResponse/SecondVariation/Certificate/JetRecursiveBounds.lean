/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/JetRecursiveBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Jet Recursive Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetCoefficientRecurrence
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.DegreeWindow
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CheckedSqrtCandidate

open Finset Finsupp MvPowerSeries
open NymanTaylor (boundedSum_sound)

namespace NymanTaylor

private def cacheJet {d : ℕ} (n : ℕ) (I : JetBounds (Fin d)) : JetBounds (Fin d) :=
  I.materialize (monomialWindow d n)

private theorem cacheJet_sound {d n : ℕ} {I : JetBounds (Fin d)} {p : MvPowerSeries (Fin d) ℝ}
    (hI : I.Encloses p n) : (cacheJet n I).Encloses p n :=
  JetBounds.materialize_sound _ (fun m hm => (mem_monomialWindow m).mpr hm) hI

def reciprocalBounds {d : ℕ} (I : JetBounds (Fin d)) (bits : ℕ) : ℕ → JetBounds (Fin d)
  | 0 => JetBounds.constant (constantBounds 0)
  | n+1 =>
    let prev := reciprocalBounds I bits n
    cacheJet (n+1) fun m =>
      if m = 0 then (I 0).inv.dyadic bits
      else
        let residual := boundedSum (reciprocalResidualIndices m) fun ab => (I ab.1).mul (prev ab.2)
        (((constantBounds 0).sub residual).mul (I 0).inv).dyadic bits

theorem reciprocalBounds_sound {d n : ℕ} {I : JetBounds (Fin d)} {p : MvPowerSeries (Fin d) ℝ}
    (hI : I.Encloses p n) (hn : 0 < n) (hZero : (I 0).avoidsZero = true) (bits : ℕ) :
    (reciprocalBounds I bits n).Encloses p⁻¹ n := by
  have hConstant : (I 0).Holds p.constantCoeff := by
    simpa [coeff_zero_eq_constantCoeff] using hI 0 (by simpa using hn)
  have hInv := Bounds.inv_sound hConstant hZero
  have hNonzero : p.constantCoeff ≠ 0 := by
    rcases of_decide_eq_true hZero with hp | hm
    · exact ((show (0:ℝ) < (I 0).lo by exact_mod_cast hp).trans_le hConstant.1).ne'
    · exact (hConstant.2.trans_lt (show ((I 0).hi:ℝ) < 0 by exact_mod_cast hm)).ne
  suffices h : ∀ k ≤ n, (reciprocalBounds I bits k).Encloses p⁻¹ k by exact h n le_rfl
  intro k
  induction k with
  | zero => intro _ m hm; omega
  | succ k ih =>
    intro hk
    rw [reciprocalBounds]
    apply cacheJet_sound
    intro m hm
    by_cases hm0 : m = 0
    · subst m
      simpa only [ite_true, eq_self, coeff_zero_eq_constantCoeff, constantCoeff_inv] using
        Bounds.of_refines hInv (Bounds.dyadic_refines bits (I 0).inv)
    · simp only [ite_eq_right hm0, reciprocalCoefficient hNonzero hm0, div_eq_mul_inv]
      have hPrev := ih (Nat.le_trans (Nat.le_succ _) hk)
      have hRes := boundedSum_sound (s := reciprocalResidualIndices m) fun ab hab => by
        have hRight := reciprocalResidual_degree hab
        have hSum : ab.1+ab.2 = m :=
          mem_antidiagonal.mp (coefficientSplits_eq_antidiagonal m ▸ mem_of_mem_erase hab)
        have hLeft : ab.1 ≤ m := by rw [← hSum]; exact le_add_of_nonneg_right (by simp)
        exact Bounds.mul_sound (hI ab.1 (((degree_mono hLeft).trans_lt hm).trans_le hk))
          (hPrev ab.2 (by omega))
      have h := Bounds.mul_sound (Bounds.sub_sound (constantBounds_sound 0) hRes) hInv
      simpa only [Rat.cast_zero, zero_sub] using Bounds.of_refines h (Bounds.dyadic_refines bits _)

def squareRootBounds {d : ℕ} (I : JetBounds (Fin d)) (root : Bounds) (bits : ℕ) :
    ℕ → JetBounds (Fin d)
  | 0 => JetBounds.constant (constantBounds 0)
  | n+1 =>
    let prev := squareRootBounds I root bits n
    cacheJet (n+1) fun m =>
      if m = 0 then root
      else
        let residual := boundedSum (squareRootResidualIndices m) fun ab => (prev ab.1).mul (prev ab.2)
        (((I m).sub residual).mul ((constantBounds 2).mul root).inv).dyadic bits

theorem squareRootBounds_sound {d n : ℕ} {I : JetBounds (Fin d)} {root : Bounds}
    {p q : MvPowerSeries (Fin d) ℝ}
    (hI : I.Encloses p n) (hSquare : q*q = p)
    (hRoot : root.Holds q.constantCoeff)
    (hRoot0 : ((constantBounds 2).mul root).avoidsZero = true)
    (hNonzero : q.constantCoeff ≠ 0) (bits : ℕ) :
    (squareRootBounds I root bits n).Encloses q n := by
  have hInv := Bounds.inv_sound (Bounds.mul_sound (constantBounds_sound 2) hRoot) hRoot0
  suffices h : ∀ k ≤ n, (squareRootBounds I root bits k).Encloses q k by exact h n le_rfl
  intro k
  induction k with
  | zero => intro _ m hm; omega
  | succ k ih =>
    intro hk
    rw [squareRootBounds]
    apply cacheJet_sound
    intro m hm
    by_cases hm0 : m = 0
    · subst m
      simpa only [ite_true, eq_self, coeff_zero_eq_constantCoeff] using hRoot
    · simp only [ite_eq_right hm0, squareRootCoefficient hSquare hNonzero hm0, div_eq_mul_inv]
      have hPrev := ih (Nat.le_trans (Nat.le_succ _) hk)
      have hRes := boundedSum_sound (s := squareRootResidualIndices m) fun ab hab => by
        obtain ⟨h₁,h₂⟩ := squareRootResidual_degrees hab
        exact Bounds.mul_sound (hPrev ab.1 (by omega)) (hPrev ab.2 (by omega))
      have h := Bounds.mul_sound (Bounds.sub_sound (hI m (hm.trans_le hk)) hRes) hInv
      simpa only [Rat.cast_ofNat] using Bounds.of_refines h (Bounds.dyadic_refines bits _)


end NymanTaylor
