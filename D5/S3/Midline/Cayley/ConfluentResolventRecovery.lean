/- GID: D5/S3/Midline/Cayley/ConfluentResolventRecovery
   generality: G
   mirror-B: D5/B/S3/Midline/Cayley/ConfluentResolventRecovery
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Single-node stationary jets determine a polynomial from two leading coefficients. -/

module

public import OmegaBuild.Commands
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.Monomial
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-!
# Confluent resolvent recovery

Stationary jets at a single point determine a polynomial with fixed leading
and trace coefficients. Only the reference value and its derivative of the
observation order need be nonzero at that point.

The derivative-to-divisibility correspondence is classical Hermite
interpolation; see C. de Boor, *Divided Differences*, Surveys in Approximation
Theory 1 (2005), Proposition 7 and equation (9), arXiv:math/0502036.
-/

compile_only_with_mathlib

@[expose] public section

set_option autoImplicit false

open Polynomial

noncomputable section

namespace D5.S3.Midline.Cayley.ConfluentResolventRecovery

private theorem lift_stationary_ideal (D P : ℝ[X]) (a : ℝ) (r : ℕ)
    (hDroot : D.eval a = 0) (hP : P.eval a ≠ 0)
    (hW : (X - C a) ^ r ∣ D.derivative * P - D * P.derivative) :
    (X - C a) ^ (r + 1) ∣ D := by
  by_cases hD : D = 0
  · simp [hD]
  have hroot : D.IsRoot a := hDroot
  have hk : 0 < D.rootMultiplicity a := (rootMultiplicity_pos hD).mpr hroot
  have hder : D.derivative ≠ 0 := by
    intro hd
    have he := eq_C_of_derivative_eq_zero hd
    have hc : D.coeff 0 = 0 := by
      simpa only [eval_C] using
        (congrArg (fun S : ℝ[X] => S.eval a) he).symm.trans hDroot
    exact hD (by rw [he, hc, C_0])
  apply (le_rootMultiplicity_iff hD).mp
  by_contra hle
  have hkr : D.rootMultiplicity a ≤ r := by omega
  have hWk : (X - C a) ^ D.rootMultiplicity a ∣
      D.derivative * P - D * P.derivative :=
    (pow_dvd_pow (X - C a) hkr).trans hW
  have hprod : (X - C a) ^ D.rootMultiplicity a ∣ D.derivative * P := by
    simpa only [sub_add_cancel] using
      dvd_add hWk ((D.pow_rootMultiplicity_dvd a).mul_right P.derivative)
  have hnot : ¬ (X - C a) ∣ P := fun hd => hP ((dvd_iff_isRoot.mp hd) : P.eval a = 0)
  have hcop : IsCoprime ((X - C a) ^ D.rootMultiplicity a) P :=
    ((irreducible_X_sub_C a).coprime_pow_of_not_dvd (D.rootMultiplicity a) hnot).symm
  have hdd := hcop.dvd_of_dvd_mul_right hprod
  have hm := (le_rootMultiplicity_iff hder).mpr hdd
  rw [derivative_rootMultiplicity_of_root hroot] at hm
  omega

private theorem eq_zero_of_stationary_ideal (H P : ℝ[X]) (a : ℝ) (r : ℕ)
    (hdeg : H.natDegree < r) (hP : P.eval a ≠ 0)
    (hPr : ((Polynomial.derivative^[r]) P).eval a ≠ 0)
    (hW : (X - C a) ^ r ∣ H.derivative * P - H * P.derivative) : H = 0 := by
  let c : ℝ := H.eval a / P.eval a
  let D : ℝ[X] := H - C c * P
  have hDroot : D.eval a = 0 := by
    dsimp [D, c]
    simp only [eval_sub, eval_mul, eval_C]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hP).symm
  have hid : D.derivative * P - D * P.derivative =
      H.derivative * P - H * P.derivative := by
    simp only [D, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
    ring
  have hDp := lift_stationary_ideal D P a r hDroot hP (hid.symm ▸ hW)
  have hDr : ((Polynomial.derivative^[r]) D).eval a = 0 := by
    apply dvd_iff_isRoot.mp
    have hd := pow_sub_dvd_iterate_derivative_of_pow_dvd r hDp
    simpa only [Nat.add_sub_cancel_left, pow_one] using hd
  have hHder : (Polynomial.derivative^[r]) H = 0 := iterate_derivative_eq_zero hdeg
  have hc : c = 0 := by
    have hz : -(c * ((Polynomial.derivative^[r]) P).eval a) = 0 := by
      simpa only [D, iterate_derivative_sub, iterate_derivative_C_mul,
        hHder, eval_sub, eval_neg, eval_zero, eval_mul, eval_C, zero_sub] using hDr
    exact (mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_right hPr
  have hHp : (X - C a) ^ (r + 1) ∣ H := by simpa only [D, hc, C_0, zero_mul, sub_zero] using hDp
  by_contra hH
  have hd := natDegree_le_of_dvd hHp hH
  simp only [natDegree_pow, natDegree_X_sub_C, Nat.mul_one] at hd
  omega

/-- Leading and trace coefficients, and `n-1` stationary jets when `n ≥ 2`,
determine a polynomial of degree
at most `n` with prescribed leading and trace coefficients. Only `P(a)` and
`P`'s derivative of order `n-1` must be nonzero; no condition is imposed on `Q(a)`.
For `n ≤ 1`, the two coefficients already determine the polynomial. -/
theorem eq_of_stationary_jets_at (P Q : ℝ[X]) (n : ℕ) (a : ℝ)
    (hPdeg : P.natDegree ≤ n) (hQdeg : Q.natDegree ≤ n)
    (htop : P.coeff n = Q.coeff n) (htrace : P.coeff (n - 1) = Q.coeff (n - 1))
    (hP : P.eval a ≠ 0) (hPr : ((Polynomial.derivative^[n - 1]) P).eval a ≠ 0)
    (hjets : ∀ k < n - 1, ((Polynomial.derivative^[k])
      (Q.derivative * P - Q * P.derivative)).eval a = 0) : P = Q := by
  by_cases hn : 2 ≤ n
  · have hd0 : (Q - P).natDegree ≤ n :=
      (natDegree_sub_le Q P).trans (max_le hQdeg hPdeg)
    have hd1 : (Q - P).natDegree ≤ n - 1 :=
      natDegree_le_pred hd0 (by simp only [coeff_sub, htop, sub_self])
    have hd2 : (Q - P).natDegree < n - 1 := by
      have hd := natDegree_le_pred hd1 (by simp only [coeff_sub, htrace, sub_self])
      omega
    have hpow : (X - C a) ^ (n - 1) ∣ Q.derivative * P - Q * P.derivative := by
      by_cases hW : Q.derivative * P - Q * P.derivative = 0
      · simp only [hW, dvd_zero]
      apply (le_rootMultiplicity_iff hW).mp
      have hm := lt_rootMultiplicity_of_isRoot_iterate_derivative hW
        (n := n - 2) (fun k hk => hjets k (by omega))
      omega
    have hid : (Q - P).derivative * P - (Q - P) * P.derivative =
        Q.derivative * P - Q * P.derivative := by rw [derivative_sub]; ring
    have hz := eq_zero_of_stationary_ideal (Q - P) P a (n - 1) hd2 hP hPr
      (hid.symm ▸ hpow)
    exact (sub_eq_zero.mp hz).symm
  · apply Polynomial.ext
    intro k
    by_cases hk : k = n
    · subst k
      exact htop
    by_cases hk' : k = n - 1
    · subst k
      exact htrace
    have hnk : n < k := by omega
    rw [coeff_eq_zero_of_natDegree_lt (hPdeg.trans_lt hnk),
      coeff_eq_zero_of_natDegree_lt (hQdeg.trans_lt hnk)]

end D5.S3.Midline.Cayley.ConfluentResolventRecovery
