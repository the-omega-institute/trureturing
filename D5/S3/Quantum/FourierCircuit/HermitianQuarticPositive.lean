/- GID: D5/S3/Quantum/FourierCircuit/HermitianQuarticPositive
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/HermitianQuarticPositive
   mirror-E: none(waiver:literal-four-dimensional-spectral-positivity-adapter)
   anchors: []
   utility: none
   digest: A literal four-dimensional Hermitian operator is positive semidefinite exactly when every coefficient of its shifted real quartic determinant is nonnegative. -/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MUB.HermitianQuarticPositive
open Matrix
open scoped ComplexOrder

def quartic (a b c d x : ℝ) : ℝ := x^4 + a*x^3 + b*x^2 + c*x + d

private theorem split_iff (a b c d : ℝ) (e : Fin 4 → ℝ)
    (he : ∀ x, quartic a b c d x = ∏ j, (x + e j)) :
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ↔ ∀ j, 0 ≤ e j := by
  constructor
  · rintro ⟨ha,hb,hc,hd⟩ j
    by_contra! h
    have hz := he (-e j)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (neg_add_cancel _)] at hz
    have hp : 0 < quartic a b c d (-e j) := by
      have hh : 0 < -e j := neg_pos.mpr h
      unfold quartic
      positivity
    exact hp.ne' hz
  · intro h
    generalize h₀ : e 0 = p
    generalize h₁ : e 1 = q
    generalize h₂ : e 2 = r
    generalize h₃ : e 3 = s
    have hp : 0 ≤ p := h₀ ▸ h 0
    have hq : 0 ≤ q := h₁ ▸ h 1
    have hr : 0 ≤ r := h₂ ▸ h 2
    have hs : 0 ≤ s := h₃ ▸ h 3
    simp only [Fin.prod_univ_four, h₀,h₁,h₂,h₃] at he
    have e0 := he 0
    have e1 := he 1
    have em := he (-1)
    have e2 := he 2
    unfold quartic at e0 e1 em e2
    have hb : b = p*q+p*r+p*s+q*r+q*s+r*s := by
      linear_combination (e1+em)/2-e0
    have hc : c = p*q*r+p*q*s+p*r*s+q*r*s := by
      linear_combination (2/3:ℝ)*(e1-em) - (e2-4*((e1+em)/2-e0)-e0)/6
    have ha : a = p+q+r+s := by
      linear_combination (e1-em)/2 - ((2/3:ℝ)*(e1-em) - (e2-4*((e1+em)/2-e0)-e0)/6)
    have hd : d = p*q*r*s := by simpa using e0
    rw [ha,hb,hc,hd]
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩

/-- For the literal Hermitian matrix, no signed diagonal frame is required:
the coefficients of det(xI + M) are simultaneously nonnegative iff M is PSD. -/
theorem positive_iff_quartic_coefficients
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M.IsHermitian) (a b c d : ℝ)
    (hdet : ∀ x : ℝ, ((x:ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + M).det =
      (quartic a b c d x : ℂ)) :
    M.PosSemidef ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d := by
  have hs (x : ℝ) : quartic a b c d x = ∏ j, (x + hM.eigenvalues j) := by
    have hc := Matrix.eval_charpoly M (-(x:ℂ))
    have hshift : Matrix.scalar (Fin 4) (-(x:ℂ)) - M =
        -((x:ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + M) := by
      ext i j
      by_cases h : i=j
      · subst j
        simp [Matrix.scalar]
        ring
      · simp [Matrix.scalar,h]
    rw [hshift, Matrix.det_neg, hdet, hM.charpoly_eq] at hc
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Fintype.card_fin, Fin.prod_univ_four] at hc
    rw [Fin.prod_univ_four]
    apply Complex.ofReal_injective
    push_cast
    linear_combination -hc
  exact hM.posSemidef_iff_eigenvalues_nonneg.trans (split_iff a b c d hM.eigenvalues hs).symm

#print axioms positive_iff_quartic_coefficients
end MUB.HermitianQuarticPositive
