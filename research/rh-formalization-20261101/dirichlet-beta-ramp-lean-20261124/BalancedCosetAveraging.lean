import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! Character cancellation and positive-kernel bounds for coset-balanced tops. -/

open scoped BigOperators ComplexConjugate

namespace BalancedCosetAveraging

/-- Equal numbers of tops in each coset give uniform differences after averaging
over the subgroup of outer translates. The thick shift can be arbitrary. -/
theorem sum_balanced_top_sub_outer
    {H Q A : Type*} [AddCommGroup H] [Fintype H] [Fintype Q] [AddCommMonoid A]
    (K : AddSubgroup H) [Fintype K] (r : Q → H) (e : Q × K ≃ H)
    (he : ∀ q k, e (q, k) = r q + (k : H))
    (m : ℕ) (top : Q → Fin m → K) (s : H) (F : H → A) :
    (∑ j : Fin m, ∑ q : Q, ∑ u : K, F (r q + (top q j : H) - (u : H) - s)) =
      m • ∑ h : H, F h := by
  classical
  have hcoset (j : Fin m) (q : Q) :
      (∑ u : K, F (r q + (top q j : H) - (u : H) - s)) =
        ∑ k : K, F (r q + (k : H) - s) := by
    apply Fintype.sum_equiv (Equiv.subLeft (top q j))
    intro u
    change F (r q + (top q j : H) - (u : H) - s) =
      F (r q + (((top q j) - u : K) : H) - s)
    rw [AddSubgroup.coe_sub, add_sub_assoc]
  have hfull : (∑ q : Q, ∑ k : K, F (r q + (k : H) - s)) = ∑ h : H, F h := by
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (e.trans (Equiv.subRight s))
    rintro ⟨q, k⟩
    change F (r q + (k : H) - s) = F (e (q, k) - s)
    rw [he]
  simp only [hcoset, hfull, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- A balanced top set annihilates every nontrivial character that survives
averaging over the subgroup. This cancels the extra characters at a fixed cutoff. -/
theorem sum_balanced_top_character_eq_zero
    {H Q : Type*} [AddCommGroup H] [Finite H] [Fintype Q]
    (K : AddSubgroup H) [Finite K] (r : Q → H) (e : Q × K ≃ H)
    (he : ∀ q k, e (q, k) = r q + (k : H))
    (m : ℕ) (top : Q → Fin m → K) (χ : AddChar H ℂ)
    (hχ : χ ≠ 0) (hK : ∀ k : K, χ k = 1) :
    ∑ j : Fin m, ∑ q : Q, χ (r q + (top q j : H)) = 0 := by
  let := Fintype.ofFinite H
  let := Fintype.ofFinite K
  have hsum := sum_balanced_top_sub_outer K r e he m top 0 χ
  rw [AddChar.sum_eq_zero_iff_ne_zero.mpr hχ, nsmul_zero] at hsum
  have hterm (j : Fin m) (q : Q) (u : K) :
      χ (r q + (top q j : H) - (u : H) - 0) = χ (r q + (top q j : H)) := by
    rw [sub_zero, sub_eq_add_neg, AddChar.map_add_eq_mul, ← AddSubgroup.coe_neg, hK, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Each outer coset may use its own quota. Equality of quotas is needed only
among its inner cosets, so the outer distribution can remain nonuniform. -/
theorem sum_nested_balanced_top_character_eq_zero
    {H Q R : Type*} [AddCommGroup H] [Fintype Q] [Fintype R]
    (A : AddSubgroup H) [Finite A] (V : AddSubgroup A) [Finite V]
    (outer : Q → H) (inner : R → A) (e : R × V ≃ A)
    (he : ∀ r v, e (r, v) = inner r + (v : A))
    (quota : Q → ℕ) (top : (q : Q) → R → Fin (quota q) → V)
    (χ : AddChar H ℂ) (hA : χ.compAddMonoidHom A.subtype ≠ 0)
    (hV : ∀ v : V, χ ((v : A) : H) = 1) :
    ∑ q : Q, ∑ j : Fin (quota q), ∑ r : R,
      χ (outer q + ((inner r + (top q r j : A) : A) : H)) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro q _
  have hq := sum_balanced_top_character_eq_zero V inner e he (quota q) (top q)
    (χ.compAddMonoidHom A.subtype) hA hV
  change (∑ j : Fin (quota q), ∑ r : R, χ ((inner r + (top q r j : A) : A) : H)) = 0 at hq
  simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum]
  rw [hq, mul_zero]

/-- A nonnegative kernel pays its total mass when the cutoff moves by
different amounts at different tops. No count of characters enters the bound. -/
theorem weighted_subgroup_convolution_sub_mean_le
    {H Q : Type*} [AddCommGroup H] [Fintype H] [Fintype Q] [Nonempty Q]
    (V : AddSubgroup H) [Fintype V] (r : Q → H) (e : Q × V ≃ H)
    (he : ∀ q v, e (q, v) = r q + (v : H))
    (m : ℕ) (top : Q → Fin m → V) (s : H) (k : H → ℝ) (hk : ∀ h, 0 ≤ k h)
    (motion : Fin m → Q → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hmove : ∀ j q, |motion j q| ≤ D) :
    |∑ j : Fin m, ∑ q : Q, motion j q *
      ((∑ u : V, k (r q + (top q j : H) - (u : H) - s)) -
        (∑ h : H, k h) / Fintype.card Q)| ≤ 2 * D * (m * ∑ h : H, k h) := by
  classical
  let mass := ∑ h : H, k h
  let mean : ℝ := mass / Fintype.card Q
  let convolution (j : Fin m) (q : Q) := ∑ u : V, k (r q + (top q j : H) - (u : H) - s)
  have hc : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 ≤ mean := div_nonneg (Finset.sum_nonneg fun h _ => hk h) hc.le
  have htotal : (∑ j : Fin m, ∑ q : Q, convolution j q) = m * mass := by
    simpa only [convolution, mass, nsmul_eq_mul] using sum_balanced_top_sub_outer V r e he m top s k
  have hmean : (∑ _j : Fin m, ∑ _q : Q, mean) = m * mass := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ mass hc.ne']
  change |∑ j : Fin m, ∑ q : Q, motion j q * (convolution j q - mean)| ≤ _
  calc
    _ ≤ ∑ j : Fin m, ∑ q : Q, |motion j q * (convolution j q - mean)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ j : Fin m, ∑ q : Q, D * (convolution j q + mean) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q _ => ?_
      have hq : 0 ≤ convolution j q := Finset.sum_nonneg fun u _ => hk _
      rw [abs_mul]
      exact mul_le_mul (hmove j q)
        (by simpa only [abs_of_nonneg hq, abs_of_nonneg hm] using abs_sub (convolution j q) mean)
        (abs_nonneg _) hD
    _ = _ := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [htotal, hmean]
      ring

/-- The finite Fourier energy of cutoff displacements equals the underlying
displacement energy with the cardinality normalization shown here. -/
theorem cutoff_displacement_fourier_energy {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (f : Q → ℝ) :
    (∑ χ : AddChar Q ℂ, ‖∑ q : Q, (f q : ℂ) * χ q‖ ^ 2) =
      (Fintype.card Q : ℝ) * ∑ q : Q, f q ^ 2 := by
  classical
  have hkernel (a b : Q) :
      (∑ χ : AddChar Q ℂ, χ a * conj (χ b)) =
        if a = b then (Fintype.card Q : ℂ) else 0 := by
    simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
    simpa only [sub_eq_zero] using (AddChar.sum_apply_eq_ite (a - b))
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ χ : AddChar Q ℂ, ∑ a : Q, ∑ b : Q,
        (f a : ℂ) * (f b : ℂ) * (χ a * conj (χ b)) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [← Complex.mul_conj']
      simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a : Q, ∑ b : Q, (f a : ℂ) * (f b : ℂ) *
        (if a = b then (Fintype.card Q : ℂ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum, hkernel]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl]
        ring
      · intro b _ hab
        rw [if_neg (Ne.symm hab), mul_zero]
      · simp

/-- Uniformly bounded cutoff displacements pay the Fourier `ℓ²` norm of the
linear coefficients, including when only a subset of the characters is used. -/
theorem cutoff_displacement_correlation_le {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (f : Q → ℝ) (hf : ∀ q, |f q| ≤ 1) (a : AddChar Q ℂ → ℂ) :
    ‖∑ χ : AddChar Q ℂ, a χ * ((∑ q : Q, (f q : ℂ) * χ q) / Fintype.card Q)‖ ≤
      Real.sqrt (∑ χ : AddChar Q ℂ, ‖a χ‖ ^ 2) := by
  classical
  let d (χ : AddChar Q ℂ) := (∑ q : Q, (f q : ℂ) * χ q) / Fintype.card Q
  have hc : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have henergy : (∑ χ : AddChar Q ℂ, ‖d χ‖ ^ 2) ≤ 1 := by
    simp only [d, norm_div, div_pow, Complex.norm_natCast, ← Finset.sum_div]
    rw [cutoff_displacement_fourier_energy]
    apply (div_le_iff₀ (pow_pos hc 2)).mpr
    have hsq : (∑ q : Q, f q ^ 2) ≤ Fintype.card Q := by
      simpa using Finset.sum_le_sum
        (s := (Finset.univ : Finset Q)) (fun q _ => (sq_le_one_iff_abs_le_one _).mpr (hf q))
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_left hsq hc.le
  change ‖∑ χ : AddChar Q ℂ, a χ * d χ‖ ≤ _
  calc
    _ ≤ ∑ χ : AddChar Q ℂ, ‖a χ‖ * ‖d χ‖ := by
      simpa only [norm_mul] using norm_sum_le Finset.univ (fun χ => a χ * d χ)
    _ ≤ Real.sqrt (∑ χ : AddChar Q ℂ, ‖a χ‖ ^ 2) *
        Real.sqrt (∑ χ : AddChar Q ℂ, ‖d χ‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := by
      simpa only [Real.sqrt_one, mul_one] using
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy)
          (Real.sqrt_nonneg (∑ χ : AddChar Q ℂ, ‖a χ‖ ^ 2))

end BalancedCosetAveraging

#print axioms BalancedCosetAveraging.sum_balanced_top_sub_outer
#print axioms BalancedCosetAveraging.sum_balanced_top_character_eq_zero
#print axioms BalancedCosetAveraging.sum_nested_balanced_top_character_eq_zero
#print axioms BalancedCosetAveraging.weighted_subgroup_convolution_sub_mean_le
#print axioms BalancedCosetAveraging.cutoff_displacement_fourier_energy
#print axioms BalancedCosetAveraging.cutoff_displacement_correlation_le
