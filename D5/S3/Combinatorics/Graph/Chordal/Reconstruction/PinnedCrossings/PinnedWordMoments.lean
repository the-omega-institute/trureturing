/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedWordMoments
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Centered moments of uniform word-letter counts. -/

import OmegaBuild.Commands
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

compile_only_with_mathlib

/-! # Uniform averages on finite words -/

open scoped BigOperators

namespace SimpleGraph.WordCore

abbrev Word (A : Type*) (L : ℕ) := Fin L → A

section Mean

variable {A : Type*} [Fintype A] [Nonempty A]
variable {L : ℕ}

noncomputable def mean (f : Word A L → ℝ) : ℝ :=
  (∑ w, f w) / (Fintype.card (Word A L) : ℝ)

private theorem card_pos (L : ℕ) : (0 : ℝ) < Fintype.card (Word A L) := by
  exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty (Word A L))

theorem mean_const (r : ℝ) : mean (fun _ : Word A L => r) = r := by
  simp [mean]

theorem mean_add (f g : Word A L → ℝ) :
    mean (fun w => f w + g w) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

theorem mean_mul (r : ℝ) (f : Word A L → ℝ) :
    mean (fun w => r * f w) = r * mean f := by
  rw [mean, mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_sum {I : Type*} [Fintype I] (f : I → Word A L → ℝ) :
    mean (fun w => ∑ i, f i w) = ∑ i, mean (f i) := by
  unfold mean
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem mean_mono {f g : Word A L → ℝ} (h : ∀ w, f w ≤ g w) :
    mean f ≤ mean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => h w) (card_pos L).le

private theorem mean_cons (f : Word A (L + 1) → ℝ) :
    mean f = (∑ a : A, mean (fun w => f (Fin.cons a w))) / Fintype.card A := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (L + 1) => A)
  have hs : (∑ w, f w) = ∑ a : A, ∑ w : Word A L, f (Fin.cons a w) := by
    calc
      _ = ∑ x : A × Word A L, f (e x) := (e.sum_comp f).symm
      _ = _ := by rw [Fintype.sum_prod_type]; rfl
  have hc : Fintype.card (Word A (L + 1)) = Fintype.card A * Fintype.card (Word A L) := by
    rw [← Fintype.card_prod]
    exact (Fintype.card_congr e).symm
  simp only [mean, hs, hc, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, ← Finset.sum_mul]
  ring

theorem mean_sum_letters (f : A → ℝ) (h : ∑ a, f a = 0) :
    ∀ L, mean (fun w : Word A L => ∑ k, f (w k)) = 0
  | 0 => by simp [mean]
  | L + 1 => by
    rw [mean_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [mean_add, mean_const, mean_sum_letters f h L, add_zero]
    simp [h]

theorem mean_sum_letters_sq (f : A → ℝ) (h : ∑ a, f a = 0) :
    ∀ L, mean (fun w : Word A L => (∑ k, f (w k)) ^ 2) =
      L * ((∑ a, f a ^ 2) / Fintype.card A)
  | 0 => by simp [mean]
  | L + 1 => by
    rw [mean_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sq]
    simp_rw [mean_add, mean_const, mean_mul (2 * f _),
      mean_sum_letters f h L, mean_sum_letters_sq f h L, mul_zero, add_zero]
    have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_succ]
    field_simp
    ring

private theorem mean_abs_le_sqrt {f : Word A L → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : mean (fun w => f w ^ 2) ≤ D) :
    mean (fun w => |f w|) ≤ Real.sqrt D := by
  let n : ℝ := Fintype.card (Word A L)
  have hn : 0 < n := card_pos L
  have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun w => |f w|)
  simp only [sq_abs, Finset.card_univ] at hc
  change (∑ w : Word A L, |f w|) ^ 2 ≤ n * ∑ w : Word A L, f w ^ 2 at hc
  have h' : ∑ w : Word A L, f w ^ 2 ≤ D * n := (div_le_iff₀ hn).mp h
  have hsq : (mean (fun w => |f w|)) ^ 2 ≤ (Real.sqrt D) ^ 2 := by
    rw [Real.sq_sqrt hD, mean, div_pow]
    apply (div_le_iff₀ (by positivity : 0 < n ^ 2)).mpr
    calc
      _ ≤ n * ∑ w : Word A L, f w ^ 2 := hc
      _ ≤ n * (D * n) := mul_le_mul_of_nonneg_left h' hn.le
      _ = D * n ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _) hsq

end Mean

section Divergence

variable {A X : Type*} [Fintype A] [Nonempty A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem letter_sum [DecidableEq A] (p : A → X) (hp : ∑ a, p a = 0)
    {L : ℕ} (w : Word A L) :
    ∑ k, p (w k) = ∑ a, (∑ k, ((if w k = a then 1 else 0) -
                (Fintype.card A : ℝ)⁻¹)) • p a := by
  classical
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hp, smul_zero, sub_zero]
  simp [ite_smul]

/-- The total expected imbalance in word copying depends only on the number of
pinned letters. The variance is scalar, so the normed space is arbitrary. -/
theorem norm_sum_letters_mean_le (p : A → X) (hp : ∑ a, p a = 0)
    {L : ℕ} (hL : 0 < L) :
    mean (fun w : Word A L => ‖∑ k, p (w k)‖) ≤
      ((L : ℝ) / Fintype.card A) * Real.sqrt (((Fintype.card A : ℝ) - 1) / L) *
        ∑ a, ‖p a‖ := by
  classical
  let s : ℝ := Fintype.card A
  let b (a i : A) : ℝ := (if i = a then 1 else 0) - s⁻¹
  let t (a : A) (w : Word A L) : ℝ := ∑ k, b a (w k)
  have hs : 0 < s := by dsimp [s]; exact_mod_cast (Fintype.card_pos (α := A))
  have hs₁ : 1 ≤ s := by dsimp [s]; exact_mod_cast (Fintype.card_pos (α := A))
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hb (a : A) : ∑ i, b a i = 0 := by
    simp [b, Finset.sum_sub_distrib, nsmul_eq_mul, ← show (Fintype.card A : ℝ) = s from rfl,
      mul_inv_cancel₀ hs.ne']
  have hb₂ (a : A) : ∑ i, b a i ^ 2 = 1 - s⁻¹ := by
    let f (i : A) : ℝ := if i = a then 1 else 0
    change ∑ i, (f i - s⁻¹) ^ 2 = _
    have he (i : A) : (f i - s⁻¹) ^ 2 =
        f i - 2 * f i * s⁻¹ + (s⁻¹) ^ 2 := by
      by_cases h : i = a
      · rw [show f i = 1 by simp [f, h]]; ring
      · rw [show f i = 0 by simp [f, h]]; ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    have hf : ∑ i, f i = 1 := by simp [f]
    rw [hf]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change 1 - 2 * 1 * s⁻¹ + s * (s⁻¹) ^ 2 = _
    field_simp
    ring
  have hD : 0 ≤ (L : ℝ) * (s - 1) / s ^ 2 :=
    div_nonneg (mul_nonneg hL'.le (sub_nonneg.mpr hs₁)) (sq_nonneg s)
  have hmean (a : A) := mean_sum_letters_sq (b a) (hb a) L
  have hsqrt : Real.sqrt ((L : ℝ) * (s - 1) / s ^ 2) =
      ((L : ℝ) / s) * Real.sqrt ((s - 1) / L) := by
    have hsqrt₁ := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hs₁) hL'.le)
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hD, mul_pow, hsqrt₁]
    field_simp
  have hA (a : A) :
      mean (fun w => |t a w|) ≤ ((L : ℝ) / s) * Real.sqrt ((s - 1) / L) := by
    rw [← hsqrt]
    apply mean_abs_le_sqrt hD
    rw [show (fun w => (t a w)^2) = (fun w => (∑ k, b a (w k))^2) from rfl,
      hmean a, hb₂]
    change (L : ℝ) * ((1 - s⁻¹) / s) ≤ _
    apply le_of_eq
    field_simp
  calc
    _ ≤ mean (fun w : Word A L => ∑ a, ‖p a‖ * |t a w|) := mean_mono fun w => by
      rw [letter_sum p hp w]
      refine (norm_sum_le _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun a _ => by
        change ‖t a w • p a‖ = _
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
    _ = ∑ a, ‖p a‖ * mean (fun w => |t a w|) := by
      rw [mean_sum]
      simp_rw [mean_mul]
    _ ≤ ∑ a, (((L : ℝ) / s) * Real.sqrt ((s - 1) / L)) * ‖p a‖ := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hA a) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

end Divergence


end SimpleGraph.WordCore
