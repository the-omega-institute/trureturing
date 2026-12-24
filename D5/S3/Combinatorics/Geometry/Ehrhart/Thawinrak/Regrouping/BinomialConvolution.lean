/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/BinomialConvolution
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Binomial Convolution for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.CycleFactorIdentities
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde

set_option autoImplicit false

open Finset Polynomial
open scoped BigOperators

namespace ThawinrakRegroup

/-- The triangular change of basis in (54). -/
def kappa : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | m+1, c+1 => m.choose c
  | _, _ => 0

theorem kappa_zero_of_lt {m c : ℕ} (h : m < c) : kappa m c = 0 := by
  cases m <;> cases c <;> simp_all [kappa, Nat.choose_eq_zero_of_lt]

theorem multichoose_eq_kappa (y k B : ℕ) (hk : k ≤ B) :
    y.multichoose k = ∑ c : Fin (B + 1), kappa k c * y.choose c := by
  rw [Fin.sum_univ_eq_sum_range (fun c => kappa k c * y.choose c)]
  change _ = ∑ c ∈ range (B + 1), kappa k c * y.choose c
  rw [← sum_subset (range_mono (show k+1 ≤ B+1 by omega))]
  · cases k with
    | zero => simp [kappa]
    | succ m =>
      rw [Nat.multichoose_eq, show y + (m+1) - 1 = y+m by omega]
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [sum_range_succ' (fun c => y.choose c * m.choose (m+1-c)),
        sum_range_succ' (fun c => kappa (m+1) c * y.choose c)]
      simp only [kappa, zero_mul, add_zero, Nat.choose_zero_right, one_mul,
        Nat.sub_zero, Nat.choose_eq_zero_of_lt (show m < m+1 by omega)]
      apply sum_congr rfl
      intro c hc
      have hcm := mem_range.mp hc
      rw [show m + 1 - (c + 1) = m - c by omega, ← Nat.choose_symm (by omega : c ≤ m), mul_comm]
  · intro c hc hck
    rw [kappa_zero_of_lt (by simpa using hck), zero_mul]

/-- Equality of arrays follows from their values against products of the binomial basis.
The proof uses just the finite triangular evaluation grid. -/
theorem choose_grid_injective {L : Type*} [Fintype L] [DecidableEq L] {B : ℕ}
    (f g : (L → Fin (B + 1)) → ℕ)
    (h : ∀ y : L → Fin (B + 1),
      (∑ c, f c * ∏ l, (y l : ℕ).choose (c l : ℕ)) =
        ∑ c, g c * ∏ l, (y l : ℕ).choose (c l : ℕ)) : f = g := by
  classical
  funext y
  induction hy : (∑ l, (y l : ℕ)) using Nat.strong_induction_on generalizing y with
  | h m ih =>
    have hrest :
        (∑ c ∈ (univ : Finset (L → Fin (B+1))).erase y,
          f c * ∏ l, (y l : ℕ).choose (c l : ℕ)) =
         ∑ c ∈ (univ : Finset (L → Fin (B+1))).erase y,
          g c * ∏ l, (y l : ℕ).choose (c l : ℕ) := by
      apply sum_congr rfl
      intro c hc
      by_cases hle : ∀ l, c l ≤ y l
      · have hne := (mem_erase.mp hc).1
        have hex : ∃ l, c l < y l := by
          by_contra! hn
          exact hne (funext fun l => le_antisymm (hle l) (hn l))
        obtain ⟨l, hl⟩ := hex
        have hlt : (∑ i, (c i : ℕ)) < ∑ i, (y i : ℕ) :=
          sum_lt_sum (fun i _ => hle i) ⟨l, mem_univ _, hl⟩
        rw [ih _ (hy ▸ hlt) c rfl]
      · push Not at hle
        obtain ⟨l, hl⟩ := hle
        have hz : (∏ i, (y i : ℕ).choose (c i : ℕ)) = 0 :=
          prod_eq_zero (mem_univ l) (Nat.choose_eq_zero_of_lt hl)
        simp [hz]
    have he := h y
    rw [← sum_erase_add _ _ (mem_univ y), ← sum_erase_add _ _ (mem_univ y)] at he
    simpa [hrest] using he

noncomputable def binomPoly (p : ℚ[X]) (k : ℕ) : ℚ[X] :=
  C ((k.factorial : ℚ)⁻¹) * ∏ i ∈ range k, (p - C (i : ℚ))

theorem binomPoly_eval_nat (p : ℚ[X]) (t y k : ℕ) (h : p.eval (t : ℚ) = (y : ℚ)) :
    (binomPoly p k).eval (t : ℚ) = (y.choose k : ℚ) := by
  change evalRingHom (t : ℚ) (binomPoly p k) = _
  simp only [binomPoly, map_mul, map_prod, map_sub, coe_evalRingHom, eval_C, h]
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  by_cases hky : k ≤ y
  · have hprod : (∏ i ∈ range k, ((y : ℚ) - (i : ℚ))) = (y.descFactorial k : ℚ) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      apply prod_congr rfl
      intro i hi
      rw [Nat.cast_sub (by have := mem_range.mp hi; omega)]
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
      inv_mul_cancel₀ hf, one_mul]
  · have hy : y ∈ range k := mem_range.mpr (by omega)
    rw [prod_eq_zero hy (sub_self _), mul_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem eval_binomPoly_scale (k : ℕ) (p : ℚ[X]) (w : ℚ) :
    (1-w)^k * (binomPoly p k).eval (w/(1-w)) =
      (k.factorial : ℚ)⁻¹ *
        ∏ i ∈ range k, ((1-w) * p.eval (w/(1-w)) - (i : ℚ) * (1-w)) := by
  change (1-w)^k * evalRingHom _ (binomPoly p k) = _
  simp only [binomPoly, map_mul, map_prod, map_sub, coe_evalRingHom, eval_C]
  rw [mul_left_comm, show (1-w)^k = ∏ _i ∈ range k, (1-w) by simp, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i hi
  ring

theorem eval_phi_scale (k : ℕ) (w : ℚ) (hw : w ≠ 1) :
    (1-w)^k * (binomPoly (X+1) k).eval (w/(1-w)) = (ThawinrakCycles.phi k).eval w := by
  rw [eval_binomPoly_scale _ _ _]
  change _ = evalRingHom w (ThawinrakCycles.phi k)
  simp only [ThawinrakCycles.phi, map_mul, map_prod, map_sub, map_one, coe_evalRingHom, eval_C, eval_X]
  have hz : (1-w) ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  have hh : (1-w) * (w/(1-w) + 1) = 1 := by field_simp; ring
  simp only [eval_add, eval_X, eval_one, hh]

theorem eval_psi_scale (k v : ℕ) (w : ℚ) (hw : w ≠ 1) :
    (1-w)^k * (binomPoly (C (v : ℚ) * X) k).eval (w/(1-w)) =
      (ThawinrakCycles.psi k v).eval w := by
  rw [eval_binomPoly_scale _ _ _]
  change _ = evalRingHom w (ThawinrakCycles.psi k v)
  simp only [ThawinrakCycles.psi, map_mul, map_prod, map_sub, map_one, coe_evalRingHom, eval_C, eval_X]
  have hz : (1-w) ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  have hh : (1-w) * ((v : ℚ) * (w/(1-w))) = (v : ℚ) * w := by field_simp
  simp only [eval_mul, eval_X, eval_C, hh]

end ThawinrakRegroup
