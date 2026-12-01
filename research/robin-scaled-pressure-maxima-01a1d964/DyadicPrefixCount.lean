import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.BadPrimeCount

/-! Draft of the dyadic to prefix conversion used by the alternative compact selector. -/

set_option autoImplicit false
open Complex DirichletCharacter Finset Real ZMod ArithmeticFunction LSeries Filter Nat
namespace QuadraticTwist

private theorem card_filter_Ioc_prefix_le
    (P : ℕ → Prop) [DecidablePred P] {C α : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α)
    (hblock : ∀ m : ℕ, 2 ≤ m →
      (((Finset.Ioc m (2 * m)).filter P).card : ℝ) ≤ C * (m : ℝ) ^ α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
      (((Finset.Ioc 0 n).filter P).card : ℝ) ≤ D * (n : ℝ) ^ α := by
  let q : ℝ := (3 / 4 : ℝ) ^ α
  let D : ℝ := max 3 (C * q / (1 - q))
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hD3 : 3 ≤ D := le_max_left _ _
  have hD : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 3).trans hD3
  have hDq : C * q ≤ D * (1 - q) :=
    (div_le_iff₀ (sub_pos.mpr hq)).mp (le_max_right _ _)
  have hcontract : (D + C) * q ≤ D := by
    nlinarith only [hDq]
  refine ⟨D, hD, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : 4 ≤ n
    · let m : ℕ := (n + 1) / 2
      have hm : 2 ≤ m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have hn2 : n ≤ 2 * m := by dsimp [m]; omega
      have hm4 : 4 * m ≤ 3 * n := by dsimp [m]; omega
      have hm4' : (4 : ℝ) * (m : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hm4
      have hsplit :
          ((Finset.Ioc 0 n).filter P).card ≤
            ((Finset.Ioc 0 m).filter P).card +
              ((Finset.Ioc m (2 * m)).filter P).card := by
        have hsub : (Finset.Ioc 0 n).filter P ⊆ (Finset.Ioc 0 (2 * m)).filter P :=
          Finset.filter_subset_filter P (Finset.Ioc_subset_Ioc_right hn2)
        refine (Finset.card_le_card hsub).trans ?_
        rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le m) (show m ≤ 2 * m by omega),
          Finset.filter_union]
        exact Finset.card_union_le _ _
      have hsplit' :
          (((Finset.Ioc 0 n).filter P).card : ℝ) ≤
            (((Finset.Ioc 0 m).filter P).card : ℝ) +
              (((Finset.Ioc m (2 * m)).filter P).card : ℝ) := by exact_mod_cast hsplit
      have hpow : (m : ℝ) ^ α ≤ q * (n : ℝ) ^ α := by
        calc
          (m : ℝ) ^ α ≤ ((3 / 4 : ℝ) * (n : ℝ)) ^ α :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith only [hm4']) hα.le
          _ = q * (n : ℝ) ^ α :=
            Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      calc
        (((Finset.Ioc 0 n).filter P).card : ℝ) ≤
            (((Finset.Ioc 0 m).filter P).card : ℝ) +
              (((Finset.Ioc m (2 * m)).filter P).card : ℝ) := hsplit'
        _ ≤ D * (m : ℝ) ^ α + C * (m : ℝ) ^ α :=
          add_le_add (ih m hmn) (hblock m hm)
        _ = (D + C) * (m : ℝ) ^ α := (add_mul _ _ _).symm
        _ ≤ (D + C) * (q * (n : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left hpow (add_nonneg hD hC)
        _ = ((D + C) * q) * (n : ℝ) ^ α := (mul_assoc _ _ _).symm
        _ ≤ D * (n : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right hcontract (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · by_cases hn0 : n = 0
      · subst n
        simp [Real.zero_rpow hα.ne']
      · have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hsmall : ((Finset.Ioc 0 n).filter P).card ≤ n := by
          simpa only [Nat.card_Ioc, Nat.sub_zero] using
            Finset.card_filter_le (Finset.Ioc 0 n) P
        have hsmall' : (((Finset.Ioc 0 n).filter P).card : ℝ) ≤ 3 := by
          exact_mod_cast (hsmall.trans (show n ≤ 3 by omega))
        calc
          (((Finset.Ioc 0 n).filter P).card : ℝ) ≤ 3 := hsmall'
          _ ≤ D := hD3
          _ = D * 1 := (mul_one _).symm
          _ ≤ D * (n : ℝ) ^ α :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hn1 hα.le) hD

end QuadraticTwist
