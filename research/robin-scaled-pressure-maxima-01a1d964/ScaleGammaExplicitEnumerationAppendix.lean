namespace ScaleGammaSpectralDraft

/-- An executable exhaustive enumeration of the rational parameters in
\((0,1/8]\), obtained from pairing two natural numbers. -/
def fastGammaParameterEnumeration (k : ℕ) : GammaParameter := by
  let m := (Nat.unpair k).1 + 1
  let n := (Nat.unpair k).2
  refine ⟨(m : ℚ) / (8 * (m : ℚ) + (n : ℚ)), ?_⟩
  push_cast
  have hm : 0 < (m : ℝ) := by
    dsimp only [m]
    positivity
  have hd : 0 < 8 * (m : ℝ) + (n : ℝ) := by positivity
  exact ⟨div_pos hm hd, (div_le_iff₀ hd).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩

theorem fastGammaParameterEnumeration_surjective :
    Function.Surjective fastGammaParameterEnumeration := by
  intro q
  rcases q with ⟨q, hqpos, hqmax⟩
  have hnum : 0 < q.num := Rat.num_pos.mpr (Rat.cast_pos.mp hqpos)
  let m := q.num.natAbs
  have hm : 0 < m := by
    have h := Int.natAbs_of_nonneg hnum.le
    change (m : ℤ) = q.num at h
    exact_mod_cast (show (0 : ℤ) < (m : ℤ) by rw [h]; exact hnum)
  have hmz : (m : ℤ) = q.num := Int.natAbs_of_nonneg hnum.le
  have hmat : (m : ℚ) = (q.num : ℚ) := by exact_mod_cast hmz
  have hQ : q = (m : ℚ) / (q.den : ℚ) := by rw [hmat, Rat.num_div_den]
  have hmden : 8 * m ≤ q.den := by
    rw [hQ] at hqmax
    push_cast at hqmax
    have h : 8 * (m : ℝ) ≤ (q.den : ℝ) := by
      have h₁ := (div_le_iff₀ (show (0 : ℝ) < (q.den : ℝ) by exact_mod_cast q.den_pos)).mp hqmax
      linarith
    exact_mod_cast h
  let n := q.den - 8 * m
  have hAdd : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hd : 8 * m + n = q.den := Nat.add_sub_of_le hmden
  refine ⟨Nat.pair (m - 1) n, ?_⟩
  apply Subtype.ext
  change (((Nat.unpair (Nat.pair (m - 1) n)).1 + 1 : ℕ) : ℚ) /
    (8 * (((Nat.unpair (Nat.pair (m - 1) n)).1 + 1 : ℕ) : ℚ) +
      ((Nat.unpair (Nat.pair (m - 1) n)).2 : ℚ)) = q
  rw [Nat.unpair_pair, hAdd]
  rw [show 8 * (m : ℚ) + (n : ℚ) = (q.den : ℚ) by exact_mod_cast hd]
  exact hQ.symm

/-- The criterion for a concrete, computable sequence of rational parameters. -/
theorem rh_iff_cofinal_computable_dyadic_gamma_arithmetic {ε b : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hb : 1 < b) :
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ J₀ : ℕ, ∃ J : ℕ, J₀ ≤ J ∧ ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ b * (J : ℝ) →
      ε * dyadicGammaArithmetic (gammaParameterAt fastGammaParameterEnumeration j) j ≤
        C * Real.exp (criticalExponent (gammaParameterAt fastGammaParameterEnumeration j) *
          ((j : ℝ) * Real.log 2)) :=
  rh_iff_cofinal_finite_dyadic_gamma_arithmetic fastGammaParameterEnumeration
    fastGammaParameterEnumeration_surjective hε hb

end ScaleGammaSpectralDraft
