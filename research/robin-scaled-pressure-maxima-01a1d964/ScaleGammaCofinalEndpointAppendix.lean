namespace ScaleGammaSpectralDraft

/-- All rational Gamma parameters used in the exact dyadic schedule. -/
def GammaParameter := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) ≤ 1 / 8}

instance : Nonempty GammaParameter := ⟨⟨1 / 8, by norm_num⟩⟩

instance : Countable GammaParameter :=
  inferInstanceAs (Countable {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) ≤ 1 / 8})

/-- An exhaustive enumeration suffices for the square-block interleaving. -/
noncomputable def gammaParameterEnumeration : ℕ → GammaParameter :=
  Classical.choose (exists_surjective_nat GammaParameter)

theorem gammaParameterEnumeration_surjective : Function.Surjective gammaParameterEnumeration :=
  Classical.choose_spec (exists_surjective_nat GammaParameter)

noncomputable def gammaParameterAt (q : ℕ → GammaParameter) (j : ℕ) : ℝ :=
  ((q (DyadicSquareBlockDraft.parameterIndex j)).1 : ℝ)

/-- At exact dyadic scales, one fixed sign on arbitrarily late fixed power
windows of actual Gamma-averaged Robin ramps characterizes RH. -/
theorem rh_iff_cofinal_exact_dyadic_gamma_ramps (q : ℕ → GammaParameter)
    (hEnum : Function.Surjective q) {ε b : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hb : 1 < b) :
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ J₀ : ℕ, ∃ J : ℕ, J₀ ≤ J ∧ ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ b * (J : ℝ) →
      ε * (gammaRampAverage (gammaParameterAt q j) ((j : ℝ) * Real.log 2)).re ≤
        C * Real.exp (criticalExponent (gammaParameterAt q j) * ((j : ℝ) * Real.log 2)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro hRH
    obtain ⟨C, hC, hbound⟩ := uniform_actual_gamma_ramp_bound_of_rh hRH
    refine ⟨C, hC, fun J₀ => ⟨max J₀ 1, le_max_left _ _, ?_⟩⟩
    intro j hj _
    have hjpos : 0 < j := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right J₀ 1).trans hj)
    have ht : 0 < (j : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hjpos) hlog
    have ha := (q (DyadicSquareBlockDraft.parameterIndex j)).2
    have h : |(gammaRampAverage (gammaParameterAt q j) ((j : ℝ) * Real.log 2)).re| ≤
        C * Real.exp (criticalExponent (gammaParameterAt q j) * ((j : ℝ) * Real.log 2)) :=
      hbound ha.1 ha.2 ht
    apply le_trans _ h
    rcases hε with rfl | rfl
    · simpa only [one_mul] using le_abs_self _
    · simpa only [neg_mul, one_mul] using neg_le_abs _
  · rintro ⟨C, hC, hwindows⟩
    by_contra hNot
    obtain ⟨a, z, hapos, hamax, hz, hzpos, hfast, hmax, hnonres⟩ :=
      exists_fast_dyadic_leader_of_not_rh hNot
    let a₀ : GammaParameter := ⟨a, hapos, hamax⟩
    obtain ⟨k, hk⟩ := hEnum a₀
    have hA : 0 < (effectiveExponent (a : ℝ) z).re :=
      (criticalExponent_pos hapos hamax).trans hfast
    obtain ⟨c, hc, hlim⟩ := gamma_ramp_tendsto_leading_pair hapos hz hzpos hmax hA
    obtain ⟨N, J₁, hviolate⟩ := eventually_signed_block_violation hc hfast hnonres hlim
      (C := C) hε
    obtain ⟨J₂, hblocks⟩ := DyadicSquareBlockDraft.eventually_contains_square_block k N hb
    obtain ⟨J, hJ, hwin⟩ := hwindows (max J₁ J₂)
    obtain ⟨m, hm, hmb, hlength, hblock⟩ := hblocks J ((le_max_right _ _).trans hJ)
    obtain ⟨i, hi, hbad⟩ := hviolate (m ^ 2) (((le_max_left _ _).trans hJ).trans hm)
    let j := m ^ 2 + i
    have hjLow : m ^ 2 ≤ j := Nat.le_add_right _ _
    have hjHigh : j < (m + 1) ^ 2 := by
      dsimp only [j]
      rw [show (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) by ring]
      omega
    have hjRe : (j : ℝ) ≤ b * (J : ℝ) :=
      (show (j : ℝ) ≤ (((m + 1) ^ 2 : ℕ) : ℝ) by exact_mod_cast hjHigh.le).trans hmb
    have hparam : gammaParameterAt q j = (a : ℝ) := by
      rw [gammaParameterAt, hblock j hjLow hjHigh, hk]
    have hw := hwin j (hm.trans hjLow) hjRe
    rw [hparam] at hw
    rw [mul_assoc] at hbad
    exact (not_lt_of_ge hw) hbad

end ScaleGammaSpectralDraft
