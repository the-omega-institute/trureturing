/- GID: D5/S3/Zeros/GRH/New/Endgame/OneSidedCriterion
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/New/Endgame/OneSidedCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compact Dirichlet GRH proof, upstream module New.Endgame.OneSidedCriterion. -/

-- Source: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean
-- Apache 2.0 license, notice and attribution: docs/reports/third-party/grh-lean/
import D5.S3.Zeros.GRH.New.Endgame.PrimeError
import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.ZeroFreeTwist
import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DualThetaRemainder
-- Adapted imports and elaboration settings for D5.
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.mathlibStandardSet false

/-! A good second scale in every long window. If E and E' are O(e^v) and their transforms
∫E(v)e^((1−s)v)dv continue with no pole in Re s ≥ 1, then for large t and any X in [0, e^t] some u
in [t, t²] has E(u) − X E'(u) ≤ e^(−t), which replaces a pointwise prime number theorem in
progressions when the second scale of (⋆) is chosen. Localised one-sided bounds and sign changes for
prime-sum errors are known. Related work: Pintz, On the sign changes of π(x) − li(x), 1976–78;
Kaczorowski, On sign-changes in the remainder-term of the prime-number formula, 1984.

One-sided bound for non-split primes gives a zero-free half-plane. If β > 1/2 and, for every prime d
of a unit class mod M forcing d ≡ 7 mod 8, the normalised error at x in the weighted count of
primes ≡ 1 mod M not split in Q(√−d) is eventually ≤ x^(β−1), then L(s,χ) has no zero in Re s > β
for χ mod M, and this takes (⋆) to GRH. It is known that a one-sided bound for a weighted sum over
primes 1 mod q gives a zero-free half-plane if there are no real zeros. Related work: M. Suzuki, On
variants of Chebyshev's conjecture, arXiv 2411.07436, 2024; Montgomery–Vaughan, Multiplicative
Number Theory I, §15.1–15.2, 2007; Landau, Über einen Satz von Tschebyschef, 1905.

This file: One-sided bound gives a zero-free half-plane; small value in every long window. -/

open Complex Filter Nat Real Set MeasureTheory Topology

/-- One-sided criterion: let β > 1/2 and a be a unit mod M such that every prime d ≡ a is ≡ 7 mod 8,
prime to M, with R_M(x) ≤ x^{β−1} for large x (`primeError`). Then `entireL` χ has no zero in Re
s > β for any χ mod M.

One-sided bound for non-split primes gives a zero-free half-plane. -/
lemma entireL_ne_zero_of_primeError_le {M} [NeZero M] {a : ZMod M} {β} (hβ : 1 / 2 < β)
  (ha : IsUnit a) (h : ∀ d : Primes, d = a → (d.1 % 8 = 7 ∧ M.Coprime d) ∧ ∀ᶠ x in atTop, primeError
  d M x ≤ x ^ (β - 1)) ρ (hρ : β < ρ.re) (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0 := by
  suffices hSelect : ∃ d : Primes, d = a ∧ ∀ (ξ : DirichletCharacter ℂ M) (s : ℂ),
      β ≤ s.re → |s.im| ≤ |ρ.im| → entireL (@quadTwist M ξ d _) s ≠ 0 by
    let ⟨d, e, hZ⟩ := hSelect
    use by_cases (entireL_ne_zero χ) (flip ?_ (((h d e).1.elim isPolar_primeError).landau (by bound)
      (le_total · 1 |>.rec ?_ ?_) (.mono (tendsto_exp_atTop (h d e).2) (by simp [exp_mul, mul_comm]))
      hρ)) <;> simp +contextual (maxDischargeDepth := 3) [le_of_lt, div_re,
      (tendsto_sub_mul_logDeriv_entireL _).1.2, *, normSq, entireL_ne_zero, (hβ.trans hρ).trans',
      ← cast_sum, tendsto_sub_mul_logDeriv_entireL, ne_of_apply_ne re, ne_of_gt]; bound
  have selectTwist {N : ℕ} [NeZero N] {β : ℝ} (Y : ℝ) {A : ZMod N}
      (hβ : 1 / 2 < β) (ha : IsUnit A)
      (H : ∀ d : Nat.Primes, d = A → d.1 % 8 = 7 ∧ N.Coprime d) :
      ∃ d : Nat.Primes, d = A ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
        β ≤ s.re → |s.im| ≤ Y → entireL (@quadTwist N ξ d _) s ≠ 0 :=
    open DirichletCharacter Finset ZMod LSeries in
    by
      classical
      obtain ⟨η, hη, hηSmall⟩ := exists_pos_mul_lt (lt_min one_pos (sub_pos.2 hβ)) 9
      have hηOne : 9 * η < 1 := hηSmall.trans_le (min_le_left _ _)
      have hStrip : 1 / 2 + 9 * η ≤ β := by
        have h := hηSmall.trans_le (min_le_right (1 : ℝ) (β - 1 / 2))
        linarith only [h]
      let α : ℝ := 1 - η / 2
      let σ : ℝ := 1 - η / 2 / 2
      have hα : 0 ≤ α := by dsimp [α]; linarith only [hηOne]
      have hασ : α < σ := by dsimp [α, σ]; linarith only [hη]
      have hσOne : σ < 1 := by dsimp [σ]; linarith only [hη]

      let K : Set ℂ := Set.Icc β 1 ×ℂ Set.Icc (-Y) Y
      have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
      have hKpos : ∀ s ∈ K, 0 < s.re := by
        intro s hs
        change s ∈ Set.Icc β 1 ×ℂ Set.Icc (-Y) Y at hs
        have hsβ : β ≤ s.re := (Complex.mem_reProdIm.mp hs).1.1
        linarith only [hβ, hsβ]
      choose γ hGamma using fun k : Fin 2 ↦ @exists_pos_le_norm_gaussianMellin k K hK hKpos
      choose G hThreeLines using three_lines_bound_of_LFunction_eq_zero
      choose C hMoment using fun k : Fin 2 ↦ sum_thetaTailIntegral_le k hη
      have hThreshold : ∀ᶠ X : ℕ in atTop, ∀ k : Fin 2, G k / (γ k) ^ 2 < (X : ℝ) ^ η :=
        Filter.eventually_all.mpr fun k ↦
          ((tendsto_rpow_atTop hη).eventually_gt_atTop (G k / (γ k) ^ 2)).natCast_atTop

      have hParity (ξ : DirichletCharacter ℂ N) :
          ∃ j : Fin 2, ξ.primitiveCharacter (-1) = -(-1) ^ j.1 := by
        simpa using! ξ.primitiveCharacter.even_or_odd.symm
      choose j hj using hParity
      let tails (ξ : DirichletCharacter ℂ N) (d : ℕ) (T : ℝ) : ℝ :=
        thetaTailIntegral (j ξ)
          (fun n ↦ ξ.primitiveCharacter n * (jacobiSym (-(d : ℤ)) n : ℂ)) T⁻¹ +
          thetaTailIntegral (j ξ) (fun n ↦
            (ξ.primitiveCharacter n * (ArithmeticFunction.moebius n : ℂ)) *
              (jacobiSym (-(d : ℤ)) n : ℂ)) T⁻¹
      have tail_nonneg (k : Fin 2) (c : ℕ → ℂ) (r : ℝ) : 0 ≤ thetaTailIntegral k c r :=
        setIntegral_nonneg measurableSet_Ioi fun t _ ↦
          div_nonneg (norm_nonneg _) (Real.sqrt_nonneg t)
      have tails_nonneg (ξ : DirichletCharacter ℂ N) (d : ℕ) (T : ℝ) : 0 ≤ tails ξ d T :=
        add_nonneg (tail_nonneg ..) (tail_nonneg ..)
      let budget (d : ℕ) (T : ℝ) : ℝ := ∑ ξ : DirichletCharacter ℂ N, tails ξ d T
      let D : ℝ := ∑ ξ : DirichletCharacter ℂ N, (C (j ξ) + C (j ξ))
      have prefix_moment {X : ℕ} {T : ℝ} (hT : 0 < T) (hXT : (X : ℝ) ≤ T ^ 2) :
          (∑ d ∈ Finset.Ioc 0 X, budget d T) ≤ D * T ^ (2 + η) := by
        unfold budget D
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_le_sum fun ξ _ ↦ ?_
        unfold tails
        rw [Finset.sum_add_distrib, add_mul]
        exact add_le_add
          (hMoment (j ξ) T hT X hXT (ξ.primitiveCharacter ·)
            (fun n ↦ ξ.primitiveCharacter.norm_le_one n))
          (hMoment (j ξ) T hT X hXT _ (norm_mul_moebius_le_one ξ.primitiveCharacter))

      let P (d : ℕ) : Prop := d.Prime ∧ (d : ZMod N) = A
      let S (X : ℕ) : Finset ℕ := (Finset.Ioc 0 X).filter P
      let coeff (d : ℕ) : ℂ := if P d then 1 else 0
      by_contra hfail

      -- At this cutoff, one zero forces a lower bound on the total contribution of d.
      have prime_budget {T : ℝ} (hT : 0 < T)
          (hLarge : ∀ k : Fin 2, G k / (γ k) ^ 2 < T ^ (2 * η))
          {d : ℕ} (hd : d.Prime) (hdA : (d : ZMod N) = A)
          (hdT : ((N * d : ℕ) : ℝ) ≤ T ^ 2) : T ^ (2 * η) ≤ budget d T := by
        let p : Nat.Primes := ⟨d, hd⟩
        let : Fact d.Prime := ⟨hd⟩
        let : NeZero (N * d) := ⟨Nat.mul_ne_zero (NeZero.ne N) hd.ne_zero⟩
        have hpA : p = A := hdA
        obtain ⟨hd8, hNd⟩ := H p hpA
        change d % 8 = 7 at hd8
        change N.Coprime d at hNd
        have hd₂ : d ≠ 2 := by omega
        have hbad : ∃ (ξ : DirichletCharacter ℂ N) (s : ℂ),
            β ≤ s.re ∧ |s.im| ≤ Y ∧ entireL (@quadTwist N ξ p _) s = 0 := by
          by_contra hnone
          exact hfail ⟨p, hpA, fun ξ s hs hY hz ↦ hnone ⟨ξ, s, hs, hY, hz⟩⟩
        obtain ⟨ξ, s, hsβ, hsY, hz⟩ := hbad
        change entireL (quadTwist ξ d) s = 0 at hz
        have hs₁ : s.re < 1 := lt_of_not_ge fun hs ↦ entireL_ne_zero (quadTwist ξ d) hs hz
        have hs₀ : 0 < s.re := by linarith only [hβ, hsβ]
        have hsK : s ∈ K := by
          change s ∈ Set.Icc β 1 ×ℂ Set.Icc (-Y) Y
          exact Complex.mem_reProdIm.mpr ⟨⟨hsβ, hs₁.le⟩, abs_le.mp hsY⟩

        let f := ξ.conductor
        let ψ : DirichletCharacter ℂ f := ξ.primitiveCharacter
        let : NeZero f := ⟨ξ.conductor_ne_zero⟩
        let : NeZero (f * d) := ⟨Nat.mul_ne_zero (NeZero.ne f) hd.ne_zero⟩
        have hf : f ∣ N := ξ.conductor_dvd_level
        have hfd : f.Coprime d := hNd.of_dvd_left hf
        have hSource : quadTwist (ψ.changeLevel hf) d ≠ 1 := quadTwist_ne_one _ d hd₂ hNd
        have hTarget : quadTwist ψ d ≠ 1 := quadTwist_ne_one _ d hd₂ hfd
        have hlevel : f * d ∣ N * d := by
          simpa only [Nat.mul_comm d] using mul_dvd_mul_left d hf
        have htwist : quadTwist (ψ.changeLevel hf) d = (quadTwist ψ d).changeLevel hlevel := by
          simp [quadTwist, ← DirichletCharacter.changeLevel_trans]
        have hInduced : ψ.changeLevel hf = ξ := ξ.changeLevel_primitiveCharacter
        have hzero : (quadTwist ψ d).LFunction s = 0 := by
          rw [← hInduced, entireL, ite_eq_right hSource, htwist,
            DirichletCharacter.LFunction_changeLevel hlevel (quadTwist ψ d) (Or.inl hTarget)] at hz
          exact (mul_eq_zero.mp hz).resolve_right
            (prod_euler_factor_ne_zero (M := N * d) (quadTwist ψ d) hs₀.ne')
        have hq : ((f * d : ℕ) : ℝ) ≤ T ^ 2 := by
          have hfN : f ≤ N := Nat.le_of_dvd (NeZero.pos N) hf
          exact (show ((f * d : ℕ) : ℝ) ≤ ((N * d : ℕ) : ℝ) by
            exact_mod_cast Nat.mul_le_mul_right d hfN).trans hdT
        have hprimitive : (quadTwist ψ d).IsPrimitive := by
          have hψ : ψ.IsPrimitive := ξ.primitiveCharacter_isPrimitive
          have hUnit : quadTwist (1 : DirichletCharacter ℂ 1) d ≠ 1 :=
            quadTwist_ne_one _ d hd₂ (Nat.coprime_one_left d)
          have hConductor (B : DirichletCharacter ℂ (f * d)) :=
            (conductor_mul_dvd_lcm_conductor (quadTwist ψ d) B⁻¹).trans (Nat.lcm_dvd_mul ..)
          have hfDvd := hConductor (quadTwist 1 d)
          have hdDvd := hConductor (ψ.changeLevel ⟨d, rfl⟩)
          have hPrime := (@quadTwist 1 1 d _).conductor_dvd_level
          apply (quadTwist ψ d).conductor_dvd_level.antisymm
          have hCancel (A B : DirichletCharacter ℂ (f * d)) : A * B * A⁻¹ = B := by
            rw [mul_comm A B, mul_inv_cancel_right]
          simp_all [quadTwist, dvd_prime Fact.out, eq_one_iff_conductor_eq_one, conductor_inv,
            conductor_changeLevel, IsPrimitive]
          exact hfd.mul_dvd_of_dvd_of_dvd (hfd.dvd_mul_right.mp hfDvd)
            (hfd.symm.dvd_mul_right.mp hdDvd)
        have hpar : quadTwist ψ d (-1) = (-1) ^ (j ξ).1 := by
          have hp : ψ (-1) = -(-1) ^ (j ξ).1 := hj ξ
          clear * - hd8 hp
          simpa (disch := omega) [hp, legendreSym.at_neg_one, ↓ZMod.χ₄_nat_three_mod_four] using
            quadTwist_apply ψ d (-1)
        have hJacobi (n : ℕ+) :
            quadTwist ψ d n = ψ n * (jacobiSym (-(d : ℤ)) n : ℂ) :=
          quadTwist_eq_jacobi_of_mod_eight ψ hd8 n n.pos

        by_contra hSmall
        have hSingle : tails ξ d T ≤ budget d T :=
          Finset.single_le_sum (fun ξ' _ ↦ tails_nonneg ξ' d T) (Finset.mem_univ ξ)
        have hTails : tails ξ d T ≤ T ^ (2 * η) :=
          hSingle.trans (lt_of_not_ge hSmall).le
        have hActual : thetaTailIntegral (j ξ) (quadTwist ψ d ·) T⁻¹ +
            thetaTailIntegral (j ξ) (fun n ↦ quadTwist ψ d n *
              (ArithmeticFunction.moebius n : ℂ)) T⁻¹ ≤ T ^ (2 * η) := by
          change thetaTailIntegral (j ξ)
            (fun n ↦ ψ n * (jacobiSym (-(d : ℤ)) n : ℂ)) T⁻¹ +
            thetaTailIntegral (j ξ) (fun n ↦
              (ψ n * (ArithmeticFunction.moebius n : ℂ)) *
                (jacobiSym (-(d : ℤ)) n : ℂ)) T⁻¹ ≤ T ^ (2 * η) at hTails
          simpa [thetaTailIntegral, gaussianTheta, hJacobi, mul_right_comm] using hTails
        have hUpper := hThreeLines (j ξ) (η := η) (T := T) (χ := quadTwist ψ d) (s := s)
          hη hprimitive hTarget hpar hT hq hActual hzero (hStrip.trans hsβ) hs₁.le
        have hLower := (hGamma (j ξ)).2 s hsK
        have hSq := pow_le_pow_left₀ (hGamma (j ξ)).1.le hLower (2 : ℕ)
        have hStrict : G (j ξ) / T ^ (2 * η) < (γ (j ξ)) ^ 2 := by
          apply (div_lt_iff₀ (Real.rpow_pos_of_pos hT _)).mpr
          simpa only [mul_comm] using
            (div_lt_iff₀ (pow_pos (hGamma (j ξ)).1 2)).mp (hLarge (j ξ))
        exact (not_lt_of_ge (hSq.trans hUpper)) hStrict

      have hCount : (fun X : ℕ ↦ ((S X).card : ℝ)) =O[atTop] fun X ↦ (X : ℝ) ^ α := by
        refine Asymptotics.IsBigO.of_bound (D * (N : ℝ) ^ α) ?_
        filter_upwards [hThreshold, Ioi_mem_atTop (0 : ℕ)] with X hLarge hX
        have hX₀ : 0 < (X : ℝ) := by exact_mod_cast (Set.mem_Ioi.mp hX)
        have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
        let T : ℝ := Real.sqrt ((N : ℝ) * (X : ℝ))
        have hT : 0 < T := Real.sqrt_pos.2 (mul_pos (lt_of_lt_of_le zero_lt_one hN₁) hX₀)
        have hT2 : T ^ 2 = (N : ℝ) * (X : ℝ) := Real.sq_sqrt (by positivity)
        have hXT : (X : ℝ) ≤ T ^ 2 := by
          rw [hT2]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hN₁ hX₀.le
        have hTpow (r : ℝ) : T ^ (2 * r) = ((N : ℝ) * (X : ℝ)) ^ r := by
          simpa only [Nat.cast_ofNat, hT2] using Real.rpow_natCast_mul hT.le 2 r
        have hLargeT (k : Fin 2) : G k / (γ k) ^ 2 < T ^ (2 * η) := by
          rw [hTpow η, ← hT2]
          exact (hLarge k).trans_le (Real.rpow_le_rpow hX₀.le hXT hη.le)
        have hWeighted : ((S X).card : ℝ) * T ^ (2 * η) ≤ D * T ^ (2 + η) := calc
          ((S X).card : ℝ) * T ^ (2 * η) = ∑ d ∈ S X, T ^ (2 * η) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ d ∈ S X, budget d T := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            obtain ⟨hdIoc, hdPrime, hdA⟩ := Finset.mem_filter.mp hd
            have hdX : d ≤ X := (Finset.mem_Ioc.mp hdIoc).2
            have hdT : ((N * d : ℕ) : ℝ) ≤ T ^ 2 := by
              rw [Nat.cast_mul, hT2]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdX) (Nat.cast_nonneg N)
            exact prime_budget hT hLargeT hdPrime hdA hdT
          _ ≤ ∑ d ∈ Finset.Ioc 0 X, budget d T :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset P _) fun d _ _ ↦
              Finset.sum_nonneg fun ξ _ ↦ tails_nonneg ξ d T
          _ ≤ D * T ^ (2 + η) := prefix_moment hT hXT
        rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hX₀.le α)]
        calc
          ((S X).card : ℝ) ≤ D * T ^ (2 + η) / T ^ (2 * η) :=
            (le_div_iff₀ (Real.rpow_pos_of_pos hT _)).mpr hWeighted
          _ = D * (N : ℝ) ^ α * (X : ℝ) ^ α := by
            rw [mul_div_assoc, ← Real.rpow_sub hT, show 2 + η - 2 * η = 2 * α by dsimp [α]; ring,
              hTpow, Real.mul_rpow (Nat.cast_nonneg N) hX₀.le, ← mul_assoc]

      have hCoeff (X : ℕ) : (∑ d ∈ Finset.Icc 1 X, ‖coeff d‖) = ((S X).card : ℝ) := by
        have hIcc : Finset.Icc 1 X = Finset.Ioc 0 X := by
          ext d
          simp only [Finset.mem_Icc, Finset.mem_Ioc]
          omega
        rw [hIcc]
        simp only [coeff, apply_ite norm, norm_one, norm_zero, S]
        exact Finset.sum_boole (R := ℝ) P _
      have hO : (fun X : ℕ ↦ ∑ d ∈ Finset.Icc 1 X, ‖coeff d‖) =O[atTop]
          fun X ↦ (X : ℝ) ^ α := by
        simpa only [hCoeff] using hCount
      have hsum : LSeriesSummable coeff (σ : ℂ) :=
        LSeriesSummable_of_sum_norm_bigO hO hα (by simpa only [Complex.ofReal_re] using hασ)
      have hσre : (σ : ℂ).re < (1 : ℂ).re := by
        simpa only [Complex.ofReal_re, Complex.one_re] using hσOne
      have habscissa : LSeries.abscissaOfAbsConv coeff < (1 : ℂ).re :=
        hsum.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr hσre)
      have hlog := LSeriesSummable_logMul_of_lt_re (f := coeff) (s := 1) habscissa
      exact ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div ha
        (hlog.norm.of_norm_bounded (by
          simp +contextual [coeff, P, Set.indicator, LSeries.term, apply_ite, ite_and,
            ← Complex.natCast_log, ArithmeticFunction.vonMangoldt_apply_prime]))
  exact selectTwist |ρ.im| hβ ha (by grind)

/-- For polar E, all R > 3 close to 3 and then all large t: |E(v)| ≤ t e^v for v ≥ 0, and for
every k the function v^k e^{−3v} E(v) is integrable on (0, ∞) with integral of modulus ≤ k!
t / R^k. -/
lemma IsPolar.eventually_moment_le {E r} (h : IsPolar E r) : ∀ᶠ R in 𝓝[>] 3, ∀ᶠ t in atTop,
    (∀ v ≥ 0, |E v| ≤ t * v.exp) ∧ ∀ k, let F v := v ^ k * (-3 * v).exp * E v
  IntegrableOn F (Ioi 0) ∧ |∫ v in Ioi 0, F v| ≤ k ! * t / R ^ k := h.elim fun m ⟨C, Φ, _, hC, e,
      A, _⟩ ↦ ((isCompact_closedBall (1 + 3) 3).exists_thickening_subset_open (isOpen_analyticAt ..)
      (A · <| by simpa using (re_le_norm _).trans ·)).elim fun ε ⟨o, D⟩ ↦ by
  filter_upwards [Ioo_mem_nhdsGT (by bound : 3 < ε + 3)] with R ⟨a, b⟩
  simp [o] at D
  -- differentiation under the integral sign
  have J k : ∀ s, 2 < re s → let F v := (-v) ^ k * E v * ((1 - s) * v).exp
    IntegrableOn F (Ioi 0) ∧ iteratedDeriv k Φ s = ∫ v in Ioi 0, F v := by
    induction' k with k ih <;> intro s hs; simp [integrableOn_laplace_of_abs_le m hC, *]
    obtain ⟨⟨ε, o, q⟩, n⟩ := exists_pos_mul_lt (sub_pos.2 hs) 2, (isOpen_re_gt _).mem_nhds hs
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le ((isOpen_re_gt _).mem_nhds
      (lt_tsub_iff_right.1 q)) (.mono n (ih · · |>.1.1)) (ih s hs).1 (by fun_prop) (.mono
      (self_mem_ae_restrict (by simp)) fun v u z j ↦ ?_) ((ih (ε + 2) (by simpa)).1.norm.div_const
      ε) (.of_forall fun v z _ ↦ ((hasDerivAt_mul_const _).cexp.const_mul _).comp_const_sub ..)
    · simpa [iteratedDeriv_succ, pow_succ, ← mul_assoc, mul_right_comm] using! this.imp id
        (·.congr_of_eventuallyEq (.mono n (ih · · |>.2)) |>.deriv)
    simp [abs_of_pos, le_div_iff₀, mul_assoc, *]
    grw [← j.out, lt_add_one (v * ε), add_one_le_exp, ← Real.exp_add]; bound
  filter_upwards [mem_atTop C, mem_atTop (tsum _)] with t c d
  use (by grw [hC · ·, c]), fun k ↦ (J k 4 (by norm_num)).rec fun i j ↦ (?_ : _ ∧ _)
  grw [← d,
    ← (summable_taylor_of_removable (1 + 3 + R) D (by simp; grind)).norm.le_tsum k (by bound)]
  norm_num [j, neg_pow (ofReal _), mul_assoc, integrable_const_mul_iff, IntegrableOn,
    mul_comm (ofReal _)] at i ⊢
  use mod_cast i.re, mod_cast by simp [field]; bound

/-- If E and E' are polar (`IsPolar`), then for all large t and every X in [0, e^t] there is u in
[t, t²] with E(u) − X E'(u) ≤ e^{−t}.

A good second scale in every long window. -/
lemma IsPolar.exists_window_sub_mul_le {E r E' r'} (h : IsPolar E r) (h' :
  IsPolar E' r') : ∀ᶠ t in atTop, ∀ X ∈ Icc 0
  t.exp, ∃ u ∈ Icc t (t ^ 2), E u - X * E' u ≤ (-t).exp := (h.eventually_moment_le.and
  (h'.eventually_moment_le.and (Ioo_mem_nhdsGT (lt_add_one _)))).exists.elim fun R ⟨c, d, p, q⟩ ↦ by
  simp_rw [IntegrableOn, abs_le, forall_and] at *
  filter_upwards [c, d, mem_atTop (99 / (R.log - .log 3)), mem_atTop 9]
    with t ⟨c, _, a⟩ ⟨d, _, b⟩ u _ X ⟨_, _⟩
  let k := ⌈t ^ 2 / 9⌉₊
  obtain ⟨w, I, K : t + t * X + 1 ≤ t.exp * t.exp⟩ := three_pos.trans p,
    mod_cast fun R : ℝ ↦ (@laplace_pow R · k), by nlinarith [t.add_one_le_exp]
  have J R o := Integrable.of_integral_ne_zero ((I R o).trans_ne (by simp; grind))
  by_contra! N
  -- `E - X E' - e^{-t}` plus two exponentials, which dominate outside the window, is `≥ 0`
  have : 0 ≤ ∫ v in Ioi 0, v ^ k * ((-R * v).exp * (7 * t).exp + (-1 * v).exp *
    (2 * t - t ^ 2).exp + (-3 * v).exp * (E v - _ * X - (-t).exp)) := setIntegral_nonneg
    (by simp) fun v (l : 0 < v) ↦ mul_nonneg (by bound) (by_cases (by bound [N v ·]) fun x ↦ ?_)
  -- but in the mean with `k ≈ t²/9` three terms are each at most a third of the negative one
  · simp (disch := first | fun_prop (disch := simp [w]) | simp [*]) [mul_add, mul_sub, ← mul_assoc,
      integral_add, integral_sub, I, -neg_mul] at this
    grw [a.2, ← b.1, (by ring : _ - _ * X = k ! * (t + t * X) / R ^ k), lt_add_one (t + _), K,
      add_sub, sub_pos] at this
    apply this.not_ge ((add_le_add_three ..).trans_eq (add_thirds _)) <;>
    simp (disch := positivity) [← log_le_log_iff] <;> nlinarith [log_three_lt_d9,
      abs_le.1 (abs_sub_ceil_le (by bound : 0 ≤ t ^ 2 / 9)), (div_le_iff₀ (by bound)).1 u]
  grw [← neg_le_iff_add_nonneg, ← c.1, d.2, (by grind : -t ≤ v), (by ring : -_ = (-3 * v).exp *
    v.exp * (t + t * X + 1)), K, ← max_le_add_of_nonneg] <;> simp [← Real.exp_add, exp_nonneg, l.le]
  contrapose! x; use ?_ <;> nlinarith
