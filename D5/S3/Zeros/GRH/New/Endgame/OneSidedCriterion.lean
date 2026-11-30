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
import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.BadPrimeCount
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

attribute [local instance] QuadraticTwist.blockLevelNeZero in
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
  -- Use the mollified dyadic count to select one prime for every character.
  have selectTwist {N : ℕ} [NeZero N] {β : ℝ} (Y : ℝ) {A : ZMod N}
      (hβ : 1 / 2 < β) (ha : IsUnit A)
      (H : ∀ d : Nat.Primes, d = A → d.1 % 8 = 7 ∧ N.Coprime d) :
      ∃ d : Nat.Primes, d = A ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
        β ≤ s.re → |s.im| ≤ Y → entireL (@quadTwist N ξ d _) s ≠ 0 :=
    open QuadraticTwist DirichletCharacter Finset ZMod ArithmeticFunction LSeries in
    by
      classical
      have card_filter_Ioc_prefix_le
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
              simp [show Finset.Ioc 0 0 = (∅ : Finset ℕ) by decide, Real.zero_rpow hα.ne']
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

      -- Count zeros of twists at the original level in the requested half-strip.
      let badTwistPrime {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N)
          (β Y : ℝ) (d : ℕ) : Prop :=
        ∃ hd : Fact d.Prime, d % 8 = 7 ∧ N.Coprime d ∧
          ∃ s : ℂ, β ≤ s.re ∧ |s.im| ≤ Y ∧ entireL (@quadTwist N ξ d hd) s = 0

      let twistZeroWindow (β Y : ℝ) : Set ℂ :=
        {s | β ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ Y}

      -- The disk lies to the right of 1 / 2 + a and leaves a margin of a around the window.
      have exists_twistZeroWindow_disk {β Y a : ℝ}
          (ha : 0 < a) (ha₈ : a ≤ 1 / 8) (hβa : 1 / 2 + 3 * a ≤ β) (hY : 0 ≤ Y) :
          ∃ (c : ℂ) (R : ℝ), 0 < R ∧
            (∀ w ∈ twistZeroWindow β Y, dist w c ≤ R - a) ∧
            ∀ z ∈ Metric.sphere c R, 1 / 2 + a ≤ z.re := by
        let ℓ : ℝ := 1 / 2 + a
        let U : ℝ := 1 - ℓ
        let Q : ℝ := U ^ 2 + Y ^ 2
        let R : ℝ := 1 + Q / (2 * a)
        let c : ℂ := ((ℓ + R : ℝ) : ℂ)
        have hQ : 0 ≤ Q := add_nonneg (sq_nonneg U) (sq_nonneg Y)
        have hdenom : 0 < 2 * a := mul_pos (by norm_num) ha
        have hR₁ : 1 ≤ R := le_add_of_nonneg_right (div_nonneg hQ hdenom.le)
        have hR : 0 < R := (by norm_num : (0 : ℝ) < 1).trans_le hR₁
        have hgap : 0 ≤ R - a :=
          sub_nonneg.mpr (ha₈.trans ((by norm_num : (1 / 8 : ℝ) ≤ 1).trans hR₁))
        have hRQ : 2 * R * a = 2 * a + Q := by
          dsimp only [R]
          field_simp [ha.ne']
        refine ⟨c, R, hR, ?_, ?_⟩
        · intro w hw
          change β ≤ w.re ∧ w.re ≤ 1 ∧ |w.im| ≤ Y at hw
          obtain ⟨hwβ, hw₁, hwY⟩ := hw
          let u : ℝ := w.re - ℓ
          have hu₂ : 2 * a ≤ u := by
            change 2 * a ≤ w.re - (1 / 2 + a)
            linarith only [hβa, hwβ]
          have huU : u ≤ U := sub_le_sub_right hw₁ ℓ
          have hu₀ : 0 ≤ u := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha.le).trans hu₂
          have huSq : u ^ 2 ≤ U ^ 2 := (sq_le_sq₀ hu₀ (hu₀.trans huU)).2 huU
          have himSq : w.im ^ 2 ≤ Y ^ 2 := by
            rw [← sq_abs w.im]
            exact (sq_le_sq₀ (abs_nonneg _) hY).2 hwY
          have hRu : 0 ≤ R * (u - 2 * a) := mul_nonneg hR.le (sub_nonneg.mpr hu₂)
          apply (sq_le_sq₀ dist_nonneg hgap).mp
          calc
            (dist w c) ^ 2 = R ^ 2 - 2 * R * u + u ^ 2 + w.im ^ 2 := by
              rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
              simp only [c, u, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
                Complex.ofReal_im, sub_zero]
              ring
            _ ≤ R ^ 2 - 4 * R * a + Q := by
              change R ^ 2 - 2 * R * u + u ^ 2 + w.im ^ 2 ≤ R ^ 2 - 4 * R * a + (U ^ 2 + Y ^ 2)
              nlinarith only [huSq, himSq, hRu]
            _ = R ^ 2 - 2 * R * a - 2 * a := by nlinarith only [hRQ]
            _ ≤ (R - a) ^ 2 := by nlinarith only [ha.le, sq_nonneg a]
        · intro z hz
          have hnorm : ‖z - c‖ = R := by
            simpa only [dist_eq_norm] using Metric.mem_sphere.mp hz
          have habs : |(z - c).re| ≤ R := (Complex.abs_re_le_norm (z - c)).trans_eq hnorm
          have hre := (abs_le.mp habs).1
          rw [Complex.sub_re] at hre
          change -R ≤ z.re - (ℓ + R) at hre
          change ℓ ≤ z.re
          linarith only [hre]

      -- Transfer zeros to the primitive inducing twist before applying the dyadic count.
      have card_badTwistPrime_dyadic_le
          {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N) {β Y a : ℝ}
          (hβ : 1 / 2 < β) (ha : 0 < a) (ha₈ : a ≤ 1 / 8)
          {c : ℂ} {R : ℝ} (hR : 0 < R)
          (hW : ∀ w ∈ twistZeroWindow β Y, dist w c ≤ R - a)
          (hsphere : ∀ z ∈ Metric.sphere c R, 1 / 2 + a ≤ z.re) :
          ∃ C > (0 : ℝ), ∀ X : ℕ, 2 ≤ X →
            (((Finset.Ioc X (2 * X)).filter (badTwistPrime ξ β Y)).card : ℝ) ≤
              C * (X : ℝ) ^ (1 - a ^ 2 / 2) := by
        classical
        obtain ⟨f, hf, ψ, hf₀, hψ, rfl⟩ := exists_isPrimitive_changeLevel_eq ξ
        let : NeZero f := hf₀
        obtain ⟨j, hpar⟩ : ∃ j : Fin 2, ψ (-1) = -(-1) ^ j.1 := by
          simpa using! ψ.even_or_odd.symm
        obtain ⟨C, hC, hcount⟩ := card_bad_quadTwist_primes_le ψ hψ j hpar ha ha₈
          (W := twistZeroWindow β Y) hR ha hW hsphere
        refine ⟨C, hC, ?_⟩
        intro X hX
        let D := thetaTwistPrimeBlock f X
        let B : Finset D :=
          D.attach.filter (fun d ↦ ∃ s ∈ twistZeroWindow β Y, (blockCharacter ψ d).LFunction s = 0)
        have hcountX := hcount X hX
        change (B.card : ℝ) ≤ C * (X : ℝ) ^ (1 - a ^ 2 / 2) at hcountX
        let e : D ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
        have hsubset : (Finset.Ioc X (2 * X)).filter (badTwistPrime (ψ.changeLevel hf) β Y) ⊆
            B.map e := by
          intro d hd
          obtain ⟨hdIoc, hdBad⟩ := Finset.mem_filter.mp hd
          unfold badTwistPrime at hdBad
          obtain ⟨hdP, hd8, hNd, s, hsβ, hsY, hz⟩ := hdBad
          let : Fact d.Prime := hdP
          let : NeZero (N * d) := ⟨Nat.mul_ne_zero (NeZero.ne N) hdP.out.ne_zero⟩
          let : NeZero (f * d) := ⟨Nat.mul_ne_zero (NeZero.ne f) hdP.out.ne_zero⟩
          have hd₂ : d ≠ 2 := by omega
          have hfd : f.Coprime d := hNd.of_dvd_left hf
          have hs₁ : s.re < 1 := lt_of_not_ge fun hs ↦
            entireL_ne_zero (quadTwist (ψ.changeLevel hf) d) hs hz
          have hs₀ : 0 < s.re := by linarith only [hβ, hsβ]
          have hsource : quadTwist (ψ.changeLevel hf) d ≠ 1 := quadTwist_ne_one _ d hd₂ hNd
          have htarget : quadTwist ψ d ≠ 1 := quadTwist_ne_one _ d hd₂ hfd
          have hlevel : f * d ∣ N * d := by
            simpa only [Nat.mul_comm d] using mul_dvd_mul_left d hf
          have htwist : quadTwist (ψ.changeLevel hf) d = (quadTwist ψ d).changeLevel hlevel := by
            simp [quadTwist, ← DirichletCharacter.changeLevel_trans]
          have hzero : (quadTwist ψ d).LFunction s = 0 := by
            rw [entireL, ite_eq_right hsource, htwist,
              DirichletCharacter.LFunction_changeLevel hlevel (quadTwist ψ d) (Or.inl htarget)] at hz
            exact (mul_eq_zero.mp hz).resolve_right
              (prod_euler_factor_ne_zero (M := N * d) (quadTwist ψ d) hs₀.ne')
          have hdD : d ∈ D := Finset.mem_filter.mpr ⟨hdIoc, hdP.out, hd8, hfd⟩
          let dD : D := ⟨d, hdD⟩
          have hdB : dD ∈ B := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_attach D dD, s, ?_, ?_⟩
            · exact ⟨hsβ, hs₁.le, hsY⟩
            · simpa only [blockCharacter, dD] using hzero
          exact Finset.mem_map.mpr ⟨dD, hdB, rfl⟩
        have hcard :
            ((Finset.Ioc X (2 * X)).filter (badTwistPrime (ψ.changeLevel hf) β Y)).card ≤ B.card :=
          (Finset.card_le_card hsubset).trans_eq (Finset.card_map e)
        have hcardReal :
            (((Finset.Ioc X (2 * X)).filter (badTwistPrime (ψ.changeLevel hf) β Y)).card : ℝ) ≤
              (B.card : ℝ) := by exact_mod_cast hcard
        exact hcardReal.trans hcountX

      have hprime : ∃ d : Nat.Primes, d = A := by
        obtain ⟨p, _, hp, hpA⟩ := Nat.forall_exists_prime_gt_and_eq_mod ha 0
        exact ⟨⟨p, hp⟩, hpA⟩
      by_cases hY : Y < 0
      · obtain ⟨d, hd⟩ := hprime
        exact ⟨d, hd, fun _ s _ hsY ↦ (not_le_of_gt hY ((abs_nonneg s.im).trans hsY)).elim⟩
      by_cases hβ₁ : 1 ≤ β
      · obtain ⟨d, hd⟩ := hprime
        exact ⟨d, hd, fun ξ s hs _ ↦ entireL_ne_zero (quadTwist ξ d) (hβ₁.trans hs)⟩
      let a : ℝ := min (1 / 8) ((β - 1 / 2) / 3)
      have ha₀ : 0 < a := lt_min (by norm_num) (div_pos (sub_pos.mpr hβ) (by norm_num))
      have ha₈ : a ≤ 1 / 8 := min_le_left _ _
      have hβa : 1 / 2 + 3 * a ≤ β := by
        have hmin : a ≤ (β - 1 / 2) / 3 := min_le_right _ _
        linarith only [hmin]
      obtain ⟨c, R, hR, hW, hsphere⟩ :=
        exists_twistZeroWindow_disk ha₀ ha₈ hβa (le_of_not_gt hY)

      let α : ℝ := 1 - a ^ 2 / 2
      let σ : ℝ := 1 - a ^ 2 / 4
      have haSq : 0 < a ^ 2 := pow_pos ha₀ _
      have haSqUpper : a ^ 2 ≤ (1 / 64 : ℝ) := by
        calc
          a ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := (sq_le_sq₀ ha₀.le (by norm_num)).2 ha₈
          _ = _ := by norm_num
      have hα : 0 < α := by dsimp only [α]; linarith only [haSqUpper]
      have hασ : α < σ := by dsimp only [α, σ]; linarith only [haSq]
      have hσ₁ : σ < 1 := by dsimp only [σ]; linarith only [haSq]

      let S (ξ : DirichletCharacter ℂ N) (n : ℕ) : Finset ℕ :=
        (Finset.Ioc 0 n).filter (badTwistPrime ξ β Y)
      have hprefix (ξ : DirichletCharacter ℂ N) :
          (fun n : ℕ ↦ ((S ξ n).card : ℝ)) =O[atTop] fun n ↦ (n : ℝ) ^ α := by
        obtain ⟨C, hC, hblock⟩ := card_badTwistPrime_dyadic_le ξ hβ ha₀ ha₈ hR hW hsphere
        obtain ⟨D, _, hD⟩ := card_filter_Ioc_prefix_le (badTwistPrime ξ β Y) hC.le hα hblock
        refine Asymptotics.IsBigO.of_bound D (Filter.Eventually.of_forall fun n ↦ ?_)
        rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α)]
        exact hD n

      let P (p : ℕ) : Prop := p.Prime ∧ (p : ZMod N) = A
      let T (n : ℕ) : Finset ℕ := (Finset.Ioc 0 n).filter P
      let f (p : ℕ) : ℂ := if P p then 1 else 0
      by_contra hfail
      -- Failure of the selector covers the residue-class primes by the finite family of bad sets.
      have hcover (n : ℕ) : (T n).card ≤ ∑ ξ : DirichletCharacter ℂ N, (S ξ n).card := by
        have hsubset : T n ⊆ Finset.univ.biUnion (fun ξ ↦ S ξ n) := by
          intro p hp
          obtain ⟨hpIoc, hpClass⟩ := Finset.mem_filter.mp hp
          change p.Prime ∧ (p : ZMod N) = A at hpClass
          obtain ⟨hpPrime, hpA⟩ := hpClass
          let d : Nat.Primes := ⟨p, hpPrime⟩
          let : Fact d.1.Prime := ⟨d.2⟩
          let : NeZero (N * d.1) := ⟨Nat.mul_ne_zero (NeZero.ne N) d.2.ne_zero⟩
          have hdA : d = A := hpA
          obtain ⟨hd8, hNd⟩ := H d hdA
          have hbad : ∃ (ξ : DirichletCharacter ℂ N) (s : ℂ),
              β ≤ s.re ∧ |s.im| ≤ Y ∧ entireL (@quadTwist N ξ d _) s = 0 := by
            by_contra hnone
            apply hfail
            refine ⟨d, hdA, ?_⟩
            intro ξ s hsβ hsY hz
            exact hnone ⟨ξ, s, hsβ, hsY, hz⟩
          obtain ⟨ξ, s, hsβ, hsY, hz⟩ := hbad
          refine Finset.mem_biUnion.mpr ⟨ξ, Finset.mem_univ _, ?_⟩
          exact Finset.mem_filter.mpr ⟨hpIoc, ⟨⟨hpPrime⟩, hd8, hNd, s, hsβ, hsY, hz⟩⟩
        exact (Finset.card_le_card hsubset).trans Finset.card_biUnion_le

      have hIcc (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
        ext p
        simp only [Finset.mem_Icc, Finset.mem_Ioc]
        omega
      have hcoeff (n : ℕ) : (∑ p ∈ Finset.Icc 1 n, ‖f p‖) = ((T n).card : ℝ) := by
        rw [hIcc]
        simp only [f, apply_ite norm, norm_one, norm_zero, T]
        exact Finset.sum_boole (R := ℝ) P _
      have hnorm (n : ℕ) :
          ‖(∑ p ∈ Finset.Icc 1 n, ‖f p‖)‖ ≤ ∑ ξ : DirichletCharacter ℂ N, ((S ξ n).card : ℝ) := by
        rw [hcoeff, Real.norm_natCast, ← Nat.cast_sum]
        exact_mod_cast hcover n
      have hO : (fun n ↦ ∑ p ∈ Finset.Icc 1 n, ‖f p‖) =O[atTop] fun n ↦ (n : ℝ) ^ α :=
        (Asymptotics.IsBigO.of_norm_le hnorm).trans <|
          Asymptotics.IsBigO.fun_sum (s := (Finset.univ : Finset (DirichletCharacter ℂ N)))
            (fun ξ _ ↦ hprefix ξ)

      have hsum : LSeriesSummable f (σ : ℂ) :=
        LSeriesSummable_of_sum_norm_bigO hO hα.le (by simpa only [Complex.ofReal_re] using hασ)
      have hσre : (σ : ℂ).re < (1 : ℂ).re := by
        simpa only [Complex.ofReal_re, Complex.one_re] using hσ₁
      have habscissa : LSeries.abscissaOfAbsConv f < (1 : ℂ).re :=
        hsum.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr hσre)
      have hlog := LSeriesSummable_logMul_of_lt_re (f := f) (s := 1) habscissa
      exact ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div ha
        (hlog.norm.of_norm_bounded (by
          simp +contextual [f, P, Set.indicator, LSeries.term, apply_ite, ite_and,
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
