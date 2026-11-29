/- GID: D5/S3/Zeros/GRH/New/Curve/FormalParameterInertNormalForm
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/New/Curve/FormalParameterInertNormalForm
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The compact theta formal-parameter normal form at inert primes at least five. -/

-- The compact construction is adapted from Alpöge's FormalParameter.lean.
-- Apache 2.0 license, notice and attribution: docs/reports/third-party/grh-lean/
import D5.S3.Zeros.GRH.New.Curve.FormalParameter
import D5.S3.Zeros.GRH.New.Curve.FormalParameterInertCoefficient

/-! The compact theta normal form for inert primes at least five. -/

set_option autoImplicit false

open PowerSeries Complex IsUltrametricDist ComplexConjugate Nat

attribute [-simp] map_smul

attribute [local simp] coeff_X subst_smul subst_sub subst_pow subst_X coeff_derivative
  congruencePart ite_apply ModEq.rfl NeZero.one_le NeZero.ne norm_p_eq_inv pow_eq_one_iff_of_nonneg
  MulChar.map_zero pow_le_one_iff_of_nonneg

attribute [local simp ←] subst_comp_subst_apply Real.rpow_mul_natCast Real.rpow_add_one

section
variable {p e Q : ℕ} [Fact (Nat.Prime p)]

private lemma coefficient_of_supported_prime (hp : 13 ≤ p ∨ (5 ≤ p ∧ e = 2)) (he : e = 1 ∨ e = 2) (hQ : p ^ e = Q + 1)
    {ϖ : ℂ_[p]} (hπ : ‖ϖ ^ Q‖ ^ 2 = (↑p)⁻¹ ^ e) (ϖ0 : ϖ ≠ 0) {m n Z μ} (hn : d⁄dX n ∈
    seriesToCp.range) (hw : d⁄dX Z ∈ seriesToCp.range) (hn0 : coeff 0 n = 0) (R : ∀ j, ¬Q ∣ j →
  coeff (j + 1) Z = 0) (nc : coeff (Q + 1) Z = -(ϖ ^ Q)⁻¹) (m0 : ∀ k ≤ 2, coeff k m = 0) (hm : d⁄dX
  m = n * d⁄dX Z) (hμ : μ = (ϖ ^ (p + 1) / p)⁻¹ • rescale ϖ (congruencePart Q (p + 1) m)) :
  ‖coeff (p + 1) μ‖ ≤ 1 ∧ ‖coeff (p + p ^ e) μ‖ ≤ 1 ∧ (ϖ ^ Q)⁻¹ • (μ - coeff (p + 1) μ •
  X ^ (p + 1) - coeff (p + p ^ e) μ • X ^ (p + p ^ e)) ∈ seriesToCp.range := by
  rcases hp with hp | ⟨hp, rfl⟩
  · exact norm_coeff_le_of_deriv hp he hQ hπ ϖ0 hn hw hn0 R nc m0 hm hμ
  · exact norm_coeff_le_of_deriv_inert_coefficient hp hQ.symm hπ hn hw R hm hμ
end

set_option maxHeartbeats 4000000 in
private lemma CMLattice.exists_formal_parameter_of_supported_prime {d} [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact
  p.Prime] [PadicPlace p] : ∃ e ϖ, ∃ (π : valRingCp p) (S E : (valRingCp p)⟦X⟧), (e ≠ 0 ∧ ‖ϖ‖ =
  p ^ (-nonsplitWeight d p) ∧ (↑p)⁻¹ ≤ ‖π.1‖ ∧ ‖π.1‖ < 1 ∧ (seriesToCp S).constantCoeff = 0 ∧
  S - S ^ p ^ e = X + π • E ∧ ∃ T ∈ C.phiSeriesRing, rescale ϖ T = ϖ • seriesToCp S) ∧
  (chiK d p ≠ 1 → (13 ≤ p ∨ (5 ≤ p ∧ chiK d p = -1)) → ∃ u₀ u₁ u₂ : valRingCp p, ∃ R ψ, ‖π.1‖ = p ^ ((chiK d p - 1) / 2 : ℝ) ∧
  (e = 1 ∧ p = d ∨ e = 2 ∧ u₀ = 0 ∧ ‖u₁.1‖ = 1) ∧ ψ = seriesToCp (u₀ • X ^ 2 + u₁ • S ^ (p + 1) +
  u₂ • S ^ (p + p ^ e) + π • R) ∧ ψ.constantCoeff = 0 ∧ ∀ n, p.Coprime n → ∃ N κ : ℂ_[p],
  (‖N‖ = 1 ∧ ‖κ‖ = p ^ ((1 - chiK d p) / 2 - 1 / (p - 1) : ℝ)) ∧ ∀ y : ℂ, n * y ∈ C.Λ → ∃ V, rescale
  ϖ (taylorVia ιₚ (C.twistedTranslate 1 y C.θ)) = rescale N (expSubst (κ • ψ) * seriesToCp V)) := by
  let a := ite (p = d) (I * √d) p
  obtain ⟨e, s, ha, hq, hs, hρ, h', t, K, he, hπ⟩ : ∃ e s : ℕ, a ∈ quadInt d ∧ primeNorm d p =
    p ^ e ∧ ‖ιₚ a‖ ^ 2 = (↑p)⁻¹ ^ s ∧ nonsplitWeight d p = s / 2 / (primeNorm d p - 1) ∧
    chiK d p = 1 + s - 2 * e ∧ 1 < p ∧ (e = 1 ∧ a = p ∧ s = 2 ∨ a * conj a = primeNorm d p ∧
    Odd p ∧ 2 < p ∧ e = s ∧ (e = 1 ∧ p = d ∨ e = 2)) ∧ e ≠ 0 ∧ ‖ιₚ a‖ < 1
  obtain ⟨rfl, _⟩ | ⟨_, _ | _⟩ := chiK_cases d p <;> [use 1, 1; use 1, 2; use 2, 2] <;> simp [a,
    nonsplitWeight, ← sq, map_sqrt_neg_sq, mul_pow, ← norm_pow, -map_mul, map_mul conj,
    sqrt_neg_mem_quadInt, *, ← ofReal_pow, inv_lt_one_iff₀,
    ← sq_lt_one_iff₀] <;> grind [QuadField.chiK_two, Fact, prime_def, Prime.odd_iff]
  obtain ⟨m, hm⟩ := exists_eq_add_one.2 (pow_pos t.le e)
  have M : NeZero m := ⟨by aesop⟩
  obtain ⟨⟨L, L₂, L0, L1, hθ, dL, nL, hL⟩, pm, ζ, hζ⟩ := C.exists_log_theta, ((coprime_pow_left_iff
    he.bot_lt p m).1 (by simp [*])).norm_natCast_eq_one ℂ_[p],
    @HasEnoughRootsOfUnity.prim ℂ_[p] _ m _
  obtain ⟨nζ, G, g : @IsSeriesGenerator p _ seriesToCp.range X, tX : @seriesToCp p _ _ X = X, l⟩ :=
    (hζ.isOfFinOrder M.1).norm_eq_one, C.isSeriesGenerator_translatedWpDeriv, by
    simp [IsSeriesGenerator, eq_comm], map_X _, hm ▸ le_self_pow he p
  have hi (i : ℤ) := hL (ζ ^ i, _) (mem_normPairClosure_of_pow_eq _ (by simp [*])
    (by simp [*, pow_succ, ← zpow_natCast, zpow_comm ζ i, hζ.zpow_eq_one]))
  have hT@⟨_, _⟩ := G.of_mem (congr($(congruencePart_eq_sum hζ 1 _) ∈ _).ge (G.smul_mem
    (by simp [*]) (sum_mem fun i _ ↦ G.smul_mem (by simp [*]) (hi i).1))) (by simp) (by simp)
  set T := @congruencePart p _ m 1 _
  obtain ⟨Z, Z0, TZ, ZT, hZ⟩ := hT.exists_subst_inverse
  obtain ⟨sZ : HasSubst Z, Z1⟩ := by simpa, by simpa [*] using congr(coeff 1 $TZ)
  have z i := congr(subst (subst Z $(show ζ ^ i • T = rescale (ζ ^ i) T by
    ext; simp +contextual [T, pow_right_comm ζ i, pow_eq_pow_of_modEq (b := 1) _ hζ.1])) Z)
  simp [*, ← rescale_eq_subst] at z
  have R n := congr(coeff (n + 1) $(z 1))
  simp [hζ.pow_eq_one_iff_dvd, pow_succ, hζ.ne_zero, or_iff_not_imp_left] at R
  have hX : ∀ k < m + 1, coeff k (Z - X) = 0
  rintro (_ | _ | k) <;> simp +contextual [not_dvd_of_pos_of_lt, *]
  obtain ⟨hd, hg, ⟨ϖ, τt⟩, wi⟩ := coeff_subst_tangent (X_pow_dvd_iff.2 hX), hZ.1 (G.rescale_mem
    (hL _ (subset_closure ⟨_, ha, rfl⟩)).1 hT.generator_mem), IsAIC.exists_pow_eq m (-coeff (m + 1)
    Z)⁻¹, (g.exists_mul_eq_one (hZ.1 (C.deriv_mem_phiSeriesRing hT.generator_mem))
    (by simp [← coeff_zero_eq_constantCoeff,
    *])).elim fun _ k ↦ inv_unique k.2 ((derivative_subst sZ).symm.trans (by simp [*])) ▸ k.1
  have cZ k hk := by simpa [hX k hk] using hd k (le_of_lt hk)
  have U k := C.one_le_norm_coeff_translatedWp_nonsplit fun f ↦ (fun i ↦
    norm_lt_one_of_eq_mul_add_mul (i p) (v := -coeff p (Z - X) * p) (i 1)
    (by simp [*]; ring) norm_p_lt_one k) ∘ mem_range_seriesToCp.1 ∘ hZ.1
  replace τt : coeff (m + 1) Z = -(ϖ ^ m)⁻¹ := by simp [τt]
  have cg k := (mem_range_seriesToCp.1 hg (m + 1)).eq_of_not_lt (K.elim k fun K k ↦
    C.exists_unit_coeff_degree_le Z0 Z1 hZ.1 ⟨C.5 ha, by simp [*]⟩ K.2.1.pow hg (by simp [*])
    (by simp [*]) fun n h ↦ (hm ▸ h).eq_or_lt.elim (· ▸ k.ne) (by simp +contextual [← cZ _ · T,
    hπ.ne, -subst_rescale_eq_subst_smul, apply_ite, *]))
  simp [eq_sub_of_add_eq (hd _ .refl T).symm, ← sub_eq_add_neg, ← sub_one_mul, mul_assoc, hπ.ne, *,
    norm_sub_eq_max_of_norm_sub_ne_norm_sub _ (ιₚ 0), pow_succ, -subst_rescale_eq_subst_smul,
    hπ.le] at cg
  have nπ := eq_of_div_eq_one (cg fun h _ _ ↦ by
    simp [h] at hm; simpa [*, field] using mt U (·.2 (by omega)))
  rw [nπ, ← norm_pow] at hs hπ
  have ϖ0 : ϖ ≠ 0 := (by simp [·, eq_comm] at hs)
  have E : (ϖ ^ m)⁻¹ • (X - X ^ (m + 1) - ϖ⁻¹ • rescale ϖ Z) ∈ seriesToCp.range
  rw [mem_range_seriesToCp]
  rintro (_ | k) <;> (try obtain ⟨_ | _ | j, ⟨⟩⟩ | _ := em (m ∣ k)) <;> simp [pow_mul,
    pow_succ' ϖ, mul_assoc, ne_of_apply_ne (m ∣ ·), *]
  obtain ⟨b, nb, c⟩ := exists_norm_eq_inv_pow_bounds (m * (j + 2)) 0 1 0 (j + 2) hm
  grw [← mem_range_seriesToCp.1 wi, coeff_derivative, norm_mul, nb, ← mul_assoc, mul_comm]; gcongr
  rw [← sq_le_sq₀, mul_pow, pow_right_comm, ← norm_pow] <;> simp [*, -norm_pow, field, ← pow_mul,
    ← pow_add, pow_le_pow_iff_right₀]; clear * - K t c; grind [ModEq.eq_of_abs_lt,
    PrimeSevenModEight]
  obtain ⟨S, S0, u, -, i⟩ :=
    (g.of_mem (by simpa [*] using (sub_mem (sub_mem g.generator_mem (pow_mem g.generator_mem
    m.succ)) (g.smul_mem hπ.le E))) (by simp [*]) (by simp [*])).exists_subst_inverse
  choose c hc using fun {g} ↦ (@i g).1; have ZS f := by
    simpa [← u, *, -u] using (rescale_eq_subst ϖ f).symm
  refine have nϖ := by rw [← pow_left_inj₀ (n := m * 2), pow_mul,
      ← norm_pow, hs] <;> simp [*, ← mul_assoc]; bound
    ⟨e, ϖ, ⟨_, hπ.le⟩, c g.generator_mem, c E, ⟨he, nϖ, by rw [← sq_le_sq₀, hs] <;> bound, hπ,
    by simp [*], map_injective _ (valRingCp p).subtype_injective (by simp [map, *]), T,
      hT.generator_mem, by simp [← ZS, *]⟩, fun _ hp ↦ ?_⟩
  obtain ⟨⟨⟩, -, o, -, ⟨⟩, he⟩ := by simpa [translatedWp] using congr(coeff 0 $dL),
    K.resolve_left (by omega)
  let L₁ := L - coeff 2 L • X ^ 2
  have dL : d⁄dX (d⁄dX L₁) = taylorVia ιₚ C.translatedWp
  simp [L₁, *, sq, smul_eq_C_mul]
  have hcoeff : 13 ≤ p ∨ (5 ≤ p ∧ e = 2) := by
    rcases hp with hp | ⟨hp, hinert⟩
    · exact Or.inl hp
    exact Or.inr ⟨hp, by omega⟩
  obtain ⟨b, v, r⟩ := coefficient_of_supported_prime hcoeff (by omega) hm hs ϖ0 (derivative_subst sZ ▸ mul_mem
    (hZ.1 (dL ▸ taylorVia_translatedWp_mem_phiSeriesRing _)) wi) wi
    (by simp [↓cZ, ↓coeff_derivative, L₁, *]) R τt (fun k _ ↦ (cZ k
    (by omega) L₁).trans (by interval_cases k <;> simp [L₁, *])) (derivative_subst sZ) rfl
  set κ := ϖ ^ _ / _; set ψ := κ⁻¹ • rescale ϖ (congruencePart m (p + 1) L)
  refine Exists.elim ?_ fun w : ‖_‖ ≤ 1 ↦ (⟨⟨coeff 2 ψ, w⟩, ⟨_, b⟩, ⟨_, v⟩, c r, ψ, ?_, ·, by
    symm; simp only [map_add, seriesToCp_smul, *, ↓congruencePart_eq_sum hζ _ (.subst Z
      _), ↓rescale_subst Z0, ← subst_rescale_eq_subst_smul _ sZ, ← coe_substAlgHom sZ, ← map_sum,
      ← congruencePart_eq_sum hζ, ← map_smul]
    ext; simp [*, coe_substAlgHom, ψ, L₁, -ite_smul]; split <;> simp [*], by
    simp [ψ, *], fun n k ↦ have : n ≠ 0 := (by simp [·, t.ne'] at k)
    ⟨(n * m)⁻¹, -(n * m) ^ 2 * κ, cast (by simp [k.norm_natCast_eq_one, *]; rfl) ?_, fun y hy ↦
      (C.rescale_translate_eq_theta_pow_mul
      (δ := ↑(n * m)) ⟨C.5 (by simp [mul_mem]), by simp_rw [map_natCast]; norm_cast⟩ (by simp [*])
      (by simpa [mul_assoc, mul_comm n] using nsmul_mem hy m)).elim fun _ e ↦ ⟨c (g.rescale_mem
      (by simpa [↓mem_range_seriesToCp, apply_ite] using hπ.le) (hZ.1 (mul_mem (pow_mem
      (prod_mem (t := .range m) fun i _ ↦ G.rescale_mem (hi i).1 (hi (-i)).2.1) (n * m * n)) e.1))),
      by simpa [κ, -inv_div, *, ↓subst_rescale_eq_subst_smul, rescale_subst, ψ, sq, ← mul_assoc,
      ← subst_pow, exp_pow_eq_rescale_exp, ← expSubst_sum,
      ← expSubst_add, ↓congruencePart_eq_sum hζ, rescale_rescale, hζ.ne_zero,
      smul_smul, ← cast_smul_eq_nsmul ℂ_[p], mul_comm ϖ] using congr(rescale ϖ (rescale (n * m :
      ℂ_[p])⁻¹ $(e.2)))⟩⟩⟩) <;> obtain ⟨h, ⟨rfl, rfl⟩ | rfl⟩ := eq_tsub_of_add_eq hm.symm, he <;>
    simp only [ψ, congruencePart, coeff_mk, map_smul, coeff_rescale, Subtype.ext_iff] at b ⊢
  simp [a] at nπ hs
  split; simpa [κ, ← hs, nπ, pow_sub₀, ϖ0, pow_succ, h, field, (mod_cast
    o.coprime_two_right.norm_natCast_eq_one _ : ‖(1 + 1 : ℂ_[p])‖ = 1)] using nL
  simp
  have : p < m := by nlinarith only [hm, t]
  rw [ite_eq_right (absurd ·.symm.le_of_lt_add (by omega)), b.antisymm ((U (by simp [hX, this.le])
    ).1.trans _)] <;> simp [← dL, κ, cZ, this, field, ← cast_succ, -cast_add,
    @Coprime.norm_natCast_eq_one p]
  repeat simp [κ, *, -hm]; congr 1; field [sub_eq_zero, t.ne']

/-- At an inert prime `p ≥ 5`, the compact theta construction has exponent two and a unit first
retained coefficient. The same formal parameter gives the factorization for every admissible
translate. -/
lemma CMLattice.exists_formal_parameter_inert {d} [PrimeSevenModEight d]
    (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : 5 ≤ p)
    (hinert : chiK d p = -1) : ∃ e ϖ, ∃ (π : valRingCp p) (S E : (valRingCp p)⟦X⟧), (e ≠ 0 ∧ ‖ϖ‖ =
  p ^ (-nonsplitWeight d p) ∧ (↑p)⁻¹ ≤ ‖π.1‖ ∧ ‖π.1‖ < 1 ∧ (seriesToCp S).constantCoeff = 0 ∧
  S - S ^ p ^ e = X + π • E ∧ ∃ T ∈ C.phiSeriesRing, rescale ϖ T = ϖ • seriesToCp S) ∧
  (∃ u₀ u₁ u₂ : valRingCp p, ∃ R ψ, ‖π.1‖ = p ^ ((chiK d p - 1) / 2 : ℝ) ∧
  (e = 2 ∧ u₀ = 0 ∧ ‖u₁.1‖ = 1) ∧ ψ = seriesToCp (u₀ • X ^ 2 + u₁ • S ^ (p + 1) +
  u₂ • S ^ (p + p ^ e) + π • R) ∧ ψ.constantCoeff = 0 ∧ ∀ n, Nat.Coprime p n → ∃ N κ : ℂ_[p],
  (‖N‖ = 1 ∧ ‖κ‖ = p ^ ((1 - chiK d p) / 2 - 1 / (p - 1) : ℝ)) ∧ ∀ y : ℂ, n * y ∈ C.Λ → ∃ V, rescale
  ϖ (taylorVia ιₚ (C.twistedTranslate 1 y C.θ)) = rescale N (expSubst (κ • ψ) * seriesToCp V)) := by
  obtain ⟨e, ϖ, π, S, E, hS, hΨ⟩ := C.exists_formal_parameter_of_supported_prime (p := p)
  have hnon : chiK d p ≠ 1 := by omega
  obtain ⟨u₀, u₁, u₂, R, ψ, hπ, hu, hψ, hzero, hfactor⟩ := hΨ hnon (.inr ⟨hp, hinert⟩)
  have hunit := hu.resolve_left fun ⟨_, hpd⟩ => by
    rcases chiK_cases d p with ⟨_, hχ⟩ | ⟨hne, _⟩
    · omega
    · exact hne hpd
  exact ⟨e, ϖ, π, S, E, hS, u₀, u₁, u₂, R, ψ, hπ, hunit, hψ, hzero, hfactor⟩
