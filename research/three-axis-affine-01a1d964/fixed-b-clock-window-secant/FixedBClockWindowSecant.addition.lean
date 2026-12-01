/- Insert this block immediately before
   `end D5.S3.Arith.Robin.PriceRecord.FixedBIntegerClock`. -/

private theorem eventually_small_clock_coefficient {f : ℝ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℝ, |B| ≤ M → |(B / log 2) * f L| < δ := by
  have habs : Tendsto (fun L => |f L|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp hf
  have hscaled : Tendsto (fun L => (M / log 2) * |f L|) atTop (𝓝 0) := by
    simpa only [mul_zero] using habs.const_mul (M / log 2)
  filter_upwards [hscaled.eventually (eventually_lt_nhds hδ)] with L hL
  intro B hB
  calc
    |(B / log 2) * f L| = (|B| / log 2) * |f L| := by
      rw [abs_mul, abs_div, abs_of_pos logTwo_pos]
    _ ≤ (M / log 2) * |f L| := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hB logTwo_pos.le) (abs_nonneg _)
    _ < δ := hL

private theorem eventually_uniform_clock_factors {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℝ, |B| ≤ M →
      (exp (-1) < relativeFactor ε B L ∧ relativeFactor ε B L < exp 1) ∧
      (-2 ≤ derivativeFactor ε B L ∧ derivativeFactor ε B L ≤ -1 / 2) := by
  have hlo : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hhi : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  have hδ : 0 < min (1 - exp (-1)) (exp 1 - 1) :=
    lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
  have hdiff : Tendsto (fun L => (1 + ε) * decay ε 5 L - 4 * decay ε 4 L) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      ((decay_tendsto_zero hε 5).const_mul (1 + ε)).sub
        ((decay_tendsto_zero hε 4).const_mul (4 : ℝ))
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    eventually_small_clock_coefficient (decay_tendsto_zero hε 5) M hδ,
    eventually_small_clock_coefficient hdiff M (show 0 < (1 / 4 : ℝ) by norm_num)]
    with L hL hfactor hderiv
  intro B hB
  have hf := hfactor B hB
  have hf₁ := (abs_lt.mp (hf.trans_le (min_le_left _ _))).2
  have hf₂ := (abs_lt.mp (hf.trans_le (min_le_right _ _))).1
  have hd := abs_lt.mp (hderiv B hB)
  have hLpos : 0 < L := by linarith only [hL]
  have hinvLo : 0 ≤ 1 / L := (one_div_pos.mpr hLpos).le
  have hinvHi : 1 / L ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL
  constructor
  · unfold relativeFactor
    exact ⟨by linarith only [hf₁], by linarith only [hf₂]⟩
  · unfold derivativeFactor
    exact ⟨by linarith only [hinvHi, hd.1], by linarith only [hinvLo, hd.2]⟩

private theorem strictAntiOn_clock_tail {ε B A : ℝ} (hA : 0 < A)
    (hderiv : ∀ L : ℝ, A ≤ L → derivativeFactor ε B L ≤ -1 / 2) :
    StrictAntiOn (price ε B) (Ici A) := by
  have hcont : ContinuousOn (price ε B) (Ici A) := by
    intro x hx
    exact (hasDerivAt_price (hA.trans_le hx)).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici A) hcont ?_
  intro x hx
  have hxA : A ≤ x := interior_subset hx
  have hxpos := hA.trans_le hxA
  rw [(hasDerivAt_price hxpos).deriv]
  exact mul_neg_of_pos_of_neg (basePrice_pos hxpos)
    ((hderiv x hxA).trans_lt (by norm_num))

private theorem clock_window_bracketed_root {ε B R t : ℝ} (hR : 0 < R - 1)
    (ht : basePrice R = t) (hlo : exp (-1) < relativeFactor ε B (R - 1))
    (hhi : relativeFactor ε B (R + 1) < exp 1) :
    ∃ L ∈ Icc (R - 1) (R + 1), price ε B L = t := by
  obtain ⟨hleft, hright⟩ := price_bracket hR hlo hhi
  rw [ht] at hleft hright
  have hcont : ContinuousOn (price ε B) (Icc (R - 1) (R + 1)) := by
    intro x hx
    exact (hasDerivAt_price (hR.trans_le hx.1)).continuousAt.continuousWithinAt
  exact intermediate_value_Icc' (by linarith : R - 1 ≤ R + 1) hcont
    (show t ∈ Icc (price ε B (R + 1)) (price ε B (R - 1)) from ⟨hleft.le, hright.le⟩)

private theorem clock_window_coordinates {R L : ℝ} (hR : 2 ≤ R)
    (hL : L ∈ Icc (R - 1) (R + 1)) : 0 < L ∧ R / 2 ≤ L ∧ L ≤ 2 * R := by
  exact ⟨by linarith only [hR, hL.1], by linarith only [hR, hL.1],
    by linarith only [hR, hL.2]⟩

private theorem basePrice_clock_window {R L : ℝ} (hR : 2 ≤ R)
    (hL : L ∈ Icc (R - 1) (R + 1)) :
    (exp (-1) / 2) * basePrice R ≤ basePrice L ∧
      basePrice L ≤ (2 * exp 1) * basePrice R := by
  obtain ⟨hLpos, hhalf, hdouble⟩ := clock_window_coordinates hR hL
  have hRpos : 0 < R := by linarith only [hR]
  let N := log 2 * exp (-R)
  have hN : 0 ≤ N := (mul_pos logTwo_pos (exp_pos _)).le
  have hlow : basePrice R / 2 ≤ N / L := calc
    _ = N / (2 * R) := by
      change N / R / 2 = N / (2 * R)
      field_simp [hRpos.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left hN hLpos hdouble
  have hhigh : N / L ≤ 2 * basePrice R := calc
    _ ≤ N / (R / 2) := div_le_div_of_nonneg_left hN (by positivity) hhalf
    _ = _ := by
      change N / (R / 2) = 2 * (N / R)
      field_simp [hRpos.ne'] <;> ring
  have hExpLow : exp (-1) ≤ exp (R - L) := exp_le_exp.mpr (by linarith only [hL.2])
  have hExpHigh : exp (R - L) ≤ exp 1 := exp_le_exp.mpr (by linarith only [hL.1])
  have hshift : basePrice L = exp (R - L) * (N / L) := by
    simpa only [N, show R + (L - R) = L by ring, show -(L - R) = R - L by ring]
      using basePrice_add R (L - R)
  rw [hshift]
  constructor
  · calc
      _ = exp (-1) * (basePrice R / 2) := by ring
      _ ≤ _ := mul_le_mul hExpLow hlow
        (div_nonneg (basePrice_pos hRpos).le (by norm_num)) (exp_pos _).le
  · calc
      _ ≤ exp 1 * (2 * basePrice R) :=
        mul_le_mul hExpHigh hhigh (div_nonneg hN hLpos.le) (exp_pos _).le
      _ = _ := by ring

private def clockPerturbation (ε L : ℝ) : ℝ := exp (-(1 + ε) * L) * L ^ 4

private theorem clockPerturbation_pos {ε L : ℝ} (hL : 0 < L) :
    0 < clockPerturbation ε L :=
  mul_pos (exp_pos _) (pow_pos hL _)

private theorem clockPerturbation_window {ε R L : ℝ} (hε : 0 < ε) (hR : 2 ≤ R)
    (hL : L ∈ Icc (R - 1) (R + 1)) :
    (exp (-(1 + ε)) / 16) * clockPerturbation ε R ≤ clockPerturbation ε L ∧
      clockPerturbation ε L ≤ (16 * exp (1 + ε)) * clockPerturbation ε R := by
  obtain ⟨hLpos, hhalf, hdouble⟩ := clock_window_coordinates hR hL
  have hRpos : 0 < R := by linarith only [hR]
  have hε₁ : 0 ≤ 1 + ε := by linarith only [hε]
  have hExpLow : exp (-(1 + ε)) ≤ exp ((1 + ε) * (R - L)) := by
    apply exp_le_exp.mpr
    simpa only [mul_neg_one] using
      mul_le_mul_of_nonneg_left (show -1 ≤ R - L by linarith only [hL.2]) hε₁
  have hExpHigh : exp ((1 + ε) * (R - L)) ≤ exp (1 + ε) := by
    apply exp_le_exp.mpr
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show R - L ≤ 1 by linarith only [hL.1]) hε₁
  have hpowLow : R ^ 4 / 16 ≤ L ^ 4 := calc
    _ = (R / 2) ^ 4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hhalf 4
  have hpowHigh : L ^ 4 ≤ 16 * R ^ 4 := calc
    _ ≤ (2 * R) ^ 4 := pow_le_pow_left₀ hLpos.le hdouble 4
    _ = _ := by ring
  let E := exp (-(1 + ε) * R)
  have hE : 0 ≤ E := (exp_pos _).le
  have hshift : clockPerturbation ε L = exp ((1 + ε) * (R - L)) * (E * L ^ 4) := by
    change exp (-(1 + ε) * L) * L ^ 4 = _
    rw [show -(1 + ε) * L = (1 + ε) * (R - L) + -(1 + ε) * R by ring, exp_add, mul_assoc]
  rw [hshift]
  constructor
  · calc
      _ = exp (-(1 + ε)) * (E * (R ^ 4 / 16)) := by
        change (exp (-(1 + ε)) / 16) * (E * R ^ 4) = _
        ring
      _ ≤ _ := mul_le_mul hExpLow (mul_le_mul_of_nonneg_left hpowLow hE)
        (mul_nonneg hE (div_nonneg (pow_nonneg hRpos.le _) (by norm_num))) (exp_pos _).le
  · calc
      _ ≤ exp (1 + ε) * (E * (16 * R ^ 4)) :=
        mul_le_mul hExpHigh (mul_le_mul_of_nonneg_left hpowHigh hE)
          (mul_nonneg hE (pow_nonneg hLpos.le _)) (exp_pos _).le
      _ = _ := by
        change _ = (16 * exp (1 + ε)) * (E * R ^ 4)
        ring

private def clockSecantLower (ε : ℝ) : ℝ :=
  (exp (-(1 + ε)) / 16) / ((4 * exp 1) * log 2)

private def clockSecantUpper (ε : ℝ) : ℝ :=
  (16 * exp (1 + ε)) / ((exp (-1) / 4) * log 2)

private theorem fixedB_price_root_window_secant {ε A R B₁ B₂ L₁ L₂ t : ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hR : 2 ≤ R) (hRA : A ≤ R - 1)
    (hanti : StrictAntiOn (price ε B₁) (Ici A))
    (hderiv : ∀ L : ℝ, A ≤ L →
      -2 ≤ derivativeFactor ε B₁ L ∧ derivativeFactor ε B₁ L ≤ -1 / 2)
    (hB : B₁ < B₂) (hL₁ : L₁ ∈ Icc (R - 1) (R + 1))
    (hL₂ : L₂ ∈ Icc (R - 1) (R + 1))
    (hroot₁ : price ε B₁ L₁ = t) (hroot₂ : price ε B₂ L₂ = t) :
    L₂ < L₁ ∧
      clockSecantLower ε * decay ε 5 R * (B₂ - B₁) ≤ L₁ - L₂ ∧
      L₁ - L₂ ≤ clockSecantUpper ε * decay ε 5 R * (B₂ - B₁) := by
  have hL₁A : A ≤ L₁ := hRA.trans hL₁.1
  have hL₂A : A ≤ L₂ := hRA.trans hL₂.1
  have hBpos := sub_pos.mpr hB
  have hidentity :
      price ε B₁ L₂ - price ε B₁ L₁ = (B₂ - B₁) * clockPerturbation ε L₂ := calc
    _ = price ε B₁ L₂ - price ε B₂ L₂ := by rw [hroot₁, hroot₂]
    _ = _ := by unfold price clockPerturbation; ring
  have hpricePos : 0 < price ε B₁ L₂ - price ε B₁ L₁ := by
    rw [hidentity]
    exact mul_pos hBpos (clockPerturbation_pos (hA.trans_le hL₂A))
  have horder : L₂ < L₁ := by
    apply lt_of_not_ge
    intro hle
    have h := hanti.antitoneOn (show L₁ ∈ Ici A from hL₁A)
      (show L₂ ∈ Ici A from hL₂A) hle
    exact (not_lt_of_ge h) (sub_pos.mp hpricePos)
  have hgap := sub_pos.mpr horder
  have hcont : ContinuousOn (price ε B₁) (Icc L₂ L₁) := by
    intro x hx
    exact (hasDerivAt_price (hA.trans_le (hL₂A.trans hx.1))).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hzeq⟩ := exists_hasDerivAt_eq_slope (price ε B₁)
    (fun L => basePrice L * derivativeFactor ε B₁ L) horder hcont
    (fun x hx => hasDerivAt_price (hA.trans_le (hL₂A.trans hx.1.le)))
  have hzA : A ≤ z := hL₂A.trans hz.1.le
  have hzR : z ∈ Icc (R - 1) (R + 1) :=
    ⟨hL₂.1.trans hz.1.le, hz.2.le.trans hL₁.2⟩
  let D := (-derivativeFactor ε B₁ z) * basePrice z
  have hzEq := (eq_div_iff hgap.ne').1 hzeq
  have hbalance : D * (L₁ - L₂) = clockPerturbation ε L₂ * (B₂ - B₁) := calc
    _ = -(basePrice z * derivativeFactor ε B₁ z * (L₁ - L₂)) := by dsimp only [D]; ring
    _ = -(price ε B₁ L₁ - price ε B₁ L₂) := by rw [hzEq]
    _ = price ε B₁ L₂ - price ε B₁ L₁ := by ring
    _ = _ := hidentity.trans (mul_comm _ _)
  obtain ⟨hflo, hfhi⟩ := basePrice_clock_window hR hzR
  obtain ⟨hglo, hghi⟩ := clockPerturbation_window hε hR hL₂
  obtain ⟨hdlo, hdhi⟩ := hderiv z hzA
  have hfz := basePrice_pos (hA.trans_le hzA)
  have hDlo : (exp (-1) / 4) * basePrice R ≤ D := calc
    _ = (1 / 2) * ((exp (-1) / 2) * basePrice R) := by ring
    _ ≤ (1 / 2) * basePrice z := mul_le_mul_of_nonneg_left hflo (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hdhi]) hfz.le
  have hDhi : D ≤ (4 * exp 1) * basePrice R := calc
    _ ≤ 2 * basePrice z := mul_le_mul_of_nonneg_right (by linarith only [hdlo]) hfz.le
    _ ≤ 2 * ((2 * exp 1) * basePrice R) := mul_le_mul_of_nonneg_left hfhi (by norm_num)
    _ = _ := by ring
  have hcrossLo :
      (exp (-(1 + ε)) / 16) * clockPerturbation ε R * (B₂ - B₁)
        ≤ (L₁ - L₂) * ((4 * exp 1) * basePrice R) := calc
    _ ≤ clockPerturbation ε L₂ * (B₂ - B₁) := mul_le_mul_of_nonneg_right hglo hBpos.le
    _ = D * (L₁ - L₂) := hbalance.symm
    _ ≤ ((4 * exp 1) * basePrice R) * (L₁ - L₂) := mul_le_mul_of_nonneg_right hDhi hgap.le
    _ = _ := mul_comm _ _
  have hcrossHi :
      (L₁ - L₂) * ((exp (-1) / 4) * basePrice R)
        ≤ (16 * exp (1 + ε)) * clockPerturbation ε R * (B₂ - B₁) := calc
    _ = ((exp (-1) / 4) * basePrice R) * (L₁ - L₂) := mul_comm _ _
    _ ≤ D * (L₁ - L₂) := mul_le_mul_of_nonneg_right hDlo hgap.le
    _ = _ := hbalance
    _ ≤ _ := mul_le_mul_of_nonneg_right hghi hBpos.le
  have hRpos : 0 < R := by linarith only [hR]
  have hfR := basePrice_pos hRpos
  have hscale : clockPerturbation ε R = basePrice R * (decay ε 5 R / log 2) := by
    unfold clockPerturbation basePrice decay
    rw [exp_split]
    field_simp [hRpos.ne', logTwo_pos.ne'] <;> ring
  have hnormalize (p q : ℝ) (hq : 0 < q) :
      (p * clockPerturbation ε R * (B₂ - B₁)) / (q * basePrice R) =
        (p / (q * log 2)) * decay ε 5 R * (B₂ - B₁) := by
    rw [hscale]
    field_simp [hq.ne', hfR.ne', logTwo_pos.ne'] <;> ring
  have hqLo : 0 < exp (-1) / 4 := div_pos (exp_pos _) (by norm_num)
  have hqHi : 0 < 4 * exp 1 := mul_pos (by norm_num) (exp_pos _)
  refine ⟨horder, ?_, ?_⟩
  · calc
      _ = _ := (hnormalize (exp (-(1 + ε)) / 16) (4 * exp 1) hqHi).symm
      _ ≤ _ := (div_le_iff₀ (mul_pos hqHi hfR)).2 hcrossLo
  · calc
      _ ≤ _ := (le_div_iff₀ (mul_pos hqLo hfR)).2 hcrossHi
      _ = _ := hnormalize (16 * exp (1 + ε)) (exp (-1) / 4) hqLo

/-- A single exact integer clock serves every bounded parameter interval. Above a common
positive cutoff, each late root is unique and lies within one of the zero-parameter root.
On any such interval, the oriented secants have uniform positive lower and upper bounds
at scale `exp (-ε * reference e) * reference e ^ 5`. -/
theorem exists_fixedB_integerClock_uniform_secant {ε : ℝ} (hε : 0 < ε) :
    ∃ (clock : ℝ → ℤ → ℝ) (c C : ℝ), clock 0 = reference ∧ 0 < c ∧ 0 < C ∧
      ∀ M : ℝ, ∃ A : ℝ, 0 < A ∧
        ∀ᶠ e : ℤ in atTop,
          A ≤ reference e - 1 ∧
          (∀ B : ℝ, |B| ≤ M →
            A ≤ clock B e ∧ |clock B e - reference e| ≤ 1 ∧
            price ε B (clock B e) = targetPrice e ∧
            inverseClock ε B (clock B e) = (e : ℝ) ∧
            ∀ x : ℝ, A ≤ x → price ε B x = targetPrice e → x = clock B e) ∧
          ∀ B₁ B₂ : ℝ, |B₁| ≤ M → |B₂| ≤ M → B₁ < B₂ →
            clock B₂ e < clock B₁ e ∧
            c * (exp (-ε * reference e) * reference e ^ 5) * (B₂ - B₁)
              ≤ clock B₁ e - clock B₂ e ∧
            clock B₁ e - clock B₂ e
              ≤ C * (exp (-ε * reference e) * reference e ^ 5) * (B₂ - B₁) := by
  classical
  let Good (B : ℝ) (e : ℤ) (x : ℝ) :=
    x ∈ Icc (reference e - 1) (reference e + 1) ∧ price ε B x = targetPrice e
  let clock (B : ℝ) (e : ℤ) : ℝ :=
    if B = 0 then reference e
    else if h : ∃ x, Good B e x then Classical.choose h else reference e
  have hzero : clock 0 = reference := by funext e; simp [clock]
  have hc : 0 < clockSecantLower ε :=
    div_pos (div_pos (exp_pos _) (by norm_num))
      (mul_pos (mul_pos (by norm_num) (exp_pos _)) logTwo_pos)
  have hC : 0 < clockSecantUpper ε :=
    div_pos (mul_pos (by norm_num) (exp_pos _))
      (mul_pos (div_pos (exp_pos _) (by norm_num)) logTwo_pos)
  refine ⟨clock, clockSecantLower ε, clockSecantUpper ε, hzero, hc, hC, ?_⟩
  intro M
  obtain ⟨a, ha⟩ := eventually_atTop.mp (eventually_uniform_clock_factors hε M)
  let A := max a 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right a 1)
  have htail (L B : ℝ) (hL : A ≤ L) (hB : |B| ≤ M) :=
    ha L ((le_max_left a 1).trans hL) B hB
  have hanti (B : ℝ) (hB : |B| ≤ M) : StrictAntiOn (price ε B) (Ici A) :=
    strictAntiOn_clock_tail hA (fun L hL => (htail L B hL hB).2.2)
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℤ), reference_tendsto.eventually_ge_atTop (A + 1)]
    with e he hRe
  let R := reference e
  have hRA : A ≤ R - 1 := (le_sub_iff_add_le).2 hRe
  have hRA' : A ≤ R + 1 := hRA.trans (by linarith)
  have hR : 2 ≤ R := by
    have hA₁ : 1 ≤ A := le_max_right a 1
    change A + 1 ≤ R at hRe
    linarith only [hA₁, hRe]
  have hbase : basePrice R = targetPrice e :=
    (Classical.choose_spec (exists_reference e)).2 he
  have hsol (B : ℝ) (hB : |B| ≤ M) : Good B e (clock B e) := by
    by_cases hBzero : B = 0
    · subst B
      rw [hzero]
      exact ⟨⟨by linarith, by linarith⟩, reference_price ε he⟩
    · have hex : ∃ x, Good B e x :=
        clock_window_bracketed_root (hA.trans_le hRA) hbase
          (htail (R - 1) B hRA hB).1.1 (htail (R + 1) B hRA' hB).1.2
      simpa only [clock, if_neg hBzero, dif_pos hex] using Classical.choose_spec hex
  refine ⟨hRA, ?_, ?_⟩
  · intro B hB
    have h := hsol B hB
    have hwin : clock B e ∈ Icc (R - 1) (R + 1) := h.1
    have hlarge : A ≤ clock B e := hRA.trans hwin.1
    have hpos : 0 < price ε B (clock B e) := by
      rw [h.2]
      exact targetPrice_pos he
    refine ⟨hlarge, abs_le.mpr ⟨?_, ?_⟩, h.2, (inverseClock_eq_iff he hpos).2 h.2, ?_⟩
    · change -1 ≤ clock B e - R
      linarith only [hwin.1]
    · change clock B e - R ≤ 1
      linarith only [hwin.2]
    · intro x hx hEq
      exact (hanti B hB).injOn hx hlarge (hEq.trans h.2.symm)
  · intro B₁ B₂ hB₁ hB₂ hB
    have h₁ := hsol B₁ hB₁
    have h₂ := hsol B₂ hB₂
    exact fixedB_price_root_window_secant hε hA hR hRA (hanti B₁ hB₁)
      (fun L hL => (htail L B₁ hL hB₁).2) hB h₁.1 h₂.1 h₁.2 h₂.2
