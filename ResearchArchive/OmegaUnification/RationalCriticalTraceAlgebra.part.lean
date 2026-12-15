/-! Proof fragments for rational critical trace exclusion (#1944).
Requires `Mathlib.Tactic` and `D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap`.
The owner may place these private lemmas in the final source namespace. -/

/-- A rational point of the critical curve supplies a rational right triangle
of area one, by the explicit degree-two isogeny substitution. -/
private theorem critical_trace_area_one (A B : ℚ)
    (hA : 0 < A) (hB : 0 < B) (hsum : A+B < 1)
    (hcrit : ((1-A)*(1-B))^2-8*A*B = 0) :
    D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap.AreaOneTriangle := by
  let w : ℚ := ((1-A)^2*(1-B)+4*A)/2
  have hwfactor : w^2-2*A*(1+A^2) =
      ((1-A)^2/4)*(((1-A)*(1-B))^2-8*A*B) := by
    dsimp [w]
    ring
  rw [hcrit, mul_zero] at hwfactor
  have hw : w^2 = 2*A*(1+A^2) := sub_eq_zero.mp hwfactor
  let P : ℚ := 2*A
  let Q : ℚ := 2*w
  have hP : 0 < P := by dsimp [P]; positivity
  have hP2 : P < 2 := by dsimp [P]; linarith
  have hPne : P ≠ 0 := ne_of_gt hP
  have hQsq : Q^2 = P^3+4*P := by
    dsimp [P, Q]
    nlinarith only [hw]
  let U : ℚ := P+4/P
  let V : ℚ := Q*(P^2-4)/P^2
  have hUfactor : U-4 = (P-2)^2/P := by
    dsimp [U]
    field_simp [hPne] <;> ring
  have hPminus : P-2 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hP2)
  have hU : 4 < U := by
    have hpos := div_pos (sq_pos_of_ne_zero hPminus) hP
    linarith only [hUfactor, hpos]
  have hUpos : 0 < U := by linarith
  have hcurve : V^2 = U^3-16*U := by
    calc
      V^2 = Q^2*(P^2-4)^2/P^4 := by dsimp [V]; ring
      _ = (P^3+4*P)*(P^2-4)^2/P^4 := by rw [hQsq]
      _ = U^3-16*U := by
        dsimp [U]
        field_simp [hPne] <;> ring
  have hgap : 0 < U^2-16 := by
    have hp := mul_pos (sub_pos.mpr hU) (show 0 < U+4 by linarith)
    nlinarith only [hp]
  have hVpos : 0 < V^2 := by
    rw [hcurve]
    have hp := mul_pos hUpos hgap
    nlinarith only [hp]
  have hVne : V ≠ 0 := by
    intro hz
    rw [hz] at hVpos
    norm_num at hVpos
  have hAbs : 0 < |V| := abs_pos.mpr hVne
  have hAbsNe : |V| ≠ 0 := ne_of_gt hAbs
  have hAbsSq : |V|^2 = U*(U^2-16) := by
    rw [sq_abs, hcurve]
    ring
  unfold D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap.AreaOneTriangle
  refine ⟨(U^2-16)/(2*|V|), 4*U/|V|, (U^2+16)/(2*|V|),
    div_pos hgap (by positivity), div_pos (by positivity) hAbs,
    div_pos (by positivity) (by positivity), ?_, ?_⟩
  · field_simp [hAbsNe] <;> ring
  · field_simp [hAbsNe] <;> nlinarith only [hAbsSq]

/-- Once the square-area right-triangle obstruction has been supplied, a
rational-square discriminant is necessarily strictly positive. -/
private theorem critical_trace_square_pos
    (hFermat : ¬ D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap.AreaOneTriangle)
    (A B w : ℚ) (hA : 0 < A) (hB : 0 < B) (hsum : A+B < 1)
    (hsq : ((1-A)*(1-B))^2-8*A*B = w^2) :
    0 < ((1-A)*(1-B))^2-8*A*B := by
  have hnonneg : 0 ≤ ((1-A)*(1-B))^2-8*A*B := by rw [hsq]; positivity
  exact lt_of_le_of_ne hnonneg (by
    intro hzero
    exact hFermat (critical_trace_area_one A B hA hB hsum hzero.symm))

/-- The numerator of the discriminant cleared by the two input denominators
is an integer. A positive square root therefore has the sharp denominator
lower bound. This lemma accepts any nonzero positive integer denominators. -/
private theorem critical_trace_square_denominator_bound
    (A B w : ℚ) (m n r s : ℤ) (hr : 0 < r) (hs : 0 < s)
    (hA : A = (m : ℚ)/(r : ℚ)) (hB : B = (n : ℚ)/(s : ℚ))
    (hw : 0 < w) (hsq : ((1-A)*(1-B))^2-8*A*B = w^2) :
    1/((r : ℚ)*(s : ℚ)) ≤ w := by
  have hR : 0 < (r : ℚ) := by exact_mod_cast hr
  have hS : 0 < (s : ℚ) := by exact_mod_cast hs
  have hRS : 0 < (r : ℚ)*(s : ℚ) := mul_pos hR hS
  let numerator : ℤ := (r-m)^2*(s-n)^2 - 8*m*n*r*s
  have hclear : ((1-A)*(1-B))^2-8*A*B =
      (numerator : ℚ)/((r : ℚ)*(s : ℚ))^2 := by
    rw [hA, hB]
    dsimp [numerator]
    push_cast
    field_simp [ne_of_gt hR, ne_of_gt hS] <;> ring
  have hmul : (numerator : ℚ) = (w*((r : ℚ)*(s : ℚ)))^2 := by
    have heq : (numerator : ℚ)/((r : ℚ)*(s : ℚ))^2 = w^2 :=
      hclear.symm.trans hsq
    calc
      (numerator : ℚ) = w^2*((r : ℚ)*(s : ℚ))^2 :=
        (div_eq_iff (ne_of_gt (sq_pos_of_pos hRS))).mp heq
      _ = _ := by ring
  have hnumQ : 0 < (numerator : ℚ) := by
    rw [hmul]
    exact sq_pos_of_pos (mul_pos hw hRS)
  have hnumZ : 0 < numerator := by exact_mod_cast hnumQ
  have hnumOneZ : 1 ≤ numerator := by omega
  have hnumOne : (1 : ℚ) ≤ (numerator : ℚ) := by exact_mod_cast hnumOneZ
  rw [hmul] at hnumOne
  have hprod : 1 ≤ w*((r : ℚ)*(s : ℚ)) := by
    by_contra! hsmall
    have hp := mul_pos (sub_pos.mpr hsmall)
      (show 0 < 1+w*((r : ℚ)*(s : ℚ)) by positivity)
    nlinarith only [hp, hnumOne]
  exact (div_le_iff₀ hRS).mpr hprod

/-- In particular the two reduced rational denominators give the desired
bound without constructing the denominator of the discriminant itself. -/
private theorem critical_trace_reduced_denominator_bound (A B w : ℚ)
    (hw : 0 < w) (hsq : ((1-A)*(1-B))^2-8*A*B = w^2) :
    1/((A.den : ℚ)*(B.den : ℚ)) ≤ w := by
  have hA : A = (A.num : ℚ)/A.den := (Rat.num_div_den A).symm
  have hB : B = (B.num : ℚ)/B.den := (Rat.num_div_den B).symm
  have hR : (0 : ℤ) < A.den := by exact_mod_cast Rat.pos A
  have hS : (0 : ℤ) < B.den := by exact_mod_cast Rat.pos B
  have bound := critical_trace_square_denominator_bound A B w A.num B.num
    (A.den : ℤ) (B.den : ℤ) hR hS (by simpa using hA) (by simpa using hB) hw hsq
  simpa using bound
