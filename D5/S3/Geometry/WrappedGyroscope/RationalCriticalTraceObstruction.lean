/- GID: D5/S3/Geometry/WrappedGyroscope/RationalCriticalTraceObstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/WrappedGyroscope/RationalCriticalTraceObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fermat square-area descent excludes rational critical local-right trace coincidences. -/
import D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic

/-! Rational exclusion of the critical local-right trace curve. -/

namespace D5.S3.Geometry.WrappedGyroscope.RationalCriticalTraceObstruction

open D5.S3.Geometry.WrappedGyroscope.CayleySharedLegGap

private def SquareArea (x y z t : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < t ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧ x*y = 2*t^2

private theorem positive_sq_of_coprime {a b c : ℤ} (ha : 0<a)
    (hab : IsCoprime a b) (h : a*b=c^2) : ∃ k : ℤ, 0<k ∧ a=k^2 := by
  obtain ⟨w, hw | hw⟩ := Int.sq_of_isCoprime hab h
  · refine ⟨|w|, abs_pos.mpr ?_, ?_⟩
    · intro hzero
      simp [hzero] at hw
      omega
    · simpa [sq_abs] using hw
  · nlinarith [sq_nonneg w]

private theorem primitive_descent {x y z t : ℤ} (h : SquareArea x y z t)
    (hc : Int.gcd x y = 1) (hxo : x % 2 = 1) :
    ∃ l r h' s : ℤ, SquareArea l r h' s ∧ h' < z := by
  rcases h with ⟨hx, hy, hz, ht, hpy, ha⟩
  have hpt : PythagoreanTriple x y z := by
    unfold PythagoreanTriple
    nlinarith
  obtain ⟨m,n,hmx,hny,hmz,hmn,hpar,hm0⟩ := hpt.coprime_classification' hc hxo hz
  have hm : 0<m := by
    by_contra! hh
    have hmz' : m=0 := by omega
    simp [hmz'] at hny
    omega
  have hn : 0<n := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos hm.le hh
    nlinarith
  have hmnlt : n<m := by
    by_contra! hh
    have := mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hm.le hn.le)
    nlinarith
  have hp : 0<m+n := by positivity
  have hq : 0<m-n := by omega
  have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  have hmp : IsCoprime m (m+n) := by
    simpa [add_comm] using hcop.add_mul_left_right 1
  have hmq : IsCoprime m (m-n) := by
    simpa [sub_eq_add_neg, add_comm] using hcop.neg_right.add_mul_left_right 1
  have hnp : IsCoprime n (m+n) := by
    simpa using hcop.symm.add_mul_left_right 1
  have hnq : IsCoprime n (m-n) := by
    simpa [sub_eq_add_neg] using hcop.symm.add_mul_left_right (-1)
  have hpo : (m+n)%2=1 := by rcases hpar with h | h <;> omega
  have hqo : (m-n)%2=1 := by rcases hpar with h | h <;> omega
  have hp2 : IsCoprime (m+n) (2:ℤ) := by
    apply Int.isCoprime_two_right.mpr
    exact ⟨(m+n)/2, by omega⟩
  have hpq : IsCoprime (m+n) (m-n) := by
    have hh := (hp2.mul_right hnp.symm).neg_right.add_mul_left_right (1:ℤ)
    convert hh using 1 <;> ring
  have harea : m*n*(m+n)*(m-n)=t^2 := by
    rw [hmx,hny] at ha
    nlinarith only [ha]
  obtain ⟨r0, hr0, hr⟩ := positive_sq_of_coprime (c := t) hm
    (hcop.mul_right (hmp.mul_right hmq)) (by linear_combination harea)
  obtain ⟨s0, hs0, hs⟩ := positive_sq_of_coprime (c := t) hn
    (hcop.symm.mul_right (hnp.mul_right hnq)) (by linear_combination harea)
  obtain ⟨t0, ht0, ht'⟩ := positive_sq_of_coprime (c := t) hp
    (hmp.symm.mul_right (hnp.symm.mul_right hpq)) (by linear_combination harea)
  obtain ⟨u0, hu0, hu⟩ := positive_sq_of_coprime (c := t) hq
    (hmq.symm.mul_right (hnq.symm.mul_right hpq.symm)) (by linear_combination harea)
  have hto : t0%2=1 := by
    rcases Int.emod_two_eq_zero_or_one t0 with hh | hh
    · rw [ht',sq,Int.mul_emod,hh] at hpo
      norm_num at hpo
    · exact hh
  have huo : u0%2=1 := by
    rcases Int.emod_two_eq_zero_or_one u0 with hh | hh
    · rw [hu,sq,Int.mul_emod,hh] at hqo
      norm_num at hqo
    · exact hh
  have hut : u0<t0 := by
    by_contra! hh
    have := mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hu0.le ht0.le)
    nlinarith only [this,ht',hu,hn]
  let l := (t0+u0)/2
  let r := (t0-u0)/2
  have hl : 2*l = t0+u0 := by dsimp [l]; omega
  have hr' : 2*r = t0-u0 := by dsimp [r]; omega
  have hlp : 0<l := by omega
  have hrp : 0<r := by omega
  have hpy' : l^2+r^2=r0^2 := by
    have h1 : 4*l^2 = (t0+u0)^2 := by rw [← hl]; ring
    have h2 : 4*r^2 = (t0-u0)^2 := by rw [← hr']; ring
    nlinarith only [h1,h2,ht',hu,hr]
  have harea' : s0^2 = 2*(l*r) := by
    have he : (2*l)*(2*r) = (t0+u0)*(t0-u0) := by rw [hl,hr']
    nlinarith only [he,ht',hu,hs]
  have hsd : 2 ∣ s0 := by
    apply @Int.Prime.dvd_pow' _ 2 _ Nat.prime_two
    rw [harea']
    exact dvd_mul_right _ _
  obtain ⟨s, hss⟩ := hsd
  have hsp : 0<s := by omega
  have hra : l*r=2*s^2 := by rw [hss] at harea'; nlinarith only [harea']
  refine ⟨l,r,r0,s,⟨hlp,hrp,hr0,hsp,hpy',hra⟩,?_⟩
  have r0_le_m : r0 ≤ m := by
    rw [hr]
    nlinarith only [show 1 ≤ r0 by omega]
  have m_lt_z : m < z := by
    nlinarith only [hmz, show 1 ≤ m by omega, sq_pos_of_pos hn]
  exact lt_of_le_of_lt r0_le_m m_lt_z

private theorem descend {x y z t : ℤ} (h : SquareArea x y z t) :
    ∃ l r h' s : ℤ, SquareArea l r h' s ∧ h' < z := by
  rcases h with ⟨hx, hy, hz, ht, hpy, ha⟩
  have hpt : PythagoreanTriple x y z := by unfold PythagoreanTriple; nlinarith
  have hg : 0 < Int.gcd x y := Nat.pos_of_ne_zero (by
    intro hh
    exact hx.ne' (Int.gcd_eq_zero_iff.mp hh).1)
  obtain ⟨x0,y0,hcp,hx0,hy0⟩ := Int.exists_gcd_one hg
  obtain ⟨z0,hz0⟩ := hpt.gcd_dvd
  let k : ℤ := Int.gcd x y
  change x=x0*k at hx0
  change y=y0*k at hy0
  change z=k*z0 at hz0
  have hk : 0<k := by dsimp [k]; exact_mod_cast hg
  have hx0p : 0<x0 := by by_contra! hh; nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hk.le]
  have hy0p : 0<y0 := by by_contra! hh; nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hk.le]
  have hz0p : 0<z0 := by by_contra! hh; nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le hh]
  have hpy0 : x0^2+y0^2=z0^2 := by
    apply (mul_right_inj' (pow_ne_zero 2 hk.ne')).mp
    rw [hx0,hy0,hz0] at hpy
    linear_combination hpy
  have hpt0 : PythagoreanTriple x0 y0 z0 := by unfold PythagoreanTriple; nlinarith
  have hpar := hpt0.even_odd_of_coprime hcp
  have hev : (2:ℤ) ∣ x0*y0 := by
    rcases hpar with h | h
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h.1) _
    · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h.2) _
  obtain ⟨w,hw⟩ := hev
  have hts : t^2=k^2*w := by
    rw [hx0,hy0] at ha
    have he : 2*t^2 = 2*(k^2*w) := by
      linear_combination -ha + k^2 * hw
    omega
  have hkd : k ∣ t := by
    apply (Int.pow_dvd_pow_iff two_ne_zero).mp
    exact ⟨w,hts⟩
  obtain ⟨t0,ht0⟩ := hkd
  have ht0p : 0<t0 := by by_contra! hh; rw [ht0] at ht; nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le hh]
  have hw' : w=t0^2 := by
    apply (mul_left_inj' (pow_ne_zero 2 hk.ne')).mp
    rw [ht0] at hts
    linear_combination -hts
  have ha0 : x0*y0=2*t0^2 := by simpa [hw'] using hw
  have hzz : z0≤z := by
    have hk1 : 1≤k := by omega
    rw [hz0]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hz0p.le]
  rcases hpar with hh | hh
  · obtain ⟨l,r,z',s,hs,hlt⟩ := primitive_descent
      ⟨hy0p,hx0p,hz0p,ht0p,by linarith,by simpa [mul_comm] using ha0⟩
      (by simpa [Int.gcd_comm] using hcp) hh.2
    exact ⟨l,r,z',s,hs,lt_of_lt_of_le hlt hzz⟩
  · obtain ⟨l,r,z',s,hs,hlt⟩ := primitive_descent
      ⟨hx0p,hy0p,hz0p,ht0p,hpy0,ha0⟩ hcp hh.1
    exact ⟨l,r,z',s,hs,lt_of_lt_of_le hlt hzz⟩

private theorem no_int_square_area {x y z t : ℤ} (h : SquareArea x y z t) : False := by
  classical
  let S : ℕ → Prop := fun n => ∃ x y z t : ℤ, SquareArea x y z t ∧ z.natAbs=n
  have hex : ∃ n, S n := ⟨z.natAbs,x,y,z,t,h,rfl⟩
  obtain ⟨x0,y0,z0,t0,h0,heq⟩ := Nat.find_spec hex
  obtain ⟨l,r,z',s,hs,hlt⟩ := descend h0
  have hmin := Nat.find_min' hex (show S z'.natAbs from ⟨l,r,z',s,hs,rfl⟩)
  rw [← heq] at hmin
  have hnat : z'.natAbs < z0.natAbs := by
    apply Int.ofNat_lt.mp
    rw [← Int.eq_natAbs_of_nonneg hs.2.2.1.le, ← Int.eq_natAbs_of_nonneg h0.2.2.1.le]
    exact hlt
  omega

private theorem no_area_one_triangle : ¬ AreaOneTriangle := by
  rintro ⟨l,r,h,hl,hr,hh,hpy,ha⟩
  let D : ℤ := (l.den : ℤ) * (r.den : ℤ) * h.den
  let L : ℤ := l.num * (r.den : ℤ) * h.den
  let R : ℤ := r.num * (l.den : ℤ) * h.den
  let H : ℤ := h.num * (l.den : ℤ) * r.den
  have hD : 0<D := by dsimp [D]; positivity
  have hL : (L:ℚ)=l*(D:ℚ) := by
    dsimp [L,D]
    push_cast
    have hv : (l.num : ℚ) = l * (l.den : ℚ) :=
      (div_eq_iff (by positivity : (l.den : ℚ) ≠ 0)).mp (Rat.num_div_den l)
    rw [hv]
    ring
  have hR : (R:ℚ)=r*(D:ℚ) := by
    dsimp [R,D]
    push_cast
    have hv : (r.num : ℚ) = r * (r.den : ℚ) :=
      (div_eq_iff (by positivity : (r.den : ℚ) ≠ 0)).mp (Rat.num_div_den r)
    rw [hv]
    ring
  have hH : (H:ℚ)=h*(D:ℚ) := by
    dsimp [H,D]
    push_cast
    have hv : (h.num : ℚ) = h * (h.den : ℚ) :=
      (div_eq_iff (by positivity : (h.den : ℚ) ≠ 0)).mp (Rat.num_div_den h)
    rw [hv]
    ring
  have hDq : (0:ℚ)<(D:ℚ) := by exact_mod_cast hD
  have hL' : 0<L := by exact_mod_cast (show 0 < (L:ℚ) by rw [hL]; positivity)
  have hR' : 0<R := by exact_mod_cast (show 0 < (R:ℚ) by rw [hR]; positivity)
  have hH' : 0<H := by exact_mod_cast (show 0 < (H:ℚ) by rw [hH]; positivity)
  have hp : (L:ℚ)^2+(R:ℚ)^2=(H:ℚ)^2 := by
    rw [hL,hR,hH]
    linear_combination (D:ℚ)^2*hpy
  have harea : (L:ℚ)*(R:ℚ)=2*(D:ℚ)^2 := by
    rw [hL,hR]
    linear_combination 2*(D:ℚ)^2*ha
  exact no_int_square_area ⟨hL',hR',hH',hD,by exact_mod_cast hp,by exact_mod_cast harea⟩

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

/-- The critical discriminant cannot vanish for positive rational ratios
whose sum is below one. -/
theorem critical_discriminant_ne_zero (A B : ℚ)
    (hA : 0 < A) (hB : 0 < B) (hsum : A+B < 1) :
    ((1-A)*(1-B))^2-8*A*B ≠ 0 := by
  intro hcrit
  exact no_area_one_triangle (critical_trace_area_one A B hA hB hsum hcrit)

/-- A square discriminant is positive and the absolute value of its square
root is bounded below by the reciprocal product of reduced denominators. -/
theorem square_discriminant_separation (A B w : ℚ)
    (hA : 0 < A) (hB : 0 < B) (hsum : A+B < 1)
    (hsq : ((1-A)*(1-B))^2-8*A*B = w^2) :
    0 < ((1-A)*(1-B))^2-8*A*B ∧
    1/((A.den : ℚ)*(B.den : ℚ)) ≤ |w| := by
  have hp := critical_trace_square_pos no_area_one_triangle A B w hA hB hsum hsq
  have hw : w ≠ 0 := by intro h; rw [hsq,h] at hp; norm_num at hp
  exact ⟨hp, critical_trace_reduced_denominator_bound A B |w| (abs_pos.mpr hw)
    (by simpa [sq_abs] using hsq)⟩

end D5.S3.Geometry.WrappedGyroscope.RationalCriticalTraceObstruction
