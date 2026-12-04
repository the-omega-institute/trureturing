/- GID: D5/S3/Analytic/MomentMinors/FiveBandSixProbeSharpSymbol
   generality: I
   mirror-B: D5/B/S3/Analytic/MomentMinors/FiveBandSixProbeSharpSymbol
   mirror-E: none(waiver:five-band-six-probe-sharp-symbol)
   anchors: []
   utility: none
   digest: An attained sharp five-band symbol floor from six-probe positivity. -/
import D5.S3.Analytic.MomentMinors.FiveBandGapCompression

/-! # The sharp five-band symbol floor at six probes -/

open Finset Matrix Set MeasureTheory
open scoped ComplexConjugate ComplexOrder
namespace D5.S3.Analytic.MomentMinors.FiveBandSixProbeSharpSymbol
open MultibandProbePositivity MultibandSymbolLowerBound FiveBandGapCompression
open FiveBandFourProbeSharpSymbol (attainingCoefficients weighted_rows_posSemidef)
open ThreeBandProbePositivity (normalization)

private def sites (g : Fin 5 → Fin 2) (i : Fin 6) : ℤ :=
  let d (k : Fin 5) : ℤ := (g k).val + 1
  ![0, d 0, d 0 + d 1, d 0 + d 1 + d 2,
    d 0 + d 1 + d 2 + d 3, d 0 + d 1 + d 2 + d 3 + d 4] i

private def admissible (g : Fin 5 → Fin 2) : Prop :=
  (∀ i : Fin 5, g i = 0 →
    ∃ j : Fin 5, g j = 0 ∧ (j.val + 1 = i.val ∨ i.val + 1 = j.val)) ∧
  (∃ i : Fin 5, g i = 1) ∧ (∃ i : Fin 5, g i = 0)

private instance (g : Fin 5 → Fin 2) : Decidable (admissible g) := by
  unfold admissible
  infer_instance

private def edgeBound (d : ℤ) : ℕ :=
  if |d| = 1 then 25 else if |d| = 2 then 112 else 0

private def gapCode (g : Fin 5 → Fin 2) : ℕ :=
  ∑ i : Fin 5, 2 ^ i.val * (g i).val

private def certificate (g : Fin 5 → Fin 2) : Fin 6 → ℕ :=
  match gapCode g with
  | 1 => ![20, 35, 20, 38, 19, 24]
  | 3 => ![4, 7, 8, 4, 6, 3]
  | 4 => ![2, 1, 3, 3, 1, 2]
  | 7 => ![10, 17, 20, 18, 4, 11]
  | 16 => ![24, 19, 38, 20, 35, 20]
  | 17 => ![3, 5, 4, 4, 5, 3]
  | 19 => ![13, 23, 28, 7, 25, 15]
  | 24 => ![3, 6, 4, 8, 7, 4]
  | 25 => ![15, 25, 7, 28, 23, 13]
  | 28 => ![11, 4, 18, 20, 17, 10]
  | _ => fun _ => 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem row_certificate :
    ∀ (g : Fin 5 → Fin 2), admissible g →
      ∀ i : Fin 6, 0 < certificate g i ∧
        ∑ j : Fin 6, edgeBound (sites g j - sites g i) * certificate g j ≤
          200 * certificate g i := by
  decide +kernel

private def adjacency (x r : ℝ) (g : Fin 5 → Fin 2) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    if |sites g j - sites g i| = 1 then x else if |sites g j - sites g i| = 2 then r else 0

private theorem mixed_psd (g : Fin 5 → Fin 2) (hg : admissible g) {x r : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/8) (hr : 0 ≤ r) (hr' : r ≤ 14/25) :
    (1 - (adjacency x r g).map Complex.ofReal).PosSemidef := by
  have hsym (i j : Fin 6) : adjacency x r g i j = adjacency x r g j i := by
    simp [adjacency, abs_sub_comm]
  have hnonneg (i j : Fin 6) : 0 ≤ adjacency x r g i j := by
    simp only [adjacency, Matrix.of_apply]
    split_ifs <;> first | assumption | exact le_rfl
  apply D5.S3.Analytic.MomentMinors.FiveBandFourProbeSharpSymbol.weighted_rows_posSemidef
    _ hsym hnonneg (fun i => (certificate g i : ℝ))
  · intro i
    exact_mod_cast (row_certificate g hg i).1
  · intro i
    have hentry (j : Fin 6) :
        adjacency x r g i j ≤ (edgeBound (sites g j - sites g i) : ℝ) / 200 := by
      simp only [adjacency, Matrix.of_apply, edgeBound]
      split_ifs <;> norm_num <;> linarith
    have hcast :
        (∑ j : Fin 6, (edgeBound (sites g j - sites g i) : ℝ) * (certificate g j : ℝ))
          ≤ 200 * (certificate g i : ℝ) := by
      exact_mod_cast (row_certificate g hg i).2
    calc
      _ ≤ ∑ j : Fin 6, ((edgeBound (sites g j - sites g i) : ℝ) *
          (certificate g j : ℝ)) / 200 := by
        apply sum_le_sum
        intro j _
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (hentry j) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← sum_div]
        exact (div_le_iff₀ (by norm_num)).2 (by simpa only [mul_comm] using hcast)

private def secondBandPolynomial (r : ℝ) : ℝ := r^3 - 2*r^2 - r + 1

private def consecutivePolynomial (r x : ℝ) : ℝ :=
  (1-x-r^2) * (1-x^2) - ((1+r)*x+r)^2

private theorem second_band_exists :
    ∃ r : ℝ, 277/500 < r ∧ r < 14/25 ∧ secondBandPolynomial r = 0 := by
  let f := fun r : ℝ => -secondBandPolynomial r
  have hcont : Continuous f := by
    unfold f secondBandPolynomial
    fun_prop
  have h := intermediate_value_Icc (a := (277/500 : ℝ)) (b := 14/25)
    (by norm_num) hcont.continuousOn
  have hzero : (0 : ℝ) ∈ Icc (f (277/500)) (f (14/25)) := by
    constructor <;> norm_num [f, secondBandPolynomial]
  obtain ⟨r, hr, hrzero⟩ := h hzero
  change -secondBandPolynomial r = 0 at hrzero
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_, by linarith⟩
  · intro heq
    rw [← heq] at hrzero
    norm_num [secondBandPolynomial] at hrzero
  · intro heq
    rw [heq] at hrzero
    norm_num [secondBandPolynomial] at hrzero

private theorem first_band_exists (r : ℝ) (hrlo : 277/500 < r) (hrhi : r < 14/25) :
    ∃ x : ℝ, 0 < x ∧ x < 1/8 ∧ consecutivePolynomial r x = 0 := by
  let f := fun x : ℝ => -consecutivePolynomial r x
  have hcont : Continuous f := by
    unfold f consecutivePolynomial
    fun_prop
  have hr : 0 < r := by linarith
  have hlow : consecutivePolynomial r 0 > 0 := by
    unfold consecutivePolynomial
    nlinarith [sq_nonneg (14/25 - r),
      mul_nonneg (sub_nonneg.mpr hrhi.le) (show 0 ≤ 14/25 + r by positivity)]
  have hhigh : consecutivePolynomial r (1/8) < 0 := by
    unfold consecutivePolynomial
    have hsq : (277/500 : ℝ)^2 ≤ r^2 :=
      pow_le_pow_left₀ (by norm_num) hrlo.le 2
    have hlinear : (1+(277/500 : ℝ))*(1/8)+(277/500 : ℝ) ≤ (1+r)*(1/8)+r := by
      linarith
    have hcomb := pow_le_pow_left₀ (by norm_num) hlinear 2
    nlinarith only [hsq,hcomb]
  have h := intermediate_value_Icc (a := (0 : ℝ)) (b := 1/8)
    (by norm_num) hcont.continuousOn
  have hzero : (0 : ℝ) ∈ Icc (f 0) (f (1/8)) := by
    constructor <;> dsimp [f] <;> linarith
  obtain ⟨x, hx, hxzero⟩ := h hzero
  change -consecutivePolynomial r x = 0 at hxzero
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, by linarith⟩
  · intro heq
    rw [← heq] at hxzero
    linarith
  · intro heq
    rw [heq] at hxzero
    linarith

private theorem admissible_row_parameters :
    ∃ r x p q : ℝ,
      277/500 < r ∧ r < 14/25 ∧ secondBandPolynomial r = 0 ∧
      0 < x ∧ x < 1/8 ∧ consecutivePolynomial r x = 0 ∧ 0 < p ∧ 0 < q ∧
      p = x*q+r ∧ q=x*p+x+r ∧ 1=x+(x+r)*q+r*p ∧
      0 < (2*p*q+2*q+1) - (2*p+2*q) := by
  obtain ⟨r,hrlo,hrhi,hrzero⟩ := second_band_exists
  obtain ⟨x,hx,hxhi,hxzero⟩ := first_band_exists r hrlo hrhi
  have hr : 0 < r := by linarith
  let a : ℝ := (1+r)*x+r
  let b : ℝ := 1 - x^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hxsq : x^2 ≤ (1/8 : ℝ)^2 := pow_le_pow_left₀ hx.le hxhi.le 2
  have hb : 0 < b := by dsimp [b]; nlinarith only [hxsq]
  let q := a / b
  let p := x*q+r
  have hq : 0 < q := div_pos ha hb
  have hp : 0 < p := by dsimp [p]; positivity
  have hqb : q*b=a := div_mul_cancel₀ a hb.ne'
  have hpdef : p = x*q+r := rfl
  have hqdef : q=x*p+x+r := by
    dsimp [b,a] at hqb
    dsimp [p]
    linarith only [hqb]
  have hpol : (1 - x - r^2)*b = a*a := by
    unfold consecutivePolynomial at hxzero
    dsimp [a,b]
    nlinarith only [hxzero]
  have hcenter : 1-x-r^2 = a*q := by
    apply mul_right_cancel₀ hb.ne'
    rw [hpol, mul_assoc, hqb]
  have hcenter' : 1=x+(x+r)*q+r*p := by
    dsimp [p,a] at *
    linarith only [hcenter]
  have hqlo : r ≤ q := by
    apply (le_div_iff₀ hb).2
    dsimp [a,b]
    nlinarith [mul_nonneg hr.le (sq_nonneg x), mul_nonneg hr.le hx.le]
  have hqhi : q ≤ 1208/1575 := by
    apply (div_le_iff₀ hb).2
    dsimp [a,b]
    have hprod : (1+r)*x ≤ (1+14/25)*(1/8) :=
      mul_le_mul (by linarith) hxhi.le hx.le (by norm_num)
    nlinarith only [hprod,hrhi,hxsq]
  have hphi : p ≤ 1033/1575 := by
    dsimp [p]
    have hprod : x*q ≤ (1/8)*(1208/1575) :=
      mul_le_mul hxhi.le hqhi hq.le (by norm_num)
    linarith only [hprod,hrhi]
  have hbnd : p*(1-q) ≤ (1033/1575)*(1-277/500) :=
    mul_le_mul hphi (by linarith) (by linarith) (by norm_num)
  refine ⟨r,x,p,q,hrlo,hrhi,hrzero,hx,hxhi,hxzero,hp,hq,hpdef,hqdef,hcenter',?_⟩
  nlinarith only [hbnd]

private theorem palindromic_probe (a : ℤ → ℂ) (h0 : a 0 = 1)
    (ha : ∀ d, 2 < |d| → a d = 0) (hc : ∀ d, a (-d) = conj (a d))
    (z : ℂ) (hz : ‖z‖ = 1) (p q : ℝ)
    (hPSD : (sectionMatrix a (fun i : Fin 6 => (i.val : ℤ))).PosSemidef) :
    0 ≤ p ^ 2 + q ^ 2 + 1 + (2 * p * q + 2 * q + 1) * (a 1 * z).re +
      (2 * p + 2 * q) * (a 2 * z ^ 2).re := by
  let s := Real.sqrt (2 * p ^ 2 + 2 * q ^ 2 + 2)
  have hsquare : 0 < 2 * p ^ 2 + 2 * q ^ 2 + 2 := by positivity
  have hs : 0 < s := Real.sqrt_pos.2 hsquare
  have hss : s ^ 2 = 2 * p ^ 2 + 2 * q ^ 2 + 2 := Real.sq_sqrt hsquare.le
  let v : Fin 6 → ℝ := ![p / s, q / s, 1 / s, 1 / s, q / s, p / s]
  have hv : (∑ i, v i ^ 2) = 1 := by
    norm_num [v, Fin.sum_univ_six]
    field_simp [hs.ne']
    nlinarith
  have hlag1 : s ^ 2 * lag v 1 = 2 * p * q + 2 * q + 1 := by
    norm_num [lag, v, Fin.sum_univ_six, Fin.isValue]
    field_simp [hs.ne']
    ring
  have hlag2 : s ^ 2 * lag v 2 = 2 * p + 2 * q := by
    norm_num [lag, v, Fin.sum_univ_six, Fin.isValue]
    field_simp [hs.ne']
    ring
  have h := weighted_lags_nonneg 2 a ha hc z hz v hv hPSD
  rw [h0, show Finset.Icc 1 2 = {1, 2} by decide] at h
  have hsmall : 0 ≤ 1 + 2 * (lag v 1 * (a 1 * z).re + lag v 2 * (a 2 * z ^ 2).re) := by
    simpa only [sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton,
      Complex.one_re, pow_one, Nat.cast_one, Nat.cast_ofNat] using h
  have hscaled := mul_nonneg (sq_nonneg s) hsmall
  rw [show s ^ 2 * (1 + 2 * (lag v 1 * (a 1 * z).re + lag v 2 * (a 2 * z ^ 2).re)) =
    s ^ 2 + 2 * ((s ^ 2 * lag v 1) * (a 1 * z).re +
      (s ^ 2 * lag v 2) * (a 2 * z ^ 2).re) by ring,
    hlag1, hlag2, hss] at hscaled
  linarith only [hscaled]

private theorem doubled_row_parameters (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hrzero : r^3 - 2*r^2 - r + 1 = 0) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p=r*q ∧ q=r*(p+1) ∧ 1=r*(q+1) := by
  let p : ℝ := 1-r
  let q : ℝ := p/r
  have hp : 0 < p := sub_pos.mpr hr'
  have hq : 0 < q := div_pos hp hr
  have hqr : q*r=p := div_mul_cancel₀ p hr.ne'
  refine ⟨p,q,hp,hq,by linarith only [hqr],?_,?_⟩
  · apply mul_right_cancel₀ hr.ne'
    rw [hqr]
    dsimp [p]
    nlinarith only [hrzero]
  · dsimp [p] at hqr
    linarith only [hqr]

private theorem phase_floor (a : ℤ → ℂ) (h0 : a 0 = 1)
    (ha : ∀ d, 2 < |d| → a d = 0) (hc : ∀ d, a (-d) = conj (a d))
    (z : ℂ) (hz : ‖z‖ = 1) (r x p q : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hrzero : r^3 - 2*r^2 - r + 1 = 0) (hp' : 0 < p) (hq' : 0 < q)
    (hp : p=x*q+r) (hq : q=x*p+x+r) (hcenter : 1=x+(x+r)*q+r*p)
    (hweight : 2*p+2*q ≤ 2*p*q+2*q+1)
    (hconsecutive : (sectionMatrix a (fun i : Fin 6 => (i.val : ℤ))).PosSemidef)
    (hdoubled : (sectionMatrix a (fun i : Fin 6 => 2 * (i.val : ℤ))).PosSemidef) :
    1 - 2*(x+r) ≤ 1 + 2*(a 1*z+a 2*z^2).re := by
  let b : ℤ → ℂ := fun j => a (2*j)
  have hb0 : b 0 = 1 := by simpa [b] using h0
  have hba : ∀ d, 2 < |d| → b d = 0 := by
    intro d hd
    apply ha
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    omega
  have hbc : ∀ d, b (-d) = conj (b d) := by simp [b, mul_neg, hc]
  have hb2 : b 2 = 0 := ha 4 (by decide)
  have hbPSD : (sectionMatrix b (fun i : Fin 6 => (i.val : ℤ))).PosSemidef := by
    have heq : sectionMatrix b (fun i : Fin 6 => (i.val : ℤ)) =
        sectionMatrix a (fun i : Fin 6 => 2*(i.val : ℤ)) := by
      ext i j
      simp [sectionMatrix, b, mul_sub]
    exact heq ▸ hdoubled
  obtain ⟨p₂,q₂,hp₂pos,hq₂pos,hp₂,hq₂,hcenter₂⟩ := doubled_row_parameters r hr hr' hrzero
  have hz₂ : ‖z^2‖ = 1 := by simp [norm_pow,hz]
  have hdouble := palindromic_probe b hb0 hba hbc (z^2) hz₂ p₂ q₂ hbPSD
  rw [hb2, zero_mul, Complex.zero_re, mul_zero, add_zero] at hdouble
  change 0 ≤ p₂^2 + q₂^2 + 1 + (2*p₂*q₂+2*q₂+1)*(a 2*z^2).re at hdouble
  have hdouble_sat : p₂^2+q₂^2+1 = (2*p₂*q₂+2*q₂+1)*r := by
    linear_combination p₂*hp₂ + q₂*hq₂ + hcenter₂
  have hdouble_weight : 0 < 2*p₂*q₂+2*q₂+1 := by positivity
  have hbeta : 0 ≤ (a 2*z^2).re+r := by
    apply nonneg_of_mul_nonneg_right _ hdouble_weight
    nlinarith only [hdouble,hdouble_sat]
  have hmain := palindromic_probe a h0 ha hc z hz p q hconsecutive
  have hmain_sat : p^2+q^2+1 = (2*p*q+2*q+1)*x+(2*p+2*q)*r := by
    linear_combination p*hp + q*hq + hcenter
  have hgain := mul_nonneg (sub_nonneg.mpr hweight) hbeta
  have ht : 0 ≤ (2*p*q+2*q+1)*((a 1*z).re+(a 2*z^2).re+(x+r)) := by
    nlinarith only [hmain,hmain_sat,hgain]
  have hsign : 0 < 2*p*q+2*q+1 := by positivity
  have hsum := nonneg_of_mul_nonneg_right ht hsign
  rw [Complex.add_re]
  linarith

private theorem gap_word_cover (p : Fin 6 → ℤ) (hzero : p 0 = 0) (hp : StrictMono p)
    (hg : ∀ k, k+1 < 6 → successiveGap p k ≤ 2)
    (hn : ∀ k, successiveGap p k = 1 → belongsToUnitPair (successiveGap p) k) :
    ∃ g : Fin 5 → Fin 2, p = sites g ∧
      (∀ i : Fin 5, g i = 0 → ∃ j : Fin 5, g j = 0 ∧
        (j.val + 1 = i.val ∨ i.val + 1 = j.val)) := by
  let g (i : Fin 5) : Fin 2 := ⟨(successiveGap p i.val-1).toNat, by
    have hlo : p i.castSucc < p i.succ := hp (by simp)
    have hhi := hg i.val (by omega)
    have hgap : successiveGap p i.val = p i.succ - p i.castSucc := by
      rw [successiveGap, dite_eq_left (show i.val+1<6 by omega)]
      rfl
    omega⟩
  have hstep (i : Fin 5) : ((g i).val : ℤ)+1 = p i.succ - p i.castSucc := by
    have hlo : p i.castSucc < p i.succ := hp (by simp)
    have hgap : successiveGap p i.val = p i.succ - p i.castSucc := by
      rw [successiveGap, dite_eq_left (show i.val+1<6 by omega)]
      rfl
    change ((successiveGap p i.val-1).toNat : ℤ)+1 = p i.succ - p i.castSucc
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hgap' (i : Fin 5) : successiveGap p i.val = ((g i).val : ℤ)+1 := by
    rw [successiveGap, dite_eq_left (show i.val+1<6 by omega)]
    exact (hstep i).symm
  refine ⟨g,?_,?_⟩
  · have h0 := hstep 0
    have h1 := hstep 1
    have h2 := hstep 2
    have h3 := hstep 3
    have h4 := hstep 4
    norm_num [Fin.castSucc, Fin.succ, Fin.isValue] at h0 h1 h2 h3 h4
    funext i
    fin_cases i <;> norm_num [sites, Fin.sum_univ_five, Fin.isValue] <;> omega
  · intro i hi
    have hi' : successiveGap p i.val = 1 := by simp [hgap', hi]
    obtain ⟨_, ⟨hipos, hl⟩ | hr⟩ := hn i.val hi'
    · let j : Fin 5 := ⟨i.val-1, by omega⟩
      have hgj := hgap' j
      have hj0 : g j = 0 := by
        change successiveGap p j.val = 1 at hl
        apply Fin.ext
        simp only [Fin.val_zero]
        omega
      exact ⟨j,hj0,Or.inl (by dsimp [j]; omega)⟩
    · have hjlt : i.val+1 < 5 := by
        by_contra hh
        have hbad : ¬ i.val+1+1<6 := by omega
        simp [successiveGap, hbad] at hr
      let j : Fin 5 := ⟨i.val+1, hjlt⟩
      have hgj := hgap' j
      have hj0 : g j = 0 := by
        change successiveGap p j.val = 1 at hr
        apply Fin.ext
        simp only [Fin.val_zero]
        omega
      exact ⟨j,hj0,Or.inr rfl⟩

private theorem section_eq_identity_complement {x r : ℝ} {g : Fin 5 → Fin 2}
    (hm : Function.Injective (sites g)) :
    sectionMatrix (attainingCoefficients x r) (sites g) =
      1 - (adjacency x r g).map Complex.ofReal := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [sectionMatrix, attainingCoefficients, adjacency]
  · have hdiff : sites g j - sites g i ≠ 0 :=
      sub_ne_zero.mpr (fun h => hij (hm h.symm))
    simp only [sectionMatrix, attainingCoefficients, adjacency, Matrix.of_apply,
      Matrix.sub_apply, map_apply, Matrix.one_apply, hij, ite_false, hdiff, zero_sub]
    split_ifs <;> simp

private theorem consecutive_psd {x r p q : ℝ}
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hp' : 0 < p) (hq' : 0 < q)
    (hp : p=x*q+r) (hq : q=x*p+x+r) (hc : 1=x+(x+r)*q+r*p) :
    (1 - (adjacency x r (fun _ => 0)).map Complex.ofReal).PosSemidef := by
  let A := adjacency x r (fun _ => 0)
  have hsym (i j : Fin 6) : A i j = A j i := by simp [A, adjacency, abs_sub_comm]
  have hnonneg (i j : Fin 6) : 0 ≤ A i j := by
    simp only [A, adjacency, Matrix.of_apply]
    split_ifs <;> first | assumption | exact le_rfl
  let weight : Fin 6 → ℝ := ![p,q,1,1,q,p]
  apply weighted_rows_posSemidef A hsym hnonneg weight
  · intro i
    fin_cases i <;> norm_num [weight, Fin.isValue, hp', hq']
  · intro i
    fin_cases i <;> norm_num [A, adjacency, sites, weight, Fin.sum_univ_five,
      Fin.sum_univ_six, Fin.isValue] <;> linarith only [hp,hq,hc]

private theorem doubled_psd {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hr' : r < 1)
    (hrzero : secondBandPolynomial r = 0) :
    (1 - (adjacency x r (fun _ => 1)).map Complex.ofReal).PosSemidef := by
  let A := adjacency x r (fun _ => 1)
  have hsym (i j : Fin 6) : A i j = A j i := by simp [A, adjacency, abs_sub_comm]
  have hnonneg (i j : Fin 6) : 0 ≤ A i j := by
    simp only [A, adjacency, Matrix.of_apply]
    split_ifs <;> first | exact hx | exact hr.le | exact le_rfl
  obtain ⟨p,q,hpp,hqq,hp,hq,hc⟩ := doubled_row_parameters r hr hr' hrzero
  let weight : Fin 6 → ℝ := ![p,q,1,1,q,p]
  apply weighted_rows_posSemidef A hsym hnonneg weight
  · intro i
    fin_cases i <;> norm_num [weight, Fin.isValue, hpp, hqq]
  · intro i
    fin_cases i <;> norm_num [A, adjacency, sites, weight, Fin.sum_univ_five,
      Fin.sum_univ_six, Fin.isValue] <;> linarith only [hp,hq,hc]

private theorem feasible_candidate {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hU : 0 < normalization u) {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (hsupp : ∀ᵐ y : ℝ, y ∉ Set.Icc b (b + w) → u y = 0)
    {x r p q : ℝ} (hx : 0 < x) (hx' : x ≤ 1/8) (hr : 277/500 < r) (hr' : r ≤ 14/25)
    (hrzero : secondBandPolynomial r = 0) (hp' : 0 < p) (hq' : 0 < q)
    (hp : p=x*q+r) (hq : q=x*p+x+r) (hc : 1=x+(x+r)*q+r*p) :
    ∀ t : Fin 6 → ℝ, (gram u L 2 (attainingCoefficients x r) t).PosSemidef := by
  have hxr : x ≤ r := by linarith
  apply (all_probes_posSemidef_iff_no_isolated_unit_gap (by decide : 0<6)
    hu hU hL hw hsupp hx.le hxr).2
  intro sites' hzero hm hgap hno
  obtain ⟨g,rfl,hpairs⟩ := gap_word_cover sites' hzero hm hgap hno
  rw [section_eq_identity_complement hm.injective]
  classical
  by_cases hall0 : g = fun _ => 0
  · rw [hall0]
    exact consecutive_psd hx.le (by linarith) hp' hq' hp hq hc
  by_cases hall1 : g = fun _ => 1
  · rw [hall1]
    exact doubled_psd hx.le (by linarith) (by linarith) hrzero
  have hmissing (k : Fin 2) (h : g ≠ fun _ => k) : ∃ i : Fin 5, g i ≠ k := by
    by_contra! hf
    exact h (funext hf)
  obtain ⟨i,hi⟩ := hmissing 0 hall0
  obtain ⟨j,hj⟩ := hmissing 1 hall1
  have hi' : g i = 1 := by
    apply Fin.ext
    have hi0 : (g i).val ≠ 0 := fun h => hi (Fin.ext h)
    have hi2 := (g i).isLt
    simpa using (show (g i).val = 1 by omega)
  have hj' : g j = 0 := by
    apply Fin.ext
    have hj1 : (g j).val ≠ 1 := fun h => hj (Fin.ext h)
    have hj2 := (g j).isLt
    simpa using (show (g j).val = 0 by omega)
  apply mixed_psd g ⟨hpairs,⟨i,hi'⟩,⟨j,hj'⟩⟩ hx.le hx' (by linarith) hr'

private theorem second_band_eq_cos {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hroot : secondBandPolynomial r = 0) :
    r = 1 / (2 * Real.cos (Real.pi / 7)) := by
  let θ := Real.pi / 7
  let c := 2 * Real.cos θ
  have hcos : 1/2 < Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by dsimp [θ]; positivity)
      (by linarith [Real.pi_pos]) (by dsimp [θ]; linarith [Real.pi_pos])
  have hc : 1 < c := by dsimp [c]; linarith
  have h₄ : Real.cos (4*θ) = -Real.cos (3*θ) := by
    rw [show 4*θ = Real.pi - 3*θ by dsimp [θ]; ring, Real.cos_pi_sub]
  have hprod : c * Real.cos (3*θ) = Real.cos (4*θ) + Real.cos (2*θ) := by
    rw [show 4*θ = 3*θ+θ by ring, show 2*θ = 3*θ-θ by ring, Real.cos_add, Real.cos_sub]
    dsimp [c]
    ring
  have hquad : c^4 + c^3 - 4*c^2 - 3*c + 2 = 0 := by
    rw [h₄, Real.cos_two_mul, Real.cos_three_mul] at hprod
    dsimp [c] at *
    linarith only [hprod]
  have hcubic : c^3 - c^2 - 2*c + 1 = 0 := by
    have hm : (c+2)*(c^3-c^2-2*c+1) = 0 := by
      linear_combination hquad
    exact (mul_eq_zero.mp hm).resolve_left (by linarith)
  let s : ℝ := 1/c
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : s < 1 := (div_lt_iff₀ (by linarith : 0 < c)).2 (by linarith)
  have hszero : secondBandPolynomial s = 0 := by
    dsimp [s,secondBandPolynomial]
    field_simp
    linear_combination hcubic
  have coefficient_negative (a b : ℝ) (ha : 0 < a) (ha' : a < 1)
      (hb : 0 < b) (hb' : b < 1) :
      a^2+a*b+b^2-2*(a+b)-1 < 0 := by
    have h₁ := mul_lt_mul_of_pos_left ha' ha
    have h₂ := mul_lt_mul_of_pos_left hb' hb
    have h₃ := mul_lt_mul_of_pos_left hb' ha
    nlinarith only [h₁,h₂,h₃,hb]
  have hfactor : (r-s)*(r^2+r*s+s^2-2*(r+s)-1) = 0 := by
    unfold secondBandPolynomial at hroot hszero
    linear_combination hroot - hszero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right
    (ne_of_lt (coefficient_negative r s hr hr' hs hs')))

private theorem consecutive_optimum {r x p q : ℝ}
    (hx : 0 ≤ x) (hxr : x ≤ r) (hp' : 0 < p) (hq' : 0 < q)
    (hp : p=x*q+r) (hq : q=x*p+x+r) (hcenter : 1=x+(x+r)*q+r*p) :
    IsGreatest {x' ∈ Set.Icc (0 : ℝ) r |
      (sectionMatrix (attainingCoefficients x' r) (fun i : Fin 6 => (i.val : ℤ))).PosSemidef} x := by
  have heq : sites (fun _ => 0) = fun i : Fin 6 => (i.val : ℤ) := by
    funext i
    fin_cases i <;> norm_num [sites, Fin.isValue]
  have hinj : Function.Injective (sites (fun _ => 0)) := by
    rw [heq]
    intro i j hij
    change (i.val : ℤ) = (j.val : ℤ) at hij
    exact Fin.ext (by exact_mod_cast hij)
  refine ⟨⟨⟨hx,hxr⟩,?_⟩,?_⟩
  · rw [← heq, section_eq_identity_complement hinj]
    exact consecutive_psd hx (hx.trans hxr) hp' hq' hp hq hcenter
  · intro x' hx'
    let a := attainingCoefficients x' r
    have h0 : a 0 = 1 := by simp [a,attainingCoefficients]
    have hband : ∀ d, 2 < |d| → a d = 0 := by
      intro d hd
      have hd0 : d ≠ 0 := by rintro rfl; norm_num at hd
      have hd1 : |d| ≠ 1 := by omega
      simp [a,attainingCoefficients,hd0,hd1,ne_of_gt hd]
    have hc : ∀ d, a (-d) = conj (a d) := by
      intro d
      simp only [a,attainingCoefficients,abs_neg,neg_eq_zero]
      split_ifs <;> simp
    have htest := palindromic_probe a h0 hband hc 1 (by norm_num) p q hx'.2
    have hsat : p^2+q^2+1 = (2*p*q+2*q+1)*x+(2*p+2*q)*r := by
      linear_combination p*hp + q*hq + hcenter
    have hw : 0 < 2*p*q+2*q+1 := by positivity
    norm_num [a,attainingCoefficients] at htest
    have hprod : 0 ≤ (2*p*q+2*q+1)*(x-x') := by
      nlinarith only [htest,hsat]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hw)

/-- Six-probe positivity yields an attained lower bound for the full five-band symbol. -/
theorem sharp_six_probe_symbol_floor {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hU : 0 < normalization u) {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (hsupp : ∀ᵐ y : ℝ, y ∉ Set.Icc b (b + w) → u y = 0) :
    let feasible (a : ℤ → ℂ) := a 0 = 1 ∧ (∀ d, 2 < |d| → a d = 0) ∧
      (∀ d, a (-d) = conj (a d)) ∧ (∀ t : Fin 6 → ℝ, (gram u L 2 a t).PosSemidef)
    ∃ r x : ℝ, r = 1 / (2 * Real.cos (Real.pi / 7)) ∧
      277/500 < r ∧ r < 14/25 ∧ r^3 - 2*r^2 - r + 1 = 0 ∧
      0 < x ∧ x < 1/8 ∧ (1-x-r^2)*(1-x^2)-((1+r)*x+r)^2 = 0 ∧
      IsGreatest {x' ∈ Set.Icc (0 : ℝ) r |
        (sectionMatrix (attainingCoefficients x' r) (fun i : Fin 6 => (i.val : ℤ))).PosSemidef} x ∧
      (∃ a, feasible a ∧ a 1 = ((-x : ℝ) : ℂ) ∧ a 2 = ((-r : ℝ) : ℂ) ∧
        1 + 2*(a 1+a 2).re = 1-2*(x+r)) ∧
      (∀ a z, feasible a → ‖z‖ = 1 → 1-2*(x+r) ≤ 1+2*(a 1*z+a 2*z^2).re) := by
  obtain ⟨r,x,p,q,hr,hr',hrzero,hx,hx',hxzero,hp',hq',hp,hq,hcenter,hweight⟩ :=
    admissible_row_parameters
  refine ⟨r,x,second_band_eq_cos (by linarith) (by linarith) hrzero,
    hr,hr',hrzero,hx,hx',hxzero,
    consecutive_optimum hx.le (by linarith) hp' hq' hp hq hcenter,?_,?_⟩
  · let a := attainingCoefficients x r
    have ha₀ : a 0 = 1 := by simp [a, attainingCoefficients]
    have ha₁ : a 1 = ((-x : ℝ) : ℂ) := by norm_num [a, attainingCoefficients]
    have ha₂ : a 2 = ((-r : ℝ) : ℂ) := by norm_num [a, attainingCoefficients]
    have ha : ∀ d, 2 < |d| → a d = 0 := by
      intro d hd
      have h₀ : d ≠ 0 := by rintro rfl; norm_num at hd
      have h₁ : |d| ≠ 1 := by omega
      simp [a, attainingCoefficients, h₀, h₁, ne_of_gt hd]
    have hc : ∀ d, a (-d) = conj (a d) := by
      intro d
      simp only [a, attainingCoefficients, abs_neg, neg_eq_zero]
      split_ifs <;> simp
    refine ⟨a,⟨ha₀,ha,hc,?_⟩,ha₁,ha₂,?_⟩
    · exact feasible_candidate hu hU hL hw hsupp hx hx'.le hr hr'.le hrzero hp' hq' hp hq hcenter
    · simp only [ha₁, ha₂, Complex.add_re, Complex.ofReal_re]
      ring
  · rintro a z ⟨h0,ha,hc,hPSD⟩ hz
    have hpatterns := (all_probes_posSemidef_iff_bounded_patterns (by decide : 0<6)
      hu hU hL hw hsupp 2 a ha hc).1 hPSD
    have hconsecutive := hpatterns (fun i : Fin 6 => (i.val : ℤ)) rfl
      (by intro i j hij; change (i.val : ℤ) < j.val; exact_mod_cast (show i.val < j.val from hij))
      (by intro i j hij; omega)
    have hdoubled := hpatterns (fun i : Fin 6 => 2*(i.val : ℤ)) rfl
      (by intro i j hij; change 2*(i.val : ℤ) < 2*(j.val : ℤ); change i.val < j.val at hij; omega)
      (by intro i j hij; omega)
    exact phase_floor a h0 ha hc z hz r x p q (by linarith) (by linarith) hrzero hp' hq'
      hp hq hcenter (by linarith) hconsecutive hdoubled

end D5.S3.Analytic.MomentMinors.FiveBandSixProbeSharpSymbol
