/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ReflectedQuadraticSlice
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ReflectedQuadraticSlice
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Linear angular slice bounds for the symmetric difference of reflected quadratic gates. -/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Width bounds for reflected quadratic sublevel sets in the signed angular chart. -/

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice

open Set MeasureTheory

private theorem distance_to_signed_roots {x a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (h : |x^2-a^2| ≤ δ*|x|) :
    x ∈ Icc (a-δ) (a+δ) ∪ Icc (-a-δ) (-a+δ) := by
  have hEq : x^2-a^2 = (|x|-a)*(|x|+a) := by
    rw [← sq_abs x]
    ring
  have hFact : abs (|x| - a) * (|x|+a) ≤ δ*|x| := by
    rw [hEq,abs_mul,abs_of_nonneg (add_nonneg (abs_nonneg _) ha)] at h
    exact h
  have hDist : abs (|x| - a) ≤ δ := by
    by_cases hd : 0 < |x|+a
    · exact le_of_mul_le_mul_right
        (hFact.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha) hδ)) hd
    · have hBoth : |x| = 0 ∧ a = 0 := by
        constructor <;> linarith only [abs_nonneg x,ha,le_of_not_gt hd]
      rw [hBoth.1,hBoth.2,sub_zero,abs_zero]
      exact hδ
  obtain ⟨hLo,hHi⟩ := abs_le.mp hDist
  rcases le_total 0 x with hx | hx
  · left
    rw [abs_of_nonneg hx] at hLo hHi
    exact ⟨by linarith,by linarith⟩
  · right
    rw [abs_of_nonpos hx] at hLo hHi
    exact ⟨by linarith,by linarith⟩

private theorem empty_center_near_zero {x a δ : ℝ} (ha : 0 ≤ a)
    (h : x^2+a ≤ δ*|x|) : |x| ≤ δ ∨ x = 0 := by
  rcases eq_or_lt_of_le (abs_nonneg x) with heq | hpos
  · exact Or.inr (abs_eq_zero.mp heq.symm)
  · left
    have hSq : |x| * |x| ≤ δ*|x| := by
      rw [← pow_two, sq_abs]
      linarith only [h,ha]
    exact le_of_mul_le_mul_right hSq hpos

private theorem signed_slice_upper (a δ : ℝ) (hδ : 0 ≤ δ) :
    (volume : Measure ℝ) {x | |x^2-a| ≤ δ*|x|} ≤ ENNReal.ofReal (4*δ) := by
  by_cases hA : 0 ≤ a
  · let b := Real.sqrt a
    have hba : b^2 = a := Real.sq_sqrt hA
    have hSubset : {x : ℝ | |x^2-a| ≤ δ*|x|} ⊆
        Icc (b-δ) (b+δ) ∪ Icc (-b-δ) (-b+δ) := by
      intro x hx
      exact distance_to_signed_roots (Real.sqrt_nonneg _) hδ (hba.symm ▸ hx)
    refine (measure_mono hSubset).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_Icc,Real.volume_Icc]
    rw [show b+δ-(b-δ) = 2*δ by ring,show -b+δ-(-b-δ) = 2*δ by ring]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [show 2*δ+2*δ = 4*δ by ring]
  · have hSubset : {x : ℝ | |x^2-a| ≤ δ*|x|} ⊆ Icc (-δ) δ := by
      intro x hx
      change |x^2-a| ≤ δ*|x| at hx
      rw [abs_of_nonneg (by linarith only [sq_nonneg x,le_of_not_ge hA])] at hx
      obtain h | rfl := empty_center_near_zero (a := -a) (by linarith)
        (show x^2 + -a ≤ δ*|x| by simpa only [sub_eq_add_neg] using hx)
      · exact abs_le.mp h
      · exact ⟨neg_nonpos.mpr hδ,hδ⟩
    refine (measure_mono hSubset).trans ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem strict_odd_crossing {d c t b b₀ : ℝ}
    (hd : 0 < d) (hc : 0 < |c|) (ht : 0 < t)
    (hb : b₀/2 < b) (hb' : b < 3*b₀/2) (hb₀ : 0 < b₀)
    (hChart : |t*b| ≤ 1/2)
    (hDist : |b-b₀| < |c|/(10*d)*t) :
    |d*(b^2-b₀^2)| < |2*t*b*Real.sqrt (1-(t*b)^2)*c| := by
  have hbPos : 0 < b := by linarith
  have hSum : 0 < b+b₀ := add_pos hbPos hb₀
  have hSumUpper : b+b₀ ≤ 5*b₀/2 := by linarith
  have hTB : 0 ≤ t*b := (mul_pos ht hbPos).le
  have hTBUpper : t*b ≤ 1/2 := by rwa [abs_of_nonneg hTB] at hChart
  have hTBsq : (t*b)^2 ≤ 1/4 := by
    nlinarith only [hTB,hTBUpper,mul_nonneg hTB (sub_nonneg.mpr hTBUpper)]
  have hRad : 0 ≤ 1-(t*b)^2 := by linarith
  have hSqrt : (1:ℝ)/2 ≤ Real.sqrt (1-(t*b)^2) := by
    apply Real.le_sqrt (by positivity) hRad |>.2
    linarith only [hTBsq]
  have hScale : |c|/(10*d)*t * (5*b₀/2) * d = t*b₀*|c|/4 := by
    field_simp [hd.ne']
    ring
  have hEven : |d*(b^2-b₀^2)| < t*b₀*|c|/4 := by
    rw [show b^2-b₀^2 = (b-b₀)*(b+b₀) by ring, abs_mul, abs_of_pos hd, abs_mul,
      abs_of_pos hSum]
    have h := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hDist hSum) hd
    have hMore :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSumUpper (by positivity : 0 ≤ |c|/(10*d)*t))
        hd.le
    calc
      d*(|b-b₀| *(b+b₀)) < d*(|c|/(10*d)*t*(b+b₀)) := h
      _ ≤ d*(|c|/(10*d)*t*(5*b₀/2)) := hMore
      _ = t*b₀*|c|/4 := by linarith only [hScale]
  have hOdd : t*b*|c| ≤ |2*t*b*Real.sqrt (1-(t*b)^2)*c| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*t*b*Real.sqrt (1-(t*b)^2))]
    have hHalf := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSqrt (by positivity : 0 ≤ 2*t*b)) hc.le
    convert hHalf using 1
    ring
  have hQuarter : t*b₀*|c|/4 ≤ t*b*|c| := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show b₀/4 ≤ b by linarith) ht.le) hc.le
    convert h using 1
    ring
  exact hEven.trans_le (hQuarter.trans hOdd)

private theorem strict_odd_crossing_lower_slice {d c t b₀ : ℝ}
    (hd : 0 < d) (hc : c ≠ 0) (ht : 0 < t) (hb₀ : 0 < b₀)
    (hWidth : |c|/(10*d)*t ≤ b₀/2)
    (hChart : t*(3*b₀/2) ≤ 1/2) :
    ENNReal.ofReal (|c|/(5*d)*t) ≤
      (volume : Measure ℝ) {b : ℝ | |t*b| < 1 ∧
        |d*(b^2-b₀^2)| < |2*t*b*Real.sqrt (1-(t*b)^2)*c|} := by
  let w := |c|/(10*d)*t
  have hC : 0 < |c| := abs_pos.mpr hc
  have hSubset : Ioo (b₀-w) (b₀+w) ⊆ {b : ℝ | |t*b| < 1 ∧
      |d*(b^2-b₀^2)| < |2*t*b*Real.sqrt (1-(t*b)^2)*c|} := by
    intro b hb
    have hLo : b₀/2 < b := by linarith only [hb.1,hWidth]
    have hHi : b < 3*b₀/2 := by linarith only [hb.2,hWidth]
    have hTB : |t*b| ≤ 1/2 := by
      have hbPos : 0 < b := by linarith
      rw [abs_of_nonneg (mul_pos ht hbPos).le]
      exact (mul_le_mul_of_nonneg_left hHi.le ht.le).trans hChart
    have hDiff : |b-b₀| < w := by
      exact abs_lt.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
    exact ⟨hTB.trans_lt (by norm_num), strict_odd_crossing hd hC ht hLo hHi hb₀ hTB hDiff⟩
  have hLen : b₀+w-(b₀-w) = |c|/(5*d)*t := by
    dsimp [w]
    ring
  have hMeasure := measure_mono (μ := (volume : Measure ℝ)) hSubset
  rwa [Real.volume_Ioo,hLen] at hMeasure

def quadraticSliceDisagreement (a d c t : ℝ) : Set ℝ :=
  let odd (b : ℝ) := 2*t*b*Real.sqrt (1-(t*b)^2)*c
  let plus : Set ℝ := {b | |t*b| < 1 ∧ d*b^2 + odd b < a}
  let minus : Set ℝ := {b | |t*b| < 1 ∧ d*b^2 - odd b < a}
  (plus \ minus) ∪ (minus \ plus)

private theorem quadratic_slice_disagreement_upper {a d c t : ℝ}
    (hd : 0 < d) (ht : 0 ≤ t) :
    (volume : Measure ℝ) (quadraticSliceDisagreement a d c t) ≤
      ENNReal.ofReal (8 * (|c| / d) * t) := by
  let δ := 2*t*|c|/d
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hSub : quadraticSliceDisagreement a d c t ⊆
      {b : ℝ | |b^2-a/d| ≤ δ*|b|} := by
    intro b hb
    let v := 2*t*b*Real.sqrt (1-(t*b)^2)*c
    have hFacts : |t*b| < 1 ∧ |d*b^2-a| ≤ |v| := by
      have hBranch :
          ((|t*b| < 1 ∧ d*b^2+v < a) ∧ ¬ (|t*b| < 1 ∧ d*b^2-v < a)) ∨
          ((|t*b| < 1 ∧ d*b^2-v < a) ∧ ¬ (|t*b| < 1 ∧ d*b^2+v < a)) := hb
      rcases hBranch with ⟨⟨hB,hYes⟩,hNo⟩ | ⟨⟨hB,hYes⟩,hNo⟩
      · have hOther := le_of_not_gt (fun h => hNo ⟨hB,h⟩)
        refine ⟨hB,abs_le.mpr ⟨?_,?_⟩⟩
        · linarith only [hOther,abs_nonneg v,neg_abs_le v]
        · linarith only [hYes,abs_nonneg v,neg_abs_le v]
      · have hOther := le_of_not_gt (fun h => hNo ⟨hB,h⟩)
        refine ⟨hB,abs_le.mpr ⟨?_,?_⟩⟩
        · linarith only [hOther,le_abs_self v]
        · linarith only [hYes,le_abs_self v]
    have hSqrt : Real.sqrt (1-(t*b)^2) ≤ 1 := by
      exact (Real.sqrt_le_left zero_le_one).2 (by nlinarith only [sq_nonneg (t*b)])
    have hV : |v| ≤ 2*t*|c| * |b| := by
      unfold v
      rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2*t)]
      calc
        2*t * |b| * Real.sqrt (1-(t*b)^2) * |c| ≤ 2*t * |b| * 1 * |c| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hSqrt (by positivity)) (abs_nonneg _)
        _ = 2*t*|c| * |b| := by ring
    have hFactor : d*b^2-a = d*(b^2-a/d) := by field_simp [hd.ne']
    have h := hFacts.2.trans hV
    rw [hFactor,abs_mul,abs_of_pos hd] at h
    change |b^2-a/d| ≤ δ*|b|
    apply le_of_mul_le_mul_left _ hd
    calc
      d*|b^2-a/d| ≤ 2*t*|c| * |b| := h
      _ = d*(δ*|b|) := by unfold δ; field_simp [hd.ne']
  apply (measure_mono hSub).trans
  convert signed_slice_upper (a/d) δ hδ using 2
  dsimp [δ]
  ring

private theorem quadratic_slice_disagreement_lower {a d c t b₀ : ℝ}
    (hd : 0 < d) (hc : c ≠ 0) (ht : 0 < t) (hb₀ : 0 < b₀) (hRoot : d*b₀^2 = a)
    (hWidth : |c|/(10*d)*t ≤ b₀/2)
    (hChart : t*(3*b₀/2) ≤ 1/2) :
    ENNReal.ofReal (|c|/(5*d)*t) ≤
      (volume : Measure ℝ) (quadraticSliceDisagreement a d c t) := by
  apply (strict_odd_crossing_lower_slice hd hc ht hb₀ hWidth hChart).trans
  apply measure_mono
  intro b hb
  let v := 2*t*b*Real.sqrt (1-(t*b)^2)*c
  have h : |d*b^2-a| < |v| := by
    have hEq : d*(b^2-b₀^2) = d*b^2-a := by rw [mul_sub,hRoot]
    rw [← hEq]
    exact hb.2
  change ((|t*b| < 1 ∧ d*b^2+v < a) ∧ ¬ (|t*b| < 1 ∧ d*b^2-v < a)) ∨
      ((|t*b| < 1 ∧ d*b^2-v < a) ∧ ¬ (|t*b| < 1 ∧ d*b^2+v < a))
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv] at h
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    exact Or.inr ⟨⟨hb.1,by linarith⟩,fun hBad => by linarith [hBad.2]⟩
  · rw [abs_of_nonpos hv] at h
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    exact Or.inl ⟨⟨hb.1,by linarith⟩,fun hBad => by linarith [hBad.2]⟩

/-- A reflected quadratic gate has a linear slice-width bound. A positive crossing
away from the angular endpoints also supplies a linear lower bound. -/
theorem reflected_quadratic_slice_bounds :
    let read (s : Set ℝ) := (volume : Measure ℝ) s
    ∀ {a d c t : ℝ}, 0 < d → 0 ≤ t →
      read (quadraticSliceDisagreement a d c t) ≤ ENNReal.ofReal (8*(|c|/d)*t) ∧
      ∀ b₀ : ℝ, c ≠ 0 → 0 < t → 0 < b₀ → d*b₀^2 = a →
        |c|/(10*d)*t ≤ b₀/2 → t*(3*b₀/2) ≤ 1/2 →
        ENNReal.ofReal (|c|/(5*d)*t) ≤ read (quadraticSliceDisagreement a d c t) := by
  intro read a d c t hd ht
  exact ⟨quadratic_slice_disagreement_upper hd ht,
    fun _ hc ht hb hRoot hWidth hChart =>
      quadratic_slice_disagreement_lower hd hc ht hb hRoot hWidth hChart⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice
