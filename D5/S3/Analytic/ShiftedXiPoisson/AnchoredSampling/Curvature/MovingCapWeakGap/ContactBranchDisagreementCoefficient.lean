/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementCoefficient
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementCoefficient
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Leading Lebesgue-volume coefficient for reflected angular gates at fixed scaled excess. -/
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementVolume
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The fixed-excess asymptotic coefficient in the signed chart. -/

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient

open Real

private theorem root_width_sq {a d c t r s : ℝ}
    (ha : 0 ≤ a) (hd : 0 < d) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hSum : r+s = (2*d*a+4*t^2*c^2)/(d^2+4*t^4*c^2))
    (hProd : r*s = a^2/(d^2+4*t^4*c^2)) :
    (√s-√r)^2 = 4*t^2*c^2/(d^2+4*t^4*c^2) *
      (1-2*a*t^2/(√(d^2+4*t^4*c^2)+d)) := by
  let P := d^2+4*t^4*c^2
  have hP : 0 < P := by dsimp [P]; positivity
  have hR : 0 < √P := Real.sqrt_pos.2 hP
  have hRS : √s*√r = a/√P := by
    rw [← Real.sqrt_mul hs, mul_comm s r, hProd, ← show P = d^2+4*t^4*c^2 from rfl,
      Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha]
  have hSq : (√P)^2 = P := Real.sq_sqrt hP.le
  have hPlus : 0 < √P+d := add_pos hR hd
  have hFactor : (√P-d)*(√P+d) = 4*t^4*c^2 := by
    calc
      (√P-d)*(√P+d) = (√P)^2-d^2 := by ring
      _ = 4*t^4*c^2 := by rw [hSq]; dsimp [P]; ring
  have hRatio : a/√P = a*√P/P := by
    field_simp
    nlinarith only [congrArg (fun x : ℝ => a*x) hSq]
  change (√s-√r)^2 = 4*t^2*c^2/P*(1-2*a*t^2/(√P+d))
  calc
    (√s-√r)^2 = (r+s)-2*(√s*√r) := by
      rw [sub_sq, Real.sq_sqrt hs, Real.sq_sqrt hr]
      ring
    _ = (2*d*a+4*t^2*c^2)/P - 2*(a/√P) := by rw [hSum,hRS]
    _ = 4*t^2*c^2/P - 2*a*(√P-d)/P := by
      rw [hRatio]
      ring
    _ = _ := by
      have hEq := (eq_div_iff hPlus.ne').2 hFactor
      rw [hEq]
      field_simp

private theorem both_quadratic_ge_negative_margin
    {a d c t : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (ha : a ≤ -(t^2*c^2/d)) {b : ℝ} :
    a ≤ d*b^2+2*t*b*√(1-(t*b)^2)*c ∧
    a ≤ d*b^2-2*t*b*√(1-(t*b)^2)*c := by
  have hRoot : √(1-(t*b)^2) ≤ 1 :=
    (Real.sqrt_le_iff).2 ⟨zero_le_one, by nlinarith [sq_nonneg (t*b)]⟩
  have hAbs : |2*t*b*√(1-(t*b)^2)*c| ≤ 2*t*|b| * |c| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg ht, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      2*t*|b| * √(1-(t*b)^2)*|c| ≤ 2*t*|b| * 1 * |c| := by gcongr
      _ = _ := by ring
  have hSquare : -(t^2*c^2/d) ≤ d*b^2-2*t*|b| * |c| := by
    rw [← neg_div, div_le_iff₀ hd, ← sq_abs b, ← sq_abs c]
    nlinarith only [sq_nonneg (d*|b| - t*|c|)]
  have h := ha.trans hSquare
  exact ⟨by linarith only [h, (abs_le.mp hAbs).1], by linarith only [h, (abs_le.mp hAbs).2]⟩

open Set MeasureTheory
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice

private theorem quadratic_test_sandwich {a d c t b : ℝ} :
    let P := d^2+4*t^4*c^2
    let f := P*(b^2)^2-(2*d*a+4*t^2*c^2)*b^2+a^2
    (|t*b| < 1 → f < 0 → b ∈ quadraticSliceDisagreement a d c t) ∧
      (b ∈ quadraticSliceDisagreement a d c t → |t*b| < 1 ∧ f ≤ 0) := by
  intro P f
  let odd := 2*t*b*√(1-(t*b)^2)*c
  let even := d*b^2-a
  have hEq (hb : |t*b| < 1) : f = even^2-odd^2 := by
    have hChart : (t*b)^2 < 1 := by
      simpa only [one_pow] using sq_lt_sq.mpr (by simpa using hb : |t*b| < |(1:ℝ)|)
    have hSqrt : (√(1-(t*b)^2))^2 = 1-(t*b)^2 :=
      Real.sq_sqrt (sub_nonneg.mpr hChart.le)
    simp only [f, P, even, odd, mul_pow] at *
    rw [hSqrt]
    ring
  have hMem : b ∈ quadraticSliceDisagreement a d c t ↔
      |t*b| < 1 ∧ ((even + odd < 0 ∧ 0 ≤ even - odd) ∨ (even - odd < 0 ∧ 0 ≤ even + odd)) := by
    simp only [quadraticSliceDisagreement, mem_union, Set.mem_sdiff, mem_ofPred_eq]
    dsimp only [even, odd]
    by_cases h : |t*b| < 1
    · simp only [h, true_and, not_lt]
      constructor <;> intro h' <;> rcases h' with h' | h'
      · left; constructor <;> linarith only [h'.1, h'.2]
      · right; constructor <;> linarith only [h'.1, h'.2]
      · left; constructor <;> linarith only [h'.1, h'.2]
      · right; constructor <;> linarith only [h'.1, h'.2]
    · simp only [h, false_and, not_false_eq_true, and_true, or_self]
  constructor
  · intro hb hf
    rw [hEq hb, sq_sub_sq] at hf
    apply hMem.mpr
    refine ⟨hb, ?_⟩
    rcases mul_neg_iff.mp hf with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inr ⟨h₂,h₁.le⟩
    · exact Or.inl ⟨h₁,h₂.le⟩
  · intro h
    obtain ⟨hb,hSign | hSign⟩ := hMem.mp h
    · exact ⟨hb, by rw [hEq hb, sq_sub_sq]; exact mul_nonpos_of_nonpos_of_nonneg hSign.1.le hSign.2⟩
    · exact ⟨hb, by rw [hEq hb, sq_sub_sq]; exact mul_nonpos_of_nonneg_of_nonpos hSign.2 hSign.1.le⟩

private theorem exact_root_volume {a d c t l u : ℝ}
    (ht : 0 < t) (hd : 0 < d) (hl : 0 < l) (hu : l ≤ u)
    (hChart : t^2*u < 1)
    (hSum : l+u = (2*d*a+4*t^2*c^2)/(d^2+4*t^4*c^2))
    (hProd : l*u = a^2/(d^2+4*t^4*c^2)) :
    volume (quadraticSliceDisagreement a d c t) = ENNReal.ofReal (2*(√u-√l)) := by
  let P := d^2+4*t^4*c^2
  have hP : 0 < P := by dsimp [P]; positivity
  have hFactor (b : ℝ) :
      P*(b^2)^2-(2*d*a+4*t^2*c^2)*b^2+a^2 = P*((b^2-l)*(b^2-u)) := by
    have hS := (eq_div_iff hP.ne').1 hSum
    have hR := (eq_div_iff hP.ne').1 hProd
    change (l+u)*P = 2*d*a+4*t^2*c^2 at hS
    change l*u*P = a^2 at hR
    rw [← hS, ← hR]
    ring
  have hLr := Real.sqrt_pos.2 hl
  have hUr : 0 ≤ u := (hl.trans_le hu).le
  have hOrder : √l ≤ √u := Real.sqrt_le_sqrt hu
  let inner : Set ℝ := Ioo (√l) (√u) ∪ Ioo (-√u) (-√l)
  let outer : Set ℝ := Icc (√l) (√u) ∪ Icc (-√u) (-√l)
  have hIn : inner ⊆ quadraticSliceDisagreement a d c t := by
    intro b hb
    have hbBounds : √l < |b| ∧ |b| < √u := by
      rcases hb with h | h
      · rw [abs_of_pos (hLr.trans h.1)]
        exact h
      · rw [abs_of_neg (h.2.trans (neg_neg_of_pos hLr))]
        exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
    have hLo : l < b^2 := by
      simpa only [sq_abs, Real.sq_sqrt hl.le] using
        (sq_lt_sq₀ (Real.sqrt_nonneg l) (abs_nonneg b)).2 hbBounds.1
    have hHi : b^2 < u := by
      simpa only [sq_abs, Real.sq_sqrt hUr] using
        (sq_lt_sq₀ (abs_nonneg b) (Real.sqrt_nonneg u)).2 hbBounds.2
    have hBChart : |t*b| < 1 := by
      have hSq : (t*b)^2 < (1:ℝ)^2 := by
        rw [mul_pow, one_pow]
        exact (mul_lt_mul_of_pos_left hHi (sq_pos_of_pos ht)).trans hChart
      simpa using sq_lt_sq.mp hSq
    apply (quadratic_test_sandwich (b := b)).1 hBChart
    rw [hFactor]
    exact mul_neg_of_pos_of_neg hP (mul_neg_of_pos_of_neg (sub_pos.mpr hLo) (sub_neg.mpr hHi))
  have hOut : quadraticSliceDisagreement a d c t ⊆ outer := by
    intro b hb
    have hLe := ((quadratic_test_sandwich (b := b)).2 hb).2
    rw [hFactor] at hLe
    have hbProd := nonpos_of_mul_nonpos_right hLe hP
    have hbLo : l ≤ b^2 := by
      by_contra! h
      exact (mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans_le hu))).not_ge hbProd
    have hbHi : b^2 ≤ u := by
      by_contra! h
      exact (mul_pos (sub_pos.mpr (hu.trans_lt h)) (sub_pos.mpr h)).not_ge hbProd
    have hLo : √l ≤ |b| := by
      simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hbLo
    have hHi : |b| ≤ √u := by
      simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hbHi
    by_cases hSign : 0 ≤ b
    · rw [abs_of_nonneg hSign] at hLo hHi
      exact Or.inl ⟨hLo,hHi⟩
    · rw [abs_of_neg (lt_of_not_ge hSign)] at hLo hHi
      exact Or.inr ⟨by linarith only [hHi], by linarith only [hLo]⟩
  have hInner : volume inner = ENNReal.ofReal (2*(√u-√l)) := by
    have hDisj : Disjoint (Ioo (√l) (√u)) (Ioo (-√u) (-√l)) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact (hLr.trans hx.1).not_ge (hy.2.le.trans (neg_nonpos.mpr hLr.le))
    dsimp only [inner]
    rw [measure_union hDisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hOrder) (sub_nonneg.mpr (neg_le_neg hOrder))]
    congr 1
    ring
  have hOuter : volume outer = ENNReal.ofReal (2*(√u-√l)) := by
    have hDisj : Disjoint (Icc (√l) (√u)) (Icc (-√u) (-√l)) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact (hLr.trans_le hx.1).not_ge (hy.2.trans (neg_nonpos.mpr hLr.le))
    dsimp only [outer]
    rw [measure_union hDisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hOrder) (sub_nonneg.mpr (neg_le_neg hOrder))]
    congr 1
    ring
  apply le_antisymm
  · rw [← hOuter]
    exact measure_mono hOut
  · rw [← hInner]
    exact measure_mono hIn

private theorem explicit_width {a d c t : ℝ}
    (ha : 0 < a) (hd : 0 < d) (ht : 0 < t)
    (hK : 0 ≤ d*a+t^2*c^2-t^2*a^2)
    (hBound : t^2*((2*d*a+4*t^2*c^2)/(d^2+4*t^4*c^2)) < 1)
    (hRat : 0 ≤ 1-2*a*t^2/(√(d^2+4*t^4*c^2)+d)) :
    (volume (quadraticSliceDisagreement a d c t)).toReal / t =
      4*|c|/√(d^2+4*t^4*c^2) * √(1-2*a*t^2/(√(d^2+4*t^4*c^2)+d)) := by
  let P := d^2+4*t^4*c^2
  let K := d*a+t^2*c^2-t^2*a^2
  let m := (d*a+2*t^2*c^2)/P
  let h := (2*t*|c| *√K)/P
  let l := m-h
  let u := m+h
  have hP : 0 < P := by dsimp [P]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hOrd : l ≤ u := by dsimp [l,u]; linarith only [hh]
  have hSum : l+u = (2*d*a+4*t^2*c^2)/P := by
    dsimp [l,u,m]
    ring
  have hProd : l*u = a^2/P := by
    have hSqK : (√K)^2 = K := Real.sq_sqrt hK
    have haNum : (d*a+2*t^2*c^2)^2-(2*t*|c| *√K)^2 = a^2*P := by
      simp only [mul_pow, sq_abs, hSqK]
      dsimp only [P,K]
      ring
    dsimp only [l,u,m,h]
    rw [← sub_div, ← add_div, ← mul_div_mul_comm, mul_comm (d*a+2*t^2*c^2-2*t*|c| * √K), ← sq_sub_sq, haNum]
    field_simp
  have hu : 0 < u := add_pos_of_pos_of_nonneg hm hh
  have hl : 0 < l := by
    have h : 0 < l*u := hProd.symm ▸ (show 0 < a^2/P by positivity)
    exact pos_of_mul_pos_left h hu.le
  have hChart : t^2*u < 1 := by
    rw [← hSum] at hBound
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hl.le) (sq_nonneg t)).trans_lt hBound
  have hLeft : 0 ≤ √u-√l := sub_nonneg.mpr (Real.sqrt_le_sqrt hOrd)
  rw [exact_root_volume ht hd hl hOrd hChart hSum hProd, ENNReal.toReal_ofReal
    (mul_nonneg (by norm_num) hLeft)]
  have hW := root_width_sq ha.le hd hl.le hu.le hSum hProd
  let R := 1-2*a*t^2/(√P+d)
  have hSquare : (2*t*|c|/√P*√R)^2 = 4*t^2*c^2/P*R := by
    have hSqR : (√R)^2 = R := Real.sq_sqrt hRat
    simp only [mul_pow, div_pow, sq_abs, Real.sq_sqrt hP.le, hSqR]
    ring
  have hEq : √u-√l = 2*t*|c|/√P*√R := by
    have hRight : 0 ≤ 2*t*|c|/√P*√R := by positivity
    have hSq : (√u-√l)^2 = (2*t*|c|/√P*√R)^2 := hW.trans hSquare.symm
    simpa only [Real.sqrt_sq hLeft, Real.sqrt_sq hRight] using congrArg Real.sqrt hSq
  rw [hEq]
  dsimp only [P, R]
  field_simp
  ring

open Filter
open scoped Topology

private theorem tendsto_disagreement_slice {a d c : ℝ → ℝ} {a₀ d₀ c₀ : ℝ}
    (ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 a₀)) (hd : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 d₀))
    (hc : Tendsto c (𝓝[>] (0:ℝ)) (𝓝 c₀)) (ha₀ : a₀ ≠ 0) (hd₀ : 0 < d₀) :
    Tendsto (fun t => (volume (quadraticSliceDisagreement (a t) (d t) (c t) t)).toReal/t)
      (𝓝[>] 0) (𝓝 (if 0 < a₀ then 4*|c₀| /d₀ else 0)) := by
  let F := 𝓝[>] (0:ℝ)
  let P (t : ℝ) := (d t)^2+4*t^4*(c t)^2
  let R (t : ℝ) := 1-2*a t*t^2/(√(P t)+d t)
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have htPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hdPos := hd.eventually (Ioi_mem_nhds hd₀)
  have hP : Tendsto P F (𝓝 (d₀^2)) := by
    simpa [P] using (hd.pow 2).add (((tendsto_const_nhds (x := (4:ℝ))).mul (ht.pow 4)).mul (hc.pow 2))
  have hsP : Tendsto (fun t => √(P t)) F (𝓝 d₀) := by
    change Tendsto ((fun x : ℝ => √x) ∘ P) F (𝓝 d₀)
    have h := (Real.continuous_sqrt.continuousAt (x := d₀^2)).tendsto.comp hP
    rw [Real.sqrt_sq hd₀.le] at h
    exact h
  by_cases hA : 0 < a₀
  · rw [ite_eq_left hA]
    have hK : Tendsto (fun t => d t*a t+t^2*(c t)^2-t^2*(a t)^2) F (𝓝 (d₀*a₀)) := by
      simpa using ((hd.mul ha).add ((ht.pow 2).mul (hc.pow 2))).sub ((ht.pow 2).mul (ha.pow 2))
    have hB : Tendsto (fun t => t^2*((2*d t*a t+4*t^2*(c t)^2)/P t)) F (𝓝 (0:ℝ)) := by
      have hQ := (((tendsto_const_nhds (x := (2:ℝ))).mul hd).mul ha).add
        (((tendsto_const_nhds (x := (4:ℝ))).mul (ht.pow 2)).mul (hc.pow 2))
      simpa using (ht.pow 2).mul (hQ.div hP (pow_ne_zero 2 hd₀.ne'))
    have hR : Tendsto R F (𝓝 1) := by
      have hNum := (((tendsto_const_nhds (x := (2:ℝ))).mul ha).mul (ht.pow 2))
      simpa [R] using (tendsto_const_nhds (x := (1:ℝ))).sub
        (hNum.div (hsP.add hd) (add_pos hd₀ hd₀).ne')
    have hFormula :
        Tendsto (fun t => 4*|c t| /√(P t)*√(R t)) F (𝓝 (4*|c₀| /d₀)) := by
      have hR' := Real.continuous_sqrt.continuousAt.tendsto.comp hR
      simpa using (((tendsto_const_nhds (x := (4:ℝ))).mul hc.abs).div hsP hd₀.ne').mul hR'
    apply hFormula.congr'
    filter_upwards [htPos, ha.eventually (Ioi_mem_nhds hA), hdPos,
      hK.eventually (Ioi_mem_nhds (mul_pos hd₀ hA)),
      hB.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1)),
      hR.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with t ht ha hd hKt hBt hRt
    exact (explicit_width ha hd ht hKt.le hBt hRt.le).symm
  · rw [ite_eq_right hA]
    have hAN : a₀ < 0 := lt_of_le_of_ne (le_of_not_gt hA) ha₀
    have hMargin : Tendsto (fun t => -(t^2*(c t)^2/d t)-a t) F (𝓝 (-a₀)) := by
      simpa using ((((ht.pow 2).mul (hc.pow 2)).div hd hd₀.ne').neg.sub ha)
    apply tendsto_const_nhds.congr'
    filter_upwards [htPos, hdPos, hMargin.eventually (Ioi_mem_nhds (neg_pos.mpr hAN))]
      with t ht hd hm
    have hEmpty : quadraticSliceDisagreement (a t) (d t) (c t) t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      have hBoth := both_quadratic_ge_negative_margin (b := b) hd ht.le
        (le_of_lt (sub_pos.mp hm))
      simp only [quadraticSliceDisagreement, mem_union, Set.mem_sdiff, mem_ofPred_eq] at hb
      exact hb.elim (fun h => hBoth.1.not_gt h.1.2) (fun h => hBoth.2.not_gt h.1.2)
    simp [hEmpty]

private theorem affine_quadratic_level_null
    {g : ℝ → ℝ} (hg : Measurable g) {D k ε : ℝ} (hD : D ≠ 0) :
    (volume : Measure (ℝ × ℝ)) {z | g z.1 + D*(z.2-k)^2 = ε} = 0 := by
  let S : Set (ℝ × ℝ) := {z | g z.1 + D*(z.2-k)^2 = ε}
  have hMeas : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  change (volume.prod volume) S = 0
  apply Measure.measure_prod_null_of_ae_null hMeas
  exact Filter.Eventually.of_forall fun r => by
    let h := √((ε-g r)/D)
    have hSubset : Prod.mk r ⁻¹' S ⊆ {k+h, k-h} := by
      intro q hq
      change g r + D*(q-k)^2 = ε at hq
      have hSq : (q-k)^2 = (ε-g r)/D := (eq_div_iff hD).2 (by linarith only [hq])
      have hSqrt : |q-k| = h := by
        simpa only [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hSq
      rcases le_or_gt k q with hq | hq
      · rw [abs_of_nonneg (sub_nonneg.mpr hq)] at hSqrt
        exact Or.inl (by linarith only [hSqrt])
      · rw [abs_of_neg (sub_neg.mpr hq)] at hSqrt
        exact Or.inr (Set.mem_singleton_iff.mpr (by linarith only [hSqrt]))
    apply measure_mono_null hSubset
    exact ((Set.finite_singleton (k-h)).insert (k+h)).measure_zero volume

private theorem tendsto_scaled_volume_of_slices
    {E : ℝ → Set ((ℝ × ℝ) × ℝ)} {V : Set (ℝ × ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hV : MeasurableSet V) (hVfinite : (volume : Measure (ℝ × ℝ)) V < ⊤)
    (hE : ∀ᶠ t in 𝓝[>] (0 : ℝ), MeasurableSet (E t))
    (hBound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z,
      (volume : Measure ℝ) (Prod.mk z ⁻¹' E t) ≤
        V.indicator (fun _ => ENNReal.ofReal (C*t)) z)
    {limit : ℝ × ℝ → ℝ}
    (hMeasLimit : Measurable limit)
    (hLimit : ∀ᵐ z : ℝ × ℝ ∂volume,
      Tendsto (fun t => ((volume : Measure ℝ) (Prod.mk z ⁻¹' E t)).toReal/t)
        (𝓝[>] (0 : ℝ)) (𝓝 (limit z))) :
    Integrable limit ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ),
      Integrable (fun z => ((volume : Measure ℝ) (Prod.mk z ⁻¹' E t)).toReal/t)) ∧
    Tendsto (fun t => ((volume : Measure ((ℝ × ℝ) × ℝ)) (E t)).toReal/t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, limit z)) ∧
    Tendsto (fun t => ∫ z, |((volume : Measure ℝ) (Prod.mk z ⁻¹' E t)).toReal/t - limit z|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let S (t : ℝ) (z : ℝ × ℝ) := (volume : Measure ℝ) (Prod.mk z ⁻¹' E t)
  let F (t : ℝ) (z : ℝ × ℝ) := (S t z).toReal/t
  let majorant := V.indicator (fun _ => C)
  have hPos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hM (t : ℝ) (ht : MeasurableSet (E t)) : Measurable (S t) :=
    measurable_measure_prodMk_left ht
  have hPoint (t : ℝ) (ht : 0 < t)
      (hB : ∀ z, S t z ≤ V.indicator (fun _ => ENNReal.ofReal (C*t)) z)
      (z : ℝ × ℝ) : S t z < ⊤ ∧ ‖F t z‖ ≤ V.indicator (fun _ => C) z := by
    by_cases hMem : z ∈ V
    · have hb := hB z
      rw [indicator_of_mem hMem] at hb ⊢
      have hFinite := hb.trans_lt ENNReal.ofReal_lt_top
      have hReal : (S t z).toReal ≤ C*t := by
        simpa [ENNReal.toReal_ofReal (mul_nonneg hC ht.le)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      refine ⟨hFinite,?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ht.le)]
      exact (div_le_iff₀ ht).2 hReal
    · have hZero : S t z = 0 := by simpa [indicator_of_notMem hMem] using hB z
      simp [F,hZero,indicator_of_notMem hMem]
  have hMeas : ∀ᶠ t in 𝓝[>] (0:ℝ), AEStronglyMeasurable (F t) volume := by
    filter_upwards [hE] with t ht
    exact ((hM t ht).ennreal_toReal.div_const t).aestronglyMeasurable
  have hUniform : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z, ‖F t z‖ ≤ majorant z := by
    filter_upwards [hPos,hBound] with t ht hB z
    exact (hPoint t ht hB z).2
  have hIntOn : IntegrableOn (fun _ : ℝ × ℝ => C) V volume := integrableOn_const hVfinite.ne
  have hInt : Integrable majorant volume := hIntOn.integrable_indicator hV
  have hConv := tendsto_integral_filter_of_dominated_convergence
    majorant hMeas (hUniform.mono fun _ h => Eventually.of_forall h) hInt hLimit
  have hLimitBound : ∀ᵐ z ∂volume, ‖limit z‖ ≤ majorant z := by
    filter_upwards [hLimit] with z hz
    exact le_of_tendsto hz.norm (hUniform.mono fun _ h => h z)
  have hLimitInt : Integrable limit := hInt.mono' hMeasLimit.aestronglyMeasurable hLimitBound
  have hSliceInt : ∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable (F t) := by
    filter_upwards [hMeas,hUniform] with t ht hB
    exact hInt.mono' ht (Eventually.of_forall hB)
  refine ⟨hLimitInt, hSliceInt, hConv.congr' ?_, ?_⟩
  · filter_upwards [hE,hPos,hBound] with t htE ht hB
    have hVolume : (volume : Measure ((ℝ × ℝ) × ℝ)) (E t) = ∫⁻ z, S t z :=
      Measure.prod_apply htE
    have hToReal := integral_toReal (μ := volume) (hM t htE).aemeasurable
      (Filter.Eventually.of_forall fun z => (hPoint t ht hB z).1)
    change (∫ z, (S t z).toReal/t) = _
    rw [integral_div, hToReal, hVolume]
  · have hError : Tendsto (fun t => ∫ z, ‖F t z - limit z‖)
        (𝓝[>] (0:ℝ)) (𝓝 (∫ _ : ℝ × ℝ, (0:ℝ))) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun z => majorant z + majorant z)
      · exact hMeas.mono fun _ h => (h.sub hMeasLimit.aestronglyMeasurable).norm
      · filter_upwards [hUniform] with t ht
        filter_upwards [hLimitBound] with z hz
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
          (norm_sub_le (F t z) (limit z)).trans (add_le_add (ht z) hz)
      · exact hInt.add hInt
      · filter_upwards [hLimit] with z hz
        simpa only [sub_self, norm_zero] using (hz.sub (tendsto_const_nhds (x := limit z))).norm
    simpa only [Real.norm_eq_abs, integral_zero, F] using hError

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap
open ContactProfile ContactCurve ContactMultiplier ContactJointDirection ContactSublevelVolume
open ContactOptimizerInvariantLaw ContactSignedDensity ContactBranchDisagreementVolume

private noncomputable def contactDepthExcess (rho k : ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1^2-k^2)*anchorScaleCoefficient rho 1 +
    (z.2-k)^2*radialCoefficient rho rho 1 +
    leadingGap rho 1/z.1^3-leadingGap rho 1/k^3

private noncomputable def contactMixLimit (rho k : ℝ) (z : ℝ × ℝ) : ℝ :=
  -(z.1*(rho*(z.2-k))*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))

private theorem contact_threshold_null (rho k ε : ℝ)
    (hD : radialCoefficient rho rho 1 ≠ 0) :
    (volume : Measure (ℝ × ℝ)) {z | contactDepthExcess rho k z = ε} = 0 := by
  let g (r : ℝ) := (r^2-k^2)*anchorScaleCoefficient rho 1 +
    leadingGap rho 1/r^3-leadingGap rho 1/k^3
  have hG : Measurable g := by unfold g; fun_prop
  have hEq (z : ℝ × ℝ) : contactDepthExcess rho k z =
      g z.1 + radialCoefficient rho rho 1*(z.2-k)^2 := by
    dsimp [contactDepthExcess,g]
    ring
  simpa only [hEq] using affine_quadratic_level_null (k := k) (ε := ε) hG hD

private def branchDisagreementEvent (rho k ε : ℝ) (ref : ℝ × ℝ) (t : ℝ) :
    Set ((ℝ × ℝ) × ℝ) :=
  let gate := contactSamples (contactHessian rho (t,k)) ref (contactInfimum rho (t,k)+ε*t^2)
  let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
  let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
  (plus \ minus) ∪ (minus \ plus)

private theorem coefficient_extensions {rho k : ℝ} (hRho : rho ∈ Ioo 0 1)
    (hk : 0 < k) {x : ℝ → ℝ × ℝ}
    (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k))) {z : ℝ × ℝ} (hz : 0 < z.1) :
    Tendsto (fun t => normalizedReferenceExcess rho k (t,x t,z)) (𝓝[>] 0)
      (𝓝 (contactDepthExcess rho k z)) ∧
    Tendsto (fun t => rotatedSeparation rho k (t,x t,z)) (𝓝[>] 0)
      (𝓝 (jointSeparation rho (0,k,k))) ∧
    Tendsto (fun t => scaledRotatedMixed rho k (t,x t,z)) (𝓝[>] 0)
      (𝓝 (contactMixLimit rho k z)) := by
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hp := hT.prodMk_nhds (hx.prodMk_nhds (tendsto_const_nhds (x := z)))
  obtain ⟨hA,hAv⟩ := normalized_excess_extension (q := z.2) hRho hk.ne' hz.ne'
  obtain ⟨hD,hDv⟩ := rotated_separation_extension (q := z.2) hRho hk.ne' hz.ne'
  obtain ⟨hC,hCv⟩ := scaled_rotation_extension (q := z.2) hRho hk.ne' hz.ne'
  refine ⟨?_,?_,?_⟩
  · rw [contactDepthExcess, ← hAv]
    exact hA.tendsto.comp hp
  · rw [← hDv]
    exact hD.tendsto.comp hp
  · rw [contactMixLimit, ← hCv]
    exact hC.tendsto.comp hp

private theorem chosen_contact_reference {rho k : ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)) :
    let H (t : ℝ) := contactHessian rho (t,k)
    let Q (t : ℝ) := contactInfimum rho (t,k)
    ∃ x : ℝ → ℝ × ℝ,
      Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)) ∧
        ∀ᶠ t in 𝓝[>] (0:ℝ),
          let d := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
          (depths (t,x t),d) ∈ cappedUnitDirections ∧ H t (depths (t,x t),d) = Q t := by
  subst k
  intro H Q
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let F := 𝓝[>] (0:ℝ)
  have hPath : Tendsto (fun t : ℝ => (t,k)) F (𝓝 (0,k)) :=
    (show ContinuousAt (fun t : ℝ => (t,k)) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  obtain ⟨hRho,_,_,_,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  obtain ⟨_,_,_,_,_,hAttain,_⟩ := moving_cap_contact_multiplier hRoot
  have hExists : ∀ᶠ t in F, ∃ y ∈ cappedUnitDirections, H t y = Q t := by
    filter_upwards [hPos,hPath.eventually hAttain] with t ht h
    obtain ⟨y,hy,hQ,_⟩ := h ht
    exact ⟨y,hy,hQ⟩
  classical
  let y (t : ℝ) := if h : ∃ y ∈ cappedUnitDirections, H t y = Q t
    then h.choose else ((0,0),(0,0))
  have hY : ∀ᶠ t in F, y t ∈ cappedUnitDirections ∧ H t (y t) = Q t := by
    filter_upwards [hExists] with t ht
    simpa only [y,dite_eq_left ht] using ht.choose_spec
  let x (t : ℝ) := scaledDepth t (y t).1
  have hX : Tendsto x F (𝓝 (k,k)) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    filter_upwards [hPos,hY,hPath.eventually (moving_sublevels_localize hRoot δ hδ)]
      with t ht hy hLoc
    exact Metric.mem_ball.mp (hLoc ht _ hy.1 (hy.2.trans_lt
      (lt_add_of_pos_right _ (pow_pos ht 5))))
  refine ⟨x,hX,?_⟩
  have hTx : Tendsto (fun t => (t,x t)) F (𝓝 (0,(k,k))) :=
    (show Tendsto (fun t : ℝ => t) F (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds hX
  filter_upwards [hPos,hY,hPath.eventually (capAt_admissible hRho),
    hTx.eventually (nearby_scaled_depth_geometry (k := k) (q := k) hRho hk)] with
    t ht hy hCap hGeom
  obtain ⟨hxR,_,hxSep⟩ := hGeom
  have hDepth : depths (t,x t) = (y t).1 := scaledDepth_inverse ht.ne' (y t).1
  have hFeas : depths (t,x t) ∈ depthTriangle 1 := hDepth.symm ▸ hy.1.1
  have hProduct : capAt rho (t,k)*(1-t*k) = rho := div_mul_cancel₀ _ hCap.2.ne'
  let d := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
  obtain ⟨hd,hdVal,hdMin⟩ := reduced_moving_exact hCap.1 ht hCap.2 hRho.2
    hProduct hRoot hxR hFeas hxSep
  refine ⟨⟨hFeas,hd⟩,?_⟩
  apply le_antisymm
  · have hMin := (hdMin (y t).2 hy.1.2).1
    change H t (depths (t,x t),d) = _ at hdVal
    rw [← hdVal] at hMin
    change H t (depths (t,x t),d) ≤ H t (depths (t,x t),(y t).2) at hMin
    rw [hDepth] at hMin
    change H t (depths (t,x t),d) ≤ Q t
    rw [hDepth]
    exact hMin.trans_eq hy.2
  · exact csInf_le (hessian_bddBelow hRoot hCap.1 ht) ⟨_,⟨hFeas,hd⟩,rfl⟩

private theorem eventually_quadratic_model
    {rho k ε : ℝ} (hRho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    (hk : 0 < k) {x : ℝ → ℝ × ℝ}
    (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
      (depths (t,x t),d) ∈ cappedUnitDirections ∧
        contactHessian rho (t,k) (depths (t,x t),d) = contactInfimum rho (t,k))
    {z : ℝ × ℝ} (hz : 0 < z.1) (hord : z.1 ≤ z.2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
      Prod.mk z ⁻¹' branchDisagreementEvent rho k ε d t =
        quadraticSliceDisagreement (ε-normalizedReferenceExcess rho k (t,x t,z))
          (rotatedSeparation rho k (t,x t,z)) (scaledRotatedMixed rho k (t,x t,z)) t := by
  let F := 𝓝[>] (0:ℝ)
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have htPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hPath := ht.prodMk_nhds (tendsto_const_nhds (x := k))
  have hXgeom := (ht.prodMk_nhds hx).eventually
    (nearby_scaled_depth_geometry (k := k) (q := k) hRho hk)
  have hZgeom := (ht.prodMk_nhds (tendsto_const_nhds (x := z))).eventually
    (nearby_scaled_depth_geometry (k := k) (q := z.2) hRho hz)
  filter_upwards [htPos,hX,hXgeom,hZgeom,hPath.eventually (capAt_admissible hRho)] with
    t ht hX hxg hzg hCap
  have hZFeas : depths (t,z) ∈ depthTriangle 1 := depthTriangle_of_scaled ht hz hord hzg.2.1
  have hEq := raw_slice_matches_quadratic (ε := ε) hRho hRoot ht hCap.1 hCap.2
    hxg.1 hz hX.1.1 hZFeas hxg.2.2 hzg.2.2
  dsimp only at hEq
  rw [hX.2] at hEq
  exact hEq

private theorem infeasible_depth_slice_empty
    {rho k ε t : ℝ} {d z : ℝ × ℝ} (ht : 0 < t)
    (hz : ¬(0 < z.1 ∧ z.1 ≤ z.2)) :
    Prod.mk z ⁻¹' branchDisagreementEvent rho k ε d t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  have hNever (θ : ℝ)
      (h : (restoredDepth t z, θ) ∈ contactSamples (contactHessian rho (t,k)) d
        (contactInfimum rho (t,k)+ε*t^2)) : False := by
    have hDepth : restoredDepth t z ∈ depthTriangle 1 := h.1
    have hOrd := scaledDepth_feasible ht hDepth
    rw [scaledDepth_of_restored ht.ne'] at hOrd
    have hPos : 0 < z.1 := by
      obtain ⟨_,hStrict,_⟩ := hDepth
      change 1-t*(z.2+z.1) < 1-t*(z.2-z.1) at hStrict
      have hMul : 0 < t*z.1 := by nlinarith only [hStrict]
      exact pos_of_mul_pos_right hMul ht.le
    exact hz ⟨hPos,hOrd⟩
  rcases hb with ⟨h,_⟩ | ⟨h,_⟩
  · exact hNever _ h.2
  · exact hNever _ h.2

set_option maxHeartbeats 800000 in
private theorem eventually_bounded_model_slices {rho k : ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {x : ℝ → ℝ × ℝ}
    (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
      (depths (t,x t),d) ∈ cappedUnitDirections ∧
        contactHessian rho (t,k) (depths (t,x t),d) = contactInfimum rho (t,k)) :
    let G := jointSeparation rho (0,k,k)
    ∃ R > 0, ∃ β > 0, ∀ ε ∈ Ioo 0 β,
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        let E := branchDisagreementEvent rho k ε
          (movingJointDirection rho (capAt rho (t,k)) k (t,x t)) t
        MeasurableSet E ∧ ∀ z,
          (volume : Measure ℝ) (Prod.mk z ⁻¹' E) ≤
            (Metric.ball (k,k) R).indicator (fun _ => ENNReal.ofReal (16/G*t)) z := by
  subst k
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  intro G
  obtain ⟨hRho,_,_,_,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hG : 0 < G := by
    obtain ⟨_,_,hpos,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hpos
  obtain ⟨R₀,hR₀,hCentral⟩ := central_coefficient_window hRho hk
  obtain ⟨R₁,hR₁,hGeom⟩ := Metric.eventually_nhds_iff_ball.mp
    (nearby_scaled_depth_geometry (q := k) (k := k) hRho hk)
  let R := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ hR₁
  obtain ⟨β,hβ,hLoc⟩ := moving_sublevels_localize_proportional hRoot R hR
  refine ⟨R,hR,β,hβ,?_⟩
  intro ε hε
  let F := 𝓝[>] (0:ℝ)
  have ht := (show Tendsto (fun t : ℝ => t) F (𝓝 0) from nhdsWithin_le_nhds)
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hPath := ht.prodMk_nhds (tendsto_const_nhds (x := k))
  have hSmall := ht.abs.eventually (Iio_mem_nhds (by simpa using hR : |(0:ℝ)| < R))
  filter_upwards [hPos,hSmall,hX,hx.eventually (Metric.ball_mem_nhds (k,k) hR),
    hPath.eventually (capAt_admissible hRho),hPath.eventually hLoc] with
    t ht htR hXt hBall hCap hLoc
  let d := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
  let E := branchDisagreementEvent rho k ε d t
  have hCC : capAt rho (t,k) ∈ Icc 0 1 := ⟨hCap.1.1.le,hCap.1.2.le⟩
  obtain ⟨hMeas,hSupport⟩ := measured_scaled_gate_support ht hCC hXt.1.2 hε.2 hXt.2 (hLoc ht)
  refine ⟨hMeas,?_⟩
  intro z
  by_cases hz : z ∈ Metric.ball (k,k) R
  · rw [indicator_of_mem hz]
    have hGeomAt (z : ℝ × ℝ) (hz : z ∈ Metric.ball (k,k) R) :
        0 < z.1 ∧ t*(z.1+z.2) < 1 ∧ 0 < capSep rho (t,k,z) := by
      have hBall : (t,z) ∈ Metric.ball ((0,(k,k)) : ℝ × (ℝ × ℝ)) R₁ := by
        rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero]
        exact max_lt (htR.trans_le (min_le_right _ _))
          ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
      exact hGeom _ hBall
    obtain ⟨hxR,_,hxSep⟩ := hGeomAt (x t) hBall
    obtain ⟨hzR,hzD,hzSep⟩ := hGeomAt z hz
    by_cases hOrd : z.1 ≤ z.2
    · have hFeas := depthTriangle_of_scaled ht hzR hOrd hzD
      obtain ⟨hSep,hMix⟩ := hCentral t (htR.trans_le (min_le_left _ _))
        (x t) (Metric.ball_subset_ball (min_le_left _ _) hBall)
        z (Metric.ball_subset_ball (min_le_left _ _) hz)
      let diag := rotatedSeparation rho k (t,x t,z)
      let mix := scaledRotatedMixed rho k (t,x t,z)
      have hDiag : 0 < diag := (half_pos hG).trans hSep
      have hSlice := raw_slice_matches_quadratic (ε := ε) hRho hRoot ht hCap.1 hCap.2
        hxR hzR hXt.1.1 hFeas hxSep hzSep
      dsimp only at hSlice
      rw [hXt.2] at hSlice
      change Prod.mk z ⁻¹' E = _ at hSlice
      change (volume : Measure ℝ) (Prod.mk z ⁻¹' E) ≤ _
      rw [hSlice]
      apply (reflected_quadratic_slice_bounds hDiag ht.le).1.trans
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ ht.le
      change 8*(|mix| /diag) ≤ 16/G
      rw [← mul_div_assoc, div_le_div_iff₀ hDiag hG]
      nlinarith only [mul_lt_mul_of_pos_right hMix hG, hSep]
    · change (volume : Measure ℝ) (Prod.mk z ⁻¹' E) ≤ _
      rw [infeasible_depth_slice_empty ht (fun h => hOrd h.2), measure_empty]
      exact zero_le
  · rw [indicator_of_notMem hz]
    have hEmpty : Prod.mk z ⁻¹' E = ∅ := hSupport z hz
    change (volume : Measure ℝ) (Prod.mk z ⁻¹' E) ≤ 0
    rw [hEmpty,measure_empty]


private noncomputable def limitingSection (rho k ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  if 0 < z.1 ∧ z.1 ≤ z.2 ∧ contactDepthExcess rho k z < ε then
    4*|contactMixLimit rho k z| /(jointSeparation rho (0,k,k))
  else 0

private theorem tendsto_contact_disagreement_volume
    {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let H (t : ℝ) := contactHessian rho (t,k)
    let Q (t : ℝ) := contactInfimum rho (t,k)
    let F := 𝓝[>] (0:ℝ)
    ∃ β > 0, ∀ ε ∈ Ioo 0 β, let coefficient := ∫ z, limitingSection rho k ε z
      0 < coefficient ∧ Integrable (limitingSection rho k ε) ∧ (∀ᶠ t in F, ∃ y ∈ cappedUnitDirections, H t y = Q t) ∧
      ∀ y : ℝ → (ℝ × ℝ) × (ℝ × ℝ), (∀ᶠ t in F, y t ∈ cappedUnitDirections ∧ H t (y t) = Q t) →
        let event (t : ℝ) := branchDisagreementEvent rho k ε (y t).2 t
        (∀ᶠ t in F, Integrable (fun z => (volume (Prod.mk z ⁻¹' event t)).toReal/t)) ∧
        Tendsto (fun t => (volume (event t)).toReal/t) F (𝓝 coefficient) ∧
        Tendsto (fun t => ∫ z, |(volume (Prod.mk z ⁻¹' event t)).toReal/t - limitingSection rho k ε z|)
          F (𝓝 0) := by
  intro k H Q F
  obtain ⟨hRho,_,_,hD,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  let G := jointSeparation rho (0,k,k)
  have hG : 0 < G := by
    obtain ⟨_,_,hpos,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hpos
  obtain ⟨x,hx,hX⟩ := chosen_contact_reference hRoot (k := k) rfl
  let d (t : ℝ) := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
  obtain ⟨R,hR,α,hα,hBound⟩ := eventually_bounded_model_slices hRoot (k := k) rfl hx hX
  obtain ⟨γ,hγ,hPrior⟩ := moving_cap_contact_branch_disagreement_volume hRoot
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hPath : Tendsto (fun t : ℝ => (t,k)) F (𝓝 (0,k)) :=
    (show ContinuousAt (fun t : ℝ => (t,k)) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨min α γ,lt_min hα hγ,?_⟩
  intro ε hε L
  have hεα : ε ∈ Ioo 0 α := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hεγ : ε ∈ Ioo 0 γ := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  let E (t : ℝ) := branchDisagreementEvent rho k ε (d t) t
  have hMeasSection : Measurable (limitingSection rho k ε) := by
    have hDepthExcess : Measurable (contactDepthExcess rho k) := by
      unfold contactDepthExcess
      fun_prop
    unfold limitingSection
    exact Measurable.ite
      ((measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_snd).inter
          (measurableSet_lt hDepthExcess measurable_const)))
      (by unfold contactMixLimit; fun_prop) measurable_const
  have hLimits : Integrable (limitingSection rho k ε) ∧
      (∀ᶠ t in F, Integrable (fun z => (volume (Prod.mk z ⁻¹' E t)).toReal/t)) ∧
      Tendsto (fun t => (volume (E t)).toReal/t) F (𝓝 L) ∧
      Tendsto (fun t => ∫ z, |(volume (Prod.mk z ⁻¹' E t)).toReal/t - limitingSection rho k ε z|)
        F (𝓝 0) := by
    have hB := hBound ε hεα
    apply tendsto_scaled_volume_of_slices (div_nonneg (by norm_num : (0:ℝ) ≤ 16) hG.le)
      Metric.isOpen_ball.measurableSet measure_ball_lt_top (hB.mono fun _ h => h.1)
      (hB.mono fun _ h => h.2) hMeasSection
    have hAE : ∀ᵐ z : ℝ × ℝ ∂volume, contactDepthExcess rho k z ≠ ε := by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using contact_threshold_null rho k ε hD.ne'
    filter_upwards [hAE] with z hneq
    by_cases hDepth : 0 < z.1 ∧ z.1 ≤ z.2
    · obtain ⟨ha,hd,hc⟩ := coefficient_extensions hRho hk hx hDepth.1
      have hA := (tendsto_const_nhds (x := ε)).sub ha
      have hA0 : ε-contactDepthExcess rho k z ≠ 0 := sub_ne_zero.mpr hneq.symm
      have hSlice := tendsto_disagreement_slice hA hd hc hA0 hG
      have hTarget : (if 0 < ε-contactDepthExcess rho k z then 4*|contactMixLimit rho k z| /G else 0) =
          limitingSection rho k ε z := by
        simp only [limitingSection,hDepth.1,hDepth.2,true_and,sub_pos,G]
      rw [hTarget] at hSlice
      apply hSlice.congr'
      filter_upwards [eventually_quadratic_model (ε := ε) hRho hRoot hk hx hX hDepth.1 hDepth.2]
        with t h
      change (volume (_ : Set ℝ)).toReal/t = (volume (Prod.mk z ⁻¹' E t)).toReal/t
      rw [show Prod.mk z ⁻¹' E t = _ from h]
    · have hTarg : limitingSection rho k ε z = 0 := by
        simp only [limitingSection]
        rw [ite_eq_right (fun h => hDepth ⟨h.1,h.2.1⟩)]
      rw [hTarg]
      apply tendsto_const_nhds.congr'
      filter_upwards [hPos] with t ht
      rw [show Prod.mk z ⁻¹' E t = ∅ from infeasible_depth_slice_empty ht hDepth, measure_empty]
      simp
  obtain ⟨c,hc,C,hC,hPrev⟩ := hPrior ε hεγ
  have hLo : ∀ᶠ t in F, c ≤ (volume (E t)).toReal/t := by
    filter_upwards [hPos,hX,hPrev] with t ht hX hP
    have hBound := hP.2 (depths (t,x t),d t) hX.1 hX.2
    change ENNReal.ofReal (c*t) ≤ volume (E t) ∧ volume (E t) ≤ ENNReal.ofReal (C*t) at hBound
    apply (le_div_iff₀ ht).2
    have hVal := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound.2) hBound.1
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hc.le ht.le)] using hVal
  obtain ⟨hDensityInt,hSliceInt,hVolumeLimit,hErrorLimit⟩ := hLimits
  refine ⟨hc.trans_le (ge_of_tendsto hVolumeLimit hLo), hDensityInt, hX.mono ?_, ?_⟩
  · intro t ht
    exact ⟨_,ht.1,ht.2⟩
  · intro y hy
    have hEvents : E =ᶠ[F] fun t => branchDisagreementEvent rho k ε (y t).2 t := by
      filter_upwards [hPos,hX,hy,hPath.eventually (moving_cap_contact_observation_independent hRoot)]
        with t ht hx hy hAxes
      obtain ⟨_,hAxis,_⟩ := hAxes ht (depths (t,x t),d t) hx.1 hx.2 (y t) hy.1 hy.2
      rcases hAxis with h | h
      · rw [h]
      · rw [h]
        have hGate := contactSamples_neg (normalizeCost 1 0 (t^5) (capAt rho (t,k)))
          (d t) (Q t+ε*t^2)
        change contactSamples (H t) (-d t) (Q t+ε*t^2) =
          contactSamples (H t) (d t) (Q t+ε*t^2) at hGate
        unfold E branchDisagreementEvent
        dsimp only
        change _ = _
        rw [hGate]
    refine ⟨?_, hVolumeLimit.congr' (hEvents.mono fun _ h => by rw [h]),
      hErrorLimit.congr' (hEvents.mono fun _ h => by rw [h])⟩
    filter_upwards [hSliceInt,hEvents] with t ht he
    simpa only [he] using ht


/-- At fixed positive scaled excess, the two-branch disagreement volume has an
explicit, strictly positive linear coefficient shared by all attaining directions. -/
theorem moving_cap_contact_branch_disagreement_coefficient :
    let read (input : (ℝ × ℝ) × ℝ) := angleDirection input.1 input.2
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let H (t : ℝ) := contactHessian rho (t,k)
    let Q (t : ℝ) := contactInfimum rho (t,k)
    let F := 𝓝[>] (0:ℝ)
    let G := jointSeparation rho (0,k,k)
    let A (z : ℝ × ℝ) := (z.1^2-k^2)*anchorScaleCoefficient rho 1 +
      (z.2-k)^2*radialCoefficient rho rho 1 +
      leadingGap rho 1/z.1^3-leadingGap rho 1/k^3
    let C (z : ℝ × ℝ) :=
      -(z.1*(rho*(z.2-k))*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
    ∃ β > 0, ∀ ε ∈ Ioo 0 β,
      let density (z : ℝ × ℝ) := if 0 < z.1 ∧ z.1 ≤ z.2 ∧ A z < ε then 4*|C z| /G else 0
      let coefficient := ∫ z, density z
      0 < coefficient ∧ Integrable density ∧
        (∀ᶠ t in F, ∃ y ∈ cappedUnitDirections, H t y = Q t) ∧
        ∀ y : ℝ → (ℝ × ℝ) × (ℝ × ℝ), (∀ᶠ t in F, y t ∈ cappedUnitDirections ∧ H t (y t) = Q t) →
          let event (t : ℝ) :=
            let gate : Set ((ℝ × ℝ) × ℝ) :=
              {z | z.1 ∈ depthTriangle 1 ∧ H t (z.1,read ((y t).2,z.2)) < Q t+ε*t^2}
            let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
            let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
            (plus \ minus) ∪ (minus \ plus)
          (∀ᶠ t in F, Integrable
            (fun z => ((volume : Measure ℝ) (Prod.mk z ⁻¹' event t)).toReal/t)) ∧
          Tendsto (fun t => ((volume : Measure ((ℝ × ℝ) × ℝ)) (event t)).toReal/t)
            F (𝓝 coefficient) ∧
          Tendsto (fun t => ∫ z, |((volume : Measure ℝ) (Prod.mk z ⁻¹' event t)).toReal/t - density z|)
            F (𝓝 0) := by
  intro read rho hRoot
  exact tendsto_contact_disagreement_volume hRoot

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient
