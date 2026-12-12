/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapWeakGap/Profile
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scalar profiles for the inverse-cube penalty and rescaled curvature. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial PureAnchorCurvatureLimit WeightedCappedLimit

private theorem exists_mem_lt_csInf_add {X : Type*} {S : Set X}
    (hS : S.Nonempty) {f : X → ℝ} (_hf : BddBelow (f '' S)) {e : ℝ} (he : 0 < e) :
    ∃ x ∈ S, f x < sInf (f '' S) + e := by
  have hlt : sInf (f '' S) < sInf (f '' S)+e := lt_add_of_pos_right _ he
  obtain ⟨v, hv, h⟩ := exists_lt_of_csInf_lt (hS.image f) hlt
  obtain ⟨x,hx,rfl⟩ := hv
  exact ⟨x,hx,h⟩

private theorem scaled_infimum_of_recovery_and_local_lower {X : Type*} {S : Set X} (hS : S.Nonempty)
    (F : ℝ → X → ℝ) (q L : ℝ) (n : ℕ)
    (hBdd : ∀ᶠ t in 𝓝[>] (0 : ℝ), BddBelow (F t '' S))
    (hInf : Tendsto (fun t => sInf (F t '' S)) (𝓝[>] 0) (𝓝 q))
    (hUpper : ∀ a > L, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x ∈ S, (F t x-q)/t^n < a)
    (hLower : ∀ path : ℝ → X,
      (∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ S) →
      Tendsto (fun t => F t (path t)) (𝓝[>] 0) (𝓝 q) →
      ∀ a < L, ∀ᶠ t in 𝓝[>] (0 : ℝ), a < (F t (path t)-q)/t^n) :
    Tendsto (fun t => (sInf (F t '' S)-q)/t^n) (𝓝[>] 0) (𝓝 L) := by
  classical
  have hT : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  obtain ⟨x0,hx0⟩ := hS
  let p : ℝ → X := fun t => if h : 0 < t ∧ BddBelow (F t '' S) then
    Classical.choose (exists_mem_lt_csInf_add ⟨x0,hx0⟩ h.2 (pow_pos h.1 (n+1)))
    else x0
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t ∈ S ∧
      F t (p t) < sInf (F t '' S)+t^(n+1) := by
    filter_upwards [hT,hBdd] with t ht hb
    rw [show p t = Classical.choose (exists_mem_lt_csInf_add ⟨x0,hx0⟩ hb (pow_pos ht (n+1))) by
      simp [p, ht, hb]]
    exact Classical.choose_spec (exists_mem_lt_csInf_add ⟨x0,hx0⟩ hb (pow_pos ht (n+1)))
  have hSmall : Tendsto (fun t : ℝ => t^(n+1)) (𝓝[>] 0) (𝓝 0) := by
    have hCont : Continuous (fun t : ℝ => t^(n+1)) := by fun_prop
    simpa using (hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t^(n+1)) (𝓝[>] 0) (𝓝 ((0 : ℝ)^(n+1))))
  have hUpper0 : Tendsto (fun t => sInf (F t '' S)+t^(n+1)) (𝓝[>] 0) (𝓝 q) := by
    simpa using hInf.add hSmall
  have hPath : Tendsto (fun t => F t (p t)) (𝓝[>] 0) (𝓝 q) := by
    refine hInf.squeeze' hUpper0 ?_ (hp.mono fun _ h => h.2.le)
    filter_upwards [hBdd,hp] with t hb h
    exact csInf_le hb ⟨p t,h.1,rfl⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b,hab,hbL⟩ := exists_between ha
    have hB := hLower p (hp.mono fun _ h => h.1) hPath b hbL
    have hTzero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hGap := hTzero.eventually (Iio_mem_nhds (sub_pos.mpr hab))
    filter_upwards [hB,hp,hT,hGap] with t hb h ht hg
    have ht' : 0 < t^n := pow_pos ht _
    have hb' := (lt_div_iff₀ ht').1 hb
    have hGoal : a*t^n < sInf (F t '' S)-q := by
      have hh : t*t^n < (b-a)*t^n := mul_lt_mul_of_pos_right hg ht'
      rw [pow_succ, mul_comm] at h
      nlinarith only [hb',h.2,hh]
    exact (lt_div_iff₀ ht').2 hGoal
  · intro a ha
    filter_upwards [hUpper a ha,hBdd,hT] with t h hb ht
    obtain ⟨x,hx,hVal⟩ := h
    exact (div_le_div_of_nonneg_right
      (sub_le_sub_right (csInf_le hb ⟨x,hx,rfl⟩) _) (pow_nonneg ht.le _)).trans_lt hVal


private theorem two_term_model_scaled_infimum {X : Type*} {S : Set X} (hS : S.Nonempty)
    (F : ℝ → X → ℝ) (gap : X → ℝ) (q L a b : ℝ) (n : ℕ) (hL : 0 < L)
    (hModel : ∀ x > 0, L ≤ a*x^n+b/x^3)
    (hBdd : ∀ᶠ t in 𝓝[>] (0 : ℝ), BddBelow (F t '' S))
    (hInf : Tendsto (fun t => sInf (F t '' S)) (𝓝[>] 0) (𝓝 q))
    (trial : ℝ → X) (hTrial : ∀ᶠ t in 𝓝[>] (0 : ℝ), trial t ∈ S)
    (hUp : Tendsto (fun t => (F t (trial t)-q)/t^n) (𝓝[>] 0) (𝓝 L))
    (hLower : ∀ path : ℝ → X,
      (∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ S) →
      Tendsto (fun t => F t (path t)) (𝓝[>] 0) (𝓝 q) →
      ∀ η > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < gap (path t) ∧
        (1-η)*(a*(gap (path t))^n+b*t^(n+3)/(gap (path t))^3) ≤ F t (path t)-q) :
    Tendsto (fun t => (sInf (F t '' S)-q)/t^n) (𝓝[>] 0) (𝓝 L) := by
  apply scaled_infimum_of_recovery_and_local_lower hS F q L n hBdd hInf
  · intro d hd
    filter_upwards [hTrial,hUp.eventually (Iio_mem_nhds hd)] with t ht hUpper
    exact ⟨trial t,ht,hUpper⟩
  · intro path hp hP d hd
    let η : ℝ := min (1/2) ((L-d)/(2*L))
    have hη : 0 < η := lt_min (by norm_num) (div_pos (sub_pos.mpr hd) (by positivity))
    have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hηd : d < (1-η)*L := by
      have hBound := (le_div_iff₀ (show 0 < 2*L by positivity)).1 (min_le_right (1/2) ((L-d)/(2*L)))
      change η*(2*L) ≤ L-d at hBound
      nlinarith only [hd,hBound]
    have hT : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
    filter_upwards [hT,hLower path hp hP η hη] with t ht h
    let g := gap (path t)
    have hTn : 0 < t^n := pow_pos ht _
    have hAt := hModel (g/t) (div_pos h.1 ht)
    have hScaled : (a*(g/t)^n+b/(g/t)^3)*t^n = a*g^n+b*t^(n+3)/g^3 := by
      rw [pow_add,div_pow,div_pow]
      field_simp [ht.ne',h.1.ne']
    have hAt' : (1-η)*L ≤ (1-η)*(a*(g/t)^n+b/(g/t)^3) :=
      mul_le_mul_of_nonneg_left hAt (sub_nonneg.mpr hη1)
    apply (lt_div_iff₀ hTn).2
    have hGoal : (1-η)*(a*(g/t)^n+b/(g/t)^3)*t^n ≤ F t (path t)-q := by
      rw [mul_assoc,hScaled]
      exact h.2
    exact (mul_lt_mul_of_pos_right (hηd.trans_le hAt') hTn).trans_le hGoal


private theorem combine_regularized_lower {ι : Type*} {l : Filter ι} {n : ℕ} {a b q : ℝ}
    {anchor gapPenalty gap scale : ι → ℝ} (hb : 0 < b)
    (hg : ∀ᶠ i in l, 0 < gap i) (hScale : ∀ᶠ i in l, 0 ≤ scale i)
    (hAnchor : ∀ η > 0, ∀ᶠ i in l, q+(1-η)*a*(gap i)^n ≤ anchor i)
    (hPenalty : Tendsto (fun i => (gap i)^3*gapPenalty i) l (𝓝 b)) :
    ∀ η > 0, ∀ᶠ i in l, 0 < gap i ∧
      (1-η)*(a*(gap i)^n+b*(scale i)^(n+3)/(gap i)^3) ≤
        anchor i + (scale i)^(n+3)*gapPenalty i-q := by
  intro η hη
  have hηb : (1-η)*b < b := by linarith only [mul_pos hη hb]
  filter_upwards [hg,hScale,hAnchor η hη,hPenalty.eventually (Ioi_mem_nhds hηb)] with i hi hs ha hp
  refine ⟨hi,?_⟩
  have hp' : ((1-η)*b)/(gap i)^3 ≤ gapPenalty i :=
    (div_le_iff₀ (pow_pos hi _)).2 (by simpa only [mul_comm] using hp.le)
  have hscaled := mul_le_mul_of_nonneg_left hp' (pow_nonneg hs (n+3))
  have hEq : (scale i)^(n+3)*((1-η)*b/(gap i)^3) =
      (1-η)*(b*(scale i)^(n+3)/(gap i)^3) := by ring
  rw [hEq] at hscaled
  linarith only [ha,hscaled]


private theorem combine_regularized_trial {l : Filter ℝ} {n : ℕ} {q A B k : ℝ}
    {anchor penalty : ℝ → ℝ} (hk : 0 < k) (ht : ∀ᶠ t in l, 0 < t)
    (hAnchor : Tendsto (fun t => (anchor t-q)/t^n) l (𝓝 A))
    (hPenalty : Tendsto (fun t => (k*t)^3*penalty t) l (𝓝 B)) :
    Tendsto (fun t => (anchor t+t^(n+3)*penalty t-q)/t^n) l (𝓝 (A+B/k^3)) := by
  refine (hAnchor.add (hPenalty.div_const (k^3))).congr' ?_
  filter_upwards [ht] with t ht'
  have hDen : t^n ≠ 0 := pow_ne_zero _ ht'.ne'
  rw [pow_add,mul_pow]
  field_simp [hDen,hk.ne']
  ring

private theorem linear_balance_unit {t : ℝ} (ht : 0 < t) :
    4 ≤ 3*t+1/t^3 ∧ (3*t+1/t^3 = 4 ↔ t = 1) := by
  have hpow : 0 < t^3 := pow_pos ht _
  have hFactor : (3*t+1/t^3-4)*t^3 = (t-1)^2*(3*t^2+2*t+1) := by
    field_simp [ht.ne']
    ring
  have hpos : 0 < 3*t^2+2*t+1 := by positivity
  constructor
  · have h := mul_nonneg (sq_nonneg (t-1)) hpos.le
    rw [← hFactor] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h hpow)
  · constructor
    · intro h
      rw [h,sub_self,zero_mul, eq_comm, mul_eq_zero] at hFactor
      by_contra hNe
      exact (pow_ne_zero 2 (sub_ne_zero.mpr hNe)) (hFactor.resolve_right hpos.ne')
    · rintro rfl
      norm_num

private theorem quadratic_balance_unit {t : ℝ} (ht : 0 < t) :
    5 ≤ 3*t^2+2/t^3 ∧ (3*t^2+2/t^3 = 5 ↔ t = 1) := by
  have hpow : 0 < t^3 := pow_pos ht _
  have hFactor : (3*t^2+2/t^3-5)*t^3 = (t-1)^2*(3*t^3+6*t^2+4*t+2) := by
    field_simp [ht.ne']
    ring
  have hpos : 0 < 3*t^3+6*t^2+4*t+2 := by positivity
  constructor
  · have h := mul_nonneg (sq_nonneg (t-1)) hpos.le
    rw [← hFactor] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h hpow)
  · constructor
    · intro h
      rw [h,sub_self,zero_mul, eq_comm, mul_eq_zero] at hFactor
      by_contra hNe
      exact (pow_ne_zero 2 (sub_ne_zero.mpr hNe)) (hFactor.resolve_right hpos.ne')
    · rintro rfl
      norm_num

private theorem linear_profile_minimum {a b k : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hBalance : 3*b=a*k^4) :
    ∀ t > 0, (4/3)*a*k ≤ a*t+b/t^3 ∧
      ((4/3)*a*k = a*t+b/t^3 ↔ t=k) := by
  intro t ht
  obtain ⟨hMin,hEq⟩ := linear_balance_unit (div_pos ht hk)
  have hProfile : a*t+b/t^3 = a*k/3*(3*(t/k)+1/(t/k)^3) := by
    field_simp [hk.ne',ht.ne']
    linear_combination hBalance
  have hScalar : 0 < a*k/3 := by positivity
  have hValue : (4/3)*a*k = a*k/3*4 := by ring
  rw [hProfile,hValue]
  exact ⟨mul_le_mul_of_nonneg_left hMin hScalar.le,
    by rw [mul_right_inj' hScalar.ne', eq_comm, hEq, div_eq_one_iff_eq hk.ne']⟩

private theorem quadratic_profile_minimum {a b k : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hBalance : 3*b=2*a*k^5) :
    ∀ t > 0, (5/3)*a*k^2 ≤ a*t^2+b/t^3 ∧
      ((5/3)*a*k^2 = a*t^2+b/t^3 ↔ t=k) := by
  intro t ht
  obtain ⟨hMin,hEq⟩ := quadratic_balance_unit (div_pos ht hk)
  have hProfile : a*t^2+b/t^3 = a*k^2/3*(3*(t/k)^2+2/(t/k)^3) := by
    field_simp [hk.ne',ht.ne']
    linear_combination hBalance
  have hScalar : 0 < a*k^2/3 := by positivity
  have hValue : (5/3)*a*k^2 = a*k^2/3*5 := by ring
  rw [hProfile,hValue]
  exact ⟨mul_le_mul_of_nonneg_left hMin hScalar.le,
    by rw [mul_right_inj' hScalar.ne', eq_comm, hEq, div_eq_one_iff_eq hk.ne']⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
