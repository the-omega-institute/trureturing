/- GID: D5/S3/Analytic/Asymptotics/SpectralFourPointContrast
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/SpectralFourPointContrast
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four equally spaced samples distinguish bounded spectral and exponential losses. -/

import D5.S3.Analytic.Asymptotics.SpectralProbabilityMinimax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Four-point contrast for bounded spectral loss

On every equally spaced four-point window in [0, π], an explicit contrast
combining the first three forward differences has opposite signs for finite
bounded cosine loss and increasing exponential loss. The probability case
follows at half the phase times by the autocorrelation identity.
-/

open Set
open scoped BigOperators

namespace SpectralFourPointContrast

private def contrast (u d κ ε : ℝ) (f : ℝ → ℝ) :=
  (f (u+3*d) - 3*f (u+2*d) + 3*f (u+d) - f u) -
    κ*(f (u+2*d) - 2*f (u+d) + f u) + ε*(f (u+d) - f u)

private theorem cosine_contrast_eq (u d κ ε β : ℝ) :
    contrast u d κ ε (fun x => 1 - Real.cos (β*x)) =
      4*Real.sin (β*d/2)^2 *
        (-(2*Real.sin (β*d/2)*Real.sin (β*(u+3*d/2))) -
          κ*Real.cos (β*(u+d))) +
      ε*(2*Real.sin (β*d/2)*Real.sin (β*(u+d/2))) := by
  let F := fun x : ℝ => 1 - Real.cos (β*x)
  let h := Real.sin (β*d/2)
  have first (x : ℝ) : F (x+d) - F x = 2*h*Real.sin (β*(x+d/2)) := by
    dsimp only [F,h]
    rw [show 1 - Real.cos (β*(x+d)) - (1 - Real.cos (β*x)) =
      Real.cos (β*x) - Real.cos (β*(x+d)) by ring, Real.cos_sub_cos]
    rw [show (β*x + β*(x+d))/2 = β*(x+d/2) by ring,
      show (β*x - β*(x+d))/2 = -(β*d/2) by ring, Real.sin_neg]
    ring
  have second (x : ℝ) : F (x+2*d) - 2*F (x+d) + F x =
      4*h^2*Real.cos (β*(x+d)) := by
    calc
      _ = (F ((x+d)+d) - F (x+d)) - (F (x+d) - F x) := by
        rw [show x+d+d=x+2*d by ring]
        ring
      _ = _ := by
        rw [first, first, ← mul_sub, Real.sin_sub_sin]
        rw [show (β*(x+d+d/2)-β*(x+d/2))/2=β*d/2 by ring,
          show (β*(x+d+d/2)+β*(x+d/2))/2=β*(x+d) by ring]
        dsimp only [h]
        ring
  have third : F (u+3*d)-3*F (u+2*d)+3*F (u+d)-F u =
      -(8*h^3*Real.sin (β*(u+3*d/2))) := by
    calc
      _ = (F ((u+d)+2*d) - 2*F ((u+d)+d) + F (u+d)) -
        (F (u+2*d) - 2*F (u+d) + F u) := by
          rw [show u+d+2*d=u+3*d by ring, show u+d+d=u+2*d by ring]
          ring
      _ = _ := by
        rw [second, second, ← mul_sub, Real.cos_sub_cos]
        rw [show (β*(u+d+d)+β*(u+d))/2=β*(u+3*d/2) by ring,
          show (β*(u+d+d)-β*(u+d))/2=β*d/2 by ring]
        dsimp only [h]
        ring
  have hsum : contrast u d κ ε F =
      (F (u+3*d)-3*F (u+2*d)+3*F (u+d)-F u) -
        κ*(F (u+2*d)-2*F (u+d)+F u) + ε*(F (u+d)-F u) := rfl
  change contrast u d κ ε F = _
  rw [hsum, third, second, first]
  dsimp only [h]
  ring

private theorem sine_min_of_between {a b x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hax : a ≤ x) (hxb : x ≤ b) :
    min (Real.sin a) (Real.sin b) ≤ Real.sin x := by
  by_cases hab : a = b
  · have hax' : a = x := le_antisymm hax (hxb.trans_eq hab.symm)
    rw [← hax', ← hab, min_self]
  have hab' : a < b := lt_of_le_of_ne (hax.trans hxb) hab
  let r := (x-a)/(b-a)
  have hden : 0 < b-a := sub_pos.mpr hab'
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hax) hden.le
  have hr1 : r ≤ 1 := (div_le_one hden).2 (by linarith)
  have hr : r*(b-a)=x-a := div_mul_cancel₀ _ hden.ne'
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show a ∈ Icc 0 Real.pi from ⟨ha, (hax.trans hxb).trans hb⟩)
    (show b ∈ Icc 0 Real.pi from ⟨ha.trans (hax.trans hxb),hb⟩)
    (sub_nonneg.mpr hr1) hr0 (show (1-r)+r=1 by ring)
  simp only [smul_eq_mul] at h
  rw [show (1-r)*a+r*b=x by linarith] at h
  have h0 := mul_le_mul_of_nonneg_left (min_le_left (Real.sin a) (Real.sin b))
    (sub_nonneg.mpr hr1)
  have h1 := mul_le_mul_of_nonneg_left (min_le_right (Real.sin a) (Real.sin b)) hr0
  linarith

private theorem pointwise_negative (u d β : ℝ) (hu : 0 ≤ u) (hd : 0 < d)
    (hwin : u+3*d ≤ Real.pi) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let m := 2*Real.sin (d/8) *
      min (Real.sin ((u+3*d/2)/4)) (Real.sin (u+3*d/2))
    let κ := m/2
    let C := Real.pi*(u+d/2)/(2*d)
    let ε := κ/(4*C)
    contrast u d κ ε (fun x => 1 - Real.cos (β*x)) < 0 := by
  let M := u+3*d/2
  let m := 2*Real.sin (d/8) * min (Real.sin (M/4)) (Real.sin M)
  let κ := m/2
  let C := Real.pi*(u+d/2)/(2*d)
  let ε := κ/(4*C)
  change contrast u d κ ε (fun x => 1 - Real.cos (β*x)) < 0
  have hM0 : 0 < M := by dsimp [M]; linarith
  have hMπ : M < Real.pi := by dsimp [M]; linarith
  have hs0 : 0 < Real.sin (d/8) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hmin0 : 0 < min (Real.sin (M/4)) (Real.sin M) :=
    lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
      (Real.sin_pos_of_pos_of_lt_pi hM0 hMπ)
  have hm0 : 0 < m := mul_pos (mul_pos two_pos hs0) hmin0
  have hκ0 : 0 < κ := half_pos hm0
  have hC0 : 0 < C := div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity)
  have hε0 : 0 < ε := div_pos hκ0 (by positivity)
  have hεC : ε*C=κ/4 := by
    dsimp only [ε]
    field_simp [hC0.ne']
  let S := Real.sin (β*d/2)
  have hS0 : 0 < S := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    have h := mul_le_of_le_one_left hd.le hβ1
    linarith
  have hβM0 : 0 ≤ β*M := mul_nonneg hβ0.le hM0.le
  have hβMπ : β*M ≤ Real.pi := (mul_le_of_le_one_left hM0.le hβ1).trans hMπ.le
  have hsinM := Real.sin_nonneg_of_nonneg_of_le_pi hβM0 hβMπ
  have hbound : -(2*S*Real.sin (β*M)) - κ*Real.cos (β*(u+d)) ≤ -(κ/2) := by
    by_cases hsmall : β ≤ 1/4
    · have harg : β*(u+d) ≤ Real.pi/3 := by
        have h := mul_le_mul_of_nonneg_right hsmall (by linarith : 0 ≤ u+d)
        linarith [Real.pi_pos]
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
        (mul_nonneg hβ0.le (by linarith : 0 ≤ u+d)) (by linarith [Real.pi_pos]) harg
      rw [Real.cos_pi_div_three] at hcos
      have h1 := mul_le_mul_of_nonneg_left hcos hκ0.le
      have h2 := mul_nonneg (mul_nonneg (show 0 ≤ (2 : ℝ) by norm_num) hS0.le) hsinM
      linarith
    · have hb : (1 : ℝ)/4 ≤ β := (lt_of_not_ge hsmall).le
      have hS : Real.sin (d/8) ≤ S := by
        apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        · linarith [mul_le_of_le_one_left hd.le hβ1]
        · have h := mul_le_mul_of_nonneg_right hb hd.le
          linarith
      have hM : min (Real.sin (M/4)) (Real.sin M) ≤ Real.sin (β*M) := by
        apply sine_min_of_between (by linarith) hMπ.le
        · have h := mul_le_mul_of_nonneg_right hb hM0.le
          linarith
        · exact mul_le_of_le_one_left hM0.le hβ1
      have hprod : m ≤ 2*S*Real.sin (β*M) := by
        calc
          m ≤ (2*S)*min (Real.sin (M/4)) (Real.sin M) :=
            mul_le_mul_of_nonneg_right (by linarith) hmin0.le
          _ ≤ 2*S*Real.sin (β*M) := mul_le_mul_of_nonneg_left hM (by positivity)
      have hcos := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (β*(u+d))) hκ0.le
      have hk : m = 2*κ := by dsimp [κ]; ring
      linarith
  have hJ : 2/Real.pi*(β*d/2) ≤ S := by
    apply Real.mul_le_sin (by positivity)
    linarith [mul_le_of_le_one_left hd.le hβ1]
  have hsc : β*(u+d/2) ≤ 2*S*C := by
    calc
      _ = 2*(2/Real.pi*(β*d/2))*C := by
        dsimp only [C]
        field_simp [Real.pi_ne_zero, hd.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hC0.le
  have hsinU : Real.sin (β*(u+d/2)) ≤ 2*S*C :=
    (Real.sin_le (mul_nonneg hβ0.le (by linarith))).trans hsc
  rw [cosine_contrast_eq]
  change 4*S^2 * (-(2*S*Real.sin (β*M))-κ*Real.cos (β*(u+d))) +
    ε*(2*S*Real.sin (β*(u+d/2))) < 0
  calc
    _ ≤ 4*S^2*(-(κ/2)) + ε*(2*S*(2*S*C)) :=
      add_le_add (mul_le_mul_of_nonneg_left hbound (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsinU (by positivity)) hε0.le)
    _ = -(S^2*κ) := by
      calc
        _ = 4*S^2*(-(κ/2)) + 4*S^2*(ε*C) := by ring
        _ = _ := by rw [hεC]; ring
    _ < 0 := neg_neg_of_pos (mul_pos (sq_pos_of_pos hS0) hκ0)

private theorem contrast_sum {ι : Type*} [Fintype ι] (u d κ ε : ℝ)
    (w : ι → ℝ) (F : ι → ℝ → ℝ) :
    contrast u d κ ε (fun x => ∑ i, w i * F i x) =
      ∑ i, w i * contrast u d κ ε (F i) := by
  simp only [contrast, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem affine_contrast (u d κ ε b g : ℝ) (f : ℝ → ℝ) :
    contrast u d κ ε (fun x => b + g*f x) = g*contrast u d κ ε f := by
  dsimp only [contrast]
  ring

private theorem exponential_contrast (u d κ ε a b g : ℝ) :
    contrast u d κ ε (fun x => b+g*(1-Real.exp (-a*(x-u)))) =
      let h := 1-Real.exp (-a*d)
      g*h*(h^2+κ*h+ε) := by
  rw [affine_contrast]
  dsimp only [contrast]
  rw [show -a*(u+3*d-u)=(-a*d+-a*d)+-a*d by ring, Real.exp_add, Real.exp_add,
      show -a*(u+2*d-u)=-a*d+-a*d by ring, Real.exp_add,
      show -a*(u+d-u)=-a*d by ring]
  simp only [sub_self, mul_zero, Real.exp_zero]
  ring

private theorem finite_cosine_nonpos {ι : Type*} [Fintype ι]
    (u d κ ε b g : ℝ) (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, |v i| ≤ 1) (hg : 0 ≤ g)
    (hpoint : ∀ β : ℝ, |β| ≤ 1 → contrast u d κ ε (fun x => 1 - Real.cos (x * β)) ≤ 0) :
    contrast u d κ ε (fun x => b + g * (∑ i, w i * (1 - Real.cos (x * v i)))) ≤ 0 := by
  rw [affine_contrast u d κ ε b g, contrast_sum u d κ ε w (fun i x => 1 - Real.cos (x * v i))]
  apply mul_nonpos_of_nonneg_of_nonpos hg
  apply Finset.sum_nonpos
  intro i _
  exact mul_nonpos_of_nonneg_of_nonpos (hw i) (hpoint _ (hv i))

private theorem finite_probability_nonpos {ι : Type*} [Fintype ι]
    (u d κ ε b g : ℝ) (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hv : ∀ i, |v i| ≤ 1) (hg : 0 ≤ g)
    (hpoint : ∀ β : ℝ, |β| ≤ 1 → contrast u d κ ε (fun x => 1 - Real.cos (x * β)) ≤ 0) :
    contrast u d κ ε (fun x => b + g *
      (1 - ((∑ i, w i * Real.cos ((x / 2) * v i)) ^ 2 +
        (∑ i, w i * Real.sin ((x / 2) * v i)) ^ 2))) ≤ 0 := by
  let P := fun y : ℝ => 1 - ((∑ i, w i * Real.cos (y * v i)) ^ 2 +
    (∑ i, w i * Real.sin (y * v i)) ^ 2)
  let W := fun p : ι × ι => w p.1 * w p.2
  let V := fun p : ι × ι => (v p.1 - v p.2) / 2
  have hW (p : ι × ι) : 0 ≤ W p := mul_nonneg (hw p.1) (hw p.2)
  have hV (p : ι × ι) : |V p| ≤ 1 := by
    have h1 := abs_le.mp (hv p.1)
    have h2 := abs_le.mp (hv p.2)
    apply abs_le.mpr
    constructor <;> dsimp only [V] <;> linarith
  have hpair := (SpectralProbabilityMinimax.spectral_probability_minimax w v hw hw1 hv).1
  have hid (y : ℝ) : P y = ∑ i, ∑ j, w i * w j * (1 - Real.cos (y * (v i - v j))) :=
    hpair y
  have hrep (x : ℝ) : P (x / 2) = ∑ p, W p * (1 - Real.cos (x * V p)) := by
    rw [hid, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [W,V]
    rw [show (x / 2) * (v i - v j) = x * ((v i - v j) / 2) by ring]
  change contrast u d κ ε (fun x => b + g * P (x / 2)) ≤ 0
  simp_rw [hrep]
  exact finite_cosine_nonpos u d κ ε b g W V hW hV hg hpoint

/-- A four-point contrast is nonpositive on finite bounded cosine losses,
strictly negative on each nonzero frequency, and strictly positive on
positive-rate exponential losses. It applies to survival probabilities
at half the phase times by autocorrelation. Fixed affine offsets cancel. -/
theorem spectral_four_point_contrast (u d : ℝ)
    (hu : 0 ≤ u) (hd : 0 < d) (hwin : u+3*d ≤ Real.pi) :
    let m := 2*Real.sin (d/8) *
      min (Real.sin ((u+3*d/2)/4)) (Real.sin (u+3*d/2))
    let κ := m/2
    let C := Real.pi*(u+d/2)/(2*d)
    let ε := κ/(4*C)
    let T := fun f : ℝ → ℝ =>
      (f (u+3*d) - 3*f (u+2*d) + 3*f (u+d) - f u) -
        κ*(f (u+2*d) - 2*f (u+d) + f u) + ε*(f (u+d) - f u)
    0 < κ ∧ 0 < ε ∧
    (∀ β : ℝ, |β| ≤ 1 →
      T (fun x => 1 - Real.cos (β*x)) ≤ 0 ∧
      (β ≠ 0 → T (fun x => 1 - Real.cos (β*x)) < 0)) ∧
    (∀ {ι : Type*} [Fintype ι] (w v : ι → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, |v i| ≤ 1) →
      ∀ b g : ℝ, 0 ≤ g →
        T (fun x => b+g*(∑ i, w i*(1-Real.cos (x*v i)))) ≤ 0 ∧
        ((∑ i, w i = 1) →
          T (fun x => b+g*(1-((∑ i, w i*Real.cos ((x/2)*v i))^2 +
            (∑ i, w i*Real.sin ((x/2)*v i))^2))) ≤ 0)) ∧
    (∀ a b g : ℝ, 0 < a → 0 < g →
      let h := 1-Real.exp (-a*d)
      let f := fun x : ℝ => b+g*(1-Real.exp (-a*(x-u)))
      T f = g*h*(h^2+κ*h+ε) ∧ 0 < g*h*ε ∧ g*h*ε ≤ T f) := by
  let M := u+3*d/2
  let m := 2*Real.sin (d/8) * min (Real.sin (M/4)) (Real.sin M)
  let κ := m/2
  let C := Real.pi*(u+d/2)/(2*d)
  let ε := κ/(4*C)
  let T := contrast u d κ ε
  have hM0 : 0 < M := by dsimp [M]; linarith
  have hMπ : M < Real.pi := by dsimp [M]; linarith
  have hmin : 0 < min (Real.sin (M/4)) (Real.sin M) :=
    lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
      (Real.sin_pos_of_pos_of_lt_pi hM0 hMπ)
  have hs : 0 < Real.sin (d/8) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hκ : 0 < κ := half_pos (mul_pos (mul_pos two_pos hs) hmin)
  have hC : 0 < C := div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity)
  have hε : 0 < ε := div_pos hκ (by positivity)
  have hpoint (β : ℝ) (hβ : |β| ≤ 1) :
      T (fun x => 1 - Real.cos (β*x)) ≤ 0 ∧
      (β ≠ 0 → T (fun x => 1 - Real.cos (β*x)) < 0) := by
    by_cases hz : β=0
    · subst β
      refine ⟨?_, fun h => (h rfl).elim⟩
      simp [T,contrast]
    have hcos (x : ℝ) : Real.cos (β*x) = Real.cos (|β| * x) := by
      rcases le_total 0 β with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
    have h := pointwise_negative u d (|β|) hu hd hwin (abs_pos.mpr hz) hβ
    change T (fun x => 1 - Real.cos (|β| * x)) < 0 at h
    simp_rw [← hcos] at h
    exact ⟨h.le, fun _ => h⟩
  have hpoint' (β : ℝ) (hβ : |β| ≤ 1) :
      contrast u d κ ε (fun x => 1 - Real.cos (x * β)) ≤ 0 := by
    simpa only [mul_comm β] using (hpoint β hβ).1
  refine ⟨hκ,hε,hpoint,?_,?_⟩
  · intro ι _ w v hw hv b g hg
    exact ⟨finite_cosine_nonpos u d κ ε b g w v hw hv hg hpoint',
      fun hw1 => finite_probability_nonpos u d κ ε b g w v hw hw1 hv hg hpoint'⟩
  · intro a b g ha hg
    let h := 1-Real.exp (-a*d)
    let f := fun x : ℝ => b+g*(1-Real.exp (-a*(x-u)))
    have hp : 0 < h :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hd))
    have heq : T f = g*h*(h^2+κ*h+ε) := exponential_contrast u d κ ε a b g
    change T f = g*h*(h^2+κ*h+ε) ∧ 0 < g*h*ε ∧ g*h*ε ≤ T f
    refine ⟨heq,mul_pos (mul_pos hg hp) hε,?_⟩
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (by linarith [sq_nonneg h, mul_nonneg hκ.le hp.le]) (mul_nonneg hg.le hp.le)

end SpectralFourPointContrast
