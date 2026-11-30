/- GID: D5/S3/Analytic/GateCharacterRank
   generality: G
   mirror-B: D5/B/S3/Analytic/GateCharacterRank
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: classify minimum character support costs at three gate angles -/

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D5.S3.Analytic.GateCharacterRank

/-- Coefficients of U_n/(n+1) for n = 0 through 5. -/
@[ext] structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

noncomputable def law (w : Weights) (x : ℝ) : ℝ :=
  w.a + w.b*x + w.c*(4*x^2-1)/3 + w.d*(2*x^3-x) +
    w.e*(16*x^4-12*x^2+1)/5 + w.f*(32*x^5-32*x^3+6*x)/6

noncomputable def slope (w : Weights) (x : ℝ) : ℝ :=
  w.b + w.c*8*x/3 + w.d*(6*x^2-1) +
    w.e*(64*x^3-24*x)/5 + w.f*(160*x^4-96*x^2+6)/6

noncomputable def rankCost (w : Weights) : ℕ :=
  (if w.a = 0 then 0 else 1) + (if w.b = 0 then 0 else 4) + (if w.c = 0 then 0 else 9) +
  (if w.d = 0 then 0 else 16) + (if w.e = 0 then 0 else 25) + (if w.f = 0 then 0 else 36)

structure Admitted (w : Weights) : Prop where
  constant_pos : 0 < w.a
  nonneg : 0 ≤ w.b ∧ 0 ≤ w.c ∧ 0 ≤ w.d ∧ 0 ≤ w.e ∧ 0 ≤ w.f
  signed : 0 < w.b ∨ 0 < w.d ∨ 0 < w.f
  normalized : w.a + w.b + w.c + w.d + w.e + w.f = 1
  readings : ∀ x, -1 ≤ x → x ≤ 1 → 0 ≤ law w x

theorem dimension_cutoff {n r : ℕ} (hn : (n+1)^2 ≤ r) (hr : r ≤ 42) : n ≤ 5 := by
  by_contra! h
  have h₀ : 7 ≤ n+1 := by omega
  have := Nat.pow_le_pow_left h₀ 2
  omega

private theorem law_deriv (w : Weights) (x : ℝ) : HasDerivAt (law w) (slope w x) x := by
  let p : Polynomial ℝ := Polynomial.C w.a + Polynomial.C w.b * Polynomial.X +
    Polynomial.C (w.c/3) * (4*Polynomial.X^2-1) +
    Polynomial.C w.d * (2*Polynomial.X^3-Polynomial.X) +
    Polynomial.C (w.e/5) * (16*Polynomial.X^4-12*Polynomial.X^2+1) +
    Polynomial.C (w.f/6) * (32*Polynomial.X^5-32*Polynomial.X^3+6*Polynomial.X)
  have he : law w = fun t => p.eval t := by
    funext t
    simp [p,law]
    ring
  rw [he]
  convert p.hasDerivAt x using 1
  all_goals first | rfl | (simp [p,slope,Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul, Polynomial.derivative_pow]; ring)

private theorem zero_slope {w : Weights} (h : Admitted w) {y : ℝ}
    (hy : -1 < y) (hy' : y < 1) (hz : law w y = 0) : slope w y = 0 := by
  have hm : IsLocalMin (law w) y := by
    filter_upwards [Ioo_mem_nhds hy hy'] with t ht
    rw [hz]
    exact h.readings t ht.1.le ht.2.le
  rw [← (law_deriv w y).deriv]
  exact hm.deriv_eq_zero

noncomputable def weights14 : Weights := ⟨2/9,4/9,1/3,0,0,0⟩
noncomputable def weights30 (t : ℝ) : Weights := ⟨t/4,(1-t)/2,3*t/4,(1-t)/2,0,0⟩
noncomputable def weights42 : Weights := ⟨3/16,0,0,1/2,5/16,0⟩

private theorem cost_support (w : Weights) (small : rankCost w ≤ 42) (ha : w.a ≠ 0) :
    (w.e = 0 ∧ w.f = 0) ∨
    (w.c = 0 ∧ w.d = 0 ∧ w.e = 0) ∨
    (w.b = 0 ∧ w.c = 0 ∧ w.f = 0) ∨
    (w.d = 0 ∧ w.f = 0) := by
  unfold rankCost at small
  split_ifs at small <;> first | omega | tauto

theorem classify14 {w : Weights} (h : Admitted w) (budget : rankCost w ≤ 14)
    (hz : law w (-1/2) = 0) : w = weights14 := by
  have hs := zero_slope h (by norm_num) (by norm_num) hz
  have he : w.d = 0 ∧ w.e = 0 ∧ w.f = 0 := by
    unfold rankCost at budget
    split_ifs at budget <;> first | omega | tauto
  obtain ⟨hd,he,hf⟩ := he
  have hn := h.normalized
  norm_num [law,slope,hd,he,hf] at hz hs
  ext <;> dsimp [weights14] <;> linarith

theorem classify30 {w : Weights} (h : Admitted w) (budget : rankCost w ≤ 30)
    (hz : law w 0 = 0) : ∃ t : ℝ, 1/2 ≤ t ∧ t < 1 ∧ w = weights30 t := by
  have hs := zero_slope h (by norm_num) (by norm_num) hz
  have hr := h.readings (-1) (by norm_num) (by norm_num)
  have hn := h.normalized
  have ha := h.constant_pos
  obtain ⟨hb,hc,hd,he,hf⟩ := h.nonneg
  have signed := h.signed
  have zf : w.f = 0 := by
    unfold rankCost at budget
    split_ifs at budget <;> omega
  have ze : w.e = 0 := by
    by_contra ne
    have zd : w.d = 0 := by
      unfold rankCost at budget
      split_ifs at budget <;> omega
    norm_num [slope,zd,zf] at hs
    rcases signed with hh | hh | hh <;> linarith
  norm_num [slope,zf,ze] at hs
  norm_num [law,zf,ze] at hz hr
  refine ⟨4*w.a, by linarith, ?_, ?_⟩
  · rcases signed with hh | hh | hh <;> linarith
  · ext <;> dsimp [weights30] <;> linarith

theorem classify42 {w : Weights} (h : Admitted w) (budget : rankCost w ≤ 42)
    (hz : law w (1/2) = 0) : w = weights42 := by
  have hs := zero_slope h (by norm_num) (by norm_num) hz
  have hr := h.readings (-1/2) (by norm_num) (by norm_num)
  have hn := h.normalized
  have ha := h.constant_pos
  obtain ⟨hb,hc,hd,he,hf⟩ := h.nonneg
  have signed := h.signed
  norm_num [law,slope] at hz hs hr
  rcases cost_support w budget ha.ne' with ⟨he,hf⟩ | ⟨hc,hd,he⟩ | ⟨hb,hc,hf⟩ | ⟨hd,hf⟩
  · exfalso
    linarith
  · exfalso
    linarith
  · ext <;> dsimp [weights42] <;> linarith
  · rcases signed with hh | hh | hh <;> exfalso <;> linarith

theorem polynomial14 (x : ℝ) : law weights14 x = (1+2*x)^2/9 := by
  simp [law,weights14]
  ring

theorem polynomial30 (t x : ℝ) : law (weights30 t) x = x^2*(t+(1-t)*x) := by
  simp [law,weights30]
  ring

theorem polynomial42 (x : ℝ) : law weights42 x = (x-1/2)^2*(x+1)^2 := by
  simp [law,weights42]
  ring

def Separated (w : Weights) : Prop := ∀ x, -1 ≤ x → x < 1 → law w x < 1

theorem realizes14 : Admitted weights14 ∧ rankCost weights14 = 14 ∧
    law weights14 (-1/2) = 0 ∧ Separated weights14 := by
  refine ⟨⟨by norm_num [weights14], by norm_num [weights14], by norm_num [weights14],
    by norm_num [weights14], ?_⟩, by norm_num [rankCost,weights14], ?_, ?_⟩
  · intro x _ _
    rw [polynomial14]
    positivity
  · norm_num [polynomial14]
  · intro x hx hy
    rw [polynomial14]
    nlinarith [mul_pos (by linarith : 0 < 3-(1+2*x)) (by linarith : 0 < 3+(1+2*x))]

theorem realizes30 {t : ℝ} (ht : 1/2 ≤ t) (ht' : t < 1) :
    Admitted (weights30 t) ∧ rankCost (weights30 t) = 30 ∧
      law (weights30 t) 0 = 0 ∧ Separated (weights30 t) := by
  have ha : 0 < t/4 := by linarith
  have hb : 0 < (1-t)/2 := by linarith
  have hc : 0 < 3*t/4 := by linarith
  refine ⟨⟨ha,⟨hb.le,hc.le,hb.le,le_rfl,le_rfl⟩,Or.inl hb,?_,?_⟩,?_,?_,?_⟩
  · dsimp [weights30]
    ring
  · intro x hx _
    rw [polynomial30]
    apply mul_nonneg (sq_nonneg _)
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-t) (by linarith : 0 ≤ x+1)]
  · norm_num [rankCost,weights30,ha.ne',hb.ne',hc.ne']
  · norm_num [polynomial30]
  · intro x hx hy
    rw [polynomial30]
    have hs : x^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+x) (by linarith : 0 ≤ 1-x)]
    have hc : t+(1-t)*x < 1 := by nlinarith [mul_pos (by linarith : 0 < 1-t) (by linarith : 0 < 1-x)]
    have hn : 0 ≤ t+(1-t)*x := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1-t) (by linarith : 0 ≤ x+1)]
    exact (mul_le_of_le_one_left hn hs).trans_lt hc

theorem realizes42 : Admitted weights42 ∧ rankCost weights42 = 42 ∧
    law weights42 (1/2) = 0 ∧ Separated weights42 := by
  refine ⟨⟨by norm_num [weights42], by norm_num [weights42], by norm_num [weights42],
    by norm_num [weights42], ?_⟩, by norm_num [rankCost,weights42], ?_, ?_⟩
  · intro x _ _
    rw [polynomial42]
    positivity
  · norm_num [polynomial42]
  · intro x hx hy
    rw [polynomial42, ← mul_pow]
    have h₁ : (x-1/2)*(x+1) < 1 := by
      nlinarith [mul_pos (by linarith : 0 < 1-x) (by linarith : 0 < x+3/2)]
    have h₂ : -1 < (x-1/2)*(x+1) := by nlinarith [sq_nonneg (x+1/4)]
    nlinarith [mul_pos (by linarith : 0 < 1-(x-1/2)*(x+1))
      (by linarith : 0 < 1+(x-1/2)*(x+1))]

theorem minimum14 {w : Weights} (h : Admitted w) (hz : law w (-1/2) = 0) : 14 ≤ rankCost w := by
  by_contra! hr
  have he := classify14 h hr.le hz
  rw [he,realizes14.2.1] at hr
  omega

theorem minimum30 {w : Weights} (h : Admitted w) (hz : law w 0 = 0) : 30 ≤ rankCost w := by
  by_contra! hr
  obtain ⟨t,ht,ht',hw⟩ := classify30 h hr.le hz
  rw [hw,(realizes30 ht ht').2.1] at hr
  omega

theorem minimum42 {w : Weights} (h : Admitted w) (hz : law w (1/2) = 0) : 42 ≤ rankCost w := by
  by_contra! hr
  have he := classify42 h hr.le hz
  rw [he,realizes42.2.1] at hr
  omega

end D5.S3.Analytic.GateCharacterRank
