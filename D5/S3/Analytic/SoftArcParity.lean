/- GID: D5/S3/Analytic/SoftArcParity
   generality: G
   mirror-B: D5/B/S3/Analytic/SoftArcParity
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: bound finite character averages and dimension from reflected readings -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace D5.S3.Analytic.SoftArcParity

open Real
open scoped BigOperators

/-- The normalized character of degree n on the conjugacy interval [0,π]. -/
noncomputable def char (n : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 1 else if x = π then (-1)^n else sin (((n:ℝ)+1)*x)/(((n:ℝ)+1)*sin x)

variable {I : Type*} [Fintype I]

noncomputable def reading (n : I → ℕ) (w : I → ℝ) (x : ℝ) := ∑ i, w i * char (n i) x

noncomputable def negWeight (n : I → ℕ) (w : I → ℝ) (i : I) : ℝ :=
  if Odd (n i) then w i else 0

noncomputable def negMass (n : I → ℕ) (w : I → ℝ) := ∑ i, negWeight n w i

private theorem char_interior (n : ℕ) {x : ℝ} (hx : 0 < x) (hp : x < π) :
    char n x = sinc (((n:ℝ)+1)*x)/sinc x := by
  have hd : 0 < (n:ℝ)+1 := by positivity
  have hs := sin_pos_of_pos_of_lt_pi hx hp
  simp only [char, if_neg hx.ne', if_neg hp.ne,
    sinc_of_ne_zero (mul_pos hd hx).ne', sinc_of_ne_zero hx.ne']
  field_simp

theorem char_reflection (n : ℕ) {x : ℝ} (hx : 0 < x) (hp : x < π) :
    char n (π-x) = (-1)^n * char n x := by
  have h₁ : 0 < π-x := by linarith
  have h₂ : π-x < π := by linarith
  simp only [char, if_neg h₁.ne', if_neg h₂.ne, if_neg hx.ne', if_neg hp.ne, sin_pi_sub]
  rw [mul_sub, show (n:ℝ)+1 = ((n+1:ℕ):ℝ) by push_cast; rfl, sin_nat_mul_pi_sub, pow_succ]
  ring

theorem central_contrast {n : I → ℕ} {w : I → ℝ} (hw : ∑ i, w i = 1) :
    1-reading n w π = 2*negMass n w := by
  conv_lhs => lhs; rw [← hw]
  rw [reading, negMass, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ho : Odd (n i)
  · simp [char,pi_ne_zero,negWeight,ho,ho.neg_one_pow]
    ring
  · have he := Nat.not_odd_iff_even.mp ho
    simp [char,pi_ne_zero,negWeight,ho,he.neg_one_pow]

theorem reflected_difference (n : I → ℕ) (w : I → ℝ) {x : ℝ} (hx : 0 < x) (hp : x < π) :
    reading n w x-reading n w (π-x) = 2*(∑ i, negWeight n w i * char (n i) x) := by
  rw [reading, reading, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [char_reflection _ hx hp]
  by_cases ho : Odd (n i)
  · simp [negWeight,ho,ho.neg_one_pow]
    ring
  · have he := Nat.not_odd_iff_even.mp ho
    simp [negWeight,ho,he.neg_one_pow]

theorem parity_readout {n : I → ℕ} {w : I → ℝ} (hw : ∑ i, w i = 1)
    {x : ℝ} (hx : 0 < x) (hp : x < π) :
    (reading n w x-reading n w (π-x))/(1-reading n w π) =
      (∑ i, negWeight n w i * char (n i) x)/negMass n w := by
  rw [central_contrast hw,reflected_difference n w hx hp]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)

structure ReadingBounds (n : I → ℕ) (w : I → ℝ) (x ε h : ℝ) : Prop where
  normalized : ∑ i, w i = 1
  nonnegative : ∀ i, 0 ≤ w i
  angle_pos : 0 < x
  angle_lt_pi : x < π
  tolerance : 0 ≤ ε
  margin_pos : 0 < h
  target : reading n w x ≤ ε
  reflected : 0 ≤ reading n w (π-x)
  central : h ≤ 1-reading n w π

variable {n : I → ℕ} {w : I → ℝ} {x ε h : ℝ}

private theorem mass_pos (b : ReadingBounds n w x ε h) : 0 < negMass n w := by
  linarith [central_contrast (n := n) b.normalized,b.margin_pos,b.central]

private theorem neg_nonneg (b : ReadingBounds n w x ε h) (i : I) : 0 ≤ negWeight n w i := by
  by_cases hi : Odd (n i) <;> simp [negWeight,hi,b.nonnegative]

theorem average_bound (b : ReadingBounds n w x ε h) :
    (∑ i, negWeight n w i * char (n i) x)/negMass n w ≤ ε/h := by
  rw [← parity_readout b.normalized b.angle_pos b.angle_lt_pi]
  have hc := b.margin_pos.trans_le b.central
  have hd : reading n w x-reading n w (π-x) ≤ ε := by linarith [b.target,b.reflected]
  apply (div_le_div_iff₀ hc b.margin_pos).mpr
  exact (mul_le_mul_of_nonneg_right hd b.margin_pos.le).trans
    (mul_le_mul_of_nonneg_left b.central b.tolerance)

theorem exists_sinc_block (b : ReadingBounds n w x ε h) :
    ∃ i, Odd (n i) ∧ 0 < w i ∧ sinc (((n i:ℝ)+1)*x) ≤ (ε/h)*sinc x := by
  have hs : 0 < sinc x := by
    rw [sinc_of_ne_zero b.angle_pos.ne']
    exact div_pos (sin_pos_of_pos_of_lt_pi b.angle_pos b.angle_lt_pi) b.angle_pos
  have hm := mass_pos b
  have hu := (div_le_iff₀ hm).mp (average_bound b)
  have hp : ∃ i, 0 < negWeight n w i := by
    by_contra! hn
    have hl := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hn i)
    exact hm.not_ge hl
  obtain ⟨k,hk⟩ := hp
  by_contra! bad
  have jump (i : I) (hi : 0 < negWeight n w i) : ε/h < char (n i) x := by
    by_cases hn : Odd (n i)
    · have hp : 0 < w i := by simpa [negWeight,hn] using hi
      rw [char_interior _ b.angle_pos b.angle_lt_pi]
      exact (lt_div_iff₀ hs).mpr (bad i hn hp)
    · simp [negWeight,hn] at hi
  have terms (i : I) : (ε/h)*negWeight n w i ≤ negWeight n w i*char (n i) x := by
    rcases (neg_nonneg b i).eq_or_lt with he | hh
    · simp [← he]
    · rw [mul_comm (ε/h)]
      exact mul_le_mul_of_nonneg_left (jump i hh).le hh.le
  have strict := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => terms i)
    ⟨k,Finset.mem_univ k,by rw [mul_comm (ε/h)]; exact mul_lt_mul_of_pos_left (jump k hk) hk⟩
  rw [← Finset.mul_sum] at strict
  exact (not_lt_of_ge hu) strict

private theorem sinc_decreases {a v : ℝ} (ha : 0 < a) (hav : a < v) (hv : v ≤ π) :
    sinc v < sinc a := by
  have hv' := ha.trans hav
  have ht := div_pos ha hv'
  have ht' := (div_lt_one hv').mpr hav
  have strict := strictConcaveOn_sin_Icc.2 ⟨le_rfl,pi_pos.le⟩ ⟨hv'.le,hv⟩
    hv'.ne (sub_pos.mpr ht') ht (by ring)
  simp only [smul_eq_mul,mul_zero,sin_zero,zero_add,div_mul_cancel₀ _ hv'.ne'] at strict
  rw [sinc_of_ne_zero hv'.ne',sinc_of_ne_zero ha.ne',div_lt_div_iff₀ hv' ha]
  have aux := mul_lt_mul_of_pos_right strict hv'
  field_simp at aux
  linarith

theorem exists_large_dimension (b : ReadingBounds n w x ε h) {v : ℝ} (hv : v ≤ π)
    (threshold : (ε/h)*sinc x ≤ sinc v) :
    ∃ i, Odd (n i) ∧ 0 < w i ∧ v ≤ ((n i:ℝ)+1)*x := by
  obtain ⟨i,hi,hw,hs⟩ := exists_sinc_block b
  refine ⟨i,hi,hw,?_⟩
  by_contra! small
  have pos := mul_pos (show 0 < (n i:ℝ)+1 by positivity) b.angle_pos
  exact (not_lt_of_ge (hs.trans threshold)) (sinc_decreases pos small hv)

/-- Total negative-parity weight at or above a character threshold. -/
noncomputable def upperMass (n : I → ℕ) (w : I → ℝ) (x cutoff : ℝ) : ℝ :=
  ∑ i, if cutoff ≤ char (n i) x then negWeight n w i else 0

theorem near_equality_mass (b : ReadingBounds n w x ε h) {floor gap : ℝ} (hg : 0 < gap)
    (hf : ∀ i, Odd (n i) → 0 < w i → floor ≤ char (n i) x) :
    upperMass n w x (floor+gap)/negMass n w ≤ (ε/h-floor)/gap := by
  have hm := mass_pos b
  have hu := (div_le_iff₀ hm).mp (average_bound b)
  have hl : floor*negMass n w + gap*upperMass n w x (floor+gap) ≤
      ∑ i, negWeight n w i*char (n i) x := by
    rw [negMass,upperMass,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : Odd (n i)
    · simp only [negWeight,if_pos hi]
      rcases (b.nonnegative i).eq_or_lt with he | hw
      · simp [← he]
      · by_cases hc : floor+gap ≤ char (n i) x
        · rw [if_pos hc,← add_mul,mul_comm (floor+gap)]
          exact mul_le_mul_of_nonneg_left hc hw.le
        · rw [if_neg hc,mul_zero,add_zero,mul_comm floor]
          exact mul_le_mul_of_nonneg_left (hf i hi hw) hw.le
    · simp [negWeight,hi]
  apply (div_le_div_iff₀ hm hg).mpr
  nlinarith only [hl,hu]

end D5.S3.Analytic.SoftArcParity
