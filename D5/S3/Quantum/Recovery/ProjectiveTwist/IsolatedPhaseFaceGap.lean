/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap
   mirror-E: none(waiver:isolated-equal-weight-phase-face)
   anchors: []
   utility: none
   digest: Four balanced unit phases pair oppositely, yielding a sharp coherent floor separated from the zero attained by a literal rank-two Gram factor. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.IsolatedPhaseFaceGap

open Complex
open scoped ComplexConjugate

private theorem mul_conj_eq_one_of_norm (z : ℂ) (h : ‖z‖ = 1) :
    z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

/-- Exact quadrilateral cancellation, including repeated unit phases. -/
theorem opposite_pairs (a b c d : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h : a + b + c + d = 0) :
    (b = -a ∧ d = -c) ∨ (c = -a ∧ d = -b) ∨ (d = -a ∧ c = -b) := by
  by_cases hs : a + b = 0
  · left
    constructor
    · linear_combination hs
    · linear_combination h-hs
  have ht : c + d = -(a+b) := by linear_combination h
  have hconj := congrArg (fun x : ℂ => conj x) ht
  simp only [map_add, map_neg] at hconj
  have hap := mul_conj_eq_one_of_norm a ha
  have hbp := mul_conj_eq_one_of_norm b hb
  have hcp := mul_conj_eq_one_of_norm c hc
  have hdp := mul_conj_eq_one_of_norm d hd
  have H1 : (a*b)*(conj a+conj b) = a+b := by linear_combination b*hap + a*hbp
  have H2 : (c*d)*(conj a+conj b) = a+b := by
    linear_combination (c*d)*hconj - d*hcp - c*hdp - ht
  have hn : conj a+conj b ≠ 0 := by
    intro hz
    apply hs
    simpa [hz] using H1.symm
  have hp : a*b = c*d := mul_right_cancel₀ hn (H1.trans H2.symm)
  have hr : (a+c)*(a+d) = 0 := by linear_combination a*h - hp
  rcases mul_eq_zero.mp hr with hz | hz
  · exact Or.inr (Or.inl ⟨by linear_combination hz, by linear_combination h-hz⟩)
  · exact Or.inr (Or.inr ⟨by linear_combination hz, by linear_combination h-hz⟩)

private def w (x y : ℝ) : ℂ := ⟨x,y⟩
noncomputable def score (a b c d : ℂ) : ℝ :=
  ‖w 0 (-6)*a + w 0 2*b + w 5 2*c + w (-5) 2*d‖ ^ 2 / 98

private theorem norm_w (x y : ℝ) : ‖w x y‖ ^ 2 = x^2+y^2 := by
  rw [← Complex.normSq_eq_norm_sq]
  unfold Complex.normSq w
  simp
  ring

private theorem two_le_sum (A B u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : 2 + ‖B‖ ≤ ‖A‖) :
    2 ≤ ‖A*u + B*v‖ := by
  have ht := norm_add_le (A*u+B*v) (-B*v)
  rw [show A*u+B*v + -B*v = A*u by ring, norm_mul, norm_mul, norm_neg, hu, hv,
    mul_one, mul_one] at ht
  linarith

private theorem two_le_sum' (A B u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : 2 + ‖A‖ ≤ ‖B‖) :
    2 ≤ ‖A*u + B*v‖ := by
  rw [add_comm]
  exact two_le_sum B A v u hv hu h

private theorem norm_w_eq {x y s : ℝ} (hs : 0 ≤ s) (h : x^2+y^2=s^2) :
    ‖w x y‖ = s := by
  have hh := (norm_w x y).trans h
  nlinarith [norm_nonneg (w x y)]

private theorem tilted_pair_bound (A B u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hA : ‖A‖^2 = 89) (hB : ‖B‖ = 5) :
    2 ≤ ‖A*u+B*v‖ := by
  apply two_le_sum A B u v hu hv
  rw [hB]
  by_contra! hbad
  nlinarith [norm_nonneg A]

/-- The objective cannot drop below 2/49 for a coherent equal-weight kernel point. -/
private theorem coherent_lower (a b c d : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h : a + b + c + d = 0) :
    2/49 ≤ score a b c d := by
  unfold score
  have H : 2 ≤ ‖w 0 (-6)*a + w 0 2*b + w 5 2*c + w (-5) 2*d‖ := by
    rcases opposite_pairs a b c d ha hb hc hd h with ⟨hb',hd'⟩ | ⟨hc',hd'⟩ | ⟨hd',hc'⟩
    · rw [hb',hd']
      rw [show w 0 (-6)*a + w 0 2*(-a) + w 5 2*c + w (-5) 2*(-c) =
          w 0 (-8)*a + w 10 0*c by
            have h₁ : w 0 (-6)-w 0 2=w 0 (-8) := by apply Complex.ext <;> norm_num [w]
            have h₂ : w 5 2-w (-5) 2=w 10 0 := by apply Complex.ext <;> norm_num [w]
            rw [← h₁, ← h₂]; ring]
      apply two_le_sum' _ _ _ _ ha hc
      rw [norm_w_eq (s:=8) (by norm_num) (by norm_num),
          norm_w_eq (s:=10) (by norm_num) (by norm_num)]
      norm_num
    · rw [hc',hd']
      rw [show w 0 (-6)*a + w 0 2*b + w 5 2*(-a) + w (-5) 2*(-b) =
          w (-5) (-8)*a + w 5 0*b by
            have h₁ : w 0 (-6)-w 5 2=w (-5) (-8) := by apply Complex.ext <;> norm_num [w]
            have h₂ : w 0 2-w (-5) 2=w 5 0 := by apply Complex.ext <;> norm_num [w]
            rw [← h₁, ← h₂]; ring]
      exact tilted_pair_bound _ _ _ _ ha hb (by rw [norm_w]; norm_num)
        (norm_w_eq (by norm_num) (by norm_num))
    · rw [hd',hc']
      rw [show w 0 (-6)*a + w 0 2*b + w 5 2*(-b) + w (-5) 2*(-a) =
          w 5 (-8)*a + w (-5) 0*b by
            have h₁ : w 0 (-6)-w (-5) 2=w 5 (-8) := by apply Complex.ext <;> norm_num [w]
            have h₂ : w 0 2-w 5 2=w (-5) 0 := by apply Complex.ext <;> norm_num [w]
            rw [← h₁, ← h₂]; ring]
      exact tilted_pair_bound _ _ _ _ ha hb (by rw [norm_w]; norm_num)
        (norm_w_eq (by norm_num) (by norm_num))
  nlinarith

/-- Attainment with phases (1,-1,i,-i). -/
private theorem coherent_attainment : score 1 (-1) I (-I) = 2/49 := by
  unfold score
  have H : w 0 (-6)*1 + w 0 2*(-1) + w 5 2*I + w (-5) 2*(-I) = w 0 2 := by
    apply Complex.ext <;> norm_num [w, Complex.mul_re, Complex.mul_im]
  rw [H,norm_w]
  norm_num

/-- Two complex coordinates suffice for the relaxed certificate. These are the columns of V. -/
noncomputable def v₁ : ℂ × ℂ := (w (3/5) 0, w (4/5) 0)
noncomputable def v₂ : ℂ × ℂ := (w (3/5) 0, w (-4/5) 0)
noncomputable def v₃ : ℂ × ℂ := (w (-3/5) (-12/25), w 0 (-16/25))
noncomputable def v₄ : ℂ × ℂ := (w (-3/5) (12/25), w 0 (16/25))

noncomputable def lenSq (v : ℂ × ℂ) : ℝ := ‖v.1‖^2 + ‖v.2‖^2

def test (a b c d : ℂ × ℂ) : ℂ × ℂ :=
  (w 0 6*a.1 + w 0 (-2)*b.1 + w 5 (-2)*c.1 + w (-5) (-2)*d.1,
   w 0 6*a.2 + w 0 (-2)*b.2 + w 5 (-2)*c.2 + w (-5) (-2)*d.2)

noncomputable def relaxedScore (a b c d : ℂ × ℂ) : ℝ :=
  lenSq (test a b c d) / 98

/-- Under the unit-column and zero-sum conditions the Gram matrix is feasible.
The nonzero first minor means this witness uses two dimensions, not one. -/
private theorem relaxed_certificate :
    lenSq v₁ = 1 ∧ lenSq v₂ = 1 ∧ lenSq v₃ = 1 ∧ lenSq v₄ = 1 ∧
      v₁ + v₂ + v₃ + v₄ = 0 ∧
      v₁.1*v₂.2 - v₂.1*v₁.2 = w (-24/25) 0 ∧
      relaxedScore v₁ v₂ v₃ v₄ = 0 := by
  have hsum : v₁ + v₂ + v₃ + v₄ = 0 := by
    apply Prod.ext <;> apply Complex.ext <;> norm_num [v₁,v₂,v₃,v₄,w]
  have hminor : v₁.1*v₂.2 - v₂.1*v₁.2 = w (-24/25) 0 := by
    apply Complex.ext <;> norm_num [v₁,v₂,w,Complex.mul_re,Complex.mul_im]
  have ht : test v₁ v₂ v₃ v₄ = 0 := by
    apply Prod.ext <;> apply Complex.ext <;>
      norm_num [test,v₁,v₂,v₃,v₄,w,Complex.mul_re,Complex.mul_im]
  refine ⟨?_,?_,?_,?_,hsum,hminor,?_⟩
  all_goals first
    | rw [relaxedScore, ht]; simp [lenSq]
    | simp only [v₁,v₂,v₃,v₄,lenSq,norm_w]; norm_num

private theorem relaxed_nonnegative (a b c d : ℂ × ℂ) : 0 ≤ relaxedScore a b c d := by
  unfold relaxedScore lenSq
  positivity

/-- The coherent and two-column-factor feasible problems have different
attained minima. The relaxed minimizer has a nonzero first minor. -/
theorem exact_relaxation_gap :
    IsLeast {r : ℝ | ∃ a b c d : ℂ,
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ ‖d‖ = 1 ∧ a+b+c+d = 0 ∧ score a b c d = r} (2/49) ∧
    IsLeast {r : ℝ | ∃ a b c d : ℂ × ℂ,
      lenSq a = 1 ∧ lenSq b = 1 ∧ lenSq c = 1 ∧ lenSq d = 1 ∧
      a+b+c+d = 0 ∧ relaxedScore a b c d = r} 0 ∧
    lenSq v₁ = 1 ∧ lenSq v₂ = 1 ∧ lenSq v₃ = 1 ∧ lenSq v₄ = 1 ∧
      v₁+v₂+v₃+v₄ = 0 ∧ relaxedScore v₁ v₂ v₃ v₄ = 0 ∧
      v₁.1*v₂.2 - v₂.1*v₁.2 ≠ 0 := by
  obtain ⟨h1,h2,h3,h4,hsum,hminor,hr⟩ := relaxed_certificate
  refine ⟨⟨?_, ?_⟩, ⟨⟨v₁,v₂,v₃,v₄,h1,h2,h3,h4,hsum,hr⟩, ?_⟩, ?_⟩
  · refine ⟨1,-1,I,-I,?_,?_,?_,?_,by ring,coherent_attainment⟩
    all_goals simp [norm_neg, Complex.norm_I, show ‖(1:ℂ)‖ = 1 by
      rw [← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs, abs_one]]
  · rintro r ⟨a,b,c,d,ha,hb,hc,hd,hzero,rfl⟩
    exact coherent_lower a b c d ha hb hc hd hzero
  · rintro r ⟨a,b,c,d,_,_,_,_,_,rfl⟩
    exact relaxed_nonnegative a b c d
  · refine ⟨h1,h2,h3,h4,hsum,hr,?_⟩
    rw [hminor]
    intro h
    have hre := congrArg Complex.re h
    norm_num [w] at hre

end D5.S3.Quantum.Recovery.ProjectiveTwist.IsolatedPhaseFaceGap
