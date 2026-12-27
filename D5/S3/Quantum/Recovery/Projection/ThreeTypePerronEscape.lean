/- GID: D5/S3/Quantum/Recovery/Projection/ThreeTypePerronEscape
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/ThreeTypePerronEscape
   mirror-E: none(waiver:three-type-perron-escape)
   anchors: []
   utility: none
   digest: Exact rational one-cross improvement for a literal three-distinct-branch incidence. -/
import D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.ThreeTypePerronEscape
open IncidenceRecoveryCone
noncomputable section

private theorem bounds_of_sq (a b : ℝ) (hb : 0 ≤ b) (h : a^2 ≤ b^2) :
    -b ≤ a ∧ a ≤ b := by
  have h₁ : a ≤ b := le_of_sq_le_sq h hb
  have h₂ : -a ≤ b := le_of_sq_le_sq (by simpa only [neg_sq] using h) hb
  exact ⟨by linarith, h₁⟩

private theorem mul_interval (a b u : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hu : 0 ≤ u)
    (hb : -u ≤ b ∧ b ≤ u) :
    -u ≤ a*b ∧ a*b ≤ u := by
  have h₁ := mul_le_mul_of_nonneg_left hb.1 ha
  have h₂ := mul_le_mul_of_nonneg_left hb.2 ha
  have h₃ := mul_le_mul_of_nonneg_right ha1 hu
  constructor <;> nlinarith only [h₁,h₂,h₃]

private theorem product_interval (p q c d u : ℝ)
    (_hp : 0 ≤ p) (_hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (_hd : 0 ≤ d) (_hd1 : d ≤ 1)
    (hu : 0 ≤ u)
    (hpc : -(7*u) ≤ p-c ∧ p-c ≤ 7*u)
    (hqd : -(7*u) ≤ q-d ∧ q-d ≤ 7*u) :
    -14*u ≤ p*q-c*d ∧ p*q-c*d ≤ 14*u := by
  have ha := mul_interval q (p-c) (7*u) hq hq1 (by positivity) hpc
  have hb := mul_interval c (q-d) (7*u) hc hc1 (by positivity) hqd
  constructor <;> nlinarith only [ha.1,ha.2,hb.1,hb.2]

private theorem coordinate_interval (x y Z c a u F : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1)
    (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (ha : (1:ℝ)/6 ≤ a) (hu : 0 ≤ u) (hu2 : u^2=F)
    (hgap : (11:ℝ)/12*(1-Z^2) ≤ F)
    (hgap2 : a*(x*y-Z*c)^2 ≤ F)
    (hdiff : (x-y)^2 ≤ 2-2*Z) :
    (-(7*u) ≤ x^2-c ∧ x^2-c ≤ 7*u) ∧
    (-(7*u) ≤ y^2-c ∧ y^2-c ≤ 7*u) := by
  have hZcmp := mul_nonneg hZ (sub_nonneg.mpr hZ1)
  have hxy2 : (x-y)^2 ≤ (2*u)^2 := by
    nlinarith only [hdiff,hgap,hZcmp,hu2,sq_nonneg u]
  have hxy := bounds_of_sq (x-y) (2*u) (by positivity) hxy2
  have hxz := mul_interval x (x-y) (2*u) hx hx1 (by positivity) hxy
  have hyz := mul_interval y (y-x) (2*u) hy hy1 (by positivity)
    (show -(2*u) ≤ y-x ∧ y-x ≤ 2*u by constructor <;> linarith [hxy.1,hxy.2])
  have hsz := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (x*y-Z*c))
  have hz2 : (x*y-Z*c)^2 ≤ (3*u)^2 := by
    nlinarith only [hsz,hgap2,hu2,sq_nonneg u]
  have hz := bounds_of_sq (x*y-Z*c) (3*u) (by positivity) hz2
  have hzc2 : (Z-1)^2 ≤ (2*u)^2 := by
    nlinarith only [hZ,hZ1,hZcmp,hgap,hu2,sq_nonneg u]
  have hzc := bounds_of_sq (Z-1) (2*u) (by positivity) hzc2
  have hzcc := mul_interval c (Z-1) (2*u) hc hc1 (by positivity) hzc
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith only [hxz.1,hxz.2,hyz.1,hyz.2,hz.1,hz.2,hzcc.1,hzcc.2]

/-- Full probability-pair residual in normalized square-root coordinates,
not merely its binary faces. The perturbation introduces exactly one cross. -/
theorem three_type_normalized_gate (x y z X Y Z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hs : x^2+y^2+z^2=1) (hS : X^2+Y^2+Z^2=1) :
    0 ≤ (11:ℝ)/12-1/10000000 +
      (5/6-2/10000000)*x^2*X^2 +
      (5/24-1/20000000)*y^2*Y^2 +
      (1/6-40/10000000)*z^2*Z^2 +
      (60/10000000)*z^2*Y^2 -(x*X+y*Y+z*Z)^2 := by
  let R := x*X+y*Y+z*Z
  let F := (11:ℝ)/12 + (5/6)* (x*X)^2 + (5/24)*(y*Y)^2 + (1/6)*(z*Z)^2 - R^2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hd : (x-X)^2+(y-Y)^2+(z-Z)^2=2-2*R := by dsimp [R]; nlinarith only [hs,hS]
  have hR1 : R ≤ 1 := by nlinarith only [hd,sq_nonneg (x-X),sq_nonneg (y-Y),sq_nonneg (z-Z)]
  have hR2 : 0 ≤ 1-R^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hR1) (add_nonneg hR zero_le_one)]
  have hF : F=(11:ℝ)/12*(1-R^2)+(5/6)*(x*X-R/10)^2+
      (5/24)*(y*Y-2*R/5)^2+(1/6)*(z*Z-R/2)^2 := by
    dsimp [F,R]; ring
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  let u := Real.sqrt F
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2=F := Real.sq_sqrt hF0
  have hgap : (11:ℝ)/12*(1-R^2) ≤ F := by
    rw [hF]; nlinarith only [sq_nonneg (x*X-R/10),sq_nonneg (y*Y-2*R/5),sq_nonneg (z*Z-R/2)]
  have hx1 : x ≤ 1 := le_of_sq_le_sq (by nlinarith only [hs,sq_nonneg y,sq_nonneg z]) zero_le_one
  have hy1 : y ≤ 1 := le_of_sq_le_sq (by nlinarith only [hs,sq_nonneg x,sq_nonneg z]) zero_le_one
  have hz1 : z ≤ 1 := le_of_sq_le_sq (by nlinarith only [hs,sq_nonneg x,sq_nonneg y]) zero_le_one
  have hX1 : X ≤ 1 := le_of_sq_le_sq (by nlinarith only [hS,sq_nonneg Y,sq_nonneg Z]) zero_le_one
  have hY1 : Y ≤ 1 := le_of_sq_le_sq (by nlinarith only [hS,sq_nonneg X,sq_nonneg Z]) zero_le_one
  have hZ1 : Z ≤ 1 := le_of_sq_le_sq (by nlinarith only [hS,sq_nonneg X,sq_nonneg Y]) zero_le_one
  have xgap : (5:ℝ)/6*(x*X-R*(1/10))^2 ≤ F := by
    rw [hF]; nlinarith only [hR2,sq_nonneg (y*Y-2*R/5),sq_nonneg (z*Z-R/2)]
  have ygap : (5:ℝ)/24*(y*Y-R*(2/5))^2 ≤ F := by
    rw [hF]; nlinarith only [hR2,sq_nonneg (x*X-R/10),sq_nonneg (z*Z-R/2)]
  have zgap : (1:ℝ)/6*(z*Z-R*(1/2))^2 ≤ F := by
    rw [hF]; nlinarith only [hR2,sq_nonneg (x*X-R/10),sq_nonneg (y*Y-2*R/5)]
  have xi := coordinate_interval x X R (1/10) (5/6) u F hx hX hx1 hX1 hR hR1
    (by norm_num) (by norm_num) (by norm_num) hu hu2 hgap xgap
    (by nlinarith only [hd,sq_nonneg (y-Y),sq_nonneg (z-Z)])
  have yi := coordinate_interval y Y R (2/5) (5/24) u F hy hY hy1 hY1 hR hR1
    (by norm_num) (by norm_num) (by norm_num) hu hu2 hgap ygap
    (by nlinarith only [hd,sq_nonneg (x-X),sq_nonneg (z-Z)])
  have zi := coordinate_interval z Z R (1/2) (1/6) u F hz hZ hz1 hZ1 hR hR1
    (by norm_num) (by norm_num) (by norm_num) hu hu2 hgap zgap
    (by nlinarith only [hd,sq_nonneg (x-X),sq_nonneg (y-Y)])
  have xx := product_interval (x^2) (X^2) (1/10) (1/10) u (sq_nonneg x)
    (by nlinarith only [hs,sq_nonneg y,sq_nonneg z]) (sq_nonneg X)
    (by nlinarith only [hS,sq_nonneg Y,sq_nonneg Z]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hu xi.1 xi.2
  have yy := product_interval (y^2) (Y^2) (2/5) (2/5) u (sq_nonneg y)
    (by nlinarith only [hs,sq_nonneg x,sq_nonneg z]) (sq_nonneg Y)
    (by nlinarith only [hS,sq_nonneg X,sq_nonneg Z]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hu yi.1 yi.2
  have zz := product_interval (z^2) (Z^2) (1/2) (1/2) u (sq_nonneg z)
    (by nlinarith only [hs,sq_nonneg x,sq_nonneg y]) (sq_nonneg Z)
    (by nlinarith only [hS,sq_nonneg X,sq_nonneg Y]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hu zi.1 zi.2
  have zy := product_interval (z^2) (Y^2) (1/2) (2/5) u (sq_nonneg z)
    (by nlinarith only [hs,sq_nonneg x,sq_nonneg y]) (sq_nonneg Y)
    (by nlinarith only [hS,sq_nonneg X,sq_nonneg Z]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hu zi.1 yi.2
  have hD : (9:ℝ)/10-1500*u ≤ -1-2*x^2*X^2-(1/2)*y^2*Y^2-40*z^2*Z^2+60*z^2*Y^2 := by
    nlinarith only [xx.2,yy.2,zz.2,zy.1,hu]
  have he : (0:ℝ) ≤ F+(1/10000000)*(-1-2*x^2*X^2-(1/2)*y^2*Y^2-40*z^2*Z^2+60*z^2*Y^2) := by
    nlinarith only [hD,hu2,sq_nonneg (u-(750:ℝ)/10000000)]
  dsimp [F,R] at he
  nlinarith only [he]

def escapeB (i j : Fin 3) : ℝ :=
  if i=0 ∧ j=0 then 5/6-2/10000000 else
  if i=1 ∧ j=1 then 5/24-1/20000000 else
  if i=2 ∧ j=2 then 1/6-40/10000000 else
  if i=1 ∧ j=2 then 60/10000000 else 0

/-- The actual full finite row probability-pair gate and all source budgets. -/
theorem actual_three_type_escape :
    let t : ℝ := 11/12-1/10000000
    (∀ i j, 0 ≤ escapeB i j) ∧
    (∀ p q : Fin 3 → ℝ, prob p → prob q → rowProbability t escapeB p q) ∧
    1*escapeB 0 0 + 2*(1-t)=1 ∧
    4*escapeB 1 1 + 2*(1-t)=1 ∧
    6*escapeB 2 2 + 4*escapeB 1 2=1 ∧
    0 < escapeB 1 2 ∧ t < 11/12 := by
  dsimp only
  refine ⟨?_,?_,by norm_num [escapeB],by norm_num [escapeB],by norm_num [escapeB],
    by norm_num [escapeB],by norm_num⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [escapeB]
  · apply (quartic_unit_iff_probability _ _).1
    intro x y hx hy hxs hys
    simp only [Fin.sum_univ_three] at hxs hys
    have H := three_type_normalized_gate (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
      (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2) (by linarith) (by linarith)
    unfold rowQuartic
    simp only [Fin.sum_univ_three, escapeB] at *
    norm_num at *
    nlinarith only [H,hxs,hys]

def ownB (a b c : ℝ) (i j : Fin 3) : ℝ :=
  if i=0 ∧ j=0 then a else
  if i=1 ∧ j=1 then b else
  if i=2 ∧ j=2 then c else 0

/-- The shared three-label test at the exact Perron probability gives
the own-only lower bound with two private unit rows on each of sources
zero and one. It holds for every own-only effective feasible allocation. -/
theorem actual_three_type_own_lower (t a b c : ℝ)
    (hA : a+2*(1-t) ≤ 1) (hB : 4*b+2*(1-t) ≤ 1) (hC : 6*c ≤ 1)
    (H : ∀ p q : Fin 3 → ℝ, prob p → prob q → rowProbability t (ownB a b c) p q) :
    11/12 ≤ t := by
  let p : Fin 3 → ℝ := fun i => if i=0 then 1/10 else if i=1 then 2/5 else 1/2
  have hp : prob p := by
    constructor
    · intro i; fin_cases i <;> norm_num [p]
    · norm_num [p,Fin.sum_univ_three]
  have h := H p p hp hp
  unfold rowProbability at h
  have hs (i : Fin 3) : Real.sqrt (p i*p i)=p i := by
    rw [←pow_two]; exact Real.sqrt_sq (hp.1 i)
  simp only [hs,Fin.sum_univ_three,ownB] at h
  norm_num [p] at h
  linarith only [h,hA,hB,hC]

/-- The restricted own-only loss is attained, with every full shared
probability-pair test and private/physical budget exactly satisfied. -/
theorem actual_three_type_own_attainment :
    let t : ℝ := 11/12
    (∀ p q : Fin 3 → ℝ, prob p → prob q →
      rowProbability t (ownB (5/6) (5/24) (1/6)) p q) ∧
    (5/6:ℝ)+2*(1-t)=1 ∧ 4*(5/24:ℝ)+2*(1-t)=1 ∧ 6*(1/6:ℝ)=1 := by
  dsimp only
  refine ⟨?_,by norm_num,by norm_num,by norm_num⟩
  apply (quartic_unit_iff_probability _ _).1
  intro x y hx hy hxs hys
  simp only [Fin.sum_univ_three] at hxs hys
  let R := x 0*y 0+x 1*y 1+x 2*y 2
  have hR : 0≤R := add_nonneg (add_nonneg (mul_nonneg (hx 0) (hy 0)) (mul_nonneg (hx 1) (hy 1))) (mul_nonneg (hx 2) (hy 2))
  have hR1 : R≤1 := by
    dsimp [R]
    nlinarith only [hxs,hys,sq_nonneg (x 0-y 0),sq_nonneg (x 1-y 1),sq_nonneg (x 2-y 2)]
  have hR2 : 0≤1-R^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hR1) (add_nonneg hR zero_le_one)]
  have hF :
      0 ≤ (11:ℝ)/12+(5/6)*(x 0*y 0)^2+(5/24)*(x 1*y 1)^2+
        (1/6)*(x 2*y 2)^2-R^2 := by
    have he : (11:ℝ)/12+(5/6)*(x 0*y 0)^2+(5/24)*(x 1*y 1)^2+
        (1/6)*(x 2*y 2)^2-R^2 = (11:ℝ)/12*(1-R^2)+
        (5/6)*(x 0*y 0-R/10)^2+(5/24)*(x 1*y 1-2*R/5)^2+
        (1/6)*(x 2*y 2-R/2)^2 := by dsimp [R]; ring
    rw [he]; positivity
  unfold rowQuartic
  simp only [Fin.sum_univ_three,ownB] at *
  norm_num at *
  dsimp [R] at hF
  nlinarith only [hF,hxs,hys]

end
end D5.S3.Quantum.Recovery.Projection.ThreeTypePerronEscape
