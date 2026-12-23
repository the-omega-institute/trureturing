/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse
   mirror-E: none(waiver:exact-reflected-phase-converse)
   anchors: []
   utility: none
   digest: Positive reflected gap identities reconstruct a four-point phase orbit and exclude a source-overlap region across the entire subquarter interval. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar proof by Wenlin Zhang (AlyciaBHZ), source commit
78761cdd4d005f249d0f0c6522bf6fef059d706b. The simultaneous sign-orbit
argument is preserved in the associated Blueprint.
-/

namespace RTDoubleSwap.PhaseConverse

def constraints (g A B X Y : ℝ) : Prop :=
  (Y-X)^2=A*B ∧ g*(2*(X+Y)-A-B)=2*X*Y

/-- The actual ordered pair and cross deficits in the reflection gauge. -/
def record (g A B X Y c s d t : ℝ) : Prop :=
  c^2+s^2=1 ∧ d^2+t^2=1 ∧ A=2*g*s^2 ∧ B=2*g*t^2 ∧
    X=g*(1-c*d-s*t) ∧ Y=g*(1-c*d+s*t)

theorem caps {g A B X Y : ℝ} (hg : 0<g) (ha : 0<A) (hb : 0<B)
    (hx : 0<X) (hy : 0<Y) (h : constraints g A B X Y) :
    A≤2*g ∧ B≤2*g ∧ X≤2*g ∧ Y≤2*g := by
  obtain ⟨hprod,hs⟩ := h
  have hd : Y-X≤(A+B)/2 ∧ X-Y≤(A+B)/2 := by
    have hb0 : 0<A+B := add_pos ha hb
    have hsq : (Y-X)^2≤((A+B)/2)^2 := by nlinarith only [hprod,sq_nonneg (A-B)]
    constructor <;> by_contra! hlt
    · have := mul_pos (sub_pos.mpr hlt)
        (show 0<(Y-X)+(A+B)/2 by linarith only [hb0,hlt])
      nlinarith only [this,hsq]
    · have := mul_pos (sub_pos.mpr hlt)
        (show 0<(X-Y)+(A+B)/2 by linarith only [hb0,hlt])
      nlinarith only [this,hsq]
  have hX : X≤2*g := by
    by_contra! hn
    have hR := mul_pos hy (sub_pos.mpr hn)
    have hL := mul_nonneg hg.le (show 0 ≤ 4*Y-(2*(X+Y)-A-B) by linarith only [hd.2])
    nlinarith only [hL,hR,hs]
  have hY : Y≤2*g := by
    by_contra! hn
    have hR := mul_pos hx (sub_pos.mpr hn)
    have hL := mul_nonneg hg.le (show 0 ≤ 4*X-(2*(X+Y)-A-B) by linarith only [hd.1])
    nlinarith only [hL,hR,hs]
  have hP : 0≤(2*g-A)*(2*g-B) := by
    have he : (2*g-A)*(2*g-B)=(2*g-X-Y)^2 := by linear_combination 2*hs-hprod
    rw [he]
    exact sq_nonneg _
  have hSum : A+B<4*g := by
    by_contra! hab
    have h1 := mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY)
    have h2 := mul_pos hx hy
    have h3 := mul_nonneg hg.le (sub_nonneg.mpr hab)
    nlinarith only [h1,h2,h3,hs]
  refine ⟨?_,?_,hX,hY⟩
  · by_contra! hn
    exact (not_lt_of_ge hP) (mul_neg_of_neg_of_pos (by linarith only [hn])
      (by linarith only [hSum,hn]))
  · by_contra! hn
    exact (not_lt_of_ge hP) (mul_neg_of_pos_of_neg (by linarith only [hSum,hn])
      (by linarith only [hn]))

private theorem paired_roots {a b p : ℝ} (ha : 0≤a) (hb : 0≤b) (hp : a*b=p^2) :
    ∃ x y : ℝ, x^2=a ∧ y^2=b ∧ x*y=p := by
  rcases ha.eq_or_lt with hz|hh
  · have ha0 : a=0 := hz.symm
    have hp0 : p=0 := by simpa [ha0] using hp.symm
    exact ⟨0, Real.sqrt b, by simp [ha0], Real.sq_sqrt hb, by simp [hp0]⟩
  · let x := Real.sqrt a
    have he : x^2=a := Real.sq_sqrt hh.le
    have hx : x≠0 := ne_of_gt (Real.sqrt_pos.2 hh)
    refine ⟨x,p/x,he,?_,?_⟩
    · rw [div_pow, div_eq_iff (pow_ne_zero _ hx), he, ←hp, mul_comm]
    · calc
        x*(p/x)=p*(x/x) := by ring
        _=p := by simp [hx]

private theorem realization {g A B X Y : ℝ} (hg : 0<g) (ha : 0<A) (hb : 0<B)
    (hx : 0<X) (hy : 0<Y) (h : constraints g A B X Y) :
    ∃ c s d t : ℝ, record g A B X Y c s d t := by
  obtain ⟨hA,hB,_,_⟩ := caps hg ha hb hx hy h
  obtain ⟨hp,hs⟩ := h
  let L := 2*g
  have hL : 0<L := by dsimp [L]; positivity
  have hn := ne_of_gt hL
  have hi : (A/L)*(B/L)=((Y-X)/L)^2 := by
    rw [div_pow]
    calc
      _ = A*B/L^2 := by ring
      _ = _ := by rw [hp]
  obtain ⟨s,t,hs0,ht0,hst⟩ := paired_roots (div_nonneg ha.le hL.le) (div_nonneg hb.le hL.le) hi
  have hj : (1-A/L)*(1-B/L)=(1-(X+Y)/L)^2 := by
    field_simp
    dsimp [L]
    linear_combination 2*hs-hp
  have hA0 : 0≤1-A/L := sub_nonneg.mpr ((div_le_iff₀ hL).mpr (by simpa [L] using hA))
  have hB0 : 0≤1-B/L := sub_nonneg.mpr ((div_le_iff₀ hL).mpr (by simpa [L] using hB))
  obtain ⟨c,d,hc,hd,hcd⟩ := paired_roots hA0 hB0 hj
  have hA1 := (eq_div_iff hn).mp hs0
  have hB1 := (eq_div_iff hn).mp ht0
  have hst1 := (eq_div_iff hn).mp hst
  have hcd1 : (c*d)*L=L-(X+Y) := by
    calc
      _ = (1-(X+Y)/L)*L := by rw [hcd]
      _ = _ := by field_simp
  dsimp [L] at hA1 hB1 hst1 hcd1
  exact ⟨c,s,d,t,by linarith only [hc,hs0],by linarith only [hd,ht0],
    by linarith only [hA1],by linarith only [hB1],by nlinarith only [hst1,hcd1],by nlinarith only [hst1,hcd1]⟩

private theorem forward {g A B X Y c s d t : ℝ} (h : record g A B X Y c s d t) :
    constraints g A B X Y := by
  obtain ⟨hc,hd,rfl,rfl,rfl,rfl⟩ := h
  constructor
  · ring
  · calc
      _ = 2*(g*(1-c*d-s*t))*(g*(1-c*d+s*t)) -
        2*g^2*((1-c^2)*(1-d^2)-s^2*t^2) := by
          linear_combination -2*g^2*hc-2*g^2*hd
      _ = _ := by rw [show 1-c^2=s^2 by linarith, show 1-d^2=t^2 by linarith]; ring

private theorem record_distinct {g A B X Y c s d t : ℝ} (ha : 0<A) (hb : 0<B)
    (hx : 0<X) (hy : 0<Y) (h : record g A B X Y c s d t) :
    s≠0 ∧ t≠0 ∧ c≠d := by
  obtain ⟨hc,hd,hA,hB,hX,hY⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro z; simp [z] at hA; exact ha.ne' hA
  · intro z; simp [z] at hB; exact hb.ne' hB
  · rintro rfl
    have h0 : (s-t)*(s+t)=0 := by linear_combination hc-hd
    rcases mul_eq_zero.mp h0 with he|he
    · have ht := sub_eq_zero.mp he
      subst t
      have : X=0 := by nlinarith only [hX,congrArg (g*·) hd]
      exact hx.ne' this
    · have ht := eq_neg_of_add_eq_zero_left he
      subst s
      have : Y=0 := by nlinarith only [hY,congrArg (g*·) hd]
      exact hy.ne' this

/-- The affine source condition evaluates the Q deficit at the P deficit's zero,
after clearing the positive slope. Both overlaps lie in the open unit interval. -/
theorem source_screen {P Q k delta A B : ℝ}
    (hP0 : 0<P) (hP1 : P<1) (hQ0 : 0<Q) (hQ1 : Q<1)
    (hd0 : 0<delta) (hd1 : delta<1/4) (ha : 0<A) (hb : 0<B)
    (hs : (4*Q^2*(1-Q))*(4*P^2-1)+(4*P^2*(1-P))*(1-4*Q^2) ≥
      (3/4)*(4*P^2*(1-P))) :
    let X := 1-4*P^2+(4*P^2*(1-P))*k
    let Y := 1-4*Q^2+(4*Q^2*(1-Q))*k
    ¬ (0<X ∧ 0<Y ∧ constraints (2*delta*(1-delta)) A B X Y) := by
  dsimp only
  let p := 4*P^2*(1-P)
  let q := 4*Q^2*(1-Q)
  have hp : 0<p := by dsimp [p]; positivity
  have hq : 0<q := by dsimp [q]; positivity
  have hδ : delta<1 := by linarith only [hd1]
  have hg : 0<2*delta*(1-delta) := by positivity
  rintro ⟨hx,hy,h⟩
  have hcap := (caps hg ha hb hx hy h).2.2.2
  have hlt : 4*delta*(1-delta) < 3/4 := by
    have hh : 0 < (1/4-delta)*(3/4-delta) := mul_pos (by linarith) (by linarith)
    nlinarith only [hh]
  change 0<1-4*P^2+p*k at hx
  change 0<1-4*Q^2+q*k at hy
  change 1-4*Q^2+q*k ≤ 2*(2*delta*(1-delta)) at hcap
  change q*(4*P^2-1)+p*(1-4*Q^2) ≥ (3/4)*p at hs
  have hprod := mul_pos hq hx
  have hprod' := mul_pos hp (show 0<3/4-(1-4*Q^2+q*k) by linarith only [hcap,hlt])
  nlinarith only [hs,hprod,hprod']


def phaseAt (c s d t : ℝ) (i : Fin 4) : ℝ×ℝ :=
  if i=0 then (c,s) else if i=1 then (c,-s) else if i=2 then (d,t) else (d,-t)

private theorem phases_injective {g A B X Y c s d t : ℝ} (ha : 0<A) (hb : 0<B)
    (hx : 0<X) (hy : 0<Y) (h : record g A B X Y c s d t) :
    Function.Injective (phaseAt c s d t) := by
  obtain ⟨hs,ht,hcd⟩ := record_distinct ha hb hx hy h
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [phaseAt] at hij ⊢
  all_goals first
    | exact hcd hij.1
    | exact hcd hij.1.symm
    | exact hs (by linarith only [hij])
    | exact ht (by linarith only [hij])

/-- The two coupled identities characterize the existence of four distinct
reflected coherent phases in the original labels under positive gaps. -/
theorem phase_equivalence {g A B X Y : ℝ} (hg : 0<g) (ha : 0<A) (hb : 0<B)
    (hx : 0<X) (hy : 0<Y) :
    constraints g A B X Y ↔
      ∃ c s d t : ℝ, record g A B X Y c s d t ∧ Function.Injective (phaseAt c s d t) := by
  constructor
  · intro h
    obtain ⟨c,s,d,t,h⟩ := realization hg ha hb hx hy h
    exact ⟨c,s,d,t,h,phases_injective ha hb hx hy h⟩
  · rintro ⟨c,s,d,t,h,_⟩
    exact forward h

end RTDoubleSwap.PhaseConverse
