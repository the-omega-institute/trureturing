/- GID: D5/S3/Analytic/Asymptotics/PhaseResolvedArcThreshold
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PhaseResolvedArcThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exponential phase moments force a sharp arc and a three-point equality support. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Sharp arc threshold for two phase-resolved returns

For a finite law on the unit circle, fixing the second moment to the square
of the first fixes the two independent real second-order moments. Weighting
each occupied point by its distance from the real-part cutoff gives the sharp
arc obstruction. The weighted slack fixes the possible equality support.
-/

open scoped BigOperators

namespace PhaseResolvedArcThreshold

/-- Moments of a finite probability spectrum on the unit circle with real-part
cutoff c. Its complex moments are x + iy and (x + iy)². -/
structure ArcPhaseFit {ι : Type*} [Fintype ι] (c x y : ℝ) (w u v : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  support : ∀ i, c ≤ u i ∧ u i^2 + v i^2 = 1
  firstReal : ∑ i, w i*u i = x
  firstImag : ∑ i, w i*v i = y
  realSquare : ∑ i, w i*u i^2 = x^2+(1-x^2-y^2)/2
  cross : ∑ i, w i*u i*v i = x*y

private theorem cutoff_of_moments {ι : Type*} [Fintype ι] (x y c : ℝ)
    (hint : x^2+y^2 < 1) (w u v : ι → ℝ) (hfit : ArcPhaseFit c x y w u v) :
    let root := Real.sqrt (1-y^2)
    let edge := (x-root)/2
    c ≤ edge ∧ (c = edge → ∀ i, 0 < w i → u i = c ∨ (u i = x-2*c ∧ v i = y)) := by
  let D := (1-x^2-y^2)/2
  let L := x-c
  let Q i := w i * (u i-c)
  let R := L*x+D
  let S := L*y
  let slack i := Q i * ((L*u i-R)^2+(L*v i-S)^2)
  have hD : 0 < D := by dsimp [D]; linarith
  have hQ (i : ι) : 0 ≤ Q i := mul_nonneg (hfit.nonneg i) (sub_nonneg.mpr (hfit.support i).1)
  have hmass : ∑ i, Q i = L := by
    simp only [Q, L, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hfit.firstReal, hfit.mass, one_mul]
  have hreal : ∑ i, Q i * u i = R := by
    calc
      _ = ∑ i, (w i*u i^2 - c*(w i*u i)) := by
        exact Finset.sum_congr rfl fun i _ => by dsimp [Q]; ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hfit.realSquare, hfit.firstReal]
        dsimp [R, L, D]
        ring
  have himag : ∑ i, Q i * v i = S := by
    calc
      _ = ∑ i, (w i*u i*v i - c*(w i*v i)) := by
        exact Finset.sum_congr rfl fun i _ => by dsimp [Q]; ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hfit.cross, hfit.firstImag]
        dsimp [S, L]
        ring
  have hL0 : 0 ≤ L := hmass ▸ Finset.sum_nonneg (fun i _ => hQ i)
  have hL : 0 < L := by
    by_contra! h
    have hLz := le_antisymm h hL0
    have hzero : ∀ i ∈ Finset.univ, Q i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hQ i)).mp (hmass.trans hLz)
    have hz : ∑ i, Q i * u i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hzero i hi, zero_mul]
    rw [hreal] at hz
    dsimp only [R] at hz
    rw [hLz] at hz
    linarith
  have hslack (i : ι) : 0 ≤ slack i :=
    mul_nonneg (hQ i) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsum : (∑ i, slack i) = L*D*(-2*c*L-D) := by
    calc
      _ = ∑ i, ((L^2+R^2+S^2)*Q i - (2*L*R)*(Q i*u i) - (2*L*S)*(Q i*v i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [slack]
        linear_combination (Q i * L^2) * (hfit.support i).2
      _ = L*(L^2-R^2-S^2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        simp_rw [← Finset.mul_sum]
        rw [hmass, hreal, himag]
        ring
      _ = _ := by dsimp [R, S, L, D]; ring
  have hdet : 0 ≤ -2*c*L-D := by
    apply nonneg_of_mul_nonneg_right ?_ (mul_pos hL hD)
    rw [← hsum]
    exact Finset.sum_nonneg fun i _ => hslack i
  have hc : c < 0 := by
    by_contra! hc
    nlinarith only [hdet, hD, mul_nonneg hc hL.le]
  have hrad : 0 ≤ 1-y^2 := by nlinarith only [hint, sq_nonneg x]
  let root := Real.sqrt (1-y^2)
  let edge := (x-root)/2
  have hroot2 : root^2 = 1-y^2 := Real.sq_sqrt hrad
  have hx2c : 0 ≤ x-2*c := by dsimp [L] at hL; linarith
  have hsquared : root^2 ≤ (x-2*c)^2 := by
    dsimp [L,D] at hdet
    nlinarith only [hdet, hroot2]
  have hbound : c ≤ edge := by
    have h := le_of_abs_le (abs_le_of_sq_le_sq hsquared hx2c)
    dsimp [edge]
    linarith
  refine ⟨hbound, ?_⟩
  intro heq i hw
  change c = edge at heq
  have hzero : -2*c*L-D=0 := by
    dsimp [edge] at heq
    have hroot : root = x-2*c := by linarith
    rw [hroot] at hroot2
    dsimp [L,D]
    nlinarith only [hroot2]
  by_cases hi : u i = c
  · exact Or.inl hi
  · right
    have hQpos : 0 < Q i := mul_pos hw (sub_pos.mpr (lt_of_le_of_ne (hfit.support i).1 (Ne.symm hi)))
    have hslack0 : ∑ i, slack i = 0 := by rw [hsum, hzero, mul_zero]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hslack j)).mp
      hslack0 i (Finset.mem_univ _)
    have hg : (L*u i-R)^2+(L*v i-S)^2 = 0 :=
      (mul_eq_zero.mp hz).resolve_left hQpos.ne'
    have h1 : L*u i=R := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      nlinarith only [hg,sq_nonneg (L*v i-S),sq_nonneg (L*u i-R)]
    have h2 : L*v i=S := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      nlinarith only [hg,sq_nonneg (L*v i-S),sq_nonneg (L*u i-R)]
    constructor
    · apply mul_left_cancel₀ hL.ne'
      dsimp only [R] at h1
      nlinarith only [h1,hzero]
    · exact mul_left_cancel₀ hL.ne' h2

private theorem construct_phase_fit (c x y : ℝ) (hxy : x^2+y^2 < 1)
    (hc : c ≤ (x-Real.sqrt (1-y^2))/2) :
    ∃ w u v : Fin 3 → ℝ, ArcPhaseFit c x y w u v := by
  let U := Real.sqrt (1-y^2)
  let d := (x-U)/2
  let q := Real.sqrt (1-d^2)
  let p := (x-d)/(U-d)
  have hU0 : 0 < U := Real.sqrt_pos.2 (by nlinarith [sq_nonneg x])
  have hU2 : U^2 = 1-y^2 := Real.sq_sqrt (by nlinarith [sq_nonneg x])
  have hxU : |x| < U := (sq_lt_sq₀ (abs_nonneg x) hU0.le).1 (by
    rw [sq_abs, hU2]
    linarith)
  have hxrange := abs_lt.mp hxU
  have hd0 : d < 0 := by dsimp only [d]; linarith [hxrange.2]
  have hdU : -U < d := by dsimp only [d]; linarith [hxrange.1]
  have hd2 : d^2 < U^2 := by
    have h : |d| < U := abs_lt.mpr ⟨hdU, hd0.trans hU0⟩
    simpa using (sq_lt_sq₀ (abs_nonneg d) hU0.le).2 h
  have hq0 : 0 < q := Real.sqrt_pos.2 (by nlinarith [sq_nonneg y])
  have hq2 : q^2 = 1-d^2 := Real.sq_sqrt (by nlinarith [sq_nonneg y])
  have hyq : |y| < q := (sq_lt_sq₀ (abs_nonneg y) hq0.le).1 (by
    rw [sq_abs, hq2]
    linarith)
  have hden : 0 < U-d := sub_pos.mpr (hd0.trans hU0)
  have hp0 : 0 ≤ p := div_nonneg (by dsimp only [d]; linarith [hxrange.1]) hden.le
  have hp1 : p ≤ 1 := (div_le_one hden).2 (by linarith [hxrange.2])
  have hpEq : p*(U-d) = x-d := div_mul_cancel₀ _ hden.ne'
  have hyRange := abs_lt.mp hyq
  have hplus : 0 ≤ 1+y/q := by
    have hh : -1 ≤ y/q := (le_div_iff₀ hq0).2 (by linarith [hyRange.1])
    linarith
  have hminus : 0 ≤ 1-y/q := by
    have hh : y/q ≤ 1 := (div_le_iff₀ hq0).2 (by linarith [hyRange.2])
    linarith
  let P := (1-p)*(1+y/q)/2
  let N := (1-p)*(1-y/q)/2
  have hP0 : 0 ≤ P := div_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hplus) (by norm_num)
  have hN0 : 0 ≤ N := div_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hminus) (by norm_num)
  have hsum : P+N = 1-p := by dsimp only [P,N]; ring
  have hdiff : (P-N)*q = (1-p)*y := by
    calc
      _ = (1-p)*((y/q)*q) := by dsimp only [P,N]; ring
      _ = _ := by rw [div_mul_cancel₀ _ hq0.ne']
  have hmean : p*U+(1-p)*d = x := by linarith
  have hvariance : p*U^2+(1-p)*d^2 = x^2+(1-x^2-y^2)/2 := by
    calc
      _ = (p*(U-d))*(U+d)+d^2 := by ring
      _ = (x-d)*(U+d)+d^2 := by rw [hpEq]
      _ = x^2+(U^2-x^2)/2 := by dsimp only [d]; ring
      _ = _ := by rw [hU2]; ring
  let w : Fin 3 → ℝ := ![p,P,N]
  let u : Fin 3 → ℝ := ![U,d,d]
  let v : Fin 3 → ℝ := ![y,q,-q]
  refine ⟨w,u,v,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    fin_cases i
    · exact hp0
    · exact hP0
    · exact hN0
  · rw [Fin.sum_univ_three]
    change p+P+N = 1
    linarith
  · intro i
    fin_cases i
    · change c ≤ U ∧ U^2+y^2=1
      exact ⟨hc.trans (hd0.trans hU0).le, by linarith⟩
    · change c ≤ d ∧ d^2+q^2=1
      exact ⟨hc, by linarith⟩
    · change c ≤ d ∧ d^2+(-q)^2=1
      exact ⟨hc, by nlinarith⟩
  · rw [Fin.sum_univ_three]
    change p*U+P*d+N*d = x
    rw [add_assoc, ← add_mul, hsum]
    exact hmean
  · rw [Fin.sum_univ_three]
    change p*y+P*q+N*(-q) = y
    calc
      _ = p*y + (P-N)*q := by ring
      _ = y := by rw [hdiff]; ring
  · rw [Fin.sum_univ_three]
    change p*U^2+P*d^2+N*d^2 = x^2+(1-x^2-y^2)/2
    rw [add_assoc, ← add_mul, hsum]
    exact hvariance
  · rw [Fin.sum_univ_three]
    change p*U*y+P*d*q+N*d*(-q) = x*y
    calc
      _ = p*U*y+d*((P-N)*q) := by ring
      _ = (p*U+(1-p)*d)*y := by rw [hdiff]; ring
      _ = _ := by rw [hmean]

/-- Exact arc feasibility for an exponential relation between two phase-resolved
moments, with three-slot attainment and an occupied-support condition at equality. -/
theorem phase_resolved_arc_threshold (x y c : ℝ) (hint : x^2+y^2 < 1) :
    let root := Real.sqrt (1-y^2)
    let edge := (x-root)/2
    (∀ {ι : Type u} [Fintype ι] (w u v : ι → ℝ), ArcPhaseFit c x y w u v →
      c ≤ edge ∧ (c = edge → ∀ i, 0 < w i → u i = c ∨ (u i = x-2*c ∧ v i = y))) ∧
    (c ≤ edge → ∃ w u v : Fin 3 → ℝ, ArcPhaseFit c x y w u v) := by
  exact ⟨fun w u v hfit => cutoff_of_moments x y c hint w u v hfit,
    construct_phase_fit c x y hint⟩

end PhaseResolvedArcThreshold
