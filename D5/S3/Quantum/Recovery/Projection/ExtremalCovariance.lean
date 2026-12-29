/- GID: D5/S3/Quantum/Recovery/Projection/ExtremalCovariance
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/ExtremalCovariance
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Matrix.Basic, mathlib/module/Mathlib.Basic.Real.Basic, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Tactic.Positivity]
   utility: none
   digest: Finite weighted covariance and extremal deficiency bounds. -/
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 100000
open scoped BigOperators

namespace D5.S3.Quantum.Recovery.Projection.ExtremalCovariance

variable {I : Type*} [Fintype I]

private theorem weighted_covariance (a g : I → ℝ) (h : (∑ i, a i * g i)=0) :
    (∑ i, a i*(1+g i)*g i) = ∑ i, a i*(g i)^2 := by
  have he : ∀ i, a i*(1+g i)*g i = a i*g i + a i*(g i)^2 := by
    intro i
    ring
  simp_rw [he, Finset.sum_add_distrib, h, zero_add]

private theorem floor_moment_comparison (l b g : ℝ) (hg : g ≤ 0) (hl : l ≤ b) :
    g*b ≤ g*l := by
  exact mul_le_mul_of_nonpos_left hl hg

private theorem finite_covariance_bound (a g l : I → ℝ) (j : I) (t d : ℝ)
    (hlin : ∑ i,a i*g i=0)
    (hphys : ∑ i,g i*l i=0)
    (hown : l j = a j*t*d)
    (hcross : ∀ i, i ≠ j → a i*(1+g i)*g i ≤ g i*l i) :
    (∑ i, a i*(g i)^2) ≤ a j*g j*(1+g j-t*d) := by
  classical
  have hle : ∑ i ∈ Finset.univ.erase j, a i*(1+g i)*g i ≤
      ∑ i ∈ Finset.univ.erase j, g i*l i := by
    apply Finset.sum_le_sum
    intro i hi
    exact hcross i (Finset.ne_of_mem_erase hi)
  have hb := Finset.sum_erase_add (Finset.univ : Finset I)
    (fun i => a i*(1+g i)*g i) (Finset.mem_univ j)
  have hp := Finset.sum_erase_add (Finset.univ : Finset I)
    (fun i => g i*l i) (Finset.mem_univ j)
  rw [weighted_covariance a g hlin] at hb
  rw [hphys,hown] at hp
  nlinarith

private theorem weighted_axis_covariance (P Q U V delta : ℝ)
    (hPQ : P*Q=delta) (hbal : U*P=V*Q) :
    U*P^4+V*delta^2=U*P^2*(P^2+delta) := by
  have hv : V*(P*Q)^2 = (V*Q)*(P^2*Q) := by ring
  rw [← hbal] at hv
  rw [← hPQ,hv]
  ring

private theorem axis_deficiency_bound (a N g delta t d S : ℝ)
    (hd : delta=1-t)
    (h : N*g*(g+delta)+S≤a*g*(1+g-t*d)) :
    (N-a)*g*(g+delta)+S≤a*g*t*(1-d) := by
  rw [hd] at *
  nlinarith

private theorem full_rank_nonnegative_remainder_zero (a N g delta t S : ℝ)
    (hN : a≤N) (hg : 0≤g) (hd : 0≤delta) (hS : 0≤S)
    (h : (N-a)*g*(g+delta)+S≤a*g*t*(1-1)) :
    S=0 := by
  have hp : 0 ≤ (N-a)*g*(g+delta) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hN) hg) (add_nonneg hg hd)
  nlinarith

private theorem reciprocal_product_excludes_two_floor (Pa Qa Pb Qb rho delta : ℝ)
    (hp : Pa*Qa=delta) (hq : Pb*Qb=delta) (hd : 0<delta) (hr : rho^2<1) :
    (Pa*Pb*rho)*(Qa*Qb*rho)<delta^2 := by
  calc
    _ = (Pa*Qa)*(Pb*Qb)*rho^2 := by ring
    _ = delta^2*rho^2 := by rw [hp,hq]; ring
    _ < delta^2 := by
      have hpos : 0 < delta^2 := by positivity
      simpa using (mul_lt_mul_of_pos_left hr hpos)

variable [DecidableEq I]

/-- The two off-axis price-side sums in normalized finite coordinates. -/
def offAxisCovariance (a g : I → ℝ) (A B : Finset I) : ℝ :=
  (∑ i ∈ A, a i*(g i)^2) + ∑ i ∈ B, a i*(g i)^2


private theorem axis_covariance_decomposition (a g : I → ℝ)
    (S O A B : Finset I) (P delta U V : ℝ)
    (hS : ∀ i ∈ S, g i=P^2) (hO : ∀ i ∈ O, g i= -delta)
    (hU : U=∑ i ∈ S, a i) (hV : V=∑ i ∈ O, a i)
    (hSO : Disjoint S O) (hAB : Disjoint A B)
    (hdisj : Disjoint (S ∪ O) (A ∪ B))
    (hcover : (S ∪ O) ∪ (A ∪ B) = Finset.univ) :
    (∑ i,a i*(g i)^2)=U*P^4+V*delta^2+offAxisCovariance a g A B := by
  have hs : (∑ i ∈ S, a i*(g i)^2)=U*P^4 := by
    rw [hU, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hS i hi]
    ring
  have ho : (∑ i ∈ O, a i*(g i)^2)=V*delta^2 := by
    rw [hV, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hO i hi]
    ring
  rw [← hcover, Finset.sum_union hdisj, Finset.sum_union hSO,
    Finset.sum_union hAB, hs, ho]
  rfl

/-- The explicit disjoint finite partition gives the own-axis reciprocal pair and
both normalized off-axis price-side sums. The cross budget is either exact or
a floor upper bound with nonpositive slack. -/
theorem extremal_covariance_deficiency (a g l : I → ℝ) (j : I)
    (S O A B : Finset I) (P Q U V delta t d : ℝ)
    (hd : delta=1-t) (hPQ : P*Q=delta) (hbal : U*P=V*Q)
    (hj : g j=P^2)
    (hlin : ∑ i,a i*g i=0) (hphys : ∑ i,g i*l i=0)
    (hown : l j=a j*t*d)
    (hcross : ∀ i, i ≠ j → l i=a i*(1+g i) ∨
      (g i≤0 ∧ l i≤a i*(1+g i)))
    (hS : ∀ i ∈ S, g i=P^2) (hO : ∀ i ∈ O, g i= -delta)
    (hUeq : U=∑ i ∈ S, a i) (hVeq : V=∑ i ∈ O, a i)
    (hSO : Disjoint S O) (hAB : Disjoint A B)
    (hdisj : Disjoint (S ∪ O) (A ∪ B))
    (hcover : (S ∪ O) ∪ (A ∪ B) = Finset.univ) :
    (U-a j)*g j*(g j+delta)+offAxisCovariance a g A B ≤
      a j*g j*t*(1-d) := by
  have hc : ∀ i, i ≠ j → a i*(1+g i)*g i ≤ g i*l i := by
    intro i hi
    rcases hcross i hi with he | ⟨hg,hl⟩
    · rw [he]
      exact le_of_eq (mul_comm _ _)
    · calc
        _ = g i*(a i*(1+g i)) := mul_comm _ _
        _ ≤ g i*l i := floor_moment_comparison _ _ _ hg hl
  have hb := finite_covariance_bound a g l j t d hlin hphys hown hc
  have hdecomp := axis_covariance_decomposition a g S O A B P delta U V
    hS hO hUeq hVeq hSO hAB hdisj hcover
  rw [hdecomp, weighted_axis_covariance P Q U V delta hPQ hbal, ← hj] at hb
  exact axis_deficiency_bound (a j) U (g j) delta t d
    (offAxisCovariance a g A B) hd hb

omit [Fintype I] in
private theorem offAxisCovariance_zero (a g : I → ℝ) (A B : Finset I)
    (ha : ∀ i ∈ A ∪ B, 0<a i) (h : offAxisCovariance a g A B=0) :
    ∀ i ∈ A ∪ B, g i=0 := by
  classical
  have hA : ∀ i ∈ A, 0≤a i*(g i)^2 := by
    intro i hi
    exact mul_nonneg (ha i (Finset.mem_union_left B hi)).le (sq_nonneg _)
  have hB : ∀ i ∈ B, 0≤a i*(g i)^2 := by
    intro i hi
    exact mul_nonneg (ha i (Finset.mem_union_right A hi)).le (sq_nonneg _)
  have hAn := Finset.sum_nonneg hA
  have hBn := Finset.sum_nonneg hB
  unfold offAxisCovariance at h
  have hAz : (∑ i ∈ A, a i*(g i)^2)=0 := by linarith
  have hBz : (∑ i ∈ B, a i*(g i)^2)=0 := by linarith
  intro i hi
  have hz : a i*(g i)^2=0 := by
    rcases Finset.mem_union.mp hi with hia | hib
    · exact (Finset.sum_eq_zero_iff_of_nonneg hA).mp hAz i hia
    · exact (Finset.sum_eq_zero_iff_of_nonneg hB).mp hBz i hib
  rcases mul_eq_zero.mp hz with he | he
  · exact False.elim ((ne_of_gt (ha i hi)) he)
  · nlinarith only [he]

/-- The composed full-rank endpoint uses the supplied moments, reciprocal axis
decomposition, and positivity on the two off-axis sides. -/
theorem full_rank_off_axis_zero (a g l : I → ℝ) (j : I)
    (S O A B : Finset I) (P Q U V delta t : ℝ)
    (hd : delta=1-t) (hPQ : P*Q=delta) (hbal : U*P=V*Q)
    (hj : g j=P^2) (hdelta : 0≤delta) (hU : a j≤U)
    (ha : ∀ i ∈ A ∪ B, 0<a i)
    (hlin : ∑ i,a i*g i=0) (hphys : ∑ i,g i*l i=0)
    (hown : l j=a j*t)
    (hcross : ∀ i, i ≠ j → l i=a i*(1+g i) ∨
      (g i≤0 ∧ l i≤a i*(1+g i)))
    (hS : ∀ i ∈ S, g i=P^2) (hO : ∀ i ∈ O, g i= -delta)
    (hUeq : U=∑ i ∈ S, a i) (hVeq : V=∑ i ∈ O, a i)
    (hSO : Disjoint S O) (hAB : Disjoint A B)
    (hdisj : Disjoint (S ∪ O) (A ∪ B))
    (hcover : (S ∪ O) ∪ (A ∪ B) = Finset.univ) :
    ∀ i ∈ A ∪ B, g i=0 := by
  classical
  have hb := extremal_covariance_deficiency a g l j S O A B P Q U V delta t 1
    hd hPQ hbal hj hlin hphys (by simpa using hown) hcross hS hO hUeq hVeq hSO hAB hdisj hcover
  have hScov : 0≤offAxisCovariance a g A B := by
    unfold offAxisCovariance
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (ha i (Finset.mem_union_left B hi)).le (sq_nonneg _)
    · apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (ha i (Finset.mem_union_right A hi)).le (sq_nonneg _)
  have hg : 0≤g j := by rw [hj]; exact sq_nonneg _
  have hz := full_rank_nonnegative_remainder_zero
    (a j) U (g j) delta t (offAxisCovariance a g A B) hU hg hdelta hScov hb
  exact offAxisCovariance_zero a g A B ha hz

/-- Two reciprocal opposite-floor inequalities cannot both hold when the
squared directional cosine is strictly below one. -/
theorem reciprocal_floor_obstruction (Pa Qa Pb Qb rho delta : ℝ)
    (hp : Pa*Qa=delta) (hq : Pb*Qb=delta) (hd : 0<delta) (hr : rho^2<1) :
    Pa*Pb*rho < delta ∨ Qa*Qb*rho < delta := by
  by_contra h
  have h1 : delta ≤ Pa*Pb*rho := le_of_not_gt (fun hh => h (Or.inl hh))
  have h2 : delta ≤ Qa*Qb*rho := le_of_not_gt (fun hh => h (Or.inr hh))
  have hb := reciprocal_product_excludes_two_floor Pa Qa Pb Qb rho delta hp hq hd hr
  have hl := mul_le_mul h1 h2 hd.le (le_trans hd.le h1)
  exact (not_lt_of_ge (by simpa [pow_two] using hl)) hb

end D5.S3.Quantum.Recovery.Projection.ExtremalCovariance
