/- GID: D5/S3/Analytic/GapMomentFeasibility
   generality: G
   mirror-B: D5/B/S3/Analytic/GapMomentFeasibility
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: realize the full second-moment ray over a gap with three nodes -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.GapMomentFeasibility

open scoped BigOperators

/-- A prescribed mean and second moment realized by finitely many points of a dictionary. -/
def Feasible (s : Set ℝ) (v m : ℝ) : Prop :=
  ∃ (n : ℕ) (x w : Fin n → ℝ), (∀ i, x i ∈ s) ∧ (∀ i, 0 ≤ w i) ∧
    ∑ i, w i = 1 ∧ ∑ i, w i * x i = v ∧ ∑ i, w i * x i^2 = m

/-- Every law on a dictionary missing the open gap lies above its moment chord. -/
theorem chord_le {s : Set ℝ} {p q v m : ℝ} (hpq : p < q)
    (hgap : ∀ x ∈ s, x ≤ p ∨ q ≤ x) (h : Feasible s v m) : (p+q)*v-p*q ≤ m := by
  obtain ⟨n,x,w,hx,hw,h1,hv,hm⟩ := h
  have nonneg : 0 ≤ ∑ i, w i * ((x i-p)*(x i-q)) := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    rcases hgap _ (hx i) with hi|hi
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi) (sub_nonpos.mpr (hi.trans hpq.le))
    · exact mul_nonneg (sub_nonneg.mpr (hpq.le.trans hi)) (sub_nonneg.mpr hi)
  have hsum : (∑ i, w i * ((x i-p)*(x i-q))) = m - v*(p+q) + (p*q) := by
    calc
      _ = ∑ i, (w i*x i^2 - (w i*x i)*(p+q) + w i*(p*q)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
                        ← Finset.sum_mul, h1,hv,hm,one_mul]
  linarith

/-- Three nodes realize every target second moment between the two chords at the fixed mean. -/
theorem three_node_weights {p v q r m : ℝ} (hp : p < v) (hq : v < q) (hr : q < r)
    (hl : (p+q)*v-p*q ≤ m) (hu : m ≤ (p+r)*v-p*r) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c=1 ∧
      a*p+b*q+c*r=v ∧ a*p^2+b*q^2+c*r^2=m := by
  have hpq : 0 < q-p := sub_pos.mpr (hp.trans hq)
  have hpr : 0 < r-p := sub_pos.mpr ((hp.trans hq).trans hr)
  have hqr : 0 < r-q := sub_pos.mpr hr
  let a := (m-(q+r)*v+q*r)/((q-p)*(r-p))
  let b := ((p+r)*v-p*r-m)/((q-p)*(r-q))
  let c := (m-(p+q)*v+p*q)/((r-p)*(r-q))
  refine ⟨a,b,c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply div_nonneg _ (mul_nonneg hpq.le hpr.le)
    nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) hpr.le]
  · exact div_nonneg (by linarith) (mul_nonneg hpq.le hqr.le)
  · exact div_nonneg (by linarith) (mul_nonneg hpr.le hqr.le)
  all_goals dsimp [a,b,c]
  all_goals
    field_simp [ne_of_gt hpq, ne_of_gt hpr, ne_of_gt hqr]
    ring

/-- On an unbounded dictionary, for a mean strictly inside an adjacent gap, the closed upper
ray starting at the chord consists exactly of the finite-law feasible second moments. -/
theorem feasible_iff_chord {s : Set ℝ} {p v q m : ℝ} (hp : p < v) (hq : v < q)
    (hpS : p ∈ s) (hqS : q ∈ s) (hgap : ∀ x ∈ s, x ≤ p ∨ q ≤ x)
    (hunbounded : ∀ b : ℝ, ∃ r ∈ s, b < r) :
    Feasible s v m ↔ (p+q)*v-p*q ≤ m := by
  refine ⟨chord_le (hp.trans hq) hgap, fun hl => ?_⟩
  obtain ⟨r,hrS,hr⟩ := hunbounded (max q ((m-p*v)/(v-p)))
  have hqr := lt_of_le_of_lt (le_max_left _ _) hr
  have hh := (div_lt_iff₀ (sub_pos.mpr hp)).1 (lt_of_le_of_lt (le_max_right _ _) hr)
  have hu : m ≤ (p+r)*v-p*r := by linarith
  obtain ⟨a,b,c,ha,hb,hc,h1,hv,hm⟩ := three_node_weights hp hq hqr hl hu
  refine ⟨3, ![p,q,r], ![a,b,c], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption
  all_goals simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  all_goals linarith

end D5.S3.Analytic.GapMomentFeasibility
