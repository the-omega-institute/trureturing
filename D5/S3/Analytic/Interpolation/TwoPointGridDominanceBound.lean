/- GID: D5/S3/Analytic/Interpolation/TwoPointGridDominanceBound
   generality: G
   mirror-B: D5/B/S3/Analytic/Interpolation/TwoPointGridDominanceBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fractional rows and ordered fills obey the distance envelope. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Analytic.Interpolation.TwoPointGridDominance

open Set
open scoped BigOperators

noncomputable section

namespace D5.S3.Analytic.Interpolation.TwoPointGridDominanceBound

open TwoPointGridDominance

private theorem logValue_strictMono : StrictMonoOn logValue (Ioi 0) := by
  intro x hx y hy hxy
  apply Real.log_lt_log
  · exact sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hx))
  · exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg hxy)) 1

theorem psiTwo_mono_mean {m n V : ℝ} (hmn : m ≤ n)
    (hL : Real.sqrt (V / 2) < m) : psiTwo m V ≤ psiTwo n V :=
  TwoPointGridDominance.psiTwo_mono_mean hmn hL

private theorem logValue_strictConcave : StrictConcaveOn ℝ (Ioi 0) logValue := by
  have hlog := LogOneSubExpDerivatives.log_one_sub_exp_derivatives
  apply strictConcaveOn_of_deriv2_neg (convex_Ioi 0) hlog.1.continuousOn
  intro x hx
  have hxpos : 0 < x := interior_subset hx
  have hsecond := (hlog.2 x hxpos).2.1
  have he : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hxpos)
  have hneg : -Real.exp x / (Real.exp x - 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos x)) (sq_pos_of_pos he)
  simpa only [logValue, iteratedDeriv_succ, iteratedDeriv_zero,
    Function.iterate_succ_apply, Function.iterate_zero, id_eq] using hsecond.trans_lt hneg

theorem pair_value_spread {m r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hRm : R < m) :
    logValue (m - R) + logValue (m + R) ≤ logValue (m - r) + logValue (m + r) :=
  TwoPointGridDominance.pair_value_spread hr hrR hRm

/-- The inner secant and the fixed coordinate have exactly the two-node quadratic moments. -/
theorem inner_secant_quadratic_moments (m v s A B C : ℝ) (hv : 0 < v) (hs : |s| < v) :
    let θ := 2 * (v + s) / (3 * v + s)
    let P := fun x => A + B * (x - (m - v)) + C * (x - (m - v)) ^ 2
    (1 - θ) * P (m - 2 * v - s) + θ * P (m + v) + P (m - s) =
      P (m - v) + P (m + v) :=
  TwoPointGridDominance.inner_secant_quadratic_moments m v s A B C hv hs

theorem inner_secant_bound {m v s : ℝ} (hv : 0 < v) (hs : |s| < v)
    (hc : 0 < m - 2 * v - s) :
    let θ := 2 * (v + s) / (3 * v + s)
    (1 - θ) * logValue (m - 2 * v - s) + θ * logValue (m + v) + logValue (m - s) ≤
      logValue (m - v) + logValue (m + v) :=
  TwoPointGridDominance.inner_secant_bound hv hs hc

theorem pair_bound {x y V : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hV : V ≤ (x - y) ^ 2 / 2) :
    logValue x + logValue y ≤ psiTwo ((x + y) / 2) V :=
  TwoPointGridDominance.pair_bound hx hy hV

theorem secant_contract {c d C D z θ : ℝ}
    (hc : 0 < c) (hcd : c < d) (hcC : c ≤ C) (hCD : C < D) (hDd : D ≤ d)
    (hz : z ∈ Icc C D) (hθ : θ ∈ Icc 0 1) (hmean : (1 - θ) * c + θ * d = z) :
    (1 - θ) * logValue c + θ * logValue d ≤
      (1 - (z - C) / (D - C)) * logValue C + (z - C) / (D - C) * logValue D :=
  TwoPointGridDominance.secant_contract hc hcd hcC hCD hDd hz hθ hmean

theorem fractional_row_bound {c d t u M₀ M₁ θ : ℝ}
    (hc : 0 < c) (hcd : c < d) (ht : 0 < t)
    (hM : M₀ < M₁)
    (htwo : {p : ℝ × ℝ | (p.1 = c ∨ p.1 = d) ∧ (p.2 = t ∨ p.2 = u) ∧
      M₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ M₁}.Nontrivial)
    (hθ : θ ∈ Ioo 0 1) (hbudget : (1 - θ) * c + θ * d + t = M₁) :
    (1 - θ) * logValue c + θ * logValue d + logValue t ≤
      psiTwo (M₁ / 2) (gridDistance (M₀ / 2) (M₁ / 2) c d ^ 2 +
        gridDistance (M₀ / 2) (M₁ / 2) t u ^ 2) :=
  TwoPointGridDominance.fractional_row_bound hc hcd ht hM htwo hθ hbudget

theorem actual_pair_bound {c d t u x y M₀ M₁ : ℝ}
    (hx : x = c ∨ x = d) (hy : y = t ∨ y = u)
    (hxpos : 0 < x) (hypos : 0 < y) (hlo : M₀ ≤ x + y) (hhi : x + y ≤ M₁) :
    logValue x + logValue y ≤ psiTwo (M₁ / 2)
      (gridDistance (M₀ / 2) (M₁ / 2) c d ^ 2 +
        gridDistance (M₀ / 2) (M₁ / 2) t u ^ 2) := by
  let m := (x + y) / 2
  let V := gridDistance (M₀ / 2) (M₁ / 2) c d ^ 2 +
    gridDistance (M₀ / 2) (M₁ / 2) t u ^ 2
  have hm : m ∈ Icc (M₀ / 2) (M₁ / 2) :=
    ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hxD := gridDistance_le hx hm
  have hyD := gridDistance_le hy hm
  have hx2 : gridDistance (M₀ / 2) (M₁ / 2) c d ^ 2 ≤ (x - m) ^ 2 := by
    nlinarith [sq_abs (x - m), gridDistance_nonneg (M₀ / 2) (M₁ / 2) c d]
  have hy2 : gridDistance (M₀ / 2) (M₁ / 2) t u ^ 2 ≤ (y - m) ^ 2 := by
    nlinarith [sq_abs (y - m), gridDistance_nonneg (M₀ / 2) (M₁ / 2) t u]
  have hV : V ≤ (x - y) ^ 2 / 2 := by dsimp [V, m] at *; nlinarith
  have hL : Real.sqrt (V / 2) < m := by
    apply (Real.sqrt_lt' (by dsimp [m]; linarith : 0 < m)).mpr
    dsimp [m]
    nlinarith [mul_pos hxpos hypos]
  exact (pair_bound hxpos hypos hV).trans (psiTwo_mono_mean hm.2 hL)

private theorem closed_row_bound {c d t u M₀ M₁ θ : ℝ}
    (hc : 0 < c) (hcd : c < d) (ht : 0 < t) (hM : M₀ < M₁)
    (htwo : {p : ℝ × ℝ | (p.1 = c ∨ p.1 = d) ∧ (p.2 = t ∨ p.2 = u) ∧
      M₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ M₁}.Nontrivial)
    (hθ : θ ∈ Icc 0 1) (hbudget : (1 - θ) * c + θ * d + t = M₁) :
    (1 - θ) * logValue c + θ * logValue d + logValue t ≤
      psiTwo (M₁ / 2) (gridDistance (M₀ / 2) (M₁ / 2) c d ^ 2 +
        gridDistance (M₀ / 2) (M₁ / 2) t u ^ 2) := by
  rcases hθ.1.eq_or_lt with hzero | hpos
  · have hz : θ = 0 := hzero.symm
    simp only [hz, sub_zero, one_mul, zero_mul, add_zero] at hbudget ⊢
    exact actual_pair_bound (Or.inl (Eq.refl c)) (Or.inl (Eq.refl t)) hc ht
      (by linarith) hbudget.le
  rcases hθ.2.eq_or_lt with hone | hlt
  · simp only [hone, sub_self, zero_mul, one_mul, zero_add] at hbudget ⊢
    exact actual_pair_bound (Or.inr (Eq.refl d)) (Or.inl (Eq.refl t)) (hc.trans hcd) ht
      (by linarith) hbudget.le
  exact fractional_row_bound hc hcd ht hM htwo ⟨hpos, hlt⟩ hbudget

theorem ordered_fill_bound {c d t u M₀ M₁ : ℝ}
    (hc : 0 < c) (hcd : c < d) (ht : 0 < t) (htu : t < u) (hM : M₀ < M₁)
    (hbase : c + t ≤ M₁)
    (htwo : {p : ℝ × ℝ | (p.1 = c ∨ p.1 = d) ∧ (p.2 = t ∨ p.2 = u) ∧
      M₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ M₁}.Nontrivial) :
    logValue c + logValue t + Knapsack.FractionalKnapsackDual.objective
      ![logValue d - logValue c, logValue u - logValue t]
      (Knapsack.FractionalKnapsackDual.greedyFill ![d - c, u - t] [0, 1]
        (M₁ - c - t)) ≤ psiTwo (M₁ / 2)
          (gridDistance (M₀ / 2) (M₁ / 2) c d ^ 2 +
            gridDistance (M₀ / 2) (M₁ / 2) t u ^ 2) := by
  have hswap : {p : ℝ × ℝ | (p.1 = t ∨ p.1 = u) ∧ (p.2 = d ∨ p.2 = c) ∧
      M₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ M₁}.Nontrivial := by
    obtain ⟨⟨x, y⟩, hx, ⟨z, w⟩, hz, hne⟩ := htwo
    refine ⟨(y, x), ?_, (w, z), ?_, ?_⟩
    · exact ⟨hx.2.1, hx.1.symm, by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
    · exact ⟨hz.2.1, hz.1.symm, by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
    · intro he
      apply hne
      have hp := Prod.mk.inj he
      exact Prod.ext hp.2 hp.1
  by_cases hfirst : d - c ≤ M₁ - c - t
  · by_cases hsecond : u - t ≤ M₁ - c - t - (d - c)
    · obtain ⟨⟨x, y⟩, hx, _, _, _⟩ := htwo
      have hxle : x ≤ d := hx.1.elim (fun h => h.le.trans hcd.le) (fun h => h.le)
      have hyle : y ≤ u := hx.2.1.elim (fun h => h.le.trans htu.le) (fun h => h.le)
      have hh := actual_pair_bound (c := c) (d := d) (t := t) (u := u)
        (Or.inr (Eq.refl d)) (Or.inr (Eq.refl u))
        (hc.trans hcd) (ht.trans htu) (M₀ := M₀) (M₁ := M₁)
        (by linarith [hx.2.2.1]) (by linarith)
      convert hh using 1 <;>
        simp [Knapsack.FractionalKnapsackDual.objective,
          Knapsack.FractionalKnapsackDual.greedyFill, Fin.sum_univ_two, hfirst, hsecond] <;> ring
    · have hθ : (M₁ - c - t - (d - c)) / (u - t) ∈ Icc (0 : ℝ) 1 := by
        exact ⟨div_nonneg (by linarith) (sub_pos.mpr htu).le,
          (div_le_one (sub_pos.mpr htu)).mpr (by linarith)⟩
      have hb : (1 - (M₁ - c - t - (d - c)) / (u - t)) * t +
          (M₁ - c - t - (d - c)) / (u - t) * u + d = M₁ := by
        field_simp [sub_ne_zero.mpr htu.ne']
        <;> ring
      have hh := closed_row_bound ht htu (hc.trans hcd) hM hswap hθ hb
      have hdist : gridDistance (M₀ / 2) (M₁ / 2) d c =
          gridDistance (M₀ / 2) (M₁ / 2) c d := min_comm _ _
      rw [hdist, add_comm (_ ^ 2) (_ ^ 2)] at hh
      convert hh using 1 <;>
        simp [Knapsack.FractionalKnapsackDual.objective,
          Knapsack.FractionalKnapsackDual.greedyFill, Fin.sum_univ_two, hfirst, hsecond] <;> ring
  · have hθ : (M₁ - c - t) / (d - c) ∈ Icc (0 : ℝ) 1 := by
      exact ⟨div_nonneg (by linarith) (sub_pos.mpr hcd).le,
        (div_le_one (sub_pos.mpr hcd)).mpr (by linarith)⟩
    have hb : (1 - (M₁ - c - t) / (d - c)) * c + (M₁ - c - t) / (d - c) * d + t = M₁ := by
      field_simp [sub_ne_zero.mpr hcd.ne']
      <;> ring
    have hh := closed_row_bound hc hcd ht hM htwo hθ hb
    convert hh using 1 <;>
      simp [Knapsack.FractionalKnapsackDual.objective,
        Knapsack.FractionalKnapsackDual.greedyFill, Fin.sum_univ_two, hfirst] <;> ring

#print axioms psiTwo_mono_mean
#print axioms pair_value_spread
#print axioms inner_secant_quadratic_moments
#print axioms inner_secant_bound
#print axioms pair_bound
#print axioms secant_contract
#print axioms fractional_row_bound
#print axioms actual_pair_bound
#print axioms ordered_fill_bound

end D5.S3.Analytic.Interpolation.TwoPointGridDominanceBound
