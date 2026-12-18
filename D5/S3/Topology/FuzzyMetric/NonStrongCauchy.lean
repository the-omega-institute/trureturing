/- GID: D5/S3/Topology/FuzzyMetric/NonStrongCauchy
   generality: I
   mirror-B: D5/B/S3/Topology/FuzzyMetric/NonStrongCauchy
   mirror-E: none(waiver:exact-counterexample-without-experimental-evidence)
   anchors: [arxiv/2609.03372v1]
   utility: none
   digest: A non-strong three-point metric where strict fuzzy contraction forces constancy. -/

module

public import D5.S3.Topology.FuzzyMetric.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

/-! A negative answer to structural necessity in Xu, Ji and Qiu,
arXiv:2609.03372v1, Problem 4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace D5.S3.Topology.FuzzyMetric

/-- Three points with squared coordinate separation in the denominator. -/
noncomputable def threePointMetric (i j : Fin 3) (t : ℝ) : ℝ :=
  t / (t + ((i.val : ℝ) - (j.val : ℝ)) ^ 2)

private theorem three_point_reciprocal (i j : Fin 3) {t : ℝ} (ht : 0 < t) :
    threePointMetric i j t = 1 / (1 + ((i.val : ℝ) - (j.val : ℝ)) ^ 2 / t) := by
  unfold threePointMetric
  have hd : 0 < t + ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := by positivity
  field_simp

private theorem three_point_product : GV product.op threePointMetric where
  nonempty := ⟨0⟩
  range i j t ht := by
    unfold threePointMetric
    exact ⟨by positivity, (div_le_one (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _))⟩
  eq_one i j t ht := by
    unfold threePointMetric
    rw [div_eq_iff (by positivity : t + ((i.val : ℝ) - (j.val : ℝ)) ^ 2 ≠ 0), one_mul]
    constructor
    · intro h
      have hz : ((i.val : ℝ) - (j.val : ℝ)) ^ 2 = 0 := by linarith
      have heq : (i.val : ℝ) = (j.val : ℝ) := sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp hz)
      exact Fin.ext (Nat.cast_inj.mp heq)
    · rintro rfl
      simp
  symm i j t _ := by unfold threePointMetric; ring
  triangle i j k t s ht hs := by
    let a : ℝ := (i.val : ℝ) - (j.val : ℝ)
    let b : ℝ := (j.val : ℝ) - (k.val : ℝ)
    have hsq : (a + b)^2 / (t + s) ≤ a^2/t + b^2/s := by
      simpa only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        using Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (Fin 2)) ![a, b]
          (g := ![t, s]) (by intro q _; fin_cases q <;> assumption)
    have hab : a + b = (i.val : ℝ) - (k.val : ℝ) := by dsimp [a, b]; ring
    change threePointMetric i j t * threePointMetric j k s ≤ threePointMetric i k (t + s)
    rw [three_point_reciprocal i j ht, three_point_reciprocal j k hs,
      three_point_reciprocal i k (add_pos ht hs), ← hab]
    change (1 / (1 + a^2/t)) * (1 / (1 + b^2/s)) ≤ 1 / (1 + (a+b)^2/(t+s))
    rw [← mul_div_mul_comm, one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    have hcross : 0 ≤ (a^2/t) * (b^2/s) := by positivity
    nlinarith only [hsq, hcross]
  continuous i j := by
    unfold threePointMetric
    refine continuous_id.continuousOn.div
      (continuous_id.add continuous_const).continuousOn ?_
    intro t ht
    have h : 0 < t := ht
    positivity

private theorem three_point_lukasiewicz : GV lukasiewicz.op threePointMetric where
  nonempty := three_point_product.nonempty
  range := three_point_product.range
  eq_one := three_point_product.eq_one
  symm := three_point_product.symm
  continuous := three_point_product.continuous
  triangle i j k t s ht hs := by
    have hu := three_point_product.range i j ht
    have hv := three_point_product.range j k hs
    have hprod := three_point_product.triangle i j k ht hs
    let u := threePointMetric i j t
    let v := threePointMetric j k s
    change max 0 (u + v - 1) ≤ _
    change u * v ≤ _ at hprod
    refine le_trans (max_le (mul_nonneg hu.1.le hv.1.le) ?_) hprod
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2)]

private theorem three_point_levels (i j : Fin 3) :
    threePointMetric i j 1 = 1/5 ∨ threePointMetric i j 1 = 1/2 ∨
      threePointMetric i j 1 = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [threePointMetric, Fin.val_fin_lt]

private theorem three_point_constant {ψ : ℝ → ℝ} {x : ℕ → Fin 3}
    (h : StrictlyContractive threePointMetric ψ x) : ∀ n, 2 ≤ n → x n = x 2 := by
  let a n := threePointMetric (x n) (x (n+1)) 1
  have hpos (n : ℕ) : 0 < a n := (three_point_product.range _ _ zero_lt_one).1
  have hle (n : ℕ) : a n ≤ 1 := (three_point_product.range _ _ zero_lt_one).2
  have hstep (n : ℕ) : ψ (a n) ≤ a (n+1) := h.2 n (n+1) zero_lt_one
  have hψ : ψ 1 = 1 := by
    have hunit : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
    have hψmem := h.1.mapsTo hunit
    by_contra hne
    have hlt := lt_of_le_of_ne hψmem.2 hne
    let u := (ψ 1 + 1)/2
    have hu : 0 < u ∧ u < 1 := ⟨by dsimp [u]; linarith [hψmem.1], by dsimp [u]; linarith⟩
    have hupper := h.1.mono ⟨hu.1, hu.2.le⟩ hunit hu.2.le
    have hlower := h.1.strictlyAbove hu
    dsimp [u] at hlower
    linarith
  have hincrease (n : ℕ) (hn : a n < 1) : a n < a (n+1) :=
    (h.1.strictlyAbove ⟨hpos n, hn⟩).trans_le (hstep n)
  have hstable (n : ℕ) (hn : a n = 1) : a (n+1) = 1 := by
    have hh := hstep n
    rw [hn, hψ] at hh
    exact le_antisymm (hle _) hh
  have htwo : a 2 = 1 := by
    by_contra hne
    have h2 := lt_of_le_of_ne (hle 2) hne
    have h1 : a 1 < 1 := lt_of_le_of_ne (hle 1) (fun he => hne (hstable 1 he))
    have h0 : a 0 < 1 :=
      lt_of_le_of_ne (hle 0) (fun he => h1.ne (hstable 0 he))
    have ha := hincrease 0 h0
    have hb := hincrease 1 h1
    rcases three_point_levels (x 0) (x 1) with e | e | e <;>
      rcases three_point_levels (x 1) (x 2) with f | f | f <;>
      rcases three_point_levels (x 2) (x 3) with g | g | g <;>
      change a 0 = _ at e <;> change a 1 = _ at f <;> change a 2 = _ at g <;>
      linarith only [e, f, g, ha, hb, h2]
  intro n hn
  have htail : a n = 1 ∧ x n = x 2 := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨htwo, rfl⟩
    | succ n _ ih =>
      have heq := (three_point_product.eq_one _ _ zero_lt_one).mp ih.1
      exact ⟨hstable n ih.1, heq.symm.trans ih.2⟩
  exact htail.2

/-- Problem 4. The same three-point model works for both named norms, and all
admissible strictly fuzzy-contractive sequences are constant from index two. -/
theorem problem4 :
    GV product.op threePointMetric ∧ GV lukasiewicz.op threePointMetric ∧
    ¬ Strong product.op threePointMetric ∧ ¬ Strong lukasiewicz.op threePointMetric ∧
    ∀ (ψ : ℝ → ℝ) (x : ℕ → Fin 3), StrictlyContractive threePointMetric ψ x →
      (∀ n, 2 ≤ n → x n = x 2) ∧ IsCauchy threePointMetric x := by
  refine ⟨three_point_product, three_point_lukasiewicz, ?_, ?_, ?_⟩
  · intro h
    have hbad := h 0 1 2 (t := 1) (by norm_num)
    norm_num [product, threePointMetric, Fin.val_fin_lt] at hbad
  · intro h
    have hbad := h 0 1 2 (t := 3) (by norm_num)
    norm_num [lukasiewicz, threePointMetric, Fin.val_fin_lt, max_def] at hbad
  · intro ψ x h
    have hc := three_point_constant h
    refine ⟨hc, ?_⟩
    intro ε hε t ht
    refine ⟨2, fun m n hm hn => ?_⟩
    rw [hc m hm, hc n hn, (three_point_product.eq_one _ _ ht).mpr rfl]
    exact sub_lt_self _ hε.1

end D5.S3.Topology.FuzzyMetric
