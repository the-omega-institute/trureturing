/- GID: D5/S3/Topology/FuzzyMetric/NonCauchy
   generality: G
   mirror-B: D5/B/S3/Topology/FuzzyMetric/NonCauchy
   mirror-E: none(waiver:exact-counterexample-without-experimental-evidence)
   anchors: [arxiv/2609.03372v1]
   utility: none
   digest: The Xu–Ji–Qiu counterexample works for every continuous t-norm. -/

module

public import D5.S3.Topology.FuzzyMetric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp

/-! Xu, Ji and Qiu supply the metric and contracting sequence in
arXiv:2609.03372v1, Definition 3.1 and Theorems 3.2 and 3.6. Domination by
minimum extends the counterexample to every continuous t-norm (Problem 3). -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace D5.S3.Topology.FuzzyMetric

/-- The exponent parameter in Definition 3.1. -/
def paperMu (i j : ℕ) (t : ℝ) : ℝ :=
  |(i : ℝ) - j| / (2 ^ t - 1) - min (i : ℝ) j

/-- The reciprocal similarity minus one in Definition 3.1. -/
def paperQ (i j : ℕ) (t : ℝ) : ℝ :=
  if i = j then 0 else 2 ^ (paperMu i j t - t)

/-- The metric of Xu, Ji and Qiu, Definition 3.1. -/
def paperMetric (i j : ℕ) (t : ℝ) : ℝ := 1 / (1 + paperQ i j t)

/-- The control of Xu, Ji and Qiu, Theorem 3.6. -/
def paperControl (u : ℝ) : ℝ := 2 * u / (1 + u)

private theorem two_pow_sub_one_pos {t : ℝ} (ht : 0 < t) : 0 < (2 : ℝ)^t - 1 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ht
  simpa using sub_pos.mpr h

private theorem paper_q_nonneg (i j : ℕ) (t : ℝ) : 0 ≤ paperQ i j t := by
  unfold paperQ
  split <;> positivity

private theorem paper_mu_le_iff (i j : ℕ) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    paperMu i j t ≤ c ↔
      (i : ℝ) + c ≤ 2^t * ((j : ℝ) + c) ∧
      (j : ℝ) + c ≤ 2^t * ((i : ℝ) + c) := by
  let a : ℝ := i
  let b : ℝ := j
  unfold paperMu
  change |a - b| / (2^t - 1) - min a b ≤ c ↔
    a+c ≤ 2^t * (b+c) ∧ b+c ≤ 2^t * (a+c)
  rw [← max_sub_min_eq_abs, max_comm b a, min_comm b a, sub_le_iff_le_add,
    div_le_iff₀ (two_pow_sub_one_pos ht)]
  have hnonneg : 0 ≤ (2 : ℝ)^t := by positivity
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    constructor
    · intro h
      have hr : b+c ≤ 2^t * (a+c) := by linarith only [h]
      exact ⟨(add_le_add_left hab c).trans (hr.trans
        (mul_le_mul_of_nonneg_left (add_le_add_left hab c) hnonneg)), hr⟩
    · rintro ⟨_, h⟩
      linarith only [h]
  · rw [min_eq_right hba, max_eq_left hba]
    constructor
    · intro h
      have hr : a+c ≤ 2^t * (b+c) := by linarith only [h]
      exact ⟨hr, (add_le_add_left hba c).trans (hr.trans
        (mul_le_mul_of_nonneg_left (add_le_add_left hba c) hnonneg))⟩
    · rintro ⟨h, _⟩
      linarith only [h]

private theorem paper_mu_triangle (i j k : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    paperMu i k (t+s) ≤ max (paperMu i j t) (paperMu j k s) := by
  let c := max (paperMu i j t) (paperMu j k s)
  have hij := (paper_mu_le_iff i j ht c).mp (le_max_left _ _)
  have hjk := (paper_mu_le_iff j k hs c).mp (le_max_right _ _)
  apply (paper_mu_le_iff i k (add_pos ht hs) c).mpr
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact ⟨hij.1.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hjk.1 (by positivity)),
    hjk.2.trans (by
      rw [mul_comm ((2 : ℝ)^t), mul_assoc]
      exact mul_le_mul_of_nonneg_left hij.2 (by positivity))⟩

private theorem paper_q_time_antitone (i j : ℕ) {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    paperQ i j u ≤ paperQ i j t := by
  by_cases h : i = j
  · simp [paperQ, h]
  simp only [paperQ, ite_eq_right h]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hpow : (2 : ℝ)^t ≤ 2^u := Real.rpow_le_rpow_of_exponent_le (by norm_num) htu
  have hdiv := div_le_div_of_nonneg_left (abs_nonneg ((i : ℝ) - j))
    (two_pow_sub_one_pos ht) (sub_le_sub_right hpow 1)
  unfold paperMu
  linarith only [htu, hdiv]

private theorem paper_q_triangle (i j k : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    paperQ i k (t+s) ≤ max (paperQ i j t) (paperQ j k s) := by
  by_cases hik : i = k
  · rw [show paperQ i k (t+s) = 0 by simp [paperQ, hik]]
    exact (paper_q_nonneg i j t).trans (le_max_left _ _)
  by_cases hij : i = j
  · subst j
    exact (paper_q_time_antitone i k hs (by linarith)).trans (le_max_right _ _)
  by_cases hjk : j = k
  · subst k
    exact (paper_q_time_antitone i j ht (by linarith)).trans (le_max_left _ _)
  have hm := paper_mu_triangle i j k ht hs
  simp only [paperQ, ite_eq_right hik, ite_eq_right hij, ite_eq_right hjk]
  rcases le_total (paperMu i j t) (paperMu j k s) with h | h
  · rw [max_eq_right h] at hm
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show paperMu i k (t+s) - (t+s) ≤ paperMu j k s - s by linarith)).trans (le_max_right _ _)
  · rw [max_eq_left h] at hm
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show paperMu i k (t+s) - (t+s) ≤ paperMu i j t - t by linarith)).trans (le_max_left _ _)

private theorem paper_min_gv : GV min paperMetric where
  nonempty := ⟨0⟩
  range i j t _ := by
    unfold paperMetric
    have hq := paper_q_nonneg i j t
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hq)⟩
  eq_one i j t _ := by
    unfold paperMetric paperQ
    by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right h, iff_false_intro h, div_eq_iff (by positivity), one_mul]
      have hp : 0 < (2 : ℝ) ^ (paperMu i j t - t) := by positivity
      exact ⟨fun he => by linarith only [he, hp], False.elim⟩
  symm i j t _ := by
    simp only [paperMetric, paperQ, paperMu, abs_sub_comm (i : ℝ) (j : ℝ),
      min_comm (i : ℝ) (j : ℝ), eq_comm (a := i) (b := j)]
  triangle i j k t s ht hs := by
    have hq := paper_q_triangle i j k ht hs
    unfold paperMetric
    rcases le_total (paperQ i j t) (paperQ j k s) with h | h
    · rw [max_eq_right h] at hq
      exact (min_le_right _ _).trans (one_div_le_one_div_of_le
        (by have := paper_q_nonneg i k (t+s); positivity) (add_le_add_right hq 1))
    · rw [max_eq_left h] at hq
      exact (min_le_left _ _).trans (one_div_le_one_div_of_le
        (by have := paper_q_nonneg i k (t+s); positivity) (add_le_add_right hq 1))
  continuous i j := by
    unfold paperMetric
    refine continuousOn_const.div (continuousOn_const.add ?_) ?_
    · unfold paperQ
      split
      · exact continuousOn_const
      · have hp : Continuous (fun t : ℝ => (2 : ℝ) ^ t) := Real.continuous_const_rpow
        have hd : ContinuousOn (fun t : ℝ => (2 : ℝ)^t - 1) (Ioi 0) :=
          (hp.sub continuous_const).continuousOn
        have hμ : ContinuousOn (paperMu i j) (Ioi 0) := by
          unfold paperMu
          exact (continuousOn_const.div hd
            (fun t ht => (two_pow_sub_one_pos ht).ne')).sub continuousOn_const
        exact hp.comp_continuousOn (hμ.sub continuous_id.continuousOn)
    · intro t _
      have hq := paper_q_nonneg i j t
      positivity

private theorem tnorm_le_min (T : ContinuousTNorm) {u v : ℝ}
    (hu : u ∈ unitInterval) (hv : v ∈ unitInterval) : T.op u v ≤ min u v := by
  have hone : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  refine le_min ?_ ?_
  · exact (T.mono hu hv hone hv.2).trans_eq (T.one_right hu)
  · rw [T.comm hu hv]
    exact (T.mono hv hu hone hu.2).trans_eq (T.one_right hv)

private theorem paper_q_shift (i j : ℕ) (t : ℝ) :
    paperQ (i+1) (j+1) t = paperQ i j t / 2 := by
  by_cases h : i = j
  · simp [paperQ, h]
  simp only [paperQ, Nat.add_left_inj, ite_eq_right h]
  have hm : paperMu (i+1) (j+1) t = paperMu i j t - 1 := by
    unfold paperMu
    simp only [Nat.cast_add, Nat.cast_one, min_add_add_right]
    have hab : (i : ℝ) + 1 - ((j : ℝ) + 1) = (i : ℝ) - j := by ring
    rw [hab]
    ring
  rw [hm, show paperMu i j t - 1 - t = paperMu i j t - t - 1 by ring,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]

private theorem paper_shift (i j : ℕ) (t : ℝ) :
    paperMetric (i+1) (j+1) t = paperControl (paperMetric i j t) := by
  unfold paperMetric paperControl
  rw [paper_q_shift]
  have hq := paper_q_nonneg i j t
  have h₁ : 0 < 1 + paperQ i j t := by positivity
  have h₂ : 0 < 1 + paperQ i j t / 2 := by positivity
  have h₃ : 0 < 1 + 1 / (1 + paperQ i j t) := by positivity
  field_simp
  ring

private theorem paper_control_admissible : AdmissibleControl paperControl where
  mapsTo := by
    intro u hu
    have hp : 0 < u := hu.1
    exact ⟨by unfold paperControl; positivity,
      (div_le_one (by positivity)).mpr (by linarith [hu.2])⟩
  continuous := by
    unfold paperControl
    refine (continuous_const.mul continuous_id).continuousOn.div
      (continuous_const.add continuous_id).continuousOn ?_
    intro u hu
    have hp : 0 < u := hu.1
    positivity
  mono := by
    intro a ha b hb hab
    have hapos : 0 < a := ha.1
    have hbpos : 0 < b := hb.1
    unfold paperControl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hab]
  strictlyAbove := by
    intro u hu
    have hpos : 0 < u := hu.1
    unfold paperControl
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [mul_pos hpos (sub_pos.mpr hu.2)]

private theorem paper_tail (N : ℕ) : paperMetric N (2*N+1) 1 = 1/2 := by
  have hn : N < 2*N+1 := by omega
  have hcast : (N : ℝ) < ((2*N+1 : ℕ) : ℝ) := by exact_mod_cast hn
  unfold paperMetric paperQ paperMu
  rw [ite_eq_right hn.ne, abs_of_neg (sub_neg.mpr hcast), min_eq_left hcast.le, Real.rpow_one]
  have hμ : -((N : ℝ) - ((2*N+1 : ℕ) : ℝ)) / (2 - 1) - (N : ℝ) - 1 = 0 := by
    push_cast
    ring
  rw [hμ, Real.rpow_zero]
  norm_num

/-- Problem 3. The paper's single witness works for every continuous t-norm,
with equality in the shift inequality and a similarity of one half on every tail. -/
theorem problem3 (T : ContinuousTNorm) :
    GV T.op paperMetric ∧ StrictlyContractive paperMetric paperControl (id : ℕ → ℕ) ∧
    (∀ i j ⦃t⦄, 0 < t →
      paperMetric (i+1) (j+1) t = paperControl (paperMetric i j t)) ∧
    (∀ N, paperMetric N (2*N+1) 1 = 1/2) ∧ ¬ IsCauchy paperMetric (id : ℕ → ℕ) := by
  have hgv : GV T.op paperMetric :=
    { paper_min_gv with
      triangle := by
        intro i j k t s ht hs
        have hu := paper_min_gv.range i j ht
        have hv := paper_min_gv.range j k hs
        exact (tnorm_le_min T ⟨hu.1.le, hu.2⟩ ⟨hv.1.le, hv.2⟩).trans
          (paper_min_gv.triangle i j k ht hs) }
  refine ⟨hgv, ⟨paper_control_admissible, fun i j {t} _ => (paper_shift i j t).ge⟩,
    fun i j {t} _ => paper_shift i j t, paper_tail, ?_⟩
  intro hc
  have hε : (1/2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨N, hN⟩ := hc hε (t := 1) zero_lt_one
  have h := hN N (2*N+1) le_rfl (by omega)
  change 1 - 1/2 < paperMetric N (2*N+1) 1 at h
  rw [paper_tail N] at h
  norm_num at h

end D5.S3.Topology.FuzzyMetric
