/- GID: D5/S3/Quantum/Analysis/NullConeGravity/WickCovarianceBudget
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/WickCovarianceBudget
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite joint Wick covariance cost has a unique balanced minimum on the selected modes. -/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.WickCovarianceBudget

open scoped BigOperators

/-- Real covariance arrays on the enumerated modes. -/
abbrev Covariance := ℕ → ℕ → ℝ

/-- The covariance quadratic form restricted to the finite cutoff. -/
noncomputable def quadratic (S : Finset ℕ) (A : Covariance) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, v i * A i j * v j

/-- The pair covariance constraint and positivity on the selected modes. -/
def compatible (S : Finset ℕ) (c : ℕ → ℝ) (A V : Covariance) : Prop :=
  (∀ x, 0 ≤ quadratic S A x) ∧ (∀ x, 0 ≤ quadratic S V x) ∧
    ∀ i ∈ S, 0 ≤ A i i ∧ 0 ≤ V i i ∧ c i ^ 2 ≤ 4 * A i i * V i i

/-- The ordinary joint Wick variance, including the terms from nonzero means. -/
noncomputable def cost (S : Finset ℕ) (A V : Covariance) (m n : ℕ → ℝ) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, 2 * (A i j ^ 2 + V i j ^ 2)) +
    4 * quadratic S A m + 4 * quadratic S V n

/-- A diagonal covariance balancing the two variance budgets. -/
noncomputable def balanced (c : ℕ → ℝ) : Covariance :=
  fun i j => if i = j then c i / 2 else 0

/-- Both marginal covariances and means agree with the balanced values on the cutoff. -/
def optimal (S : Finset ℕ) (c : ℕ → ℝ) (A V : Covariance) (m n : ℕ → ℝ) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, A i j = balanced c i j ∧ V i j = balanced c i j) ∧
  (∀ i ∈ S, m i = 0 ∧ n i = 0)

private noncomputable def gapRow (S : Finset ℕ) (c : ℕ → ℝ)
    (A V : Covariance) (i : ℕ) : ℝ :=
  (∑ j ∈ S, 2 * (A i j ^ 2 + V i j ^ 2)) - c i ^ 2

private theorem row_split (S : Finset ℕ) (c : ℕ → ℝ)
    (A V : Covariance) {i : ℕ} (hi : i ∈ S) :
    gapRow S c A V i =
      (∑ j ∈ S.erase i, 2 * (A i j ^ 2 + V i j ^ 2)) +
      2 * (A i i - V i i)^2 + (4 * A i i * V i i - c i^2) := by
  unfold gapRow
  rw [← Finset.sum_erase_add S (fun j => 2 * (A i j ^ 2 + V i j ^ 2)) hi]
  ring

private theorem row_nonneg {S : Finset ℕ} {c : ℕ → ℝ}
    {A V : Covariance} {i : ℕ} (hi : i ∈ S)
    (h : c i ^ 2 ≤ 4 * A i i * V i i) : 0 ≤ gapRow S c A V i := by
  rw [row_split S c A V hi]
  have hoff : 0 ≤ ∑ j ∈ S.erase i, 2 * (A i j ^ 2 + V i j ^ 2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith [sq_nonneg (A i i - V i i)]

private theorem row_zero {S : Finset ℕ} {c : ℕ → ℝ} {A V : Covariance}
    {i : ℕ} (hi : i ∈ S) (hc : 0 < c i) (ha : 0 ≤ A i i)
    (hu : c i ^ 2 ≤ 4 * A i i * V i i) (hz : gapRow S c A V i = 0) :
    ∀ j ∈ S, A i j = balanced c i j ∧ V i j = balanced c i j := by
  rw [row_split S c A V hi] at hz
  have hoff : 0 ≤ ∑ j ∈ S.erase i, 2 * (A i j ^ 2 + V i j ^ 2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hoffzero : (∑ j ∈ S.erase i, 2 * (A i j ^ 2 + V i j ^ 2)) = 0 := by
    linarith [sq_nonneg (A i i - V i i)]
  have hab : A i i = V i i := by
    nlinarith [sq_nonneg (A i i - V i i)]
  have hprod : c i ^ 2 = 4 * A i i * V i i := by
    linarith [sq_nonneg (A i i - V i i)]
  have had : A i i = c i / 2 := by
    rw [← hab] at hprod
    have hf : (2 * A i i - c i) * (2 * A i i + c i) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hf with hf | hf
    · linarith
    · linarith
  intro j hj
  by_cases he : i = j
  · subst j
    simp [balanced, had, ← hab]
  · have hje : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm he, hj⟩
    have hzj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => show 0 ≤ 2 * (A i j ^ 2 + V i j ^ 2) by positivity)).mp hoffzero j hje
    have hAz : A i j = 0 := by nlinarith [sq_nonneg (V i j)]
    have hVz : V i j = 0 := by nlinarith [sq_nonneg (A i j)]
    simp [balanced, he, hAz, hVz]

private theorem quadratic_balanced {S : Finset ℕ} {c : ℕ → ℝ}
    {A : Covariance} {m : ℕ → ℝ}
    (hA : ∀ i ∈ S, ∀ j ∈ S, A i j = balanced c i j) :
    quadratic S A m = ∑ i ∈ S, (c i / 2) * m i^2 := by
  unfold quadratic
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [hA i hi i hi]
    simp [balanced]
    ring
  · intro j hj hjne
    rw [hA i hi j hj]
    simp [balanced, Ne.symm hjne]

private theorem means_zero {S : Finset ℕ} {c : ℕ → ℝ}
    {A : Covariance} {m : ℕ → ℝ} (hc : ∀ i ∈ S, 0 < c i)
    (hA : ∀ i ∈ S, ∀ j ∈ S, A i j = balanced c i j)
    (hm : quadratic S A m = 0) : ∀ i ∈ S, m i = 0 := by
  rw [quadratic_balanced hA] at hm
  have hnonneg : ∀ i ∈ S, 0 ≤ (c i / 2) * m i^2 :=
    fun i hi => mul_nonneg (by linarith [hc i hi]) (sq_nonneg _)
  intro i hi
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hm i hi
  rcases mul_eq_zero.mp hz with hz | hz
  · linarith [hc i hi]
  · nlinarith

private theorem cost_gap (S : Finset ℕ) (c : ℕ → ℝ)
    (A V : Covariance) (m n : ℕ → ℝ) :
    cost S A V m n - (∑ i ∈ S, c i^2) =
      (∑ i ∈ S, gapRow S c A V i) + 4 * quadratic S A m + 4 * quadratic S V n := by
  unfold cost gapRow
  rw [Finset.sum_sub_distrib]
  ring

private theorem optimal_cost {S : Finset ℕ} {c : ℕ → ℝ}
    {A V : Covariance} {m n : ℕ → ℝ} (h : optimal S c A V m n) :
    cost S A V m n = ∑ i ∈ S, c i^2 := by
  have hrow : ∀ i ∈ S, gapRow S c A V i = 0 := by
    intro i hi
    unfold gapRow
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [(h.1 i hi i hi).1, (h.1 i hi i hi).2]
      simp [balanced]
      ring
    · intro j hj hjne
      rw [(h.1 i hi j hj).1, (h.1 i hi j hj).2]
      simp [balanced, Ne.symm hjne]
  have hm : quadratic S A m = 0 := by
    rw [quadratic_balanced (fun i hi j hj => (h.1 i hi j hj).1)]
    exact Finset.sum_eq_zero fun i hi => by simp [(h.2 i hi).1]
  have hn : quadratic S V n = 0 := by
    rw [quadratic_balanced (fun i hi j hj => (h.1 i hi j hj).2)]
    exact Finset.sum_eq_zero fun i hi => by simp [(h.2 i hi).2]
  have hgap := cost_gap S c A V m n
  rw [Finset.sum_eq_zero hrow, hm, hn] at hgap
  linarith

private theorem balanced_compatible {S : Finset ℕ} {c : ℕ → ℝ}
    (hc : ∀ i ∈ S, 0 < c i) : compatible S c (balanced c) (balanced c) := by
  have hq : ∀ x, 0 ≤ quadratic S (balanced c) x := by
    intro x
    rw [quadratic_balanced (fun i _ j _ => rfl)]
    exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (by linarith [hc i hi]) (sq_nonneg _)
  refine ⟨hq, hq, ?_⟩
  intro i hi
  have hci := hc i hi
  have hd : balanced c i i = c i / 2 := by simp [balanced]
  rw [hd]
  refine ⟨by positivity, by positivity, ?_⟩
  have hproduct : c i ^ 2 = 4 * (c i / 2) * (c i / 2) := by ring
  exact hproduct.le

/-- The sharp joint covariance budget and its unique balanced restriction to the selected modes. -/
theorem wick_budget :
    let law : Finset ℕ → (ℕ → ℝ) → Covariance → Covariance → Prop := compatible
    ∀ (S : Finset ℕ) (c : ℕ → ℝ), (∀ i ∈ S, 0 < c i) →
      (∀ (A V : Covariance) (m n : ℕ → ℝ), law S c A V →
        ((∑ i ∈ S, c i^2) ≤ cost S A V m n) ∧
        (cost S A V m n = (∑ i ∈ S, c i^2) ↔ optimal S c A V m n)) ∧
      law S c (balanced c) (balanced c) ∧
      cost S (balanced c) (balanced c) (fun _ => 0) (fun _ => 0) = ∑ i ∈ S, c i^2 := by
  dsimp only
  intro S c hc
  refine ⟨?_, balanced_compatible hc, optimal_cost ?_⟩
  · intro A V m n h
    have hrows : ∀ i ∈ S, 0 ≤ gapRow S c A V i :=
      fun i hi => row_nonneg hi (h.2.2 i hi).2.2
    have hsum := Finset.sum_nonneg hrows
    have hgap := cost_gap S c A V m n
    have hm := h.1 m
    have hn := h.2.1 n
    refine ⟨by linarith, ⟨?_, optimal_cost⟩⟩
    intro he
    rw [he, sub_self] at hgap
    have hzero : (∑ i ∈ S, gapRow S c A V i) = 0 := by linarith
    have hdiag : ∀ i ∈ S, ∀ j ∈ S, A i j = balanced c i j ∧ V i j = balanced c i j := by
      intro i hi
      obtain ⟨ha,_,hu⟩ := h.2.2 i hi
      exact row_zero hi (hc i hi) ha hu
        ((Finset.sum_eq_zero_iff_of_nonneg hrows).mp hzero i hi)
    have hm0 : quadratic S A m = 0 := by linarith
    have hn0 : quadratic S V n = 0 := by linarith
    exact ⟨hdiag, fun i hi => ⟨
      means_zero hc (fun i hi j hj => (hdiag i hi j hj).1) hm0 i hi,
      means_zero hc (fun i hi j hj => (hdiag i hi j hj).2) hn0 i hi⟩⟩
  · exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

end D5.S3.Quantum.Analysis.NullConeGravity.WickCovarianceBudget
