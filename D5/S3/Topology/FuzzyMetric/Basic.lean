/- GID: D5/S3/Topology/FuzzyMetric/Basic
   generality: G
   mirror-B: D5/B/S3/Topology/FuzzyMetric/Basic
   mirror-E: none(waiver:abstract-definitions-without-experimental-evidence)
   anchors: [arxiv/2609.03372v1]
   utility: none
   digest: Continuous t-norms and the George–Veeramani metric and sequence predicates. -/

module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The predicates of Xu, Ji and Qiu, arXiv:2609.03372v1, Definitions 2.1, 2.3,
2.5 and 2.6. The operations are written on reals, with their laws restricted to
the indicated intervals. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace D5.S3.Topology.FuzzyMetric

/-- A continuous triangular norm on the closed unit interval. -/
structure ContinuousTNorm where
  op : ℝ → ℝ → ℝ
  mem_unit : ∀ ⦃x y⦄, x ∈ unitInterval → y ∈ unitInterval → op x y ∈ unitInterval
  comm : ∀ ⦃x y⦄, x ∈ unitInterval → y ∈ unitInterval → op x y = op y x
  assoc : ∀ ⦃x y z⦄, x ∈ unitInterval → y ∈ unitInterval → z ∈ unitInterval →
    op (op x y) z = op x (op y z)
  one_right : ∀ ⦃x⦄, x ∈ unitInterval → op x 1 = x
  mono : ∀ ⦃x⦄, x ∈ unitInterval → MonotoneOn (op x) unitInterval
  continuous : ContinuousOn (fun p : ℝ × ℝ => op p.1 p.2) (unitInterval ×ˢ unitInterval)

/-- The product t-norm. -/
def product : ContinuousTNorm where
  op := (· * ·)
  mem_unit := fun {_ _} hx hy => unitInterval.mul_mem hx hy
  comm := fun {_ _} _ _ => mul_comm _ _
  assoc := fun {_ _ _} _ _ _ => mul_assoc _ _ _
  one_right := fun {_} _ => mul_one _
  mono := by
    intro x hx a ha b hb h
    exact mul_le_mul_of_nonneg_left h hx.1
  continuous := (continuous_fst.mul continuous_snd).continuousOn

private theorem lukasiewicz_left (x y z : ℝ) (hz : z ≤ 1) :
    max 0 (max 0 (x + y - 1) + z - 1) = max 0 (x + y + z - 2) := by
  by_cases h : 0 ≤ x + y - 1
  · rw [max_eq_right h]
    congr 1
    ring
  · have h₁ : z - 1 ≤ 0 := sub_nonpos.mpr hz
    have h₂ : x + y + z - 2 ≤ 0 := by linarith
    rw [max_eq_left (le_of_not_ge h), zero_add, max_eq_left h₁, max_eq_left h₂]

/-- The Łukasiewicz t-norm. -/
def lukasiewicz : ContinuousTNorm where
  op x y := max 0 (x + y - 1)
  mem_unit := by
    intro x y hx hy
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [hx.2, hy.2])⟩
  comm := by
    intro x y _ _
    rw [add_comm]
  assoc := by
    intro x y z hx _ hz
    calc
      max 0 (max 0 (x + y - 1) + z - 1) = max 0 (x + y + z - 2) :=
        lukasiewicz_left x y z hz.2
      _ = max 0 (y + z + x - 2) := by congr 1; ring
      _ = max 0 (x + max 0 (y + z - 1) - 1) := by
        rw [add_comm x, lukasiewicz_left y z x hx.2]
  one_right := by
    intro x hx
    simpa using max_eq_right hx.1
  mono := by
    intro x hx a ha b hb h
    exact max_le_max_left _ (by linarith)
  continuous :=
    (continuous_const.max ((continuous_fst.add continuous_snd).sub continuous_const)).continuousOn

/-- George–Veeramani axioms for a given triangle operation. -/
structure GV {X : Type*} (T : ℝ → ℝ → ℝ) (M : X → X → ℝ → ℝ) : Prop where
  nonempty : Nonempty X
  range : ∀ x y ⦃t⦄, 0 < t → M x y t ∈ Ioc 0 1
  eq_one : ∀ x y ⦃t⦄, 0 < t → (M x y t = 1 ↔ x = y)
  symm : ∀ x y ⦃t⦄, 0 < t → M x y t = M y x t
  triangle : ∀ x y z ⦃t s⦄, 0 < t → 0 < s → T (M x y t) (M y z s) ≤ M x z (t + s)
  continuous : ∀ x y, ContinuousOn (M x y) (Ioi 0)

/-- The strong (non-Archimedean) same-time triangle inequality. -/
def Strong {X : Type*} (T : ℝ → ℝ → ℝ) (M : X → X → ℝ → ℝ) : Prop :=
  ∀ x y z ⦃t⦄, 0 < t → T (M x y t) (M y z t) ≤ M x z t

/-- The controls allowed in strict fuzzy contractivity. -/
structure AdmissibleControl (ψ : ℝ → ℝ) : Prop where
  mapsTo : MapsTo ψ (Ioc 0 1) (Ioc 0 1)
  continuous : ContinuousOn ψ (Ioc 0 1)
  mono : MonotoneOn ψ (Ioc 0 1)
  strictlyAbove : ∀ ⦃u⦄, u ∈ Ioo 0 1 → u < ψ u

/-- Strict fuzzy contractivity with a fixed admissible control, at all index
pairs and positive real times. -/
def StrictlyContractive {X : Type*} (M : X → X → ℝ → ℝ) (ψ : ℝ → ℝ) (x : ℕ → X) : Prop :=
  AdmissibleControl ψ ∧
    ∀ m n ⦃t⦄, 0 < t → ψ (M (x m) (x n) t) ≤ M (x (m + 1)) (x (n + 1)) t

/-- The George–Veeramani Cauchy condition. -/
def IsCauchy {X : Type*} (M : X → X → ℝ → ℝ) (x : ℕ → X) : Prop :=
  ∀ ⦃ε⦄, ε ∈ Ioo 0 1 → ∀ ⦃t⦄, 0 < t →
    ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → 1 - ε < M (x m) (x n) t

end D5.S3.Topology.FuzzyMetric
