/- GID: D5/S3/Combinatorics/Graph/Forts/MojallalBaseRank
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Forts/MojallalBaseRank
   mirror-E: none(waiver:structural-branch-minor-proof)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Rank]
   utility: none
   digest: Two embedded Mojallal branches force real symmetric matrix rank at least fourteen. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open scoped Matrix

namespace MojallalRank

/-- The root is `none`. The other vertices are ordered
`a₀, p₀, b₀, c₀, a₁, p₁, b₁, c₁`. -/
abbrev BranchVertex := Option (Fin 8)

private abbrev a₀ : Fin 8 := 0
private abbrev p₀ : Fin 8 := 1
private abbrev b₀ : Fin 8 := 2
private abbrev c₀ : Fin 8 := 3
private abbrev a₁ : Fin 8 := 4
private abbrev p₁ : Fin 8 := 5
private abbrev b₁ : Fin 8 := 6
private abbrev c₁ : Fin 8 := 7

/-- The eleven edges of one rooted branch from Mojallal, §3.1. -/
def branchEdges : List (BranchVertex × BranchVertex) :=
  [(some a₀, some a₁),
    (some a₀, some p₀), (some a₀, some b₀), (some b₀, some c₀),
    (none, some a₀), (none, some c₀),
    (some a₁, some p₁), (some a₁, some b₁), (some b₁, some c₁),
    (none, some a₁), (none, some c₁)]

abbrev BranchAdj (i j : BranchVertex) : Prop :=
  (i, j) ∈ branchEdges ∨ (j, i) ∈ branchEdges

private def regularRows : Fin 7 → Fin 8 :=
  ![p₁, b₁, c₁, a₁, b₀, c₀, a₀]

private def regularCols : Fin 7 → BranchVertex :=
  ![some a₁, some c₁, none, some a₀, some b₀, some c₀, some p₀]

private def singularRows : Fin 7 → Fin 8 :=
  ![p₀, p₁, b₀, c₀, a₀, a₁, b₁]

private def singularCols : Fin 7 → BranchVertex :=
  ![some a₀, some a₁, some b₀, some c₀, none, some b₁, some c₁]

private theorem seven_row {ι : Type*} (B : Matrix ι ι ℝ) (r c : Fin 7 → ι)
    {x : Fin 7 → ℝ} (hx : (B.submatrix r c) *ᵥ x = 0) (i : Fin 7) :
    B (r i) (c 0) * x 0 + (B (r i) (c 1) * x 1 + (B (r i) (c 2) * x 2 +
      (B (r i) (c 3) * x 3 + (B (r i) (c 4) * x 4 + (B (r i) (c 5) * x 5 +
        B (r i) (c 6) * x 6))))) = 0 := by
  simpa only [Matrix.mulVec_apply_eq_sum, Matrix.submatrix_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, Pi.zero_apply] using! congrFun hx i

private theorem seven_eq_zero {x : Fin 7 → ℝ}
    (h₀ : x 0 = 0) (h₁ : x 1 = 0) (h₂ : x 2 = 0) (h₃ : x 3 = 0)
    (h₄ : x 4 = 0) (h₅ : x 5 = 0) (h₆ : x 6 = 0) : x = 0 := by
  funext i
  change x i = 0
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆

private theorem branch_minor
    (B : Matrix BranchVertex BranchVertex ℝ)
    (hs : B.IsSymm)
    (hp : ∀ i j, i ≠ j → (B i j ≠ 0 ↔ BranchAdj i j)) :
    ∃ (r : Fin 7 → Fin 8) (c : Fin 7 → BranchVertex),
      (B.submatrix (some ∘ r) c).det ≠ 0 := by
  have hzero (i j : BranchVertex) (hne : i ≠ j) (hnadj : ¬ BranchAdj i j) :
      B i j = 0 :=
    not_ne_iff.mp fun h => hnadj ((hp i j hne).mp h)
  have hedge (i j : BranchVertex) (hne : i ≠ j) (hadj : BranchAdj i j) :
      B i j ≠ 0 :=
    (hp i j hne).mpr hadj
  have hbc := hs.apply (some b₀) (some c₀)
  have hγ : B (some b₀) (some c₀) ≠ 0 :=
    hedge (some b₀) (some c₀) (by decide) (by decide)
  by_cases hΔ : B (some b₀) (some b₀) * B (some c₀) (some c₀) -
      B (some b₀) (some c₀) ^ 2 ≠ 0
  · refine ⟨regularRows, regularCols, ?_⟩
    intro hdet
    obtain ⟨x, hxne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hrow := seven_row B (some ∘ regularRows) regularCols hx
    have row₀ : B (some p₁) (some a₁) * x 0 = 0 := by
      simpa (disch := decide) only [hzero, zero_mul, zero_add, add_zero] using! hrow 0
    have hx₀ := (mul_eq_zero.mp row₀).resolve_left
      (hedge (some p₁) (some a₁) (by decide) (by decide))
    have row₁ : B (some b₁) (some c₁) * x 1 = 0 := by
      simpa (disch := decide) only [hzero, hx₀, mul_zero, zero_mul, zero_add, add_zero]
        using! hrow 1
    have hx₁ := (mul_eq_zero.mp row₁).resolve_left
      (hedge (some b₁) (some c₁) (by decide) (by decide))
    have row₂ : B (some c₁) none * x 2 = 0 := by
      simpa (disch := decide) only [hzero, hx₀, hx₁, mul_zero, zero_mul, zero_add, add_zero]
        using! hrow 2
    have hx₂ := (mul_eq_zero.mp row₂).resolve_left
      (hedge (some c₁) none (by decide) (by decide))
    have row₃ : B (some a₁) (some a₀) * x 3 = 0 := by
      simpa (disch := decide) only [hzero, hx₀, hx₁, hx₂, mul_zero, zero_mul, zero_add, add_zero]
        using! hrow 3
    have hx₃ := (mul_eq_zero.mp row₃).resolve_left
      (hedge (some a₁) (some a₀) (by decide) (by decide))
    have row₄ : B (some b₀) (some b₀) * x 4 + B (some b₀) (some c₀) * x 5 = 0 := by
      simpa (disch := decide) only [hzero, hx₀, hx₁, hx₂, hx₃, mul_zero, zero_mul,
        zero_add, add_zero] using! hrow 4
    have row₅ : B (some c₀) (some b₀) * x 4 + B (some c₀) (some c₀) * x 5 = 0 := by
      simpa (disch := decide) only [hzero, hx₀, hx₁, hx₂, hx₃, mul_zero, zero_mul,
        zero_add, add_zero] using! hrow 5
    rw [hbc] at row₅
    have pivot₄ : (B (some b₀) (some b₀) * B (some c₀) (some c₀) -
        B (some b₀) (some c₀) ^ 2) * x 4 = 0 := by
      linear_combination B (some c₀) (some c₀) * row₄ - B (some b₀) (some c₀) * row₅
    have hx₄ := (mul_eq_zero.mp pivot₄).resolve_left hΔ
    have pivot₅ : B (some b₀) (some c₀) * x 5 = 0 := by
      simpa only [hx₄, mul_zero, zero_add] using row₄
    have hx₅ := (mul_eq_zero.mp pivot₅).resolve_left hγ
    have row₆ : B (some a₀) (some p₀) * x 6 = 0 := by
      simpa (disch := decide) only [hzero, hx₀, hx₁, hx₂, hx₃, hx₄, hx₅, mul_zero,
        zero_mul, zero_add, add_zero] using! hrow 6
    have hx₆ := (mul_eq_zero.mp row₆).resolve_left
      (hedge (some a₀) (some p₀) (by decide) (by decide))
    exact hxne (seven_eq_zero hx₀ hx₁ hx₂ hx₃ hx₄ hx₅ hx₆)
  · have hΔzero := not_ne_iff.mp hΔ
    refine ⟨singularRows, singularCols, ?_⟩
    intro hdet
    obtain ⟨x, hxne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hrow := seven_row B (some ∘ singularRows) singularCols hx
    have row₀ : B (some p₀) (some a₀) * x 0 = 0 := by
      simpa (disch := decide) only [hzero, zero_mul, zero_add, add_zero] using! hrow 0
    have hx₀ := (mul_eq_zero.mp row₀).resolve_left
      (hedge (some p₀) (some a₀) (by decide) (by decide))
    have row₁ : B (some p₁) (some a₁) * x 1 = 0 := by
      simpa (disch := decide) only [hzero, hx₀, mul_zero, zero_mul, zero_add, add_zero]
        using! hrow 1
    have hx₁ := (mul_eq_zero.mp row₁).resolve_left
      (hedge (some p₁) (some a₁) (by decide) (by decide))
    have row₂ : B (some b₀) (some b₀) * x 2 + B (some b₀) (some c₀) * x 3 = 0 := by
      simpa (disch := decide) only [hzero, hx₀, hx₁, mul_zero, zero_mul, zero_add, add_zero]
        using! hrow 2
    have row₃ : B (some c₀) (some b₀) * x 2 + (B (some c₀) (some c₀) * x 3 +
        B (some c₀) none * x 4) = 0 := by
      simpa (disch := decide) only [hzero, hx₀, hx₁, mul_zero, zero_mul, zero_add, add_zero]
        using! hrow 3
    rw [hbc] at row₃
    have pivot₄ : (B (some b₀) (some c₀) * B (some c₀) none) * x 4 = 0 := by
      linear_combination B (some b₀) (some c₀) * row₃ - B (some c₀) (some c₀) * row₂ +
        x 2 * hΔzero
    have hx₄ := (mul_eq_zero.mp pivot₄).resolve_left
      (mul_ne_zero hγ (hedge (some c₀) none (by decide) (by decide)))
    have row₄ : B (some a₀) (some b₀) * x 2 = 0 := by
      simpa (disch := decide) only [hzero, hx₀, hx₁, hx₄, mul_zero, zero_mul, zero_add, add_zero]
        using! hrow 4
    have hx₂ := (mul_eq_zero.mp row₄).resolve_left
      (hedge (some a₀) (some b₀) (by decide) (by decide))
    have pivot₃ : B (some b₀) (some c₀) * x 3 = 0 := by
      simpa only [hx₂, mul_zero, zero_add] using row₂
    have hx₃ := (mul_eq_zero.mp pivot₃).resolve_left hγ
    have row₅ : B (some a₁) (some b₁) * x 5 = 0 := by
      simpa (disch := decide) only [hzero, hx₀, hx₁, hx₂, hx₃, hx₄, mul_zero, zero_mul,
        zero_add, add_zero] using! hrow 5
    have hx₅ := (mul_eq_zero.mp row₅).resolve_left
      (hedge (some a₁) (some b₁) (by decide) (by decide))
    have row₆ : B (some b₁) (some c₁) * x 6 = 0 := by
      simpa (disch := decide) only [hzero, hx₀, hx₁, hx₂, hx₃, hx₄, hx₅, mul_zero,
        zero_mul, zero_add, add_zero] using! hrow 6
    have hx₆ := (mul_eq_zero.mp row₆).resolve_left
      (hedge (some b₁) (some c₁) (by decide) (by decide))
    exact hxne (seven_eq_zero hx₀ hx₁ hx₂ hx₃ hx₄ hx₅ hx₆)

private theorem rank_ge_fourteen_of_branch_minors
    {V : Type*} [Fintype V] (A : Matrix V V ℝ) (r₀ c₀ r₁ c₁ : Fin 7 → V)
    (hs : A.IsSymm)
    (h₀ : (A.submatrix r₀ c₀).det ≠ 0)
    (h₁ : (A.submatrix r₁ c₁).det ≠ 0)
    (hcross : ∀ i j : Fin 7, A (r₁ i) (r₀ j) = 0) :
    14 ≤ A.rank := by
  let rows : Fin 7 ⊕ Fin 7 → V := Sum.elim c₀ r₁
  let cols : Fin 7 ⊕ Fin 7 → V := Sum.elim r₀ c₁
  have hblocks : A.submatrix rows cols =
      Matrix.fromBlocks (A.submatrix r₀ c₀)ᵀ (A.submatrix c₀ c₁) 0
        (A.submatrix r₁ c₁) := by
    apply Matrix.ext
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hs.apply (r₀ j) (c₀ i)
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => exact hcross i j
      | inr j => rfl
  have hdet : (A.submatrix rows cols).det ≠ 0 := by
    rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose]
    exact mul_ne_zero h₀ h₁
  have hrank : (A.submatrix rows cols).rank = 14 := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using! Matrix.rank_of_det_ne_zero hdet
  rw [← hrank]
  exact Matrix.rank_submatrix_le A rows cols

/-- The rank bound for a graph with two embedded Mojallal branches. Each embedding
preserves and reflects adjacency. Between the interiors, vertices are distinct
and nonadjacent. For the one-vertex sum both embeddings send `none` to the root. -/
theorem rank_D_ge_fourteen {V : Type*} [Fintype V] (D : SimpleGraph V)
    (e₀ e₁ : BranchVertex ↪ V)
    (hadj₀ : ∀ i j, D.Adj (e₀ i) (e₀ j) ↔ BranchAdj i j)
    (hadj₁ : ∀ i j, D.Adj (e₁ i) (e₁ j) ↔ BranchAdj i j)
    (hcross : ∀ i j : Fin 8, e₁ (some i) ≠ e₀ (some j) ∧ ¬ D.Adj (e₁ (some i)) (e₀ (some j)))
    (A : Matrix V V ℝ)
    (hs : A.IsSymm)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ D.Adj i j)) :
    14 ≤ A.rank := by
  have restrict (e : BranchVertex ↪ V)
      (hadj : ∀ i j, D.Adj (e i) (e j) ↔ BranchAdj i j) :
      ∃ (r : Fin 7 → Fin 8) (c : Fin 7 → BranchVertex),
        (A.submatrix (fun i => e (some (r i))) (fun j => e (c j))).det ≠ 0 := by
    have hsymm : (A.submatrix e e).IsSymm :=
      Matrix.IsSymm.ext fun i j => hs.apply (e i) (e j)
    have hpattern : ∀ i j, i ≠ j → ((A.submatrix e e) i j ≠ 0 ↔ BranchAdj i j) := by
      intro i j hne
      exact (hp (e i) (e j) (fun heq => hne (e.injective heq))).trans (hadj i j)
    obtain ⟨r, c, hdet⟩ := branch_minor (A.submatrix e e) hsymm hpattern
    exact ⟨r, c, hdet⟩
  obtain ⟨r₀, c₀, h₀⟩ := restrict e₀ hadj₀
  obtain ⟨r₁, c₁, h₁⟩ := restrict e₁ hadj₁
  apply rank_ge_fourteen_of_branch_minors A
    (fun i => e₀ (some (r₀ i))) (fun i => e₀ (c₀ i))
    (fun i => e₁ (some (r₁ i))) (fun i => e₁ (c₁ i)) hs h₀ h₁
  intro i j
  obtain ⟨hne, hnadj⟩ := hcross (r₁ i) (r₀ j)
  exact not_ne_iff.mp fun h => hnadj ((hp _ _ hne).mp h)

end MojallalRank
