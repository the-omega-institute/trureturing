/- GID: D5/S3/Combinatorics/Graph/Walks/Q61OriginalReturnAxes
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61OriginalReturnAxes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact axis updates for the original singleton-mark return matrices. -/
import D5.S3.Combinatorics.Graph.Walks.Q61QuadraticReturnBound

/-! The original singleton returns of the two-coordinate compiler
(`q61-two-coordinate-decision.txt`, Sections 1 and 3). Rows are Bob
source states and columns are Bob destination states. -/

namespace Q61OriginalReturnAxes

open Q61AssignmentGuards Q61QuadraticReturnBound
open scoped BigOperators

noncomputable section

/-- The only excesses above the column-zero candidate in each row. -/
def returnPenalty (z : Fin 2 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![0, 0, 1 + z 0 - z 1], ![0, 1 + z 1 - z 0, 0]]

/-- Expanding the literal matrix from the original guard compiler, including
its two cross-row penalties. This identity holds even outside the guard. -/
theorem literalReturnMatrix_candidate (z : Fin 2 → ℝ) (x : Score) (i j : Fin 3) :
    x i + literalReturnMatrix z i j = x i - returnGuard z i + returnPenalty z i j := by
  classical
  let η : Score := ![0, -z 0, -z 1]
  let c : Fin 3 → Fin 3 → ℝ := ![![0, z 0, z 1], ![-z 0, 0, 1], ![-z 1, 1, 0]]
  have hmean : (∑ k, η k) / (Fintype.card (Fin 3) : ℝ) = -(z 0 + z 1) / 3 := by
    simp [Fin.sum_univ_three, η] <;> ring
  change x i + guardMatrix (Equiv.refl (Fin 3)) η c i j = _
  simp only [guardMatrix, Matrix.of_apply, Equiv.refl_apply, hmean]
  fin_cases i <;> fin_cases j <;> norm_num [η, c, returnGuard, returnPenalty] <;> ring

private theorem endpointUpdate_eq_min_three (A : Payoff) (x : Score) (j : Fin 3) :
    endpointUpdate A x j = min (x 0 + A 0 j) (min (x 1 + A 1 j) (x 2 + A 2 j)) := by
  apply le_antisymm
  · exact le_min (endpointUpdate_le A x 0 j)
      (le_min (endpointUpdate_le A x 1 j) (endpointUpdate_le A x 2 j))
  · unfold endpointUpdate
    apply Finset.le_inf' Finset.univ_nonempty _
    intro i _
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

/-- Exact output formulas in the unconstrained input deviations from the
mean-zero singleton guard. -/
theorem literalReturnMatrix_scores (z : Fin 2 → ℝ) (x : Score) :
    let u : Score := fun i => x i - returnGuard z i
    endpointUpdate (literalReturnMatrix z) x 0 = min (u 0) (min (u 1) (u 2)) ∧
    endpointUpdate (literalReturnMatrix z) x 1 =
      min (u 0) (min (u 1) (u 2 + (1 + z 1 - z 0))) ∧
    endpointUpdate (literalReturnMatrix z) x 2 =
      min (u 0) (min (u 1 + (1 + z 0 - z 1)) (u 2)) := by
  dsimp only
  simp [endpointUpdate_eq_min_three, literalReturnMatrix_candidate, returnPenalty]

private theorem returnPenalty_nonneg (z : Fin 2 → ℝ) (hz : |z 0 - z 1| ≤ 1)
    (i j : Fin 3) : 0 ≤ returnPenalty z i j := by
  fin_cases i <;> fin_cases j <;> simp [returnPenalty] <;>
    linarith only [(abs_le.mp hz).1, (abs_le.mp hz).2]

private theorem returnPenalty_zero (z : Fin 2 → ℝ) (i j : Fin 3)
    (h : j = 0 ∨ j = i ∨ i = 0) : returnPenalty z i j = 0 := by
  rcases h with h | h | h
  · subst j
    fin_cases i <;> rfl
  · subst j
    fin_cases i <;> rfl
  · subst i
    fin_cases j <;> rfl

/-- A row minimizing its column-zero candidate attains that same minimum in
its diagonal column. If row zero minimizes, it attains all columns. -/
theorem literalReturnMatrix_row_witness (z : Fin 2 → ℝ) (hz : |z 0 - z 1| ≤ 1)
    (x : Score) (i : Fin 3)
    (hi : ∀ k, x i - returnGuard z i ≤ x k - returnGuard z k) :
    (∀ j, x i - returnGuard z i ≤ endpointUpdate (literalReturnMatrix z) x j) ∧
    (∀ j, j = 0 ∨ j = i ∨ i = 0 →
      endpointUpdate (literalReturnMatrix z) x j = x i + literalReturnMatrix z i j ∧
      endpointUpdate (literalReturnMatrix z) x j = x i - returnGuard z i) := by
  have hlo (j : Fin 3) : x i - returnGuard z i ≤ endpointUpdate (literalReturnMatrix z) x j := by
    unfold endpointUpdate
    apply Finset.le_inf' Finset.univ_nonempty _
    intro k _
    rw [literalReturnMatrix_candidate]
    linarith only [hi k, returnPenalty_nonneg z hz k j]
  refine ⟨hlo, fun j hj => ?_⟩
  have hrow : x i + literalReturnMatrix z i j = x i - returnGuard z i := by
    rw [literalReturnMatrix_candidate, returnPenalty_zero z i j hj, add_zero]
  have heq : endpointUpdate (literalReturnMatrix z) x j = x i - returnGuard z i := by
    exact le_antisymm ((endpointUpdate_le _ _ i j).trans_eq hrow) (hlo j)
  exact ⟨heq.trans hrow.symm, heq⟩

/-- After subtraction of column zero the output is on one of the two
nonnegative coordinate axes (the origin belongs to both). -/
def ReturnAxes (y : Score) : Prop :=
  (∀ j, y 0 ≤ y j) ∧ (y 1 = y 0 ∨ y 2 = y 0)

theorem literalReturnMatrix_axes (z : Fin 2 → ℝ) (hz : |z 0 - z 1| ≤ 1)
    (x : Score) : ReturnAxes (endpointUpdate (literalReturnMatrix z) x) := by
  let u : Score := fun i => x i - returnGuard z i
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3)) u
  have hmin (k : Fin 3) : u i ≤ u k := by
    rw [← hi]
    exact Finset.inf'_le u (Finset.mem_univ k)
  obtain ⟨hlo, hw⟩ := literalReturnMatrix_row_witness z hz x i hmin
  have h0 := (hw 0 (Or.inl rfl)).2
  refine ⟨fun j => h0.le.trans (hlo j), ?_⟩
  fin_cases i
  · exact Or.inl ((hw 1 (Or.inr (Or.inr rfl))).2.trans h0.symm)
  · exact Or.inl ((hw 1 (Or.inr (Or.inl rfl))).2.trans h0.symm)
  · exact Or.inr ((hw 2 (Or.inr (Or.inl rfl))).2.trans h0.symm)

/-- Every actual wrapped marked branch ends on the two axes. -/
theorem wrappedReturnMatrix_axes (l r : Bool) (x : Score) :
    ReturnAxes (endpointUpdate (wrappedReturnMatrix l r) x) := by
  unfold wrappedReturnMatrix
  apply literalReturnMatrix_axes
  cases l <;> cases r <;> norm_num [Q61ClosedCircleTransfer.cut]

/-- This is the complete-Bob recurrence on the original word of matrices,
with no restriction on the initial scores or the preceding word. -/
theorem endpointScores_ending_mark_axes {E : Type*} (M : E → Payoff) (marked : E → Bool)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (pre : List E) (f : E) (hf : marked f = true) (x : Score) :
    ReturnAxes (endpointScores M x (pre ++ [f])) := by
  obtain ⟨l, r, hM⟩ := hreturn f hf
  rw [endpointScores_snoc, hM]
  exact wrappedReturnMatrix_axes l r _

/-- A common scalar and one elevated coordinate. The axis index is 1 or 2
at a return, and a zero elevation includes the common-score case. -/
def axisScore (k : Fin 3) (s x : ℝ) : Score := fun i => s + if i = k then x else 0

theorem ReturnAxes.exists_axis {y : Score} (hy : ReturnAxes y) :
    ∃ k : Fin 3, k ≠ 0 ∧ ∃ x : ℝ, 0 ≤ x ∧ y = axisScore k (y 0) x := by
  rcases hy.2 with h | h
  · refine ⟨2, by decide, y 2 - y 0, sub_nonneg.mpr (hy.1 2), ?_⟩
    funext i
    fin_cases i <;> simp [axisScore, h] <;> ring
  · refine ⟨1, by decide, y 1 - y 0, sub_nonneg.mpr (hy.1 1), ?_⟩
    funext i
    fin_cases i <;> simp [axisScore, h] <;> ring

/-- Row `i` of a min-plus product is the endpoint update of row `i` of
its left factor by the right factor. -/
def minPlusMul (A B : Payoff) : Payoff :=
  Matrix.of fun i j => endpointUpdate B (A i) j

private theorem endpointUpdate_mul (A B : Payoff) (x : Score) (j : Fin 3) :
    endpointUpdate B (endpointUpdate A x) j = endpointUpdate (minPlusMul A B) x j := by
  apply le_antisymm
  · change _ ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun i => x i + endpointUpdate B (A i) j)
    apply Finset.le_inf' Finset.univ_nonempty _
    intro i _
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3))
      (fun k => A i k + B k j)
    change endpointUpdate B (A i) j = A i k + B k j at hk
    linarith only [hk, endpointUpdate_le B (endpointUpdate A x) k j, endpointUpdate_le A x i k]
  · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3))
      (fun k => endpointUpdate A x k + B k j)
    change endpointUpdate B (endpointUpdate A x) j = endpointUpdate A x k + B k j at hk
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3))
      (fun i => x i + A i k)
    change endpointUpdate A x k = x i + A i k at hi
    have h := endpointUpdate_le (minPlusMul A B) x i j
    change endpointUpdate (minPlusMul A B) x j ≤ x i + endpointUpdate B (A i) j at h
    linarith only [hk, hi, h, endpointUpdate_le B (A i) k j]

/-- A nonempty word has a real min-plus matrix product, independent of the
initial scores. The first letter supplies the initial product. -/
def wordProduct {E : Type*} (M : E → Payoff) (e : E) (tail : List E) : Payoff :=
  tail.foldl (fun A f => minPlusMul A (M f)) (M e)

theorem endpointScores_eq_wordProduct {E : Type*} (M : E → Payoff) (e : E)
    (tail : List E) (x : Score) :
    endpointScores M x (e :: tail) = endpointUpdate (wordProduct M e tail) x := by
  induction tail using List.reverseRecOn with
  | nil => rfl
  | append_singleton tail f ih =>
    change endpointScores M x ((e :: tail) ++ [f]) = _
    rw [endpointScores_snoc, ih]
    have hp : wordProduct M e (tail ++ [f]) = minPlusMul (wordProduct M e tail) (M f) := by
      simp [wordProduct, List.foldl_append]
    rw [hp]
    funext j
    exact endpointUpdate_mul _ _ _ j

/-- The smaller cost from the two unelevated input rows. -/
def axisBase (A : Payoff) (k j : Fin 3) : ℝ :=
  if k = 1 then min (A 0 j) (A 2 j) else min (A 0 j) (A 1 j)

private theorem min_shift (s a b : ℝ) : min (s + a) (s + b) = s + min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left (add_le_add_right h s), min_eq_left h]
  · rw [min_eq_right (add_le_add_right h s), min_eq_right h]

/-- Every endpoint of a complete matrix product from an axis input is a
minimum of two affine candidates, with slopes zero and one. -/
theorem endpointUpdate_axis (A : Payoff) (k : Fin 3) (hk : k ≠ 0) (s x : ℝ) (j : Fin 3) :
    endpointUpdate A (axisScore k s x) j = s + min (axisBase A k j) (A k j + x) := by
  rw [endpointUpdate_eq_min_three]
  fin_cases k
  · exact (hk rfl).elim
  · change min (s + 0 + A 0 j) (min (s + x + A 1 j) (s + 0 + A 2 j)) =
        s + min (min (A 0 j) (A 2 j)) (A 1 j + x)
    simp only [add_zero, show s + x + A 1 j = s + (A 1 j + x) by ring, min_shift]
    rw [min_comm (A 1 j + x) (A 2 j), ← min_assoc]
  · change min (s + 0 + A 0 j) (min (s + 0 + A 1 j) (s + x + A 2 j)) =
        s + min (min (A 0 j) (A 1 j)) (A 2 j + x)
    simp only [add_zero, show s + x + A 2 j = s + (A 2 j + x) by ring, min_shift, ← min_assoc]

/-- The center of the two score levels on an outgoing axis. -/
def axisCenter (y : Score) (k : Fin 3) : ℝ := (y 0 + y k) / 2

private theorem axisCenter_axisScore (k : Fin 3) (hk : k ≠ 0) (s x : ℝ) :
    axisCenter (axisScore k s x) k = s + x / 2 := by
  simp [axisCenter, axisScore, Ne.symm hk] <;> ring

/-- The four possible affine branches specify their closed domains, the
outgoing elevation and, for each nonconstant elevation, the center advance.
The two mixed-slope branches have slopes +1 and -1 in the elevation. -/
def AxisBranches (a b : Score) (s x : ℝ) (y : Score) (k : Fin 3) : Prop :=
  (a 0 ≤ b 0 + x → a k ≤ b k + x → y k - y 0 = a k - a 0) ∧
  (b 0 + x ≤ a 0 → b k + x ≤ a k → y k - y 0 = b k - b 0) ∧
  (a 0 ≤ b 0 + x → b k + x ≤ a k →
    y k - y 0 = x + b k - a 0 ∧
    axisCenter y k = s + x / 2 + (a 0 + b k) / 2) ∧
  (b 0 + x ≤ a 0 → a k ≤ b k + x →
    y k - y 0 = -x + a k - b 0 ∧
    axisCenter y k = s + x / 2 + (b 0 + a k) / 2)

private theorem axisBranches_of_min (a b : Score) (s x : ℝ) (y : Score)
    (h : ∀ j, y j = s + min (a j) (b j + x)) (k : Fin 3) :
    AxisBranches a b s x y k := by
  have h0 := h 0
  have hk := h k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0L hkL
    rw [min_eq_left h0L] at h0
    rw [min_eq_left hkL] at hk
    linarith only [h0, hk]
  · intro h0R hkR
    rw [min_eq_right h0R] at h0
    rw [min_eq_right hkR] at hk
    linarith only [h0, hk]
  · intro h0L hkR
    rw [min_eq_left h0L] at h0
    rw [min_eq_right hkR] at hk
    constructor
    · linarith only [h0, hk]
    · unfold axisCenter
      linarith only [h0, hk]
  · intro h0R hkL
    rw [min_eq_right h0R] at h0
    rw [min_eq_left hkL] at hk
    constructor
    · linarith only [h0, hk]
    · unfold axisCenter
      linarith only [h0, hk]

/-- A between-mark interval, including its closing original mark, has one
fixed real product. For either incoming axis it induces the two-affine
endpoint formula and the center translation on each nonconstant outgoing
branch. In particular this applies with any finite cap on the word length. -/
theorem markedInterval_reduction {E : Type*} (M : E → Payoff) (marked : E → Bool)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (pre : List E) (f : E) (hf : marked f = true) :
    ∃ A : Payoff,
      (∀ input, endpointScores M input (pre ++ [f]) = endpointUpdate A input) ∧
      ∀ k : Fin 3, k ≠ 0 → ∀ s x : ℝ, 0 ≤ x →
        let y := endpointScores M (axisScore k s x) (pre ++ [f])
        ReturnAxes y ∧
        axisCenter (axisScore k s x) k = s + x / 2 ∧
        (∀ j, y j = s + min (axisBase A k j) (A k j + x)) ∧
        ∀ l : Fin 3, AxisBranches (axisBase A k) (A k) s x y l := by
  have hprod : ∃ A : Payoff,
      ∀ input, endpointScores M input (pre ++ [f]) = endpointUpdate A input := by
    cases pre with
    | nil => exact ⟨M f, fun _ => rfl⟩
    | cons e tail =>
      exact ⟨wordProduct M e (tail ++ [f]), fun input => endpointScores_eq_wordProduct M e _ input⟩
  obtain ⟨A, hA⟩ := hprod
  refine ⟨A, hA, fun k hk s x _ => ?_⟩
  dsimp only
  have hform (j : Fin 3) : endpointScores M (axisScore k s x) (pre ++ [f]) j =
      s + min (axisBase A k j) (A k j + x) := by
    rw [hA, endpointUpdate_axis A k hk]
  exact ⟨endpointScores_ending_mark_axes M marked hreturn pre f hf _,
    axisCenter_axisScore k hk s x, hform,
    fun l => axisBranches_of_min _ _ _ _ _ hform l⟩

end

end Q61OriginalReturnAxes
