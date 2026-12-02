/- GID: D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Fin, mathlib/module/Mathlib.Algebra.Order.BigOperators.Ring.Finset, mathlib/module/Mathlib.Analysis.SpecificLimits.Basic, mathlib/module/Mathlib.Data.List.OfFn]
   utility: none
   digest: Quadratic upper bounds for offline min-plus payoffs with marked returns. -/
import D5.S3.Combinatorics.Graph.Walks.Q61ApproximateReturnStability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.OfFn

/-! The finite-horizon quadratic upper bound in §2 of
`q61-quadratic-false-return.txt`. Scores are the complete-Bob endpoint
scores. All losses in this file are measured in mean-score units. -/

namespace Q61QuadraticReturnBound

open Maths MeyerovitchYoungQ61Complete Q61AssignmentGuards Q61TightWalkPayoff
open Q61ApproximateReturnStability Filter
open scoped BigOperators Topology

noncomputable section

abbrev Score := Fin 3 → ℝ
abbrev Payoff := Matrix (Fin 3) (Fin 3) ℝ

def meanScore (x : Score) : ℝ := (x 0 + x 1 + x 2) / 3

def returnLoss (A : Payoff) (x : Score) : ℝ :=
  meanScore x - meanScore (endpointUpdate A x)

def wordLoss {E : Type*} (M : E → Payoff) (x : Score) (a : List E) : ℝ :=
  meanScore x - meanScore (endpointScores M x a)

def columnDeficit (A : Payoff) (x : Score) (j : Fin 3) : ℝ :=
  x j + A j j - endpointUpdate A x j

theorem columnDeficit_nonneg (A : Payoff) (x : Score) (j : Fin 3) :
    0 ≤ columnDeficit A x j :=
  sub_nonneg.mpr (endpointUpdate_le A x j j)

theorem sum_columnDeficit (A : Payoff) (x : Score)
    (hdiag : assignmentCost A (Equiv.refl _) = 0) :
    (∑ j, columnDeficit A x j) = 3 * returnLoss A x := by
  have hd : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa only [assignmentCost, Equiv.refl_apply, Fin.sum_univ_three] using hdiag
  simp only [Fin.sum_univ_three, columnDeficit, returnLoss, meanScore]
  linarith only [hd]

/-- At the mean-zero singleton guard, every diagonal candidate and every
comparison through column or row zero ties at zero. The remaining two
candidates are nonnegative. -/
structure StarReset (A : Payoff) (U : Score) : Prop where
  mean_zero : meanScore U = 0
  diagonal : ∀ j, U j + A j j = 0
  in_column_zero : ∀ i, U i + A i 0 = 0
  in_row_zero : ∀ j, U 0 + A 0 j = 0
  guard : ∀ i j, 0 ≤ U i + A i j

theorem StarReset.endpointUpdate_eq_zero {A : Payoff} {U : Score}
    (h : StarReset A U) (j : Fin 3) : endpointUpdate A U j = 0 := by
  apply le_antisymm ((endpointUpdate_le A U j j).trans_eq (h.diagonal j))
  exact Finset.le_inf' Finset.univ_nonempty _ (fun i _ => h.guard i j)

theorem StarReset.assignmentCost_zero {A : Payoff} {U : Score}
    (h : StarReset A U) : assignmentCost A (Equiv.refl _) = 0 := by
  have hm := h.mean_zero
  unfold meanScore at hm
  simp only [assignmentCost, Equiv.refl_apply, Fin.sum_univ_three]
  linarith only [hm, h.diagonal 0, h.diagonal 1, h.diagonal 2]

/-- The actual column deficits control both sides of each comparison with
the anchored input difference. -/
theorem StarReset.anchored_deficits {A : Payoff} {U : Score}
    (h : StarReset A U) (x : Score) (j : Fin 3) :
    (x 0 - U 0) - (x j - U j) ≤ columnDeficit A x 0 ∧
    (x j - U j) - (x 0 - U 0) ≤ columnDeficit A x j := by
  unfold columnDeficit
  constructor
  · linarith only [endpointUpdate_le A x j 0, h.diagonal 0, h.in_column_zero j]
  · linarith only [endpointUpdate_le A x 0 j, h.diagonal j, h.in_row_zero j]

/-- Pairwise output differences bound the absolute deviation from the mean.
The contribution of the coordinate itself vanishes in the average. -/
private theorem centered_le_of_pairwise (y : Score) (b : ℝ)
    (h : ∀ j k, y j - y k ≤ b) (j : Fin 3) :
    |y j - meanScore y| ≤ 2 * b / 3 := by
  unfold meanScore
  apply abs_le.mpr
  fin_cases j
  · change -(2 * b / 3) ≤ y 0 - (y 0 + y 1 + y 2) / 3 ∧
        y 0 - (y 0 + y 1 + y 2) / 3 ≤ 2 * b / 3
    exact ⟨by linarith only [h 1 0, h 2 0], by linarith only [h 0 1, h 0 2]⟩
  · change -(2 * b / 3) ≤ y 1 - (y 0 + y 1 + y 2) / 3 ∧
        y 1 - (y 0 + y 1 + y 2) / 3 ≤ 2 * b / 3
    exact ⟨by linarith only [h 0 1, h 2 1], by linarith only [h 1 0, h 1 2]⟩
  · change -(2 * b / 3) ≤ y 2 - (y 0 + y 1 + y 2) / 3 ∧
        y 2 - (y 0 + y 1 + y 2) / 3 ≤ 2 * b / 3
    exact ⟨by linarith only [h 0 2, h 1 2], by linarith only [h 2 0, h 2 1]⟩

theorem StarReset.output_spread_le {A : Payoff} {U : Score}
    (h : StarReset A U) (x : Score) (j k : Fin 3) :
    endpointUpdate A x j - endpointUpdate A x k ≤ 3 * returnLoss A x := by
  let u : Score := fun i => x i - U i
  have hu (i i' : Fin 3) : u i - u i' ≤ ∑ l, columnDeficit A x l := by
    have hlo : u 0 - u i' ≤ columnDeficit A x 0 := (h.anchored_deficits x i').1
    have hhi : u i - u 0 ≤ columnDeficit A x i := (h.anchored_deficits x i).2
    rw [Fin.sum_univ_three]
    fin_cases i
    · change u 0 - u i' ≤ columnDeficit A x 0 + columnDeficit A x 1 + columnDeficit A x 2
      linarith only [hlo, columnDeficit_nonneg A x 1, columnDeficit_nonneg A x 2]
    · change u 1 - u i' ≤ columnDeficit A x 0 + columnDeficit A x 1 + columnDeficit A x 2
      change u 1 - u 0 ≤ columnDeficit A x 1 at hhi
      linarith only [hlo, hhi, columnDeficit_nonneg A x 2]
    · change u 2 - u i' ≤ columnDeficit A x 0 + columnDeficit A x 1 + columnDeficit A x 2
      change u 2 - u 0 ≤ columnDeficit A x 2 at hhi
      linarith only [hlo, hhi, columnDeficit_nonneg A x 1]
  obtain ⟨lo, _, hlo⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3)) u
  have hmin (i : Fin 3) : u lo ≤ u i := by
    rw [← hlo]
    exact Finset.inf'_le u (Finset.mem_univ i)
  have houtlo : u lo ≤ endpointUpdate A x k := by
    unfold endpointUpdate
    apply Finset.le_inf' Finset.univ_nonempty _
    intro i _
    have hi := hmin i
    change u lo ≤ x i - U i at hi
    linarith only [hi, h.guard i k]
  have houthi : endpointUpdate A x j ≤ u j := by
    change endpointUpdate A x j ≤ x j - U j
    linarith only [endpointUpdate_le A x j j, h.diagonal j]
  have hspread := hu j lo
  rw [sum_columnDeficit A x h.assignmentCost_zero] at hspread
  linarith only [hspread, houtlo, houthi]

theorem StarReset.centered_output_le {A : Payoff} {U : Score}
    (h : StarReset A U) (x : Score) (j : Fin 3) :
    |endpointUpdate A x j - meanScore (endpointUpdate A x)| ≤ 2 * returnLoss A x := by
  simpa only [show ∀ d : ℝ, 2 * (3 * d) / 3 = 2 * d from fun d => by ring] using
    centered_le_of_pairwise (endpointUpdate A x) (3 * returnLoss A x) (h.output_spread_le x) j

/-- The raw score with mean zero and projective coordinates `z`. -/
def returnGuard (z : Fin 2 → ℝ) : Score :=
  ![-(z 0 + z 1) / 3, z 0 - (z 0 + z 1) / 3, z 1 - (z 0 + z 1) / 3]

/-- The literal-target return is the identity-assignment guard compiler with
both interval endpoints equal to `z` and projective translation `-z`. -/
def literalReturnMatrix (z : Fin 2 → ℝ) : Payoff :=
  guardMatrix (Equiv.refl (Fin 3)) ![0, -z 0, -z 1]
    ![![0, z 0, z 1], ![-z 0, 0, 1], ![-z 1, 1, 0]]

theorem literalReturnMatrix_starReset (z : Fin 2 → ℝ) (hz : |z 0 - z 1| ≤ 1) :
    StarReset (literalReturnMatrix z) (returnGuard z) := by
  classical
  let η : Score := ![0, -z 0, -z 1]
  let c : Fin 3 → Fin 3 → ℝ := ![![0, z 0, z 1], ![-z 0, 0, 1], ![-z 1, 1, 0]]
  have hmean : (∑ j, η j) / (Fintype.card (Fin 3) : ℝ) = -(z 0 + z 1) / 3 := by
    simp [Fin.sum_univ_three, η]
    <;> ring
  have hoff (j : Fin 3) : η j - (∑ k, η k) / (Fintype.card (Fin 3) : ℝ) =
      -returnGuard z j := by
    rw [hmean]
    fin_cases j <;> simp [η, returnGuard] <;> ring
  have hentry (i j : Fin 3) :
      literalReturnMatrix z i j = -returnGuard z j + c i j := by
    change guardMatrix (Equiv.refl (Fin 3)) η c i j = _
    simp only [guardMatrix, Matrix.of_apply, Equiv.refl_apply, hoff]
    by_cases hij : i = j
    · subst i
      have hd : c j j = 0 := by fin_cases j <;> rfl
      simp only [hd, ite_true]
    · rw [@ite_eq_right (i = j) (Classical.propDecidable (i = (Equiv.refl (Fin 3)) j)) hij ℝ 0 (c i j)]
  have hm : meanScore (returnGuard z) = 0 := by
    simp [meanScore, returnGuard]
    <;> ring
  have hd (j : Fin 3) : returnGuard z j + literalReturnMatrix z j j = 0 := by
    rw [hentry]
    fin_cases j <;> simp [returnGuard, c] <;> ring
  have hc (i : Fin 3) : returnGuard z i + literalReturnMatrix z i 0 = 0 := by
    rw [hentry]
    fin_cases i <;> simp [returnGuard, c] <;> ring
  have hr (j : Fin 3) : returnGuard z 0 + literalReturnMatrix z 0 j = 0 := by
    rw [hentry]
    fin_cases j <;> simp [returnGuard, c] <;> ring
  refine ⟨hm, hd, hc, hr, fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hd _).ge
    | exact (hc _).ge
    | exact (hr _).ge
    | rw [hentry]
      simp [returnGuard, c]
      linarith only [(abs_le.mp hz).1, (abs_le.mp hz).2]

/-- The four retained wrapped `C → P` branches use both choices of the
source endpoint independently and have literal output zero at the guard. -/
def wrappedReturnMatrix (left right : Bool) : Payoff :=
  literalReturnMatrix ![2 + Q61ClosedCircleTransfer.cut left, 2 + Q61ClosedCircleTransfer.cut right]

theorem wrappedReturnMatrix_starReset (left right : Bool) :
    StarReset (wrappedReturnMatrix left right)
      (returnGuard ![2 + Q61ClosedCircleTransfer.cut left, 2 + Q61ClosedCircleTransfer.cut right]) := by
  apply literalReturnMatrix_starReset
  cases left <;> cases right <;> norm_num [Q61ClosedCircleTransfer.cut]

private theorem meanScore_add_const (x : Score) (d : ℝ) :
    meanScore (fun j => x j + d) = meanScore x + d := by
  unfold meanScore
  ring

private theorem meanScore_mono : Monotone meanScore := by
  intro x y h
  unfold meanScore
  linarith only [h 0, h 1, h 2]

private theorem meanScore_zero : meanScore (fun _ => 0) = 0 := by
  norm_num [meanScore]

private theorem endpointScores_split {E : Type*} (M : E → Payoff) (x : Score)
    (a b : List E) :
    endpointScores M x (a ++ b) = endpointScores M (endpointScores M x a) b := by
  simp only [endpointScores, List.foldl_append]

theorem wordLoss_append {E : Type*} (M : E → Payoff) (x : Score) (a b : List E) :
    wordLoss M x (a ++ b) = wordLoss M x a + wordLoss M (endpointScores M x a) b := by
  simp only [wordLoss, endpointScores_split]
  ring

theorem wordLoss_snoc {E : Type*} (M : E → Payoff) (x : Score) (a : List E) (e : E) :
    wordLoss M x (a ++ [e]) = wordLoss M x a + returnLoss (M e) (endpointScores M x a) := by
  rw [wordLoss_append] <;> rfl

theorem returnLoss_nonneg {A : Payoff} (hdiag : assignmentCost A (Equiv.refl _) ≤ 0)
    (x : Score) : 0 ≤ returnLoss A x := by
  have h := (assignment_certificate A x (Equiv.refl _)).1.trans hdiag
  simp only [scoreIncrement, Fin.sum_univ_three] at h
  unfold returnLoss meanScore
  linarith only [h]

theorem wordLoss_nonneg {E : Type*} (M : E → Payoff)
    (hdiag : ∀ e, assignmentCost (M e) (Equiv.refl _) ≤ 0) (x : Score) (a : List E) :
    0 ≤ wordLoss M x a := by
  induction a using List.reverseRecOn with
  | nil => simp [wordLoss, endpointScores]
  | append_singleton a e ih =>
    rw [wordLoss_snoc]
    exact add_nonneg ih (returnLoss_nonneg (hdiag e) _)

/-- An actual inter-mark block inherits the zero-start gap, up to twice the
loss on the preceding mark. The same block is run from both starting scores. -/
theorem block_gap_le_loss_add_twice_markLoss {E : Type*} (M : E → Payoff)
    {A : Payoff} {U : Score} (hreset : StarReset A U) (x : Score) (a : List E)
    {gap : ℝ} (hgap : gap ≤ wordLoss M (fun _ => 0) a) :
    gap ≤ wordLoss M (endpointUpdate A x) a + 2 * returnLoss A x := by
  let y := endpointUpdate A x
  let d := 2 * returnLoss A x
  have hcompare (j : Fin 3) :
      |endpointScores M (fun i => y i - meanScore y) a j -
        endpointScores M (fun _ => 0) a j| ≤ d := by
    apply endpointScores_abs_sub_le
    intro i
    simpa only [sub_zero] using hreset.centered_output_le x i
  have hshift :
      endpointScores M (fun i => y i - meanScore y) a =
        fun j => endpointScores M y a j + (-meanScore y) := by
    simpa only [sub_eq_add_neg] using endpointScores_add_const M a y (-meanScore y)
  have hlo (j : Fin 3) : endpointScores M y a j + (-meanScore y) - d ≤
      endpointScores M (fun _ => 0) a j := by
    have hj := (abs_le.mp (hcompare j)).2
    rw [hshift] at hj
    linarith only [hj]
  have hmean := meanScore_mono (show (fun j => (endpointScores M y a j + (-meanScore y)) + (-d)) ≤
      endpointScores M (fun _ => 0) a from fun j => by
        simpa only [sub_eq_add_neg] using hlo j)
  rw [meanScore_add_const, meanScore_add_const] at hmean
  unfold wordLoss at hgap ⊢
  rw [meanScore_zero] at hgap
  change gap ≤ meanScore y - meanScore (endpointScores M y a) + d
  linarith only [hgap, hmean]

section Walks

variable {V E : Type*} {G : EdgeGraph V E}
variable (M : E → Payoff) (marked : E → Bool)

private theorem countP_snoc (a : List E) (f : E) :
    (a ++ [f]).countP marked = a.countP marked + (if marked f then 1 else 0) := by
  simp [List.countP_append, List.countP_cons]

/-- The induction retains the suffix after the last mark. Its stored bound
leaves two copies of the last mark's loss available for the next block. -/
private structure LastMark {s t : V} (x : Score) (c : ℝ) (p : G.Walk s t) where
  pre : List E
  last : E
  tail : G.Walk (G.target last) t
  split : p.edges = (pre ++ [last]) ++ tail.edges
  is_marked : marked last = true
  lengths : List ℕ
  positive : ∀ n ∈ lengths, 0 < n
  count : lengths.length + 1 = p.edges.countP marked
  length_le : lengths.sum ≤ (pre ++ [last]).length
  budget : (lengths.map (fun n : ℕ => c / (n : ℝ))).sum +
      2 * returnLoss (M last) (endpointScores M x pre) ≤
    3 * wordLoss M x (pre ++ [last])

variable {P : V} {c : ℝ}
variable (hdiag : ∀ e, assignmentCost (M e) (Equiv.refl _) ≤ 0)
variable (htarget : ∀ e, marked e = true → G.target e = P)
variable (hreset : ∀ e, marked e = true → ∃ U, StarReset (M e) U)
variable (hgap : ∀ {t} (p : G.Walk P t), 0 < p.edges.countP marked →
  c / (p.length : ℝ) ≤ wordLoss M (fun _ => 0) p.edges)

include hgap in
private theorem gap_of_start_eq {s t : V} (p : G.Walk s t) (hs : s = P)
    (hm : 0 < p.edges.countP marked) :
    c / (p.length : ℝ) ≤ wordLoss M (fun _ => 0) p.edges := by
  subst s
  exact hgap p hm

include hdiag htarget hreset hgap in
private theorem lastMark_exists {s t : V} (x : Score) (p : G.Walk s t)
    (hp : 0 < p.edges.countP marked) : Nonempty (LastMark M marked x c p) := by
  induction p with
  | nil => simp [EdgeGraph.Walk.edges] at hp
  | @concat u p f hf ih =>
    have hcount : (p.concat f hf).edges.countP marked =
        p.edges.countP marked + (if marked f then 1 else 0) := countP_snoc marked p.edges f
    by_cases hmark : marked f = true
    · rw [hcount, if_pos hmark] at hp
      by_cases hprev : 0 < p.edges.countP marked
      · obtain ⟨d⟩ := ih hprev
        let a := d.pre ++ [d.last]
        let b := d.tail.concat f hf
        have hs : (p.concat f hf).edges = a ++ b.edges := by
          simp only [EdgeGraph.Walk.edges_concat, d.split, a, b, List.append_assoc]
        have hmarkBlock : 0 < b.edges.countP marked := by
          change 0 < (d.tail.edges ++ [f]).countP marked
          rw [countP_snoc, if_pos hmark]
          omega
        have hBgap := gap_of_start_eq M marked hgap b (htarget d.last d.is_marked) hmarkBlock
        obtain ⟨U, hU⟩ := hreset d.last d.is_marked
        have hstep : c / (b.length : ℝ) ≤ wordLoss M (endpointScores M x a) b.edges +
            2 * returnLoss (M d.last) (endpointScores M x d.pre) := by
          dsimp only [a]
          rw [endpointScores_snoc]
          exact block_gap_le_loss_add_twice_markLoss M hU _ b.edges hBgap
        have hloss : wordLoss M x (p.edges ++ [f]) =
            wordLoss M x a + wordLoss M (endpointScores M x a) b.edges := by
          change wordLoss M x (p.concat f hf).edges = _
          rw [hs, wordLoss_append]
        have hnewMark : returnLoss (M f) (endpointScores M x p.edges) ≤
            wordLoss M (endpointScores M x a) b.edges := by
          change _ ≤ wordLoss M (endpointScores M x a) (d.tail.edges ++ [f])
          rw [wordLoss_snoc, ← endpointScores_split]
          change _ ≤ wordLoss M (endpointScores M x a) d.tail.edges +
            returnLoss (M f) (endpointScores M x (a ++ d.tail.edges))
          rw [← d.split]
          linarith only [wordLoss_nonneg M hdiag (endpointScores M x a) d.tail.edges]
        refine ⟨⟨p.edges, f, .nil, by simp [EdgeGraph.Walk.edges], hmark,
          b.length :: d.lengths, ?_, ?_, ?_, ?_⟩⟩
        · intro n hn
          rcases List.mem_cons.mp hn with rfl | hn
          · change 0 < d.tail.length + 1
            omega
          · exact d.positive n hn
        · rw [hcount, if_pos hmark, ← d.count] <;> rfl
        · have hlen : (p.edges ++ [f]).length = a.length + b.length := by
            calc
              _ = (a ++ b.edges).length := congrArg List.length hs
              _ = _ := by rw [List.length_append, b.edges_length]
          have hdlen : d.lengths.sum ≤ a.length := d.length_le
          change b.length + d.lengths.sum ≤ (p.edges ++ [f]).length
          omega
        · simp only [List.map_cons, List.sum_cons]
          have hbudget := d.budget
          change (d.lengths.map (fun n : ℕ => c / (n : ℝ))).sum +
            2 * returnLoss (M d.last) (endpointScores M x d.pre) ≤
              3 * wordLoss M x a at hbudget
          linarith only [hbudget, hstep, hnewMark, hloss]
      · have hzero : p.edges.countP marked = 0 := by omega
        refine ⟨⟨p.edges, f, .nil, by simp [EdgeGraph.Walk.edges], hmark,
          [], by simp, ?_, Nat.zero_le _, ?_⟩⟩
        · rw [hcount, if_pos hmark, hzero] <;> rfl
        · simp only [List.map_nil, List.sum_nil, zero_add, wordLoss_snoc]
          linarith only [wordLoss_nonneg M hdiag x p.edges,
            returnLoss_nonneg (hdiag f) (endpointScores M x p.edges)]
    · have hcount' : (p.concat f hf).edges.countP marked = p.edges.countP marked := by
        rw [hcount, if_neg hmark, Nat.add_zero]
      obtain ⟨d⟩ := ih (hcount' ▸ hp)
      refine ⟨⟨d.pre, d.last, d.tail.concat f hf, ?_, d.is_marked,
        d.lengths, d.positive, d.count.trans hcount'.symm, d.length_le, d.budget⟩⟩
      simp only [EdgeGraph.Walk.edges_concat, d.split, List.append_assoc]

include hdiag htarget hreset hgap in
/-- The inter-mark lengths are positive, use at most the horizon, and
their reciprocal sum times `c` is at most three times the physical loss.
The count is truncated at zero when there are no marks. -/
theorem interMark_reciprocal_sum {s t : V} (p : G.Walk s t) (x : Score) :
    ∃ lengths : List ℕ,
      (∀ n ∈ lengths, 0 < n) ∧
      lengths.length = p.edges.countP marked - 1 ∧ lengths.sum ≤ p.length ∧
      (lengths.map (fun n : ℕ => c / (n : ℝ))).sum ≤ 3 * wordLoss M x p.edges := by
  by_cases hp : 0 < p.edges.countP marked
  · obtain ⟨d⟩ := lastMark_exists M marked hdiag htarget hreset hgap x p hp
    have hlen := congrArg List.length d.split
    rw [p.edges_length, List.length_append] at hlen
    have hcount := d.count
    refine ⟨d.lengths, d.positive, by omega, d.length_le.trans (by omega), ?_⟩
    have h := d.budget
    rw [d.split, wordLoss_append]
    linarith only [h, returnLoss_nonneg (hdiag d.last) (endpointScores M x d.pre),
      wordLoss_nonneg M hdiag (endpointScores M x (d.pre ++ [d.last])) d.tail.edges]
  · have hzero : p.edges.countP marked = 0 := by omega
    refine ⟨[], by simp, by simp [hzero], Nat.zero_le _, ?_⟩
    simp only [List.map_nil, List.sum_nil]
    linarith only [wordLoss_nonneg M hdiag x p.edges]

end Walks

private theorem list_sum_over_indices {α : Type*} (f : α → ℝ) (a : List α) :
    (∑ i : Fin a.length, f (a.get i)) = (a.map f).sum := by
  rw [← List.sum_ofFn, List.ofFn_comp', List.ofFn_get]

private theorem reciprocal_sum_lower (ns : List ℕ) (hpos : ∀ n ∈ ns, 0 < n)
    (T : ℕ) (hT : 0 < T) (hlen : ns.sum ≤ T) {c : ℝ} (hc : 0 ≤ c) :
    c * (ns.length : ℝ) ^ 2 / (T : ℝ) ≤ (ns.map (fun n : ℕ => c / (n : ℝ))).sum := by
  cases ns with
  | nil => simp
  | cons n ns =>
    let a := n :: ns
    change c * (a.length : ℝ) ^ 2 / (T : ℝ) ≤ (a.map (fun n : ℕ => c / (n : ℝ))).sum
    have hpositive (i : Fin a.length) : 0 < (a.get i : ℝ) := by
      exact_mod_cast hpos _ (List.get_mem a i)
    have hsum : (∑ i : Fin a.length, (a.get i : ℝ)) = (a.sum : ℝ) := by
      rw [list_sum_over_indices, ← Nat.cast_list_sum]
    have hsum_pos : 0 < (a.sum : ℝ) := by
      exact_mod_cast (show 0 < a.sum from by
        change 0 < n + ns.sum
        have hn := hpos n List.mem_cons_self
        omega)
    have hsum_le : (a.sum : ℝ) ≤ (T : ℝ) := by exact_mod_cast hlen
    have hcs := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (Fin a.length))
      (fun _ => (1 : ℝ)) (g := fun i => (a.get i : ℝ)) (fun i _ => hpositive i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, one_pow, hsum] at hcs
    calc
      _ = c * ((a.length : ℝ) ^ 2 / (T : ℝ)) := by ring
      _ ≤ c * ((a.length : ℝ) ^ 2 / (a.sum : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hsum_pos hsum_le) hc
      _ ≤ c * ∑ i : Fin a.length, 1 / (a.get i : ℝ) := mul_le_mul_of_nonneg_left hcs hc
      _ = _ := by
        rw [Finset.mul_sum, ← list_sum_over_indices (fun n : ℕ => c / (n : ℝ)) a]
        exact Finset.sum_congr rfl (fun i _ => mul_one_div c (a.get i : ℝ))

/-- All walk lengths and mark counts are allowed, including the empty walk. -/
theorem wordLoss_ge_quadratic {V E : Type*} {G : EdgeGraph V E} {P : V} {c : ℝ}
    (M : E → Payoff) (marked : E → Bool)
    (hdiag : ∀ e, assignmentCost (M e) (Equiv.refl _) ≤ 0)
    (htarget : ∀ e, marked e = true → G.target e = P)
    (hreset : ∀ e, marked e = true → ∃ U, StarReset (M e) U)
    (hgap : ∀ {t} (p : G.Walk P t), 0 < p.edges.countP marked →
      c / (p.length : ℝ) ≤ wordLoss M (fun _ => 0) p.edges)
    (hc : 0 ≤ c) {s t : V} (p : G.Walk s t) (x : Score) {T : ℕ} (hT : p.length ≤ T) :
    c / 3 * ((p.edges.countP marked - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ) ≤
      wordLoss M x p.edges := by
  by_cases hTpos : 0 < T
  · obtain ⟨ns, hns, hcount, hlength, hloss⟩ :=
      interMark_reciprocal_sum M marked hdiag htarget hreset hgap p x
    have hcs := (reciprocal_sum_lower ns hns T hTpos (hlength.trans hT) hc).trans hloss
    rw [hcount] at hcs
    calc
      _ = (c * ((p.edges.countP marked - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ)) / 3 := by ring
      _ ≤ _ := (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).2 (by
        simpa only [mul_comm (wordLoss M x p.edges) 3] using hcs)
  · have hzero : T = 0 := by omega
    rw [hzero, Nat.cast_zero, div_zero]
    exact wordLoss_nonneg M hdiag x p.edges

/-- Square completion for every count and horizon. The count bound includes
the empty horizon, and no division by zero is needed in the marked case. -/
theorem reward_sub_quadratic_le {e γ : ℝ} (he : 0 ≤ e) (hγ : 0 < γ)
    {r T : ℕ} (hrT : r ≤ T) :
    e * (r : ℝ) - γ * ((r - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ) ≤
      e + e ^ 2 / (4 * γ) * (T : ℝ) := by
  by_cases hr : 0 < r
  · have hT : 0 < (T : ℝ) := by exact_mod_cast hr.trans_le hrT
    have hcast : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
      have hrNat : r = (r - 1) + 1 := by omega
      simpa only [Nat.cast_add_one] using congrArg (fun n : ℕ => (n : ℝ)) hrNat
    calc
      _ = e + e ^ 2 / (4 * γ) * (T : ℝ) -
            (2 * γ * ((r - 1 : ℕ) : ℝ) - e * (T : ℝ)) ^ 2 / (4 * γ * (T : ℝ)) := by
          conv_lhs => rw [hcast]
          field_simp [hγ.ne', hT.ne'] <;> ring
      _ ≤ _ := sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))
  · have hr0 : r = 0 := by omega
    have hnonneg : 0 ≤ e + e ^ 2 / (4 * γ) * (T : ℝ) := add_nonneg he (by positivity)
    simpa [hr0] using hnonneg

private theorem matrixMinimum_le_meanScore {E : Type*} (M : E → Payoff) (a : List E) :
    matrixMinimum M a ≤ meanScore (endpointScores M (fun _ => 0) a) := by
  have h (j : Fin 3) : matrixMinimum M a ≤ endpointScores M (fun _ => 0) a j := by
    rw [matrixMinimum_eq_inf]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  unfold meanScore
  linarith only [h 0, h 1, h 2]

private theorem sum_markBonus {E : Type*} (marked : E → Bool) (e : ℝ) (a : List E) :
    (a.map (fun f => if marked f then e else 0)).sum = e * (a.countP marked : ℝ) := by
  induction a with
  | nil => simp
  | cons f a ih =>
    by_cases hf : marked f = true
    · simp only [List.map_cons, List.sum_cons, List.countP_cons, if_pos hf, ih,
        Nat.cast_add, Nat.cast_one]
      ring
    · simp only [List.map_cons, List.sum_cons, List.countP_cons, if_neg hf, ih,
        Nat.add_zero, zero_add]

/-- Finite-horizon upper bound for the rewarded complete-Bob payoff.
Alice may start at any vertex. The gap is tested only on marked walks
from the common target of the marks, at physical zero. -/
theorem matrixMinimum_reward_le {V E : Type*} {G : EdgeGraph V E} {P : V} {c e : ℝ}
    (M : E → Payoff) (marked : E → Bool)
    (hdiag : ∀ f, assignmentCost (M f) (Equiv.refl _) ≤ 0)
    (htarget : ∀ f, marked f = true → G.target f = P)
    (hreset : ∀ f, marked f = true → ∃ U, StarReset (M f) U)
    (hgap : ∀ {t} (p : G.Walk P t), 0 < p.edges.countP marked →
      c / (p.length : ℝ) ≤ wordLoss M (fun _ => 0) p.edges)
    (hc : 0 < c) (he : 0 ≤ e) {s t : V} (p : G.Walk s t) {T : ℕ} (hT : p.length ≤ T) :
    matrixMinimum (fun f i j => M f i j + (if marked f then e else 0)) p.edges ≤
      e + e ^ 2 / (4 * (c / 3)) * (T : ℝ) := by
  have hreward := matrixMinimum_edge_bonus M (fun f => if marked f then e else 0) p.edges
  rw [sum_markBonus] at hreward
  have hpay : matrixMinimum M p.edges ≤ -wordLoss M (fun _ => 0) p.edges := by
    simpa only [wordLoss, meanScore_zero, zero_sub, neg_neg] using
      matrixMinimum_le_meanScore M p.edges
  have hloss := wordLoss_ge_quadratic M marked hdiag htarget hreset hgap hc.le p (fun _ => 0) hT
  have hrT : p.edges.countP marked ≤ T := by
    have hr := List.countP_le_length (p := marked) (l := p.edges)
    rw [p.edges_length] at hr
    exact hr.trans hT
  rw [hreward]
  calc
    _ ≤ e * (p.edges.countP marked : ℝ) -
          c / 3 * ((p.edges.countP marked - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ) := by
        linarith only [hpay, hloss]
    _ ≤ _ := reward_sub_quadratic_le he (by positivity) hrT

/-- The norm of a nonzero quadratic integer is a nonzero integer.
A positive bound on the conjugate gives a reciprocal bound on its value. -/
theorem sqrtTwo_separation (a b : ℤ) {K : ℝ} (hK : 0 < K)
    (hx : (a : ℝ) + (b : ℝ) * Real.sqrt 2 ≠ 0)
    (hconj : |(a : ℝ) - (b : ℝ) * Real.sqrt 2| ≤ K) :
    1 / K ≤ |(a : ℝ) + (b : ℝ) * Real.sqrt 2| := by
  have hy : (a : ℝ) - (b : ℝ) * Real.sqrt 2 ≠ 0 := by
    intro hz
    by_cases hb : b = 0
    · apply hx
      simpa [hb] using hz
    · have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      apply irrational_sqrt_two.ne_rational a b
      exact (eq_div_iff hb').2 (by linarith only [hz])
  have hprod : ((a ^ 2 - 2 * b ^ 2 : ℤ) : ℝ) =
      ((a : ℝ) + (b : ℝ) * Real.sqrt 2) * ((a : ℝ) - (b : ℝ) * Real.sqrt 2) := by
    push_cast
    calc
      _ = (a : ℝ) ^ 2 - (b : ℝ) ^ 2 * (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      _ = _ := by ring
  have hn : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
    intro hz
    have hcast : ((a ^ 2 - 2 * b ^ 2 : ℤ) : ℝ) = 0 := by
      exact_mod_cast hz
    exact mul_ne_zero hx hy (hprod.symm.trans hcast)
  have hnorm : (1 : ℝ) ≤ |((a ^ 2 - 2 * b ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  rw [hprod, abs_mul] at hnorm
  exact (div_le_iff₀ hK).2 (hnorm.trans (mul_le_mul_of_nonneg_left hconj (abs_nonneg _)))

/-- Coefficients of `d * x` in the basis `1, √2`, with a bound on the
conjugate of that scaled number. -/
def HasQuadraticBound (d B x : ℝ) : Prop :=
  ∃ a b : ℤ, d * x = (a : ℝ) + (b : ℝ) * Real.sqrt 2 ∧
    |(a : ℝ) - (b : ℝ) * Real.sqrt 2| ≤ B

private theorem HasQuadraticBound.add {d B B' x y : ℝ}
    (hx : HasQuadraticBound d B x) (hy : HasQuadraticBound d B' y) :
    HasQuadraticBound d (B + B') (x + y) := by
  obtain ⟨a, b, hx, hBx⟩ := hx
  obtain ⟨a', b', hy, hBy⟩ := hy
  refine ⟨a + a', b + b', ?_, ?_⟩
  · rw [mul_add, hx, hy]
    push_cast
    ring
  · push_cast
    have heq : (a : ℝ) + (a' : ℝ) - ((b : ℝ) + (b' : ℝ)) * Real.sqrt 2 =
        ((a : ℝ) - (b : ℝ) * Real.sqrt 2) + ((a' : ℝ) - (b' : ℝ) * Real.sqrt 2) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add hBx hBy)

/-- Each minimum is attained by an actual row. This keeps both the
denominator and the conjugate bound along the zero-start recurrence. -/
theorem endpointScores_quadraticBound {E : Type*} (M : E → Payoff) {d C : ℝ}
    (hentry : ∀ f i j, HasQuadraticBound d (d * C) (M f i j)) (a : List E) (j : Fin 3) :
    HasQuadraticBound d (d * C * (a.length : ℝ)) (endpointScores M (fun _ => 0) a j) := by
  induction a using List.reverseRecOn generalizing j with
  | nil => exact ⟨0, 0, by simp [endpointScores], by simp⟩
  | append_singleton a f ih =>
    rw [endpointScores_snoc]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3))
      (fun i => endpointScores M (fun _ => 0) a i + M f i j)
    change endpointUpdate (M f) (endpointScores M (fun _ => 0) a) j =
      endpointScores M (fun _ => 0) a i + M f i j at hi
    rw [hi]
    simpa only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one] using (ih i).add (hentry f i j)

theorem endpointMean_quadraticBound {E : Type*} (M : E → Payoff) {d C : ℝ}
    (hentry : ∀ f i j, HasQuadraticBound d (d * C) (M f i j)) (a : List E) :
    HasQuadraticBound (3 * d) (3 * d * C * (a.length : ℝ))
      (meanScore (endpointScores M (fun _ => 0) a)) := by
  let y := endpointScores M (fun _ => 0) a
  have h (j : Fin 3) : HasQuadraticBound d (d * C * (a.length : ℝ)) (y j) :=
    endpointScores_quadraticBound M hentry a j
  obtain ⟨p, q, hval, hbound⟩ := ((h 0).add (h 1)).add (h 2)
  refine ⟨p, q, ?_, ?_⟩
  · calc
      (3 * d) * meanScore y = d * (y 0 + y 1 + y 2) := by unfold meanScore; ring
      _ = _ := hval
  · convert hbound using 1 <;> ring

/-- A strictly negative zero-start endpoint mean has an inverse-length gap.
The averaging step contributes the factor of three in the denominator. -/
theorem zeroStart_gap_of_quadraticEntries {E : Type*} (M : E → Payoff) {d C : ℝ}
    (hd : 0 < d) (hC : 0 < C)
    (hentry : ∀ f i j, HasQuadraticBound d (d * C) (M f i j)) (a : List E)
    (ha : 0 < a.length) (hnegative : meanScore (endpointScores M (fun _ => 0) a) < 0) :
    1 / ((3 * d) ^ 2 * C * (a.length : ℝ)) ≤ wordLoss M (fun _ => 0) a := by
  let μ := meanScore (endpointScores M (fun _ => 0) a)
  have hμ : μ < 0 := hnegative
  obtain ⟨p, q, hval, hbound⟩ := endpointMean_quadraticBound M hentry a
  change (3 * d) * μ = _ at hval
  have hn : 0 < (a.length : ℝ) := by exact_mod_cast ha
  have hD : 0 < 3 * d := by positivity
  have hK : 0 < 3 * d * C * (a.length : ℝ) := by positivity
  have hne : (p : ℝ) + (q : ℝ) * Real.sqrt 2 ≠ 0 := by
    rw [← hval]
    exact mul_ne_zero hD.ne' hμ.ne
  have hsep := sqrtTwo_separation p q hK hne hbound
  rw [← hval, abs_mul, abs_of_pos hD, abs_of_neg hμ] at hsep
  rw [wordLoss, meanScore_zero, zero_sub]
  change 1 / ((3 * d) ^ 2 * C * (a.length : ℝ)) ≤ -μ
  apply (div_le_iff₀ (by positivity : 0 < (3 * d) ^ 2 * C * (a.length : ℝ))).2
  calc
    1 ≤ ((3 * d) * (-μ)) * (3 * d * C * (a.length : ℝ)) := (div_le_iff₀ hK).1 hsep
    _ = _ := by ring

/-- With zero potential and the identity assignment, excluding a tight
zero-start walk gives the strictly negative mean needed by separation. -/
theorem endpointMean_neg_of_not_tight {V E : Type*} {G : EdgeGraph V E}
    (M : E → Payoff) (hdiag : ∀ f, assignmentCost (M f) (Equiv.refl _) ≤ 0)
    {s t : V} (p : G.Walk s t)
    (hnot : ¬ TightAlong G M (fun _ => Equiv.refl _) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) p) :
    meanScore (endpointScores M (fun _ => 0) p.edges) < 0 := by
  have hcap (f : E) : assignmentCost (M f) (Equiv.refl _) ≤
      0 + (0 : ℝ) - 0 := by simpa only [add_zero, sub_zero] using hdiag f
  have h := walk_assignment_certificate G M (fun _ => Equiv.refl _)
    (fun _ => 0) (fun _ => 0) hcap (fun _ => 0) p
  have hs : (p.edges.map (fun _ => (0 : ℝ))).sum = 0 := by simp
  have htotal : (∑ j, endpointScores M (fun _ => 0) p.edges j) ≤ 0 ∧
      ((∑ j, endpointScores M (fun _ => 0) p.edges j) = 0 ↔
        TightAlong G M (fun _ => Equiv.refl _) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) p) := by
    simpa only [Finset.sum_const_zero, sub_zero, add_zero, hs] using h
  have hlt := lt_of_le_of_ne htotal.1 (fun hz => hnot (htotal.2.mp hz))
  rw [Fin.sum_univ_three] at hlt
  exact div_neg_of_neg_of_pos hlt (by norm_num)

/-- Section 2's finite-horizon bound with entry denominator `d` and
unscaled conjugate bound `C`. The compiler uses `d = 3` and `C = 96`.
Strict negativity is the graph and nonhalting input to this estimate. -/
theorem matrixMinimum_wrappedReturn_reward_le {V E : Type*} {G : EdgeGraph V E}
    {P : V} {d C e : ℝ} (M : E → Payoff) (marked : E → Bool)
    (hd : 0 < d) (hC : 0 < C) (he : 0 ≤ e)
    (hdiag : ∀ f, assignmentCost (M f) (Equiv.refl _) ≤ 0)
    (htarget : ∀ f, marked f = true → G.target f = P)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (hentry : ∀ f i j, HasQuadraticBound d (d * C) (M f i j))
    (hnegative : ∀ {t} (q : G.Walk P t), 0 < q.edges.countP marked →
      meanScore (endpointScores M (fun _ => 0) q.edges) < 0)
    {s t : V} (p : G.Walk s t) {T : ℕ} (hT : p.length ≤ T) :
    matrixMinimum (fun f i j => M f i j + (if marked f then e else 0)) p.edges ≤
      e + (3 * (3 * d) ^ 2 * C / 4) * e ^ 2 * (T : ℝ) := by
  let c := 1 / ((3 * d) ^ 2 * C)
  have hc : 0 < c := by dsimp [c]; positivity
  have hr (f : E) (hf : marked f = true) : ∃ U, StarReset (M f) U := by
    obtain ⟨l, r, hm⟩ := hreturn f hf
    rw [hm]
    exact ⟨_, wrappedReturnMatrix_starReset l r⟩
  have hg {u : V} (q : G.Walk P u) (hm : 0 < q.edges.countP marked) :
      c / (q.length : ℝ) ≤ wordLoss M (fun _ => 0) q.edges := by
    have hq : 0 < q.edges.length :=
      hm.trans_le (List.countP_le_length (p := marked) (l := q.edges))
    have h := zeroStart_gap_of_quadraticEntries M hd hC hentry q.edges hq (hnegative q hm)
    rw [q.edges_length] at h
    simpa only [c, div_div] using h
  calc
    _ ≤ e + e ^ 2 / (4 * (c / 3)) * (T : ℝ) :=
      matrixMinimum_reward_le M marked hdiag htarget hr hg hc he p hT
    _ = _ := by
      dsimp only [c]
      field_simp [hd.ne', hC.ne'] <;> ring

/-- A convergent sequence of normalized finite-horizon maxima inherits
the quadratic coefficient. The same statement applies to either start rule. -/
theorem value_le_of_finite_upper {best : ℕ → ℝ} {e K value : ℝ}
    (hbest : ∀ T : ℕ, 0 < T → best T ≤ e + K * (T : ℝ))
    (hlim : Tendsto (fun T : ℕ => best T / (T : ℝ)) atTop (𝓝 value)) :
    value ≤ K := by
  have hmajorant : Tendsto (fun T : ℕ => e / (T : ℝ) + K) atTop (𝓝 K) := by
    simpa only [zero_add] using
      (tendsto_const_div_atTop_nhds_zero_nat e).add_const K
  apply le_of_tendsto_of_tendsto hlim hmajorant
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
  have hT' : 0 < T := by omega
  have hpos : 0 < (T : ℝ) := by exact_mod_cast hT'
  calc
    best T / (T : ℝ) ≤ (e + K * (T : ℝ)) / (T : ℝ) :=
      div_le_div_of_nonneg_right (hbest T hT') hpos.le
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hpos.ne']

end

end Q61QuadraticReturnBound
