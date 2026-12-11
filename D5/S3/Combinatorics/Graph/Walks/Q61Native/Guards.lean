/- GID: D5/S3/Combinatorics/Graph/Walks/Q61Native/Guards
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61Native/Guards
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Literal quadratic matrices and attained one-edge guards for native returns. -/
import D5.S3.Combinatorics.Graph.Walks.Q61EndpointEnvelope

/-!
Source: Lemma 213.1 and equation (213.8) of
`MEYEROVITCH_YOUNG_ASSIGNMENT_THRESHOLD_AND_COUPLED_ROTATION_CONTINUATION_V.md`,
Theory revision f7793740bb84fe42c7b0242c5f57b55d00445f38.

The game and questions are due to Meyerovitch and Young; the two-below-angle
construction is the supplied Theory author's construction. This module defines
its literal physical matrices and the repository's existing offline complete-
Bob recurrence. Rows are source states, columns are destination states, and
Y permutes BOTH indices. Every edge has duration one. Preparations retain all
45 costs, although the displayed entry and returns use only the core edges.

Scope: literal data and one-edge certificates for the positive-embedding
sqrt(2) fixture (213.8). The companion `Q61Native.Returns` composes these
certificates, proves the closed return intervals and computes the common suffix.
The general five-real-parameter chamber version of Lemma
213.1, infinite orbit/density, fixed-clock state bounds, itinerary rates and
the original unrestricted Q6.1/Q6.2 are not proved here. The charts are defined
rows; their behavior is computed from matrices, never postulated.

The finite certificates below check every competitor at each literal edge.
The companion derives closed intervals from `wordProduct` and
`Q61EndpointEnvelope.min_translate_reconstruct`. No sample or floating-point
calculation occurs in the proof terms.
-/

namespace Q61TwoBelowNativeReturns

open Maths MeyerovitchYoungQ61Complete Q61AssignmentGuards
open Q61QuadraticReturnBound Q61OriginalReturnAxes

noncomputable section

/-- The positive real embedding; no abstract quadratic-field order is assumed. -/
def s : ℝ := Real.sqrt 2

def t : ℝ := 1 / 4 + 2 * s / 15
def r : ℝ := 1 / 5
def b : ℝ := 1 / 2 + s / 5
def v : ℝ := 1 / 25
def ell : ℝ := 1 / 3
def d : ℝ := t - r
def e : ℝ := b - v
def c : ℝ := 3 * b - 2
def h : ℝ := 1 - d - e
def width : ℝ := c + h
def cut : ℝ := ell + h
def top : ℝ := ell + width
def z₀ : ℝ := 2 * b - 1

def gI : ℝ := -t / 3
def gP : ℝ := (2 - 3 * b - 2 * t) / 3
def gM : ℝ := (1 - 2 * b - 3 * t) / 3
def gE : ℝ := -t - 1 / 3

private theorem root_bounds : (7 : ℝ) / 5 < s ∧ s < 10 / 7 := by
  have hnonneg : 0 ≤ s := Real.sqrt_nonneg 2
  have hsquare : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · by_contra hn
    have hle : s ≤ (7 : ℝ) / 5 := le_of_not_gt hn
    have hp := mul_nonneg hnonneg (sub_nonneg.mpr hle)
    nlinarith only [hsquare, hp, hle]
  · by_contra hn
    have hle : (10 : ℝ) / 7 ≤ s := le_of_not_gt hn
    have hp : 0 ≤ (s - 10 / 7) * (s + 10 / 7) :=
      mul_nonneg (sub_nonneg.mpr hle) (by linarith only [hnonneg])
    nlinarith only [hsquare, hp]

/-- All comparisons in (213.3), with each max/min comparison expanded into
its component strict inequalities. This certifies that the fixture is inside
that chamber; it does not generalize the return theorem to the whole chamber. -/
theorem fixture_chamber :
    0 < r ∧ r < t ∧ t < 1 ∧ 0 < v ∧ v < d ∧ d < b ∧ b < 1 ∧
    0 < c ∧ 0 < h ∧ 0 < ell ∧ 1 - b < ell ∧ 1 - 2 * t + r < ell ∧
    2 - 2 * b - d < ell ∧ cut < 2 - 2 * b - v ∧ cut < 3 - 3 * b - d ∧
    top < 1 - d ∧ d - v < 1 - b ∧ 1 - b + d + t < 1 ∧
    b + v < 1 - b + d + t ∧ t < 2 * b - 1 ∧ c < 2 * t ∧ ell < z₀ ∧ z₀ < top := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp [r, t, v, d, b, c, h, e, ell, cut, top, width, z₀]
    linarith only [root_bounds.1, root_bounds.2]

inductive Phase
  | a | bb
  deriving DecidableEq

instance : Fintype Phase := ⟨{.a, .bb}, by intro x; cases x <;> simp⟩

/-- Four critical, four preparation, return, loop, and identity preparation. -/
inductive Edge
  | xp | xm | yp | ym | ret | loop | uxp | uxm | uyp | uym | ui
  deriving DecidableEq

instance : Fintype Edge :=
  ⟨{.xp, .xm, .yp, .ym, .ret, .loop, .uxp, .uxm, .uyp, .uym, .ui},
    by intro x; cases x <;> simp⟩

/-- The existing repository graph semantics; no new notion of legal word. -/
def graph : EdgeGraph Phase Edge where
  source
    | .ret => .bb
    | _ => .a
  target
    | .ret | .loop => .a
    | _ => .bb

theorem edge_count : Fintype.card Edge = 11 := by decide

/-- One list entry is one physical edge, also for critical-return pairs. -/
def duration (_ : Edge) : ℕ := 1

/-- Equation (213.1), including its original min/max and column shifts.
`prep = true` replaces precisely C(2,1) by 1, then subtracts 10 everywhere. -/
def literalCritical (a toll : ℝ) (prep : Bool) : Payoff :=
  let C : Payoff := ![![0, min 1 (1 - a), 1], ![-max 0 (-a), 0, 1],
    ![0, if prep then 1 else -toll, 0]]
  fun i j => C i j + (![ -a, 2 * a, -a] : Score) j / 3 - if prep then 10 else 0

def returnMatrix : Payoff := ![![0, 1, 1], ![0, 0, 1], ![0, 1, 0]]

/-- The same permutation is applied to the source and destination index. -/
def swapY : Fin 3 → Fin 3 := ![0, 2, 1]

def matrix : Edge → Payoff
  | .xp => literalCritical t r false
  | .xm => literalCritical (t - 1) r false
  | .yp => fun i j => literalCritical b v false (swapY i) (swapY j)
  | .ym => fun i j => literalCritical (b - 1) v false (swapY i) (swapY j)
  | .ret => returnMatrix
  | .loop => fun _ _ => -1
  | .uxp => literalCritical t r true
  | .uxm => literalCritical (t - 1) r true
  | .uyp => fun i j => literalCritical b v true (swapY i) (swapY j)
  | .uym => fun i j => literalCritical (b - 1) v true (swapY i) (swapY j)
  | .ui => fun i j => returnMatrix i j - 10

private def plusMatrix (theta toll : ℝ) : Payoff :=
  ![![-theta / 3, 1 - theta + 2 * theta / 3, 1 - theta / 3],
    ![-theta / 3, 2 * theta / 3, 1 - theta / 3],
    ![-theta / 3, -toll + 2 * theta / 3, -theta / 3]]

private def minusMatrix (theta toll : ℝ) : Payoff :=
  let q := 1 - theta
  ![![q / 3, 1 - 2 * q / 3, 1 + q / 3],
    ![-2 * q / 3, -2 * q / 3, 1 + q / 3],
    ![q / 3, -toll - 2 * q / 3, q / 3]]

private def expandedMatrix : Edge → Payoff
  | .xp => plusMatrix t r
  | .xm => minusMatrix t r
  | .yp => fun i j => plusMatrix b v (swapY i) (swapY j)
  | .ym => fun i j => minusMatrix b v (swapY i) (swapY j)
  | .ret => returnMatrix
  | .loop => fun _ _ => -1
  | .uxp => fun i j => plusMatrix t (-1) i j - 10
  | .uxm => fun i j => minusMatrix t (-1) i j - 10
  | .uyp => fun i j => plusMatrix b (-1) (swapY i) (swapY j) - 10
  | .uym => fun i j => minusMatrix b (-1) (swapY i) (swapY j) - 10
  | .ui => fun i j => returnMatrix i j - 10

private theorem matrix_eq_expanded : matrix = expandedMatrix := by
  have ht0 : 0 ≤ t := by dsimp [t]; linarith only [root_bounds.1]
  have ht1 : t ≤ 1 := by dsimp [t]; linarith only [root_bounds.2]
  have hb0 : 0 ≤ b := by dsimp [b]; linarith only [root_bounds.1]
  have hb1 : b ≤ 1 := by dsimp [b]; linarith only [root_bounds.2]
  have mt : min (1 : ℝ) (1 - t) = 1 - t := min_eq_right (by linarith only [ht0])
  have xt : max (0 : ℝ) (-t) = 0 := max_eq_left (by linarith only [ht0])
  have nt : min (1 : ℝ) (1 - (t - 1)) = 1 := min_eq_left (by linarith only [ht1])
  have yt : max (0 : ℝ) (1 - t) = 1 - t := max_eq_right (by linarith only [ht1])
  have mb : min (1 : ℝ) (1 - b) = 1 - b := min_eq_right (by linarith only [hb0])
  have xb : max (0 : ℝ) (-b) = 0 := max_eq_left (by linarith only [hb0])
  have nb : min (1 : ℝ) (1 - (b - 1)) = 1 := min_eq_left (by linarith only [hb1])
  have yb : max (0 : ℝ) (1 - b) = 1 - b := max_eq_right (by linarith only [hb1])
  funext f i j
  cases f <;> fin_cases i <;> fin_cases j <;>
    simp [matrix, expandedMatrix, literalCritical, plusMatrix, minusMatrix, swapY,
      returnMatrix, mt, xt, nt, yt, mb, xb, nb, yb] <;> ring

private def xpPair : graph.Walk .a .a :=
  (EdgeGraph.Walk.nil : graph.Walk .a .a) |>.concat .xp rfl |>.concat .ret rfl
private def xmPair : graph.Walk .a .a :=
  (EdgeGraph.Walk.nil : graph.Walk .a .a) |>.concat .xm rfl |>.concat .ret rfl
private def ypPair : graph.Walk .a .a :=
  (EdgeGraph.Walk.nil : graph.Walk .a .a) |>.concat .yp rfl |>.concat .ret rfl
private def ymPair : graph.Walk .a .a :=
  (EdgeGraph.Walk.nil : graph.Walk .a .a) |>.concat .ym rfl |>.concat .ret rfl

/-- Literal closed walks of (213.4), and the common physical suffix. -/
def I : graph.Walk .a .a := xpPair
def P : graph.Walk .a .a :=
  (((ymPair.append ypPair).append xpPair).append ymPair).append xpPair
def M : graph.Walk .a .a :=
  (((ypPair.append ymPair).append xpPair).append xpPair).append xpPair
def E : graph.Walk .a .a := I.append P
def S : graph.Walk .a .a := xmPair

theorem physical_lengths :
    I.edges.length = 2 ∧ P.edges.length = 10 ∧ M.edges.length = 10 ∧
    E.edges.length = 12 ∧ S.edges.length = 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The actual three-state row, in global order 0,X,Y. -/
def chart (z : ℝ) : Score := ![0, z + d, z]

/-- A raw row includes its true common scalar; it is not a quotient row. -/
def raw (gain z : ℝ) : Score := fun j => gain + chart z j

def suffixRow (z : ℝ) : Score :=
  ![z + d - 1 + (1 - t) / 3, z + d - 1 + (1 - t) / 3, z + (1 - t) / 3]

/-- Finite attained-infimum certificate, with an arbitrary predecessor in
each column. Winners need not form a permutation. -/
private theorem update_of_winner (winner : Fin 3 → Fin 3) {f : Edge} {x y : Score}
    (lower : ∀ i j, y j ≤ x i + matrix f i j)
    (attain : ∀ j, x (winner j) + matrix f (winner j) j = y j) :
    endpointUpdate (matrix f) x = y := by
  funext j
  apply le_antisymm
  · exact (endpointUpdate_le _ _ (winner j) j).trans_eq (attain j)
  · unfold endpointUpdate
    apply Finset.le_inf' Finset.univ_nonempty _
    intro i _
    exact lower i j

private theorem scores_cons {f : Edge} (tail : List Edge) {x y : Score}
    (hxy : endpointUpdate (matrix f) x = y) :
    endpointScores matrix x (f :: tail) = endpointScores matrix y tail := by
  change endpointScores matrix (endpointUpdate (matrix f) x) tail = _
  exact congrArg (fun q => endpointScores matrix q tail) hxy

/-- Only finite index splitting and linear arithmetic after literal-matrix
expansion. Each invocation proves all nine competitor inequalities. -/
local macro "native_step" winner:term : tactic =>
  `(tactic| (
    apply update_of_winner $winner
    · intro i j
      rw [matrix_eq_expanded]
      fin_cases i <;> fin_cases j <;>
        simp only [expandedMatrix, plusMatrix, minusMatrix, returnMatrix, swapY,
          t, r, b, v, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Matrix.cons_val_succ, Matrix.cons_val_succ'] <;>
        linarith only [root_bounds.1, root_bounds.2]
    · intro j
      rw [matrix_eq_expanded]
      fin_cases j <;>
        simp only [expandedMatrix, plusMatrix, minusMatrix, returnMatrix, swapY,
          t, r, b, v, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Matrix.cons_val_succ, Matrix.cons_val_succ'] <;>
        ring))

private theorem i_left_step_1 :
    endpointUpdate (matrix .xp) ![0, ((23 / 60) + (2 / 15) * s), (1 / 3)] =
      ![((-1 / 12) + (-2 / 45) * s), ((3 / 10) + (4 / 45) * s), ((1 / 4) + (-2 / 45) * s)] := by
  native_step ![0, 2, 2]

private theorem i_left_step_2 :
    endpointUpdate (matrix .ret) ![((-1 / 12) + (-2 / 45) * s), ((3 / 10) + (4 / 45) * s),
        ((1 / 4) + (-2 / 45) * s)] =
      ![((-1 / 12) + (-2 / 45) * s), ((3 / 10) + (4 / 45) * s), ((1 / 4) + (-2 / 45) * s)] := by
  native_step ![0, 1, 2]

private theorem i_right_step_1 :
    endpointUpdate (matrix .xp) ![0, ((28 / 75) + (2 / 5) * s), ((97 / 300) + (4 / 15) * s)] =
      ![((-1 / 12) + (-2 / 45) * s), ((29 / 100) + (16 / 45) * s), ((6 / 25) + (2 / 9) * s)] := by
  native_step ![0, 2, 2]

private theorem i_right_step_2 :
    endpointUpdate (matrix .ret) ![((-1 / 12) + (-2 / 45) * s), ((29 / 100) + (16 / 45) * s),
        ((6 / 25) + (2 / 9) * s)] =
      ![((-1 / 12) + (-2 / 45) * s), ((29 / 100) + (16 / 45) * s), ((6 / 25) + (2 / 9) * s)] := by
  native_step ![0, 1, 2]

private theorem p_left_step_1 :
    endpointUpdate (matrix .ym) ![0, ((23 / 60) + (2 / 15) * s), (1 / 3)] =
      ![((1 / 6) + (-1 / 15) * s), ((11 / 20) + (1 / 15) * s), ((2 / 15) * s)] := by
  native_step ![0, 1, 2]

private theorem p_left_step_2 :
    endpointUpdate (matrix .ret) ![((1 / 6) + (-1 / 15) * s), ((11 / 20) + (1 / 15) * s),
        ((2 / 15) * s)] =
      ![((1 / 6) + (-1 / 15) * s), ((11 / 20) + (1 / 15) * s), ((2 / 15) * s)] := by
  native_step ![0, 1, 2]

private theorem p_left_step_3 :
    endpointUpdate (matrix .yp) ![((1 / 6) + (-1 / 15) * s), ((11 / 20) + (1 / 15) * s),
        ((2 / 15) * s)] =
      ![((-2 / 15) * s), (23 / 60), ((1 / 3) + (4 / 15) * s)] := by
  native_step ![0, 1, 2]

private theorem p_left_step_4 :
    endpointUpdate (matrix .ret) ![((-2 / 15) * s), (23 / 60), ((1 / 3) + (4 / 15) * s)] =
      ![((-2 / 15) * s), (23 / 60), ((1 / 3) + (4 / 15) * s)] := by
  native_step ![0, 1, 2]

private theorem p_left_step_5 :
    endpointUpdate (matrix .xp) ![((-2 / 15) * s), (23 / 60), ((1 / 3) + (4 / 15) * s)] =
      ![((-1 / 12) + (-8 / 45) * s), ((11 / 12) + (-8 / 45) * s), ((1 / 4) + (2 / 9) * s)] := by
  native_step ![0, 0, 2]

private theorem p_left_step_6 :
    endpointUpdate (matrix .ret) ![((-1 / 12) + (-8 / 45) * s), ((11 / 12) + (-8 / 45) * s),
        ((1 / 4) + (2 / 9) * s)] =
      ![((-1 / 12) + (-8 / 45) * s), ((11 / 12) + (-8 / 45) * s), ((1 / 4) + (2 / 9) * s)] := by
  native_step ![0, 0, 2]

private theorem p_left_step_7 :
    endpointUpdate (matrix .ym) ![((-1 / 12) + (-8 / 45) * s), ((11 / 12) + (-8 / 45) * s),
        ((1 / 4) + (2 / 9) * s)] =
      ![((1 / 12) + (-11 / 45) * s), ((13 / 12) + (-11 / 45) * s),
          ((-1 / 12) + (16 / 45) * s)] := by
  native_step ![0, 0, 2]

private theorem p_left_step_8 :
    endpointUpdate (matrix .ret) ![((1 / 12) + (-11 / 45) * s), ((13 / 12) + (-11 / 45) * s),
        ((-1 / 12) + (16 / 45) * s)] =
      ![((1 / 12) + (-11 / 45) * s), ((13 / 12) + (-11 / 45) * s),
          ((-1 / 12) + (16 / 45) * s)] := by
  native_step ![0, 0, 2]

private theorem p_left_step_9 :
    endpointUpdate (matrix .xp) ![((1 / 12) + (-11 / 45) * s), ((13 / 12) + (-11 / 45) * s),
        ((-1 / 12) + (16 / 45) * s)] =
      ![((-13 / 45) * s), ((-7 / 60) + (4 / 9) * s), ((-1 / 6) + (14 / 45) * s)] := by
  native_step ![0, 2, 2]

private theorem p_left_step_10 :
    endpointUpdate (matrix .ret) ![((-13 / 45) * s), ((-7 / 60) + (4 / 9) * s),
        ((-1 / 6) + (14 / 45) * s)] =
      ![((-13 / 45) * s), ((-7 / 60) + (4 / 9) * s), ((-1 / 6) + (14 / 45) * s)] := by
  native_step ![0, 1, 2]

private theorem p_right_step_1 :
    endpointUpdate (matrix .ym) ![0, ((131 / 150) + (-1 / 5) * s), ((247 / 300) + (-1 / 3) * s)] =
      ![((1 / 6) + (-1 / 15) * s), ((26 / 25) + (-4 / 15) * s), ((49 / 100) + (-1 / 5) * s)] := by
  native_step ![0, 1, 2]

private theorem p_right_step_2 :
    endpointUpdate (matrix .ret) ![((1 / 6) + (-1 / 15) * s), ((26 / 25) + (-4 / 15) * s),
        ((49 / 100) + (-1 / 5) * s)] =
      ![((1 / 6) + (-1 / 15) * s), ((26 / 25) + (-4 / 15) * s), ((49 / 100) + (-1 / 5) * s)] := by
  native_step ![0, 1, 2]

private theorem p_right_step_3 :
    endpointUpdate (matrix .yp) ![((1 / 6) + (-1 / 15) * s), ((26 / 25) + (-4 / 15) * s),
        ((49 / 100) + (-1 / 5) * s)] =
      ![((-2 / 15) * s), ((131 / 150) + (-1 / 3) * s), ((247 / 300) + (-1 / 15) * s)] := by
  native_step ![0, 1, 2]

private theorem p_right_step_4 :
    endpointUpdate (matrix .ret) ![((-2 / 15) * s), ((131 / 150) + (-1 / 3) * s),
        ((247 / 300) + (-1 / 15) * s)] =
      ![((-2 / 15) * s), ((131 / 150) + (-1 / 3) * s), ((247 / 300) + (-1 / 15) * s)] := by
  native_step ![0, 1, 2]

private theorem p_right_step_5 :
    endpointUpdate (matrix .xp) ![((-2 / 15) * s), ((131 / 150) + (-1 / 3) * s),
        ((247 / 300) + (-1 / 15) * s)] =
      ![((-1 / 12) + (-8 / 45) * s), ((11 / 12) + (-8 / 45) * s), ((37 / 50) + (-1 / 9) * s)] := by
  native_step ![0, 0, 2]

private theorem p_right_step_6 :
    endpointUpdate (matrix .ret) ![((-1 / 12) + (-8 / 45) * s), ((11 / 12) + (-8 / 45) * s),
        ((37 / 50) + (-1 / 9) * s)] =
      ![((-1 / 12) + (-8 / 45) * s), ((11 / 12) + (-8 / 45) * s), ((37 / 50) + (-1 / 9) * s)] := by
  native_step ![0, 0, 2]

private theorem p_right_step_7 :
    endpointUpdate (matrix .ym) ![((-1 / 12) + (-8 / 45) * s), ((11 / 12) + (-8 / 45) * s),
        ((37 / 50) + (-1 / 9) * s)] =
      ![((1 / 12) + (-11 / 45) * s), ((13 / 12) + (-11 / 45) * s),
          ((61 / 150) + (1 / 45) * s)] := by
  native_step ![0, 0, 2]

private theorem p_right_step_8 :
    endpointUpdate (matrix .ret) ![((1 / 12) + (-11 / 45) * s), ((13 / 12) + (-11 / 45) * s),
        ((61 / 150) + (1 / 45) * s)] =
      ![((1 / 12) + (-11 / 45) * s), ((13 / 12) + (-11 / 45) * s),
          ((61 / 150) + (1 / 45) * s)] := by
  native_step ![0, 0, 2]

private theorem p_right_step_9 :
    endpointUpdate (matrix .xp) ![((1 / 12) + (-11 / 45) * s), ((13 / 12) + (-11 / 45) * s),
        ((61 / 150) + (1 / 45) * s)] =
      ![((-13 / 45) * s), ((28 / 75) + (1 / 9) * s), ((97 / 300) + (-1 / 45) * s)] := by
  native_step ![0, 2, 2]

private theorem p_right_step_10 :
    endpointUpdate (matrix .ret) ![((-13 / 45) * s), ((28 / 75) + (1 / 9) * s),
        ((97 / 300) + (-1 / 45) * s)] =
      ![((-13 / 45) * s), ((28 / 75) + (1 / 9) * s), ((97 / 300) + (-1 / 45) * s)] := by
  native_step ![0, 1, 2]

private theorem m_left_step_1 :
    endpointUpdate (matrix .yp) ![0, ((131 / 150) + (-1 / 5) * s), ((247 / 300) + (-1 / 3) * s)] =
      ![((-1 / 6) + (-1 / 15) * s), ((53 / 75) + (-4 / 15) * s), ((5 / 6) + (-1 / 15) * s)] := by
  native_step ![0, 1, 0]

private theorem m_left_step_2 :
    endpointUpdate (matrix .ret) ![((-1 / 6) + (-1 / 15) * s), ((53 / 75) + (-4 / 15) * s),
        ((5 / 6) + (-1 / 15) * s)] =
      ![((-1 / 6) + (-1 / 15) * s), ((53 / 75) + (-4 / 15) * s), ((5 / 6) + (-1 / 15) * s)] := by
  native_step ![0, 1, 0]

private theorem m_left_step_3 :
    endpointUpdate (matrix .ym) ![((-1 / 6) + (-1 / 15) * s), ((53 / 75) + (-4 / 15) * s),
        ((5 / 6) + (-1 / 15) * s)] =
      ![((-2 / 15) * s), ((131 / 150) + (-1 / 3) * s), ((1 / 3) + (-2 / 15) * s)] := by
  native_step ![0, 1, 1]

private theorem m_left_step_4 :
    endpointUpdate (matrix .ret) ![((-2 / 15) * s), ((131 / 150) + (-1 / 3) * s),
        ((1 / 3) + (-2 / 15) * s)] =
      ![((-2 / 15) * s), ((131 / 150) + (-1 / 3) * s), ((1 / 3) + (-2 / 15) * s)] := by
  native_step ![0, 1, 2]

private theorem m_left_step_5 :
    endpointUpdate (matrix .xp) ![((-2 / 15) * s), ((131 / 150) + (-1 / 3) * s),
        ((1 / 3) + (-2 / 15) * s)] =
      ![((-1 / 12) + (-8 / 45) * s), ((3 / 10) + (-2 / 45) * s), ((1 / 4) + (-8 / 45) * s)] := by
  native_step ![0, 2, 2]

private theorem m_left_step_6 :
    endpointUpdate (matrix .ret) ![((-1 / 12) + (-8 / 45) * s), ((3 / 10) + (-2 / 45) * s),
        ((1 / 4) + (-8 / 45) * s)] =
      ![((-1 / 12) + (-8 / 45) * s), ((3 / 10) + (-2 / 45) * s), ((1 / 4) + (-8 / 45) * s)] := by
  native_step ![0, 1, 2]

private theorem m_left_step_7 :
    endpointUpdate (matrix .xp) ![((-1 / 12) + (-8 / 45) * s), ((3 / 10) + (-2 / 45) * s),
        ((1 / 4) + (-8 / 45) * s)] =
      ![((-1 / 6) + (-2 / 9) * s), ((13 / 60) + (-4 / 45) * s), ((1 / 6) + (-2 / 9) * s)] := by
  native_step ![0, 2, 2]

private theorem m_left_step_8 :
    endpointUpdate (matrix .ret) ![((-1 / 6) + (-2 / 9) * s), ((13 / 60) + (-4 / 45) * s),
        ((1 / 6) + (-2 / 9) * s)] =
      ![((-1 / 6) + (-2 / 9) * s), ((13 / 60) + (-4 / 45) * s), ((1 / 6) + (-2 / 9) * s)] := by
  native_step ![0, 1, 2]

private theorem m_left_step_9 :
    endpointUpdate (matrix .xp) ![((-1 / 6) + (-2 / 9) * s), ((13 / 60) + (-4 / 45) * s),
        ((1 / 6) + (-2 / 9) * s)] =
      ![((-1 / 4) + (-4 / 15) * s), ((2 / 15) + (-2 / 15) * s), ((1 / 12) + (-4 / 15) * s)] := by
  native_step ![0, 2, 2]

private theorem m_left_step_10 :
    endpointUpdate (matrix .ret) ![((-1 / 4) + (-4 / 15) * s), ((2 / 15) + (-2 / 15) * s),
        ((1 / 12) + (-4 / 15) * s)] =
      ![((-1 / 4) + (-4 / 15) * s), ((2 / 15) + (-2 / 15) * s), ((1 / 12) + (-4 / 15) * s)] := by
  native_step ![0, 1, 2]

private theorem m_right_step_1 :
    endpointUpdate (matrix .yp) ![0, ((28 / 75) + (2 / 5) * s), ((97 / 300) + (4 / 15) * s)] =
      ![((-1 / 6) + (-1 / 15) * s), ((31 / 150) + (1 / 3) * s), ((5 / 6) + (-1 / 15) * s)] := by
  native_step ![0, 1, 0]

private theorem m_right_step_2 :
    endpointUpdate (matrix .ret) ![((-1 / 6) + (-1 / 15) * s), ((31 / 150) + (1 / 3) * s),
        ((5 / 6) + (-1 / 15) * s)] =
      ![((-1 / 6) + (-1 / 15) * s), ((31 / 150) + (1 / 3) * s), ((5 / 6) + (-1 / 15) * s)] := by
  native_step ![0, 1, 0]

private theorem m_right_step_3 :
    endpointUpdate (matrix .ym) ![((-1 / 6) + (-1 / 15) * s), ((31 / 150) + (1 / 3) * s),
        ((5 / 6) + (-1 / 15) * s)] =
      ![((-2 / 15) * s), ((28 / 75) + (4 / 15) * s), ((-1 / 6) + (7 / 15) * s)] := by
  native_step ![0, 1, 1]

private theorem m_right_step_4 :
    endpointUpdate (matrix .ret) ![((-2 / 15) * s), ((28 / 75) + (4 / 15) * s),
        ((-1 / 6) + (7 / 15) * s)] =
      ![((-2 / 15) * s), ((28 / 75) + (4 / 15) * s), ((-1 / 6) + (7 / 15) * s)] := by
  native_step ![0, 1, 2]

private theorem m_right_step_5 :
    endpointUpdate (matrix .xp) ![((-2 / 15) * s), ((28 / 75) + (4 / 15) * s),
        ((-1 / 6) + (7 / 15) * s)] =
      ![((-1 / 12) + (-8 / 45) * s), ((-1 / 5) + (5 / 9) * s), ((-1 / 4) + (19 / 45) * s)] := by
  native_step ![0, 2, 2]

private theorem m_right_step_6 :
    endpointUpdate (matrix .ret) ![((-1 / 12) + (-8 / 45) * s), ((-1 / 5) + (5 / 9) * s),
        ((-1 / 4) + (19 / 45) * s)] =
      ![((-1 / 12) + (-8 / 45) * s), ((-1 / 5) + (5 / 9) * s), ((-1 / 4) + (19 / 45) * s)] := by
  native_step ![0, 1, 2]

private theorem m_right_step_7 :
    endpointUpdate (matrix .xp) ![((-1 / 12) + (-8 / 45) * s), ((-1 / 5) + (5 / 9) * s),
        ((-1 / 4) + (19 / 45) * s)] =
      ![((-1 / 6) + (-2 / 9) * s), ((-17 / 60) + (23 / 45) * s), ((-1 / 3) + (17 / 45) * s)] := by
  native_step ![0, 2, 2]

private theorem m_right_step_8 :
    endpointUpdate (matrix .ret) ![((-1 / 6) + (-2 / 9) * s), ((-17 / 60) + (23 / 45) * s),
        ((-1 / 3) + (17 / 45) * s)] =
      ![((-1 / 6) + (-2 / 9) * s), ((-17 / 60) + (23 / 45) * s), ((-1 / 3) + (17 / 45) * s)] := by
  native_step ![0, 1, 2]

private theorem m_right_step_9 :
    endpointUpdate (matrix .xp) ![((-1 / 6) + (-2 / 9) * s), ((-17 / 60) + (23 / 45) * s),
        ((-1 / 3) + (17 / 45) * s)] =
      ![((-1 / 4) + (-4 / 15) * s), ((-11 / 30) + (7 / 15) * s), ((-5 / 12) + (1 / 3) * s)] := by
  native_step ![0, 2, 2]

private theorem m_right_step_10 :
    endpointUpdate (matrix .ret) ![((-1 / 4) + (-4 / 15) * s), ((-11 / 30) + (7 / 15) * s),
        ((-5 / 12) + (1 / 3) * s)] =
      ![((-1 / 4) + (-4 / 15) * s), ((-11 / 30) + (7 / 15) * s), ((-5 / 12) + (1 / 3) * s)] := by
  native_step ![0, 1, 2]

private theorem s_left_step_1 :
    endpointUpdate (matrix .xm) ![0, ((23 / 60) + (2 / 15) * s), (1 / 3)] =
      ![((1 / 4) + (-2 / 45) * s), ((-11 / 30) + (4 / 45) * s), ((7 / 12) + (-2 / 45) * s)] := by
  native_step ![0, 2, 2]

private theorem s_left_step_2 :
    endpointUpdate (matrix .ret) ![((1 / 4) + (-2 / 45) * s), ((-11 / 30) + (4 / 45) * s),
        ((7 / 12) + (-2 / 45) * s)] =
      ![((-11 / 30) + (4 / 45) * s), ((-11 / 30) + (4 / 45) * s), ((7 / 12) + (-2 / 45) * s)] := by
  native_step ![1, 1, 2]

private theorem s_right_step_1 :
    endpointUpdate (matrix .xm) ![0, ((28 / 75) + (2 / 5) * s), ((97 / 300) + (4 / 15) * s)] =
      ![((1 / 4) + (-2 / 45) * s), ((-113 / 300) + (16 / 45) * s), ((43 / 75) + (2 / 9) * s)] := by
  native_step ![0, 2, 2]

private theorem s_right_step_2 :
    endpointUpdate (matrix .ret) ![((1 / 4) + (-2 / 45) * s), ((-113 / 300) + (16 / 45) * s),
        ((43 / 75) + (2 / 9) * s)] =
      ![((-113 / 300) + (16 / 45) * s), ((-113 / 300) + (16 / 45) * s),
          ((43 / 75) + (2 / 9) * s)] := by
  native_step ![1, 1, 2]

private theorem entry_output_step_1 :
    endpointUpdate (matrix .xp) ![0, 0, 0] =
      ![((-1 / 12) + (-2 / 45) * s), ((-1 / 30) + (4 / 45) * s), ((-1 / 12) + (-2 / 45) * s)] := by
  native_step ![0, 2, 2]

private theorem entry_output_step_2 :
    endpointUpdate (matrix .ret) ![((-1 / 12) + (-2 / 45) * s), ((-1 / 30) + (4 / 45) * s),
        ((-1 / 12) + (-2 / 45) * s)] =
      ![((-1 / 12) + (-2 / 45) * s), ((-1 / 30) + (4 / 45) * s), ((-1 / 12) + (-2 / 45) * s)] := by
  native_step ![0, 1, 2]

private theorem entry_output_step_3 :
    endpointUpdate (matrix .ym) ![((-1 / 12) + (-2 / 45) * s), ((-1 / 30) + (4 / 45) * s),
        ((-1 / 12) + (-2 / 45) * s)] =
      ![((-5 / 12) + (4 / 45) * s), ((2 / 15) + (1 / 45) * s), ((-5 / 12) + (4 / 45) * s)] := by
  native_step ![2, 1, 2]

private theorem entry_output_step_4 :
    endpointUpdate (matrix .ret) ![((-5 / 12) + (4 / 45) * s), ((2 / 15) + (1 / 45) * s),
        ((-5 / 12) + (4 / 45) * s)] =
      ![((-5 / 12) + (4 / 45) * s), ((2 / 15) + (1 / 45) * s), ((-5 / 12) + (4 / 45) * s)] := by
  native_step ![0, 1, 2]

private theorem entry_output_step_5 :
    endpointUpdate (matrix .yp) ![((-5 / 12) + (4 / 45) * s), ((2 / 15) + (1 / 45) * s),
        ((-5 / 12) + (4 / 45) * s)] =
      ![((-7 / 12) + (1 / 45) * s), ((-1 / 30) + (-2 / 45) * s), ((-1 / 12) + (2 / 9) * s)] := by
  native_step ![0, 1, 2]

private theorem entry_output_step_6 :
    endpointUpdate (matrix .ret) ![((-7 / 12) + (1 / 45) * s), ((-1 / 30) + (-2 / 45) * s),
        ((-1 / 12) + (2 / 9) * s)] =
      ![((-7 / 12) + (1 / 45) * s), ((-1 / 30) + (-2 / 45) * s), ((-1 / 12) + (2 / 9) * s)] := by
  native_step ![0, 1, 2]

private theorem entry_output_step_7 :
    endpointUpdate (matrix .xp) ![((-7 / 12) + (1 / 45) * s), ((-1 / 30) + (-2 / 45) * s),
        ((-1 / 12) + (2 / 9) * s)] =
      ![((-2 / 3) + (-1 / 45) * s), ((2 / 15) + (2 / 45) * s), ((-1 / 6) + (8 / 45) * s)] := by
  native_step ![0, 1, 2]

private theorem entry_output_step_8 :
    endpointUpdate (matrix .ret) ![((-2 / 3) + (-1 / 45) * s), ((2 / 15) + (2 / 45) * s),
        ((-1 / 6) + (8 / 45) * s)] =
      ![((-2 / 3) + (-1 / 45) * s), ((2 / 15) + (2 / 45) * s), ((-1 / 6) + (8 / 45) * s)] := by
  native_step ![0, 1, 2]

private theorem entry_output_step_9 :
    endpointUpdate (matrix .ym) ![((-2 / 3) + (-1 / 45) * s), ((2 / 15) + (2 / 45) * s),
        ((-1 / 6) + (8 / 45) * s)] =
      ![((-1 / 2) + (-4 / 45) * s), ((3 / 10) + (-1 / 45) * s), ((-1 / 2) + (14 / 45) * s)] := by
  native_step ![0, 1, 2]

private theorem entry_output_step_10 :
    endpointUpdate (matrix .ret) ![((-1 / 2) + (-4 / 45) * s), ((3 / 10) + (-1 / 45) * s),
        ((-1 / 2) + (14 / 45) * s)] =
      ![((-1 / 2) + (-4 / 45) * s), ((3 / 10) + (-1 / 45) * s), ((-1 / 2) + (14 / 45) * s)] := by
  native_step ![0, 1, 2]

private theorem entry_output_step_11 :
    endpointUpdate (matrix .xp) ![((-1 / 2) + (-4 / 45) * s), ((3 / 10) + (-1 / 45) * s),
        ((-1 / 2) + (14 / 45) * s)] =
      ![((-7 / 12) + (-2 / 15) * s), ((-8 / 15) + (2 / 5) * s), ((-7 / 12) + (4 / 15) * s)] := by
  native_step ![0, 2, 2]

private theorem entry_output_step_12 :
    endpointUpdate (matrix .ret) ![((-7 / 12) + (-2 / 15) * s), ((-8 / 15) + (2 / 5) * s),
        ((-7 / 12) + (4 / 15) * s)] =
      ![((-7 / 12) + (-2 / 15) * s), ((-8 / 15) + (2 / 5) * s), ((-7 / 12) + (4 / 15) * s)] := by
  native_step ![0, 1, 2]

end

end Q61TwoBelowNativeReturns
