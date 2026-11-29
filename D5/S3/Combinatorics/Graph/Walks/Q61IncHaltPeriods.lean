/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.NumberTheory.Zsqrtd.ToReal]
   utility: none
   digest: Exact periods and a word-gain checker for the literal increment-halt game. -/
import D5.S3.Combinatorics.Graph.Walks.Q61EndpointEnvelope
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-! Literal increment–halt compiler of `q61-two-coordinate-decision.txt` and
periods of `q61-inc-halt-small-reward-proof.txt`. Branches use the compiler's
zero-based order and the original three Bob states. Integer quadratic entries
are in triple-score units. The real payoff divides each entry by three. -/

namespace Q61IncHaltPeriods

open Maths Q61AssignmentGuards Q61MarkedReturnPayoff

abbrev Quad := Zsqrtd (2 : ℕ)

local instance : Zsqrtd.Nonsquare 2 := ⟨by
  intro n hn
  have h : n ≤ 1 := by nlinarith
  interval_cases n <;> norm_num at hn⟩

inductive Phase
  | p | x | y | seed | q0 | left | right | halt | cleanup
  deriving DecidableEq

inductive Operation
  | advanceX | advanceY | prelude | clearX | afterX | clearY | seed
  | seedLoop | startMachine | incEntry | incBulk | incFirstExit | incTransfer
  | incSecondExit | halt | cleanup | close
  deriving DecidableEq

structure Instruction where
  source : Phase
  target : Phase
  driftX : ℤ
  driftY : ℤ
  testX : Bool
  testY : Bool
  literalTarget : Bool

def instruction : Operation → Instruction
  | .advanceX      => ⟨.p,       .p,        1,  0, false, false, false⟩
  | .advanceY      => ⟨.p,       .p,        0,  1, false, false, false⟩
  | .prelude       => ⟨.p,       .x,        0,  0, false, false, false⟩
  | .clearX        => ⟨.x,       .x,       -1,  0, false, false, false⟩
  | .afterX        => ⟨.x,       .y,        0,  0, true,  false, false⟩
  | .clearY        => ⟨.y,       .y,        0, -1, false, false, false⟩
  | .seed          => ⟨.y,       .seed,     1,  0, true,  true,  false⟩
  | .seedLoop      => ⟨.seed,    .seed,     6,  0, false, true,  false⟩
  | .startMachine  => ⟨.seed,    .q0,       0,  0, false, true,  false⟩
  | .incEntry      => ⟨.q0,      .left,    -1,  0, false, true,  false⟩
  | .incBulk       => ⟨.left,    .left,    -1, 10, false, false, false⟩
  | .incFirstExit  => ⟨.left,    .right,   10,  0, true,  false, false⟩
  | .incTransfer   => ⟨.right,   .right,    1, -1, false, false, false⟩
  | .incSecondExit => ⟨.right,   .halt,     0,  0, false, true,  false⟩
  | .halt          => ⟨.halt,    .cleanup,  0,  0, false, true,  false⟩
  | .cleanup       => ⟨.cleanup, .cleanup, -1,  0, false, true,  false⟩
  | .close         => ⟨.cleanup, .p,        0,  0, true,  true,  true⟩

structure AxisLift where
  lower : Quad
  upper : Quad
  displacement : Quad

private def offset : Phase → Quad
  | .p => 0
  | _ => 2

private def theta : Quad := ⟨-1, 1⟩

/-- Intersect a source interval with the translated target interval.
Test intervals are visited in order, with ascending wraps in each interval. -/
def axisLifts (src dst : Phase) (drift : ℤ) (tested literalTarget : Bool) :
    List AxisLift :=
  let intervals : List (Quad × Quad) := if tested then [(0, 0), (1, 1)] else [(0, 1)]
  let targetHi : Quad := if literalTarget then 0 else 1
  intervals.flatMap fun (left, right) =>
    (List.range (2 * drift.natAbs + 3)).filterMap fun i =>
      let wrap : ℤ := (i : ℤ) - (drift.natAbs : ℤ) - 1
      let localShift := (drift : Quad) * theta - (wrap : Quad)
      let lo := max left (-localShift)
      let hi := min right (targetHi - localShift)
      if lo ≤ hi then
        some ⟨lo + offset src, hi + offset src, offset dst - offset src + localShift⟩
      else none

def branches (op : Operation) : List (AxisLift × AxisLift) :=
  let a := instruction op
  let xs := axisLifts a.source a.target a.driftX a.testX a.literalTarget
  let ys := axisLifts a.source a.target a.driftY a.testY a.literalTarget
  xs.flatMap fun x => ys.map fun y => (x, y)

/-- An Alice edge is a retained compiler branch or one of the all-pairs connectors. -/
inductive Edge
  | guarded (op : Operation) (branch : Fin (branches op).length)
  | connector (source target : Phase)

def graph : EdgeGraph Phase Edge where
  source
    | .guarded op _ => (instruction op).source
    | .connector s _ => s
  target
    | .guarded op _ => (instruction op).target
    | .connector _ t => t

def marked : Edge → Bool
  | .guarded .close _ => true
  | _ => false

/-- The centered displacement plus the original residual table, in triple units.
The first matrix coordinate is the source Bob state. -/
def tripleMatrix : Edge → Matrix (Fin 3) (Fin 3) Quad
  | .connector _ _ => fun _ _ => -3
  | .guarded op i =>
    let (x, y) := (branches op).get i
    let η : Fin 3 → Quad := ![0, x.displacement, y.displacement]
    let residual : Fin 3 → Fin 3 → Quad :=
      ![![0, x.upper, y.upper], ![-x.lower, 0, 1], ![-y.lower, 1, 0]]
    fun r c => 3 * η c - (x.displacement + y.displacement) + 3 * residual r c

noncomputable def quadReal : Quad →+* ℝ :=
  Zsqrtd.toReal (by norm_num : (0 : ℤ) ≤ 2)

private theorem quadReal_mk (a b : ℤ) :
    quadReal ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
  simp [quadReal, Zsqrtd.toReal, Zsqrtd.lift_apply_apply]

private theorem quadReal_nonneg {z : Quad} (hz : Zsqrtd.Nonneg z) :
    0 ≤ quadReal z := by
  let r := Real.sqrt 2
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨a, b, rfl | rfl | rfl⟩ := Zsqrtd.nonneg_cases hz
  · rw [quadReal_mk]
    simp only [Int.cast_natCast]
    exact add_nonneg (Nat.cast_nonneg a) (mul_nonneg (Nat.cast_nonneg b) hr)
  · have h : Zsqrtd.SqLe b 2 a 1 := Zsqrtd.nonnegg_pos_neg.mp hz
    unfold Zsqrtd.SqLe at h
    have hh : (2 : ℝ) * b * b ≤ 1 * a * a := by exact_mod_cast h
    have hbr : (b : ℝ) * r ≤ a := by
      apply (mul_self_le_mul_self_iff (mul_nonneg (Nat.cast_nonneg b) hr)
        (Nat.cast_nonneg a)).mpr
      calc
        ((b : ℝ) * r) * ((b : ℝ) * r) = (r * r) * b * b := by ring
        _ ≤ (a : ℝ) * a := by
          rw [hrr]
          simpa only [one_mul] using hh
    rw [quadReal_mk]
    simp only [Int.cast_neg, Int.cast_natCast]
    change 0 ≤ (a : ℝ) + -(b : ℝ) * r
    linarith only [hbr]
  · have h : Zsqrtd.SqLe a 1 b 2 := Zsqrtd.nonnegg_neg_pos.mp hz
    unfold Zsqrtd.SqLe at h
    have hh : (1 : ℝ) * a * a ≤ 2 * b * b := by exact_mod_cast h
    have har : (a : ℝ) ≤ b * r := by
      apply (mul_self_le_mul_self_iff (Nat.cast_nonneg a)
        (mul_nonneg (Nat.cast_nonneg b) hr)).mpr
      calc
        (a : ℝ) * a ≤ (r * r) * b * b := by
          rw [hrr]
          simpa only [one_mul] using hh
        _ = ((b : ℝ) * r) * ((b : ℝ) * r) := by ring
    rw [quadReal_mk]
    simp only [Int.cast_neg, Int.cast_natCast]
    change 0 ≤ -(a : ℝ) + (b : ℝ) * r
    linarith only [har]

theorem quadReal_mono : Monotone quadReal := by
  intro a b h
  change Zsqrtd.Nonneg (b - a) at h
  have hr := quadReal_nonneg h
  rw [map_sub] at hr
  exact sub_nonneg.mp hr

noncomputable def eval (scale : ℝ) (x : Quad) : ℝ := scale * quadReal x

private theorem eval_mono (scale : ℝ) (hs : 0 ≤ scale) : Monotone (eval scale) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (quadReal_mono h) hs

private theorem eval_min (scale : ℝ) (hs : 0 ≤ scale) (a b : Quad) :
    eval scale (min a b) = min (eval scale a) (eval scale b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (eval_mono scale hs h)]
  · rw [min_eq_right h, min_eq_right (eval_mono scale hs h)]

private theorem eval_add (scale : ℝ) (a b : Quad) :
    eval scale (a + b) = eval scale a + eval scale b := by
  simp only [eval, map_add, mul_add]

noncomputable def scaledMatrix (scale : ℝ) (e : Edge) : Q61QuadraticReturnBound.Payoff :=
  fun i j => eval scale (tripleMatrix e i j)

/-- Literal unscaled payoffs in the original game. -/
noncomputable def matrix : Edge → Q61QuadraticReturnBound.Payoff := scaledMatrix (1 / 3)

structure Triple where
  zero : Quad
  one : Quad
  two : Quad
  deriving DecidableEq

def Triple.get (x : Triple) : Fin 3 → Quad := ![x.zero, x.one, x.two]

def Triple.constant (a : Quad) : Triple := ⟨a, a, a⟩

private def next (x : Triple) (e : Edge) (j : Fin 3) : Quad :=
  min (x.zero + tripleMatrix e 0 j)
    (min (x.one + tripleMatrix e 1 j) (x.two + tripleMatrix e 2 j))

def step (x : Triple) (e : Edge) : Triple := ⟨next x e 0, next x e 1, next x e 2⟩

def run (x : Triple) (word : List Edge) : Triple := word.foldl step x

private theorem step_get (x : Triple) (e : Edge) (j : Fin 3) :
    (step x e).get j = next x e j := by
  fin_cases j <;> rfl

private theorem endpointUpdate_three (A : Q61QuadraticReturnBound.Payoff)
    (x : Q61QuadraticReturnBound.Score) (j : Fin 3) :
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

private theorem step_spec (scale : ℝ) (hs : 0 ≤ scale) (x : Triple) (e : Edge) :
    endpointUpdate (scaledMatrix scale e) (fun i => eval scale (x.get i)) =
      fun j => eval scale ((step x e).get j) := by
  funext j
  rw [endpointUpdate_three, step_get]
  simp only [next, eval_min scale hs, eval_add, scaledMatrix]
  rfl

/-- Exact realization of the discrete update as the original real min-plus
recurrence, including the choice of score units. -/
theorem run_spec (scale : ℝ) (hs : 0 ≤ scale) (word : List Edge) (x : Triple) :
    endpointScores (scaledMatrix scale) (fun i => eval scale (x.get i)) word =
      fun j => eval scale ((run x word).get j) := by
  induction word generalizing x with
  | nil => rfl
  | cons e es ih =>
    change endpointScores (scaledMatrix scale)
      (endpointUpdate (scaledMatrix scale e) (fun i => eval scale (x.get i))) es =
        fun j => eval scale ((run (step x e) es).get j)
    rw [step_spec scale hs, ih]

/-- Check each score against a single exact step before reusing it as the next
input. The checkpoints keep kernel reduction local to one edge. -/
def checkRun : Triple → List Edge → List Triple → Option Triple
  | x, [], [] => some x
  | x, e :: es, y :: ys => if step x e = y then checkRun y es ys else none
  | _, _, _ => none

theorem checkRun_sound (x : Triple) (word : List Edge) (trace : List Triple) (out : Triple)
    (h : checkRun x word trace = some out) : run x word = out := by
  induction word generalizing x trace with
  | nil =>
    cases trace with
    | nil => exact Option.some.inj h
    | cons y ys => simp [checkRun] at h
  | cons e es ih =>
    cases trace with
    | nil => simp [checkRun] at h
    | cons y ys =>
      by_cases hy : step x e = y
      · have ht : checkRun y es ys = some out := by
          simpa only [checkRun, ite_eq_left hy] using h
        change run (step x e) es = out
        rw [hy]
        exact ih y ys ht
      · simp [checkRun, hy] at h

private def branch (op : Operation) (i : ℕ)
    (valid : i < (branches op).length := by decide +kernel) : Edge :=
  .guarded op ⟨i, valid⟩

private def close : Edge := branch .close 0
private def cleanupOne : Edge := branch .cleanup 1
private def cleanupFive : Edge := branch .cleanup 5

private def throughHalt : graph.Walk .p .cleanup :=
  (EdgeGraph.Walk.nil : graph.Walk .p .p)
    |>.concat (branch .prelude 4) rfl
    |>.concat (branch .afterX 4) rfl
    |>.concat (branch .seed 1) rfl
    |>.concat (branch .startMachine 5) rfl
    |>.concat (branch .incEntry 5) rfl
    |>.concat (branch .incFirstExit 1) rfl
    |>.concat (branch .incSecondExit 5) rfl
    |>.concat (branch .halt 5) rfl

private def firstCleanup : graph.Walk .cleanup .cleanup :=
  (EdgeGraph.Walk.nil : graph.Walk .cleanup .cleanup)
    |>.concat cleanupOne rfl
    |>.concat cleanupFive rfl
    |>.concat cleanupOne rfl
    |>.concat cleanupFive rfl
    |>.concat cleanupFive rfl

private def shortcut : graph.Walk .p .cleanup :=
  (EdgeGraph.Walk.nil : graph.Walk .p .p).concat (.connector .p .cleanup) rfl

inductive Period
  | two | nine | fourteen | nineteen

/-- Closed Alice walks on the actual compiler graph. -/
def periodWalk : Period → graph.Walk .p .p
  | .two => shortcut.concat close rfl
  | .nine => throughHalt.concat close rfl
  | .fourteen => (throughHalt.append firstCleanup).concat close rfl
  | .nineteen => ((throughHalt.append firstCleanup).append firstCleanup).concat close rfl

def periodWord (p : Period) : List Edge := (periodWalk p).edges

def periodLength : Period → ℕ
  | .two => 2
  | .nine => 9
  | .fourteen => 14
  | .nineteen => 19

theorem periodWord_length (p : Period) : (periodWord p).length = periodLength p := by
  cases p <;> decide +kernel

theorem periodWord_marks (p : Period) : markCount marked (periodWord p) = 1 := by
  cases p <;> decide +kernel

def zeroScore : Triple := Triple.constant 0

private def scoreAtHalt : Triple := ⟨⟨10, -10⟩, ⟨-26, 20⟩, ⟨16, -10⟩⟩

private def scoreAfterFive : Triple := ⟨⟨3, -5⟩, ⟨-12, 10⟩, ⟨9, -5⟩⟩

private def scoreAfterTen : Triple := ⟨⟨-4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩

private theorem run_halt : run zeroScore throughHalt.edges = scoreAtHalt :=
  checkRun_sound _ _ [
    ⟨⟨-4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩,
    ⟨⟨-4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩,
    ⟨⟨-3, -1⟩, ⟨0, 2⟩, ⟨3, -1⟩⟩,
    ⟨⟨-3, -1⟩, ⟨0, 2⟩, ⟨3, -1⟩⟩,
    ⟨⟨-4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩,
    scoreAtHalt, scoreAtHalt, scoreAtHalt] _ (by decide +kernel)

private theorem run_firstCleanup : run scoreAtHalt firstCleanup.edges = scoreAfterFive :=
  checkRun_sound _ _ [
    ⟨⟨8, -9⟩, ⟨-22, 18⟩, ⟨14, -9⟩⟩,
    ⟨⟨7, -8⟩, ⟨-20, 16⟩, ⟨13, -8⟩⟩,
    ⟨⟨5, -7⟩, ⟨-16, 14⟩, ⟨11, -7⟩⟩,
    ⟨⟨4, -6⟩, ⟨-14, 12⟩, ⟨10, -6⟩⟩,
    scoreAfterFive] _ (by decide +kernel)

private theorem run_secondCleanup : run scoreAfterFive firstCleanup.edges = scoreAfterTen :=
  checkRun_sound _ _ [
    ⟨⟨1, -4⟩, ⟨-8, 8⟩, ⟨7, -4⟩⟩,
    ⟨⟨0, -3⟩, ⟨-6, 6⟩, ⟨6, -3⟩⟩,
    ⟨⟨-2, -2⟩, ⟨-2, 4⟩, ⟨4, -2⟩⟩,
    ⟨⟨-3, -1⟩, ⟨0, 2⟩, ⟨3, -1⟩⟩,
    scoreAfterTen] _ (by decide +kernel)

def tripleGain : Period → Quad
  | .two => ⟨-5, 0⟩
  | .nine => ⟨14, -10⟩
  | .fourteen => ⟨7, -5⟩
  | .nineteen => 0

private theorem run_append (x : Triple) (a b : List Edge) :
    run x (a ++ b) = run (run x a) b := by
  exact List.foldl_append

theorem run_period (p : Period) :
    run zeroScore (periodWord p) = Triple.constant (tripleGain p) := by
  cases p with
  | two =>
    exact checkRun_sound _ _ [Triple.constant (-3), Triple.constant (tripleGain .two)]
      _ (by decide +kernel)
  | nine =>
    change run zeroScore (throughHalt.edges ++ [close]) = _
    rw [run_append, run_halt]
    decide +kernel
  | fourteen =>
    change run zeroScore ((throughHalt.append firstCleanup).edges ++ [close]) = _
    rw [EdgeGraph.Walk.edges_append, run_append, run_append, run_halt, run_firstCleanup]
    decide +kernel
  | nineteen =>
    change run zeroScore (((throughHalt.append firstCleanup).append firstCleanup).edges ++
      [close]) = _
    rw [EdgeGraph.Walk.edges_append, EdgeGraph.Walk.edges_append, run_append, run_append,
      run_append, run_halt, run_firstCleanup, run_secondCleanup]
    decide +kernel

noncomputable def d : ℝ := (10 * Real.sqrt 2 - 14) / 3

noncomputable def rawGain : Period → ℝ
  | .two => -(5 / 3)
  | .nine => -d
  | .fourteen => -d / 2
  | .nineteen => 0

private theorem eval_tripleGain (p : Period) : eval (1 / 3) (tripleGain p) = rawGain p := by
  cases p <;> simp [tripleGain, rawGain, eval, quadReal_mk, d] <;> ring

private theorem eval_constant (scale : ℝ) (a : Quad) (j : Fin 3) :
    eval scale ((Triple.constant a).get j) = eval scale a := by
  fin_cases j <;> rfl

/-- The physical zero-start endpoint vector is scalar, with the exact original
unrewarded gain in each coordinate. -/
theorem period_zero (p : Period) :
    endpointScores matrix (fun _ => (0 : ℝ)) (periodWord p) = fun _ => rawGain p := by
  have h := run_spec (1 / 3) (by norm_num) (periodWord p) zeroScore
  rw [run_period] at h
  simpa only [matrix, zeroScore, eval_constant, eval_tripleGain,
    show eval (1 / 3) 0 = 0 by simp [eval]] using h

/-- One copy of a period adds its raw gain and its single mark reward to
every common incoming score. -/
theorem period_shift (p : Period) (reward common : ℝ) :
    endpointScores (rewardMatrices matrix marked reward) (fun _ => common) (periodWord p) =
      fun _ => common + (reward + rawGain p) := by
  rw [endpointScores_reward, periodWord_marks]
  have hz := Q61TightWalkPayoff.endpointScores_add_const matrix (periodWord p)
      (fun _ => (0 : ℝ)) common
  rw [period_zero] at hz
  simp only [zero_add] at hz
  rw [hz]
  funext j
  simp only [Nat.cast_one, one_mul]
  ring

/-- The copies concatenate at the shared phase P. -/
def repeatWalk (p : Period) : ℕ → graph.Walk .p .p
  | 0 => .nil
  | n + 1 => (repeatWalk p n).append (periodWalk p)

def repeatWord (p : Period) (n : ℕ) : List Edge := (repeatWalk p n).edges

private theorem repeatWord_succ (p : Period) (n : ℕ) :
    repeatWord p (n + 1) = repeatWord p n ++ periodWord p :=
  EdgeGraph.Walk.edges_append _ _

theorem repeatWord_length (p : Period) (n : ℕ) :
    (repeatWord p n).length = n * periodLength p := by
  induction n with
  | zero => simp [repeatWord, repeatWalk]
  | succ n ih =>
    rw [repeatWord_succ, List.length_append, ih, periodWord_length, Nat.succ_mul]

/-- Repetition of the actual edge word gives the accumulated common shift. -/
theorem repeat_shift (p : Period) (reward common : ℝ) (n : ℕ) :
    endpointScores (rewardMatrices matrix marked reward) (fun _ => common) (repeatWord p n) =
      fun _ => common + n * (reward + rawGain p) := by
  induction n with
  | zero => simp [repeatWord, repeatWalk, endpointScores]
  | succ n ih =>
    simp only [repeatWord_succ, endpointScores, List.foldl_append] at ih ⊢
    rw [ih]
    change endpointScores (rewardMatrices matrix marked reward)
      (fun _ => common + (n : ℝ) * (reward + rawGain p)) (periodWord p) = _
    rw [period_shift]
    funext j
    simp only [Nat.cast_succ]
    ring

/-- Exact free-endpoint payoff at the horizons that finish a copy. -/
theorem repeat_payoff (p : Period) (reward : ℝ) (n : ℕ) :
    MeyerovitchYoungQ61Complete.matrixMinimum (rewardMatrices matrix marked reward)
      (repeatWord p n) = n * (reward + rawGain p) := by
  rw [matrixMinimum_eq_inf, repeat_shift]
  simp only [zero_add]
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_univ (0 : Fin 3))
  · exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ => le_rfl

section WordGain

open Q61EndpointEnvelope

private def incoming (y : Quad) : Triple := ⟨min y 0, y, 0⟩

private def kink (l u : Triple) (j : Fin 3) : Quad :=
  u.get j - (l.get j - (-6))

private def breakpoints (l u : Triple) : List Quad :=
  [-6, 0, 6, kink l u 0, kink l u 1, kink l u 2]

private def gain (l u : Triple) (y : Quad) : Quad :=
  let col := fun j : Fin 3 => min (y - (-6) + l.get j) (u.get j)
  col 0 + col 1 + col 2 - y - min y 0

private theorem quadReal_min (a b : Quad) :
    quadReal (min a b) = min (quadReal a) (quadReal b) := by
  simpa only [eval, one_mul] using eval_min 1 (by norm_num) a b

private theorem incoming_real (y : Quad) :
    (fun j => eval 1 ((incoming y).get j)) = incomingScore 0 (quadReal y) := by
  funext j
  fin_cases j
  · change eval 1 (min y 0) = min (0 + quadReal y) 0
    simp only [eval, one_mul, quadReal_min, map_zero, zero_add]
  · change eval 1 y = 0 + quadReal y
    simp only [eval, one_mul, zero_add]
  · change eval 1 0 = 0
    simp only [eval, map_zero, mul_zero]

private theorem replay_run (word : List Edge) (y : Quad) :
    endpointScores (tripleMatrices matrix) (incomingScore 0 (quadReal y)) word =
      fun j => quadReal ((run (incoming y) word).get j) := by
  have hm : tripleMatrices matrix = scaledMatrix 1 := by
    funext e i j
    change 3 * (1 / 3 * quadReal (tripleMatrix e i j)) = 1 * quadReal (tripleMatrix e i j)
    ring
  rw [hm, ← incoming_real]
  simpa only [eval, one_mul] using run_spec 1 (by norm_num) word (incoming y)

private theorem gain_real (l u : Triple) (y : Quad) :
    quadReal (gain l u y) =
      replayGain (-6) (fun j => quadReal (l.get j)) (fun j => quadReal (u.get j))
        (quadReal y) := by
  simp [gain, replayGain, endpointEnvelope, Fin.sum_univ_three, quadReal_min, map_ofNat]

private theorem breakpoint_preimage (l u : Triple) (Y : ℝ)
    (hY : Y ∈ replayBreakpoints (-6) 6 (fun j => quadReal (l.get j))
      (fun j => quadReal (u.get j))) :
    ∃ y ∈ breakpoints l u, quadReal y = Y := by
  classical
  simp only [replayBreakpoints, Finset.mem_insert] at hY
  rcases hY with h | h | h | h
  · exact ⟨-6, by simp [breakpoints], by simpa [map_ofNat] using h.symm⟩
  · exact ⟨0, by simp [breakpoints], by simpa using h.symm⟩
  · exact ⟨6, by simp [breakpoints], by simpa [map_ofNat] using h.symm⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    refine ⟨kink l u j, ?_, by simp [kink, map_ofNat]⟩
    fin_cases j <;> simp [breakpoints]

/-- Check a single word's bound on nine times the raw physical mean gain.
Both endpoint traces and all six candidate gains are checked. -/
def checkWordGain (word : List Edge) (leftTrace rightTrace : List Triple)
    (bound : Quad) : Bool :=
  match checkRun (incoming (-6)) word leftTrace, checkRun (incoming 6) word rightTrace with
  | some l, some u => (breakpoints l u).all fun y => decide (gain l u y ≤ bound)
  | _, _ => false

/-- A successful check bounds the word at every real marked-boundary input. -/
theorem checkWordGain_sound (word : List Edge) (leftTrace rightTrace : List Triple)
    (bound : Quad) (h : checkWordGain word leftTrace rightTrace bound = true)
    (v : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    9 * (Q61QuadraticReturnBound.meanScore
          (endpointScores matrix (incomingScore v y) word) -
        Q61QuadraticReturnBound.meanScore (incomingScore v y)) ≤ quadReal bound := by
  cases hL : checkRun (incoming (-6)) word leftTrace with
  | none => simp [checkWordGain, hL] at h
  | some l =>
    cases hU : checkRun (incoming 6) word rightTrace with
    | none => simp [checkWordGain, hL, hU] at h
    | some u =>
      have hc : (breakpoints l u).all (fun z => decide (gain l u z ≤ bound)) = true := by
        simpa only [checkWordGain, hL, hU] using h
      have hl : replayLeft matrix word = fun j => quadReal (l.get j) := by
        have hr := replay_run word (-6)
        rw [checkRun_sound _ _ _ _ hL] at hr
        simpa [replayLeft, map_ofNat] using hr
      have hu : replayRight matrix word = fun j => quadReal (u.get j) := by
        have hr := replay_run word 6
        rw [checkRun_sound _ _ _ _ hU] at hr
        simpa [replayRight, map_ofNat] using hr
      obtain ⟨Y, hY, _, _, _, hmax⟩ := replayMaximum_physical matrix word
      have hg := hmax v y hy
      rw [hl, hu] at hY hg
      obtain ⟨z, hz, rfl⟩ := breakpoint_preimage l u Y hY
      rw [← gain_real l u z] at hg
      exact hg.trans (quadReal_mono (of_decide_eq_true (List.all_eq_true.mp hc z hz)))

/-- The shortcut's certified upper bound agrees with the gain on scalar input. -/
theorem shortcut_gain_bound (v : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    9 * (Q61QuadraticReturnBound.meanScore
          (endpointScores matrix (incomingScore v y) (periodWord .two)) -
        Q61QuadraticReturnBound.meanScore (incomingScore v y)) ≤ -15 := by
  have h := checkWordGain_sound (periodWord .two)
    [Triple.constant (-9), Triple.constant (-11)]
    [Triple.constant (-3), Triple.constant (-5)]
    (-15) (by decide +kernel) v hy
  simpa [map_ofNat] using h

end WordGain

end Q61IncHaltPeriods
