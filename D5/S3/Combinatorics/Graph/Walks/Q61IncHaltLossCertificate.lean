/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltLossCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Independent exact checker and attaining words for guarded increment-halt returns. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltPeriods

/-! Exact checker for the guarded increment–halt returns of lengths 9 through 18.
Targets are nine times the unrewarded physical raw mean gain, as in
`q61-inc-halt-small-reward-proof.txt`. A layer check reads two adjacent
frontiers and checks each compiler successor directly. -/

namespace Q61IncHaltLossCertificate

open Q61IncHaltPeriods Q61EndpointEnvelope Q61QuadraticReturnBound
open Maths MeyerovitchYoungQ61Complete Q61AssignmentGuards

set_option linter.constructorNameAsVariable false

local instance : Zsqrtd.Nonsquare 2 := ⟨by
  intro n hn
  have h : n ≤ 1 := by nlinarith
  interval_cases n <;> norm_num at hn⟩

/-- Target values, extended constantly below and above the table. -/
def target (n : ℕ) : Quad :=
  if n ≤ 11 then ⟨42, -30⟩
  else if n ≤ 13 then ⟨-30, 21⟩
  else if n ≤ 17 then ⟨21, -15⟩
  else ⟨195, -138⟩

theorem target_mono : Monotone target := by
  intro m n h
  unfold target
  split_ifs <;> first | exact le_rfl | (exfalso; omega) | decide +kernel

private theorem quadReal_strictMono : StrictMono quadReal := by
  apply quadReal_mono.strictMono_of_injective
  change Function.Injective (Zsqrtd.toReal (by norm_num : (0 : ℤ) ≤ 2))
  apply Zsqrtd.toReal_injective
  intro n hn
  have h := congrArg Int.natAbs hn
  rw [Int.natAbs_mul] at h
  change 2 = n.natAbs * n.natAbs at h
  exact Zsqrtd.Nonsquare.ns 2 n.natAbs h

private theorem quadReal_min (a b : Quad) :
    quadReal (min a b) = min (quadReal a) (quadReal b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (quadReal_mono h)]
  · rw [min_eq_right h, min_eq_right (quadReal_mono h)]

@[simp] private theorem quadReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    quadReal (ofNat(n) : Quad) = (ofNat(n) : ℝ) :=
  map_ofNat quadReal n

private noncomputable def realScore (x : Triple) : Score := fun j => quadReal (x.get j)

private def incoming (y : Quad) : Triple := ⟨min y 0, y, 0⟩

private theorem incoming_real (y : Quad) :
    realScore (incoming y) = incomingScore 0 (quadReal y) := by
  funext j
  fin_cases j
  · change quadReal (min y 0) = min (0 + quadReal y) 0
    simp only [quadReal_min, map_zero, zero_add]
  · change quadReal y = 0 + quadReal y
    simp only [zero_add]
  · exact map_zero quadReal

structure Pair where
  left : Triple
  right : Triple

def Pair.advance (p : Pair) (e : Edge) : Pair := ⟨step p.left e, step p.right e⟩

def Pair.Dominated (a b : Pair) : Prop :=
  (∀ j, a.left.get j ≤ b.left.get j) ∧ (∀ j, a.right.get j ≤ b.right.get j)

private theorem triple_step_mono (e : Edge) {a b : Triple}
    (h : ∀ j, a.get j ≤ b.get j) (j : Fin 3) : (step a e).get j ≤ (step b e).get j := by
  have col (k : Fin 3) :
      min (a.zero + tripleMatrix e 0 k)
          (min (a.one + tripleMatrix e 1 k) (a.two + tripleMatrix e 2 k)) ≤
        min (b.zero + tripleMatrix e 0 k)
          (min (b.one + tripleMatrix e 1 k) (b.two + tripleMatrix e 2 k)) :=
    min_le_min (add_le_add_left (show a.zero ≤ b.zero from h 0) _)
      (min_le_min (add_le_add_left (show a.one ≤ b.one from h 1) _)
        (add_le_add_left (show a.two ≤ b.two from h 2) _))
  fin_cases j
  · exact col 0
  · exact col 1
  · exact col 2

private theorem Pair.Dominated.advance {a b : Pair} (h : a.Dominated b) (e : Edge) :
    (a.advance e).Dominated (b.advance e) :=
  ⟨triple_step_mono e h.1, triple_step_mono e h.2⟩

private def tripleLE (a b : Triple) : Bool :=
  decide (a.zero ≤ b.zero) && decide (a.one ≤ b.one) && decide (a.two ≤ b.two)

private theorem tripleLE_sound {a b : Triple} (h : tripleLE a b = true) (j : Fin 3) :
    a.get j ≤ b.get j := by
  simp only [tripleLE, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨h₀, h₁⟩, h₂⟩
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂

def Pair.dominated (a b : Pair) : Bool := tripleLE a.left b.left && tripleLE a.right b.right

private theorem Pair.dominated_sound {a b : Pair} (h : a.dominated b = true) :
    a.Dominated b := by
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨tripleLE_sound hl, tripleLE_sound hr⟩

private def initialPair : Pair := ⟨incoming (-6), incoming 6⟩

def Pair.ofWord (word : List Edge) : Pair :=
  ⟨run initialPair.left word, run initialPair.right word⟩

private theorem wordPair_snoc (word : List Edge) (e : Edge) :
    Pair.ofWord (word ++ [e]) = (Pair.ofWord word).advance e := by
  simp only [Pair.ofWord, Pair.advance, run, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem scaledMatrix_one : tripleMatrices matrix = scaledMatrix 1 := by
  funext e i j
  change 3 * (1 / 3 * quadReal (tripleMatrix e i j)) = 1 * quadReal (tripleMatrix e i j)
  ring

private theorem replay_readouts (word : List Edge) :
    replayLeft matrix word = realScore (Pair.ofWord word).left ∧
      replayRight matrix word = realScore (Pair.ofWord word).right := by
  have h (z : Quad) :
      endpointScores (scaledMatrix 1) (incomingScore 0 (quadReal z)) word =
        realScore (run (incoming z) word) := by
    rw [← incoming_real]
    change endpointScores (scaledMatrix 1) (fun j => quadReal ((incoming z).get j)) word =
      fun j => quadReal ((run (incoming z) word).get j)
    simpa only [eval, one_mul] using run_spec 1 (by norm_num) word (incoming z)
  exact ⟨by simpa [replayLeft, scaledMatrix_one, Pair.ofWord, initialPair] using h (-6),
    by simpa [replayRight, scaledMatrix_one, Pair.ofWord, initialPair] using h 6⟩

private def tripleOf (f : Fin 3 → Quad) : Triple := ⟨f 0, f 1, f 2⟩

@[simp] private theorem tripleOf_get (f : Fin 3 → Quad) (j : Fin 3) :
    (tripleOf f).get j = f j := by
  fin_cases j <;> rfl

/-- Evaluate the envelope at its two endpoints. This also gives a valid
readout pair when certificate entries are arbitrary triples. -/
private def normalize (p : Pair) : Pair :=
  ⟨tripleOf (fun j => min (p.left.get j) (p.right.get j)),
    tripleOf (fun j => min (p.left.get j + 12) (p.right.get j))⟩

private theorem normalize_readouts (p : Pair) (j : Fin 3) :
    realScore (normalize p).left j =
        min (realScore p.left j) (realScore p.right j) ∧
      realScore (normalize p).right j =
        min (realScore p.left j + 12) (realScore p.right j) := by
  simp [normalize, realScore, quadReal_min]

private theorem normalize_envelope (p : Pair) {Y : ℝ} (hY : Y ∈ Set.Icc (-6 : ℝ) 6) :
    endpointEnvelope (-6) (realScore p.left) (realScore p.right) Y =
      endpointEnvelope (-6) (realScore (normalize p).left)
        (realScore (normalize p).right) Y := by
  funext j
  have h := min_translate_reconstruct (realScore p.left j + 6) (realScore p.right j)
    hY.1 hY.2
  simp only [endpointEnvelope, (normalize_readouts p j).1, (normalize_readouts p j).2]
  simpa only [show Y + (realScore p.left j + 6) = Y - (-6) + realScore p.left j by ring,
    show -6 + (realScore p.left j + 6) = realScore p.left j by ring,
    show 6 + (realScore p.left j + 6) = realScore p.left j + 12 by ring] using h

private def gain (p : Pair) (Y : Quad) : Quad :=
  let col := fun j => min (Y - (-6) + p.left.get j) (p.right.get j)
  col 0 + col 1 + col 2 - Y - min Y 0

private theorem gain_real (p : Pair) (Y : Quad) :
    quadReal (gain p Y) =
      replayGain (-6) (realScore p.left) (realScore p.right) (quadReal Y) := by
  simp [gain, replayGain, realScore, endpointEnvelope, Fin.sum_univ_three, quadReal_min]

private def kink (p : Pair) (j : Fin 3) : Quad :=
  p.right.get j - (p.left.get j - (-6))

private def breakpoints (p : Pair) : List Quad := [-6, 0, 6, kink p 0, kink p 1, kink p 2]

private theorem breakpoint_preimage (p : Pair) {Y : ℝ}
    (h : Y ∈ replayBreakpoints (-6) 6 (realScore p.left) (realScore p.right)) :
    ∃ z ∈ breakpoints p, quadReal z = Y := by
  classical
  simp only [replayBreakpoints, Finset.mem_insert] at h
  rcases h with rfl | rfl | rfl | h
  · exact ⟨-6, by simp [breakpoints], by simp⟩
  · exact ⟨0, by simp [breakpoints], by simp⟩
  · exact ⟨6, by simp [breakpoints], by simp⟩
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    refine ⟨kink p j, ?_, ?_⟩
    · fin_cases j <;> simp [breakpoints]
    · rw [← hj]
      simp [kink, realScore]

/-- All six gains are evaluated in the quadratic ring. -/
def Pair.rawMaximum (p : Pair) : Quad :=
  let q := normalize p
  (breakpoints q).foldl (fun best z => max best (gain q z)) (gain q (-6))

private theorem foldMaximum_spec (p : Pair) (xs : List Quad) (base : Quad) :
    ∃ z, (z = base ∨ z ∈ xs) ∧
      xs.foldl (fun best t => max best (gain p t)) (gain p base) = gain p z ∧
      ∀ t, t = base ∨ t ∈ xs → gain p t ≤ gain p z := by
  induction xs generalizing base with
  | nil => exact ⟨base, Or.inl rfl, rfl, by simp⟩
  | cons x xs ih =>
    rcases le_total (gain p base) (gain p x) with h | h
    · obtain ⟨z, hz, he, hmax⟩ := ih x
      refine ⟨z, Or.inr (List.mem_cons.mpr hz), ?_, ?_⟩
      · simpa only [List.foldl_cons, max_eq_right h] using he
      · intro t ht
        rcases ht with rfl | ht
        · exact h.trans (hmax x (Or.inl rfl))
        · exact hmax t (List.mem_cons.mp ht)
    · obtain ⟨z, hz, he, hmax⟩ := ih base
      refine ⟨z, hz.imp id (List.mem_cons_of_mem _), ?_, ?_⟩
      · simpa only [List.foldl_cons, max_eq_left h] using he
      · intro t ht
        rcases ht with rfl | ht
        · exact hmax _ (Or.inl rfl)
        rcases List.mem_cons.mp ht with rfl | ht
        · exact h.trans (hmax base (Or.inl rfl))
        · exact hmax t (Or.inr ht)

private theorem envelope_maximum (p : Pair) :
    ∃ Y ∈ Set.Icc (-6 : ℝ) 6,
      replayGain (-6) (realScore p.left) (realScore p.right) Y = quadReal p.rawMaximum ∧
      ∀ Z ∈ Set.Icc (-6 : ℝ) 6,
        replayGain (-6) (realScore p.left) (realScore p.right) Z ≤ quadReal p.rawMaximum := by
  let q := normalize p
  have hr (j : Fin 3) : realScore q.left j ≤ realScore q.right j ∧
      realScore q.right j ≤ (6 : ℝ) - (-6) + realScore q.left j := by
    rw [(normalize_readouts p j).1, (normalize_readouts p j).2]
    refine ⟨min_le_min (by linarith) le_rfl, ?_⟩
    rcases le_total (realScore p.left j) (realScore p.right j) with hl | hu
    · rw [min_eq_left hl]
      linarith only [min_le_left (realScore p.left j + 12) (realScore p.right j)]
    · rw [min_eq_right hu]
      linarith only [min_le_right (realScore p.left j + 12) (realScore p.right j)]
  obtain ⟨Z, hZ, hZI, hbest, hmax⟩ := replayGain_maximum (L := -6) (U := 6)
    (by norm_num) (by norm_num) (realScore q.left) (realScore q.right) hr
  obtain ⟨z, hz, rfl⟩ := breakpoint_preimage q hZ
  obtain ⟨w, hw, he, hupper⟩ := foldMaximum_spec q (breakpoints q) (-6)
  change p.rawMaximum = gain q w at he
  have hw' : quadReal w ∈ replayBreakpoints (-6) 6 (realScore q.left) (realScore q.right) := by
    classical
    have hk (j : Fin 3) : quadReal (kink q j) ∈
        replayBreakpoints (-6) 6 (realScore q.left) (realScore q.right) := by
      simp only [replayBreakpoints, Finset.mem_insert]
      exact Or.inr (Or.inr (Or.inr (Finset.mem_image.mpr
        ⟨j, Finset.mem_univ _, by simp [kink, realScore]⟩)))
    have hm : w ∈ breakpoints q := hw.elim (fun ew => by rw [ew]; simp [breakpoints]) id
    simp only [breakpoints, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [replayBreakpoints]
    · simp [replayBreakpoints]
    · simp [replayBreakpoints]
    · exact hk 0
    · exact hk 1
    · exact hk 2
  have hexact : replayGain (-6) (realScore q.left) (realScore q.right) (quadReal z) =
      quadReal p.rawMaximum := by
    apply le_antisymm
    · rw [← gain_real q z]
      exact quadReal_mono ((hupper z (Or.inr hz)).trans_eq he.symm)
    · rw [he, gain_real q w]
      exact hbest _ hw'
  have hreplay {Y : ℝ} (hY : Y ∈ Set.Icc (-6 : ℝ) 6) :
      replayGain (-6) (realScore p.left) (realScore p.right) Y =
        replayGain (-6) (realScore q.left) (realScore q.right) Y := by
    unfold replayGain
    rw [normalize_envelope p hY]
  exact ⟨_, hZI, (hreplay hZI).trans hexact,
    fun Y hY => (hreplay hY).trans_le ((hmax Y hY).trans_eq hexact)⟩

/-- Nine times the gain in the unrewarded physical raw mean. -/
noncomputable def physicalGain (word : List Edge) (v y : ℝ) : ℝ :=
  9 * (meanScore (endpointScores matrix (incomingScore v y) word) -
    meanScore (incomingScore v y))

private theorem physicalGain_le_maximum {word : List Edge} {p : Pair}
    (h : (Pair.ofWord word).Dominated p) (v : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    physicalGain word v y ≤ quadReal p.rawMaximum := by
  have hY : 3 * y ∈ Set.Icc (-6 : ℝ) 6 :=
    ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  have hc (j : Fin 3) :
      endpointEnvelope (-6) (realScore (Pair.ofWord word).left)
        (realScore (Pair.ofWord word).right) (3 * y) j ≤
      endpointEnvelope (-6) (realScore p.left) (realScore p.right) (3 * y) j :=
    min_le_min (add_le_add_right (quadReal_mono (h.1 j)) _) (quadReal_mono (h.2 j))
  obtain ⟨hl, hu⟩ := replay_readouts word
  unfold physicalGain
  rw [← replayGain_eq_nine_meanGain matrix word v hy, hl, hu]
  obtain ⟨_, _, _, hmax⟩ := envelope_maximum p
  apply le_trans _ (hmax _ hY)
  simp only [replayGain, Fin.sum_univ_three]
  linarith only [hc 0, hc 1, hc 2]

private theorem matrix_diagonal (e : Edge) :
    assignmentCost (matrix e) (Equiv.refl _) ≤ 0 := by
  cases e with
  | connector s t =>
    norm_num [assignmentCost, Fin.sum_univ_three, matrix, scaledMatrix, eval, tripleMatrix]
  | guarded op i =>
    simp [assignmentCost, Fin.sum_univ_three, matrix, scaledMatrix, eval, tripleMatrix]
    linarith

private theorem physicalGain_snoc_le (word : List Edge) (e : Edge) (v y : ℝ) :
    physicalGain (word ++ [e]) v y ≤ physicalGain word v y := by
  have h := returnLoss_nonneg (matrix_diagonal e)
    (endpointScores matrix (incomingScore v y) word)
  unfold physicalGain
  rw [endpointScores_snoc]
  unfold returnLoss at h
  linarith only [h]

/-- The number of compulsory steps from a phase through its closing mark. -/
def remaining : Phase → ℕ
  | .p => 9
  | .x => 8
  | .y => 7
  | .seed => 6
  | .q0 => 5
  | .left => 4
  | .right => 3
  | .halt => 2
  | .cleanup => 1

private theorem remaining_step {op : Operation} (h : op ≠ .close) :
    remaining (instruction op).source ≤ 1 + remaining (instruction op).target := by
  cases op <;> first | (exact (h rfl).elim) | decide +kernel

private def phases : List Phase := [.p, .x, .y, .seed, .q0, .left, .right, .halt, .cleanup]

private def operations : List Operation :=
  [.advanceX, .advanceY, .prelude, .clearX, .afterX, .clearY, .seed, .seedLoop,
    .startMachine, .incEntry, .incBulk, .incFirstExit, .incTransfer, .incSecondExit,
    .halt, .cleanup, .close]

abbrev Label := (op : Operation) × Fin (branches op).length

/-- Enumerate every guarded compiler branch with the given source phase. -/
def labels (phase : Phase) : List Label :=
  operations.flatMap fun op =>
    if (instruction op).source = phase then
      (List.finRange (branches op).length).map (Sigma.mk op)
    else []

private theorem mem_labels {phase : Phase} {op : Operation} (i : Fin (branches op).length)
    (hs : (instruction op).source = phase) : (⟨op, i⟩ : Label) ∈ labels phase := by
  apply List.mem_flatMap.mpr
  refine ⟨op, ?_, ?_⟩
  · cases op <;> simp [operations]
  · rw [ite_eq_left hs]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- Exact guarded prefixes of the compiler graph. A mark is a separate,
terminal transition. -/
inductive Prefix : ℕ → Phase → List Edge → Prop
  | start : Prefix 0 .p []
  | snoc {n : ℕ} {p : Phase} {word : List Edge} (pre : Prefix n p word)
      (op : Operation) (i : Fin (branches op).length) (hs : (instruction op).source = p)
      (hn : op ≠ .close) :
      Prefix (n + 1) (instruction op).target (word ++ [.guarded op i])

inductive ShortReturn : ℕ → List Edge → Prop
  | close {n : ℕ} {word : List Edge} (pre : Prefix n .cleanup word)
      (i : Fin (branches Operation.close).length) :
      ShortReturn (n + 1) (word ++ [.guarded .close i])

/-- Characterize which edges may precede the single final mark. -/
def UnmarkedGuarded : Edge → Prop
  | .guarded op _ => op ≠ .close
  | .connector _ _ => False

/-- Every actual legal unmarked guarded walk from P is covered. -/
theorem Prefix.ofWalk {p : Phase} (w : graph.Walk .p p)
    (h : ∀ e ∈ w.edges, UnmarkedGuarded e) : Prefix w.length p w.edges := by
  induction w with
  | nil => exact .start
  | concat pre e hs ih =>
    have hp : Prefix pre.length _ pre.edges :=
      ih (fun f hf => h f (by simp [hf]))
    have he := h e (by simp)
    cases e with
    | connector s t => exact False.elim he
    | guarded op i => exact hp.snoc op i hs he

/-- Apply the certificate to a legal walk followed by any compiler closing branch. -/
theorem ShortReturn.ofWalk (pre : graph.Walk .p .cleanup)
    (h : ∀ e ∈ pre.edges, UnmarkedGuarded e) (i : Fin (branches Operation.close).length) :
    ShortReturn (pre.concat (.guarded .close i) rfl).length
      (pre.concat (.guarded .close i) rfl).edges :=
  .close (Prefix.ofWalk pre h) i

theorem Prefix.length_eq {n : ℕ} {p : Phase} {word : List Edge} (h : Prefix n p word) :
    word.length = n := by
  induction h with
  | start => rfl
  | snoc pre op i hs hn ih => simp [ih]

theorem ShortReturn.length_eq {n : ℕ} {word : List Edge} (h : ShortReturn n word) :
    word.length = n := by
  cases h with
  | close pre i => simp [pre.length_eq]

private theorem Prefix.earliest_le {n : ℕ} {p : Phase} {word : List Edge}
    (h : Prefix n p word) : 9 ≤ n + remaining p := by
  induction h with
  | start => decide +kernel
  | snoc pre op i hs hn ih =>
    have hr := remaining_step hn
    rw [hs] at hr
    omega

abbrev Frontier := Phase → Array Pair

def startFrontier : Frontier
  | .p => #[initialPair]
  | _ => #[]

/-- For a nonterminal successor, `none` asks for a strict cutoff and
`some j` designates a dominator at index `j` in its destination bucket. -/
abbrev Hints := Phase → ℕ → Label → Option ℕ

private def checkSuccessorWithLookup (n : ℕ) (lookup : Phase → ℕ → Option Pair)
    (pair : Pair) (label : Label)
    (hint : Option ℕ) : Bool :=
  let dest := (instruction label.1).target
  let next := pair.advance (.guarded label.1 label.2)
  if label.1 = .close then
    decide (next.rawMaximum ≤ target (n + 1))
  else if n + 1 + remaining dest ≤ 18 then
    match hint with
    | none => decide (next.rawMaximum < target (n + 1 + remaining dest))
    | some j =>
      match lookup dest j with
      | none => false
      | some kept => next.dominated kept
  else true

private def checkSuccessor (n : ℕ) (after : Frontier) (pair : Pair) (label : Label)
    (hint : Option ℕ) : Bool :=
  checkSuccessorWithLookup n (fun p i => (after p)[i]?) pair label hint

/-- Check a bounded interval of a single phase bucket. -/
def checkBucketChunk (n : ℕ) (before after : Phase → ℕ → Option Pair) (hints : Hints)
    (p : Phase) (first count : ℕ) : Bool :=
  (List.range' first count).all fun i =>
    match before p i with
    | none => false
    | some pair =>
      (labels p).all fun label => checkSuccessorWithLookup n after pair label (hints p i label)

/-- Check one elapsed-length layer. The loops read only the old and new
buckets and one candidate. No candidate set or dominance masks are built. -/
def checkLayer (n : ℕ) (before after : Frontier) (hints : Hints) : Bool :=
  phases.all fun p =>
    let outgoing := labels p
    (List.range (before p).size).all fun i =>
      match (before p)[i]? with
      | none => false
      | some pair =>
        outgoing.all fun label => checkSuccessor n after pair label (hints p i label)

theorem checkLayer_of_bucketChunks {n : ℕ} {before after : Frontier} {hints : Hints}
    (h : ∀ p, checkBucketChunk n (fun p i => (before p)[i]?) (fun p i => (after p)[i]?)
      hints p 0 (before p).size = true) : checkLayer n before after hints = true := by
  unfold checkLayer
  apply List.all_eq_true.mpr
  intro p _
  rw [List.range_eq_range']
  exact h p

private theorem checkLayer_covers {n : ℕ} {before after : Frontier} {hints : Hints}
    (h : checkLayer n before after hints = true) {p : Phase} {i : ℕ} {pair : Pair}
    (hi : (before p)[i]? = some pair) {op : Operation} (j : Fin (branches op).length)
    (hs : (instruction op).source = p) :
    checkSuccessor n after pair ⟨op, j⟩ (hints p i ⟨op, j⟩) = true := by
  unfold checkLayer at h
  have hp : p ∈ phases := by cases p <;> simp [phases]
  have hb := List.all_eq_true.mp h p hp
  obtain ⟨hsiz, _⟩ := Array.getElem?_eq_some_iff.mp hi
  have hc := List.all_eq_true.mp hb i (List.mem_range.mpr hsiz)
  change (match (before p)[i]? with
    | none => false
    | some a => (labels p).all fun l => checkSuccessor n after a l (hints p i l)) = true at hc
  rw [hi] at hc
  exact List.all_eq_true.mp hc _ (mem_labels j hs)

/-- Layer 0 and all later frontiers can be supplied separately. The statement
permits each Boolean equality to be checked in isolation. -/
def Checked (frontier : ℕ → Frontier) (hints : ℕ → Hints) : Prop :=
  frontier 0 = startFrontier ∧
    ∀ n < 18, checkLayer n (frontier n) (frontier (n + 1)) (hints n) = true

/-- An eligible prefix is strictly below its earliest cutoff, or a pair
in its own phase and length bucket dominates both exact endpoints. -/
theorem frontier_invariant {frontier : ℕ → Frontier} {hints : ℕ → Hints}
    (checked : Checked frontier hints) {n : ℕ} {p : Phase} {word : List Edge}
    (pre : Prefix n p word) (eligible : n + remaining p ≤ 18) :
    (∀ v y, y ∈ Set.Icc (-2 : ℝ) 2 →
      physicalGain word v y < quadReal (target (n + remaining p))) ∨
    ∃ (i : ℕ) (pair : Pair),
      (frontier n p)[i]? = some pair ∧ (Pair.ofWord word).Dominated pair := by
  induction pre with
  | start =>
    right
    refine ⟨0, initialPair, ?_, ⟨fun _ => le_rfl, fun _ => le_rfl⟩⟩
    rw [checked.1]
    rfl
  | @snoc n p word pre op j hs hn ih =>
    have hr := remaining_step hn
    rw [hs] at hr
    have he : n + remaining p ≤ n + 1 + remaining (instruction op).target := by omega
    rcases ih (he.trans eligible) with dead | ⟨i, pair, hi, hd⟩
    · left
      intro v y hy
      exact (physicalGain_snoc_le word _ v y).trans_lt
        ((dead v y hy).trans_le (quadReal_mono (target_mono he)))
    have hc := checkLayer_covers (checked.2 n (by omega)) hi j hs
    have hd' :
        (Pair.ofWord (word ++ [.guarded op j])).Dominated (pair.advance (.guarded op j)) := by
      rw [wordPair_snoc]
      exact hd.advance _
    simp only [checkSuccessor, checkSuccessorWithLookup, ite_eq_right hn, ite_eq_left eligible] at hc
    cases hh : hints n p i (⟨op, j⟩ : Label) with
    | none =>
      rw [hh] at hc
      left
      intro v y hy
      exact (physicalGain_le_maximum hd' v hy).trans_lt
        (quadReal_strictMono (of_decide_eq_true hc))
    | some k =>
      rw [hh] at hc
      cases hk : (frontier (n + 1) (instruction op).target)[k]? with
      | none => simp [hk] at hc
      | some kept =>
        simp only [hk] at hc
        have he := Pair.dominated_sound hc
        exact Or.inr ⟨k, kept, hk, ⟨fun l => (hd'.1 l).trans (he.1 l),
          fun l => (hd'.2 l).trans (he.2 l)⟩⟩

/-- Sound upper bound on every actual guarded short return. Every closing
mark is checked at its own physical length and is never fed to the next layer. -/
theorem shortReturn_gain_le {frontier : ℕ → Frontier} {hints : ℕ → Hints}
    (checked : Checked frontier hints) {n : ℕ} {word : List Edge} (ret : ShortReturn n word)
    (hn : n ≤ 18) (v : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    physicalGain word v y ≤ quadReal (target n) := by
  cases ret with
  | @close n word pre j =>
    have he : n + remaining .cleanup ≤ 18 := hn
    rcases frontier_invariant checked pre he with dead | ⟨i, pair, hi, hd⟩
    · exact (physicalGain_snoc_le word _ v y).trans (dead v y hy).le
    have hc := checkLayer_covers (checked.2 n (by omega)) hi j rfl
    change decide ((pair.advance (.guarded .close j)).rawMaximum ≤ target (n + 1)) = true at hc
    have hd' : (Pair.ofWord (word ++ [.guarded .close j])).Dominated
        (pair.advance (.guarded .close j)) := by
      rw [wordPair_snoc]
      exact hd.advance _
    exact (physicalGain_le_maximum hd' v hy).trans (quadReal_mono (of_decide_eq_true hc))

theorem ShortReturn.length_ge_nine {n : ℕ} {word : List Edge} (ret : ShortReturn n word) :
    9 ≤ n := by
  cases ret with
  | close pre _ => exact pre.earliest_le

/-- Outstanding finite upper check for the concrete 9–18 table. -/
def FiniteUpperCheck : Prop :=
  ∃ (frontier : ℕ → Frontier) (hints : ℕ → Hints), Checked frontier hints

private def Label.edge (l : Label) : Edge := .guarded l.1 l.2

private def legalFinish (p : Phase) : List Label → Bool
  | [] => false
  | l :: ls => decide ((instruction l.1).source = p) &&
    (if l.1 = .close then ls.isEmpty else legalFinish (instruction l.1).target ls)

private theorem legalFinish_sound (ls : List Label) {n : ℕ} {p : Phase} {word : List Edge}
    (pre : Prefix n p word) (h : legalFinish p ls = true) :
    ShortReturn (n + ls.length) (word ++ ls.map Label.edge) := by
  induction ls generalizing n p word with
  | nil => simp [legalFinish] at h
  | cons l ls ih =>
    obtain ⟨op, j⟩ := l
    simp only [legalFinish, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hs, ht⟩ := h
    by_cases hc : op = .close
    · subst op
      change Phase.cleanup = p at hs
      subst p
      cases ls with
      | nil => exact .close pre j
      | cons l ls => simp at ht
    · have htail : legalFinish (instruction op).target ls = true := by
        simpa only [ite_eq_right hc] using ht
      have hr := ih (pre.snoc op j hs hc) htail
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ls.length,
        List.map_cons, List.append_assoc, List.singleton_append, Label.edge] using hr

private def sumTriple (s : Triple) : Quad := s.zero + s.one + s.two

private theorem incoming_physical (z : Quad) :
    (fun j => eval (1 / 3) ((incoming z).get j)) = incomingScore 0 (quadReal z / 3) := by
  funext j
  fin_cases j
  · change 1 / 3 * quadReal (min z 0) = min (0 + quadReal z / 3) 0
    simp only [quadReal_min, map_zero, zero_add]
    rcases le_total (quadReal z) 0 with h | h
    · rw [min_eq_left h, min_eq_left (div_nonpos_of_nonpos_of_nonneg h (by norm_num))]
      ring
    · rw [min_eq_right h, min_eq_right (div_nonneg h (by norm_num))]
      ring
  · change 1 / 3 * quadReal z = 0 + quadReal z / 3
    ring
  · change 1 / 3 * quadReal 0 = 0
    simp

private theorem runGain_spec (word : List Edge) (z : Quad) :
    physicalGain word 0 (quadReal z / 3) =
      quadReal (sumTriple (run (incoming z) word) - sumTriple (incoming z)) := by
  have hr := run_spec (1 / 3 : ℝ) (by norm_num) word (incoming z)
  unfold physicalGain
  rw [← incoming_physical z, show matrix = scaledMatrix (1 / 3) from rfl, hr]
  change 9 * (((eval (1 / 3) (run (incoming z) word).zero +
    eval (1 / 3) (run (incoming z) word).one + eval (1 / 3) (run (incoming z) word).two) / 3) -
    ((eval (1 / 3) (incoming z).zero + eval (1 / 3) (incoming z).one +
      eval (1 / 3) (incoming z).two) / 3)) = _
  simp only [sumTriple, eval, map_sub, map_add]
  ring

private structure Witness where
  input : Quad
  trace : List (Label × Triple)

private def Witness.check (n : ℕ) (w : Witness) : Bool :=
  let ls := w.trace.map Prod.fst
  (decide (ls.length = n) && legalFinish .p ls) &&
    ((decide ((-6 : Quad) ≤ w.input) && decide (w.input ≤ 6)) &&
      match checkRun (incoming w.input) (ls.map Label.edge) (w.trace.map Prod.snd) with
      | none => false
      | some out => decide (sumTriple out - sumTriple (incoming w.input) = target n))

private theorem Witness.sound {n : ℕ} {w : Witness} (h : w.check n = true) :
    ∃ word y, ShortReturn n word ∧ y ∈ Set.Icc (-2 : ℝ) 2 ∧
      physicalGain word 0 y = quadReal (target n) := by
  let ls := w.trace.map Prod.fst
  let word := ls.map Label.edge
  let z := w.input
  change ((decide (ls.length = n) && legalFinish .p ls) &&
    ((decide ((-6 : Quad) ≤ z) && decide (z ≤ 6)) &&
      match checkRun (incoming z) word (w.trace.map Prod.snd) with
      | none => false
      | some out => decide (sumTriple out - sumTriple (incoming z) = target n))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hpath⟩, ⟨hlo, hhi⟩, hgain⟩ := h
  refine ⟨word, quadReal z / 3, ?_, ?_, ?_⟩
  · have hr := legalFinish_sound ls Prefix.start hpath
    simpa only [Nat.zero_add, List.nil_append, hlen, word] using hr
  · have hl : -6 ≤ quadReal z := by simpa using quadReal_mono hlo
    have hu : quadReal z ≤ 6 := by simpa using quadReal_mono hhi
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  · rw [runGain_spec]
    cases hc : checkRun (incoming z) word (w.trace.map Prod.snd) with
    | none => simp [hc] at hgain
    | some out =>
      rw [checkRun_sound _ _ _ _ hc]
      exact congrArg quadReal (of_decide_eq_true (by simpa only [hc] using hgain))

private def branchLabel (op : Operation) (i : ℕ)
    (valid : i < (branches op).length := by decide +kernel) : Label :=
  ⟨op, ⟨i, valid⟩⟩

private def toY9 : List (Label × Triple) :=
  [(branchLabel .prelude 4, ⟨⟨-4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩),
   (branchLabel .afterX 4, ⟨⟨-4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩)]

private def toY10 : List (Label × Triple) :=
  [(branchLabel .advanceX 1, ⟨⟨1, -1⟩, ⟨4, -1⟩, ⟨1, -1⟩⟩),
   (branchLabel .prelude 4, ⟨⟨-3, -1⟩, ⟨6, -1⟩, ⟨3, -1⟩⟩),
   (branchLabel .afterX 10, ⟨⟨-2, -1⟩, ⟨4, -1⟩, ⟨4, -1⟩⟩)]

private def toY11 : List (Label × Triple) :=
  [(branchLabel .advanceX 1, ⟨⟨1, -1⟩, ⟨-2, 2⟩, ⟨1, -1⟩⟩),
   (branchLabel .prelude 4, ⟨⟨-3, -1⟩, ⟨0, 2⟩, ⟨3, -1⟩⟩),
   (branchLabel .clearX 4, ⟨⟨-4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩),
   (branchLabel .afterX 4, ⟨⟨-4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩)]

private def toY17 : List (Label × Triple) :=
  [(branchLabel .advanceX 4, ⟨⟨2, -1⟩, ⟨11, -7⟩, ⟨2, -1⟩⟩),
   (branchLabel .advanceX 1, ⟨⟨3, -2⟩, ⟨9, -5⟩, ⟨3, -2⟩⟩),
   (branchLabel .advanceX 1, ⟨⟨4, -3⟩, ⟨7, -3⟩, ⟨4, -3⟩⟩),
   (branchLabel .prelude 4, ⟨⟨0, -3⟩, ⟨9, -3⟩, ⟨6, -3⟩⟩),
   (branchLabel .afterX 10, ⟨⟨1, -3⟩, ⟨7, -3⟩, ⟨7, -3⟩⟩)]

private def machineTrace : List (Label × Triple) :=
  [(branchLabel .seed 1, ⟨⟨-3, -1⟩, ⟨0, 2⟩, ⟨3, -1⟩⟩),
   (branchLabel .startMachine 5, ⟨⟨-3, -1⟩, ⟨0, 2⟩, ⟨3, -1⟩⟩),
   (branchLabel .incEntry 5, ⟨⟨-4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩),
   (branchLabel .incFirstExit 1, ⟨⟨10, -10⟩, ⟨-26, 20⟩, ⟨16, -10⟩⟩),
   (branchLabel .incSecondExit 5, ⟨⟨10, -10⟩, ⟨-26, 20⟩, ⟨16, -10⟩⟩),
   (branchLabel .halt 5, ⟨⟨10, -10⟩, ⟨-26, 20⟩, ⟨16, -10⟩⟩)]

private def closeTrace : List (Label × Triple) :=
  [(branchLabel .close 0, (Triple.constant ⟨14, -10⟩))]

private def threeLoopsClose : List (Label × Triple) :=
  [(branchLabel .cleanup 1, ⟨⟨8, -9⟩, ⟨-22, 18⟩, ⟨14, -9⟩⟩),
   (branchLabel .cleanup 5, ⟨⟨7, -8⟩, ⟨-20, 16⟩, ⟨13, -8⟩⟩),
   (branchLabel .cleanup 1, ⟨⟨5, -7⟩, ⟨-16, 14⟩, ⟨11, -7⟩⟩),
   (branchLabel .close 2, ⟨⟨-20, 14⟩, ⟨-20, 14⟩, ⟨10, -7⟩⟩)]

private def fiveLoopsClose : List (Label × Triple) :=
  [(branchLabel .cleanup 1, ⟨⟨8, -9⟩, ⟨-22, 18⟩, ⟨14, -9⟩⟩),
   (branchLabel .cleanup 5, ⟨⟨7, -8⟩, ⟨-20, 16⟩, ⟨13, -8⟩⟩),
   (branchLabel .cleanup 1, ⟨⟨5, -7⟩, ⟨-16, 14⟩, ⟨11, -7⟩⟩),
   (branchLabel .cleanup 5, ⟨⟨4, -6⟩, ⟨-14, 12⟩, ⟨10, -6⟩⟩),
   (branchLabel .cleanup 5, ⟨⟨3, -5⟩, ⟨-12, 10⟩, ⟨9, -5⟩⟩),
   (branchLabel .close 0, (Triple.constant ⟨7, -5⟩))]

private def longMachineTrace : List (Label × Triple) :=
  [(branchLabel .seed 1, ⟨⟨-3, -1⟩, ⟨0, 2⟩, ⟨3, -1⟩⟩),
   (branchLabel .seedLoop 1, ⟨⟨5, -7⟩, ⟨-16, 14⟩, ⟨11, -7⟩⟩),
   (branchLabel .startMachine 5, ⟨⟨5, -7⟩, ⟨-16, 14⟩, ⟨11, -7⟩⟩),
   (branchLabel .incEntry 5, ⟨⟨4, -6⟩, ⟨-14, 12⟩, ⟨10, -6⟩⟩),
   (branchLabel .incBulk 2, ⟨⟨17, -15⟩, ⟨2, 0⟩, ⟨-19, 15⟩⟩),
   (branchLabel .incBulk 0, ⟨⟨29, -24⟩, ⟨20, -12⟩, ⟨-49, 36⟩⟩),
   (branchLabel .incBulk 2, ⟨⟨42, -33⟩, ⟨36, -24⟩, ⟨-78, 57⟩⟩),
   (branchLabel .incBulk 0, ⟨⟨54, -42⟩, ⟨54, -36⟩, ⟨-108, 78⟩⟩),
   (branchLabel .incBulk 2, ⟨⟨67, -51⟩, ⟨70, -48⟩, ⟨-137, 99⟩⟩),
   (branchLabel .incBulk 2, ⟨⟨80, -60⟩, ⟨86, -60⟩, ⟨-166, 120⟩⟩),
   (branchLabel .incFirstExit 1, ⟨⟨94, -70⟩, ⟨58, -40⟩, ⟨-152, 110⟩⟩),
   (branchLabel .incTransfer 1, ⟨⟨94, -70⟩, ⟨55, -37⟩, ⟨-149, 107⟩⟩),
   (branchLabel .incTransfer 1, ⟨⟨94, -70⟩, ⟨52, -34⟩, ⟨-146, 104⟩⟩),
   (branchLabel .incSecondExit 5, ⟨⟨94, -70⟩, ⟨52, -34⟩, ⟨100, -70⟩⟩),
   (branchLabel .halt 5, ⟨⟨94, -70⟩, ⟨52, -34⟩, ⟨100, -70⟩⟩),
   (branchLabel .close 2, ⟨⟨48, -34⟩, ⟨48, -34⟩, ⟨99, -70⟩⟩)]

private def shiftTrace (q : Quad) : List (Label × Triple) → List (Label × Triple) :=
  List.map fun (l, s) => (l, ⟨s.zero + q, s.one + q, s.two + q⟩)

private def witness : ℕ → Witness
  | 9  => ⟨0, toY9 ++ machineTrace ++ closeTrace⟩
  | 10 => ⟨⟨6, -3⟩, toY10 ++ shiftTrace ⟨2, -1⟩ (machineTrace ++ closeTrace)⟩
  | 11 => ⟨0, toY11 ++ machineTrace ++ closeTrace⟩
  | 12 => ⟨0, toY9 ++ machineTrace ++ threeLoopsClose⟩
  | 13 => ⟨⟨6, -3⟩, toY10 ++ shiftTrace ⟨2, -1⟩ (machineTrace ++ threeLoopsClose)⟩
  | 14 => ⟨0, toY9 ++ machineTrace ++ fiveLoopsClose⟩
  | 15 => ⟨⟨6, -3⟩, toY10 ++ shiftTrace ⟨2, -1⟩ (machineTrace ++ fiveLoopsClose)⟩
  | 16 => ⟨0, toY11 ++ machineTrace ++ fiveLoopsClose⟩
  | 17 => ⟨⟨15, -9⟩, toY17 ++ shiftTrace ⟨5, -3⟩ (machineTrace ++ fiveLoopsClose)⟩
  | _  => ⟨0, toY9 ++ longMachineTrace⟩

set_option maxHeartbeats 2000000 in
-- The ten finite traces are reduced by the kernel.
/-- One legal attaining input and word per row, checked by exact score
checkpoints. -/
theorem target_attained (n : ℕ) (hn : 9 ≤ n) (h18 : n ≤ 18) :
    ∃ word y, ShortReturn n word ∧ y ∈ Set.Icc (-2 : ℝ) 2 ∧
      physicalGain word 0 y = quadReal (target n) := by
  apply Witness.sound (w := witness n)
  interval_cases n <;> decide +kernel

/-- The finite upper check suffices to identify the exact physical maximum
at every short-return length. Starting at a common translation of the
attaining input does not change its gain. -/
theorem shortReturn_table (certificate : FiniteUpperCheck) (n : ℕ)
    (hn : 9 ≤ n) (h18 : n ≤ 18) :
    (∀ word v y, ShortReturn n word → y ∈ Set.Icc (-2 : ℝ) 2 →
      physicalGain word v y ≤ quadReal (target n)) ∧
    (∃ word y, ShortReturn n word ∧ y ∈ Set.Icc (-2 : ℝ) 2 ∧
      ∀ v, physicalGain word v y = quadReal (target n)) := by
  obtain ⟨frontier, hints, checked⟩ := certificate
  refine ⟨fun _ v _ hret hy => shortReturn_gain_le checked hret h18 v hy, ?_⟩
  obtain ⟨word, y, hret, hy, hgain⟩ := target_attained n hn h18
  refine ⟨word, y, hret, hy, fun v => ?_⟩
  calc
    physicalGain word v y = replayGain (-6) (replayLeft matrix word) (replayRight matrix word)
        (3 * y) := (replayGain_eq_nine_meanGain matrix word v hy).symm
    _ = physicalGain word 0 y := replayGain_eq_nine_meanGain matrix word 0 hy
    _ = quadReal (target n) := hgain

end Q61IncHaltLossCertificate

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.checked.get.constants.foldStage2 (fun names name _ => names.push name)
    (#[] : Array Name)
  let allowed := #[`Classical.choice, `Quot.sound, `propext]
  let mut used : Array Name := #[]
  for name in names do
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} depends on unapproved axiom {axiomName}"
      unless used.contains axiomName do
        used := used.push axiomName
  logInfo m!"Q61 axiom closure ({names.size} declarations): {used.qsort Name.lt}"

#print axioms Q61IncHaltLossCertificate.frontier_invariant
#print axioms Q61IncHaltLossCertificate.shortReturn_gain_le
#print axioms Q61IncHaltLossCertificate.target_attained
#print axioms Q61IncHaltLossCertificate.shortReturn_table
