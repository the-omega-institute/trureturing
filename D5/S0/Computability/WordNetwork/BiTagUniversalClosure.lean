/- GID: D5/S0/Computability/WordNetwork/BiTagUniversalClosure
   generality: G
   mirror-B: none(waiver:unbounded-symbolic-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.TuringMachine.ToPartrec]
   utility: none
   digest: A finite-support witness bounds executable discovery of native control labels. -/

import D5.S0.Computability.WordNetwork.BiTagUniversalNumbering

namespace D5.S0.Computability.WordNetwork.BiTagUniversalClosure

open Turing Turing.PartrecToTM2
open BiTagUniversalSource (Track Store Alphabet SingleLabel NativeLabel)
open BiTagUniversalNumbering (alphabetIndex LabelList)

private local instance : Fintype Alphabet := Fintype.ofEquiv (Fin 1250) alphabetIndex.symm
private local instance : DecidableEq Alphabet := fun a b =>
  decidable_of_iff (alphabetIndex a = alphabetIndex b) alphabetIndex.injective.eq_iff

private abbrev StackStmt := TM2.Stmt Track Λ' Store
private abbrev SingleStmt := TM1.Stmt Alphabet SingleLabel Store

private def stackStmtEq (a b : StackStmt) : Decidable (a = b) :=
  match a with
  | .push k f next => by
    cases b
    case push l g rest =>
      by_cases h : k = l
      · subst l
        letI := stackStmtEq next rest
        exact decidable_of_iff' (f = g ∧ next = rest) (by simp)
      · exact .isFalse (by intro eq; cases eq; exact h rfl)
    all_goals exact .isFalse (by intro eq; cases eq)
  | .peek k f next => by
    cases b
    case peek l g rest =>
      by_cases h : k = l
      · subst l
        letI := stackStmtEq next rest
        exact decidable_of_iff' (f = g ∧ next = rest) (by simp)
      · exact .isFalse (by intro eq; cases eq; exact h rfl)
    all_goals exact .isFalse (by intro eq; cases eq)
  | .pop k f next => by
    cases b
    case pop l g rest =>
      by_cases h : k = l
      · subst l
        letI := stackStmtEq next rest
        exact decidable_of_iff' (f = g ∧ next = rest) (by simp)
      · exact .isFalse (by intro eq; cases eq; exact h rfl)
    all_goals exact .isFalse (by intro eq; cases eq)
  | .load f next => by
    cases b
    case load g rest =>
      letI := stackStmtEq next rest
      exact decidable_of_iff' (f = g ∧ next = rest) (by simp)
    all_goals exact .isFalse (by intro eq; cases eq)
  | .branch p yes no => by
    cases b
    case branch p' yes' no' =>
      letI := stackStmtEq yes yes'
      letI := stackStmtEq no no'
      exact decidable_of_iff' (p = p' ∧ yes = yes' ∧ no = no') (by simp)
    all_goals exact .isFalse (by intro eq; cases eq)
  | .goto f => by
    cases b
    case goto g => exact decidable_of_iff' (f = g) (by simp)
    all_goals exact .isFalse (by intro eq; cases eq)
  | .halt => by
    cases b
    case halt => exact .isTrue rfl
    all_goals exact .isFalse (by intro eq; cases eq)
termination_by structural a

private local instance : DecidableEq StackStmt := stackStmtEq

private local instance (k : K') : DecidableEq (TM2to1.StAct K' Track Store k) := fun a b => by
  cases a <;> cases b
  case push.push f g => exact decidable_of_iff' (f = g) (by simp)
  case peek.peek f g => exact decidable_of_iff' (f = g) (by simp)
  case pop.pop f g => exact decidable_of_iff' (f = g) (by simp)
  all_goals exact .isFalse (by intro h; cases h)

private local instance : DecidableEq SingleLabel := fun a b => by
  cases a <;> cases b
  case normal.normal q q' => exact decidable_of_iff' (q = q') (by simp)
  case go.go k action next l action' next' =>
    by_cases h : k = l
    · subst l
      exact decidable_of_iff' (action = action' ∧ next = next') (by simp)
    · exact .isFalse (by intro eq; cases eq; exact h rfl)
  case ret.ret q q' => exact decidable_of_iff' (q = q') (by simp)
  all_goals exact .isFalse (by intro h; cases h)

private def singleStmtEq (a b : SingleStmt) : Decidable (a = b) :=
  match a with
  | .move d next => by
    cases b
    case move d' rest =>
      letI := singleStmtEq next rest
      exact decidable_of_iff' (d = d' ∧ next = rest) (by simp)
    all_goals exact .isFalse (by intro eq; cases eq)
  | .write f next => by
    cases b
    case write g rest =>
      letI := singleStmtEq next rest
      exact decidable_of_iff' (f = g ∧ next = rest) (by simp)
    all_goals exact .isFalse (by intro eq; cases eq)
  | .load f next => by
    cases b
    case load g rest =>
      letI := singleStmtEq next rest
      exact decidable_of_iff' (f = g ∧ next = rest) (by simp)
    all_goals exact .isFalse (by intro eq; cases eq)
  | .branch p yes no => by
    cases b
    case branch p' yes' no' =>
      letI := singleStmtEq yes yes'
      letI := singleStmtEq no no'
      exact decidable_of_iff' (p = p' ∧ yes = yes' ∧ no = no') (by simp)
    all_goals exact .isFalse (by intro eq; cases eq)
  | .goto f => by
    cases b
    case goto g => exact decidable_of_iff' (f = g) (by simp)
    all_goals exact .isFalse (by intro eq; cases eq)
  | .halt => by
    cases b
    case halt => exact .isTrue rfl
    all_goals exact .isFalse (by intro eq; cases eq)
termination_by structural a

private local instance : DecidableEq SingleStmt := singleStmtEq

instance : DecidableEq NativeLabel := by
  change DecidableEq (Option SingleStmt × Store)
  infer_instance

private abbrev Table (Q : Type) := BiTagTM0Ring.Source Alphabet Q

variable {Q : Type}

private def successors (M : Table Q) (q : Q) : List Q :=
  (List.finRange 1250).filterMap fun a => (M q (alphabetIndex.symm a)).map Prod.fst

private theorem mem_successors (M : Table Q) (q next : Q) :
    next ∈ successors M q ↔ ∃ a op, M q a = some (next, op) := by
  simp only [successors, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, h⟩
    cases instruction : M q (alphabetIndex.symm i) with
    | none => simp [instruction] at h
    | some pair =>
      obtain ⟨target, op⟩ := pair
      have eq : target = next := by simpa only [instruction, Option.map_some, Option.some.injEq] using h
      exact ⟨alphabetIndex.symm i, op, by simpa only [eq] using instruction⟩
  · rintro ⟨a, op, h⟩
    exact ⟨alphabetIndex a, by simp [Equiv.symm_apply_apply, h]⟩

-- This witness bounds termination. The executable search only reads the
-- start label, the queue, and the native table on the 1250 symbols.
private def Bounded (M : Table Q) (start : Q) : Prop :=
  ∃ bound : Finset Q, start ∈ bound ∧
    ∀ {q a next op}, q ∈ bound → M q a = some (next, op) → next ∈ bound

private structure Frontier (M : Table Q) (start : Q) (bound : Finset Q)
    (visited pending : List Q) : Prop where
  bounded : ∀ q ∈ visited ++ pending, q ∈ bound
  starts : start ∈ visited ++ pending
  visitedEdges : ∀ {q a next op}, q ∈ visited → M q a = some (next, op) →
    next ∈ visited ++ pending

private theorem Frontier.skip {M : Table Q} {start q : Q} {bound : Finset Q}
    {visited pending : List Q} (valid : Frontier M start bound visited (q :: pending))
    (seen : q ∈ visited) : Frontier M start bound visited pending := by
  have transfer {a : Q} (h : a ∈ visited ++ q :: pending) : a ∈ visited ++ pending := by
    simp only [List.mem_append, List.mem_cons] at h ⊢
    rcases h with already | rfl | still
    · exact Or.inl already
    · exact Or.inl seen
    · exact Or.inr still
  refine ⟨?_, transfer valid.starts, fun hq ht => transfer (valid.visitedEdges hq ht)⟩
  intro a ha
  rcases List.mem_append.mp ha with inVisited | inPending
  · exact valid.bounded a (List.mem_append_left _ inVisited)
  · exact valid.bounded a (List.mem_append_right _ (List.mem_cons_of_mem _ inPending))

private theorem Frontier.visit {M : Table Q} {start q : Q} {bound : Finset Q}
    {visited pending : List Q} (valid : Frontier M start bound visited (q :: pending))
    (boundEdges : ∀ {p a next op}, p ∈ bound → M p a = some (next, op) → next ∈ bound) :
    Frontier M start bound (q :: visited) (pending ++ successors M q) := by
  have transfer {a : Q} (h : a ∈ visited ++ q :: pending) :
      a ∈ (q :: visited) ++ (pending ++ successors M q) := by
    simp only [List.mem_append, List.mem_cons] at h ⊢
    rcases h with visitedAlready | same | pendingAlready
    · exact Or.inl (Or.inr visitedAlready)
    · exact Or.inl (Or.inl same)
    · exact Or.inr (Or.inl pendingAlready)
  have qBound : q ∈ bound := valid.bounded q (List.mem_append_right _ (List.mem_cons.2 (Or.inl rfl)))
  refine ⟨?_, transfer valid.starts, ?_⟩
  · intro a h
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with (rfl | seen) | waiting | next
    · exact qBound
    · exact valid.bounded a (List.mem_append_left _ seen)
    · exact valid.bounded a (List.mem_append_right _ (List.mem_cons_of_mem _ waiting))
    · obtain ⟨symbol, op, instruction⟩ := (mem_successors M q a).mp next
      exact boundEdges qBound instruction
  · intro p a next op hp instruction
    rcases List.mem_cons.mp hp with same | seen
    · subst p
      exact List.mem_append_right _ (List.mem_append_right _
        ((mem_successors M q next).mpr ⟨a, op, instruction⟩))
    · exact transfer (valid.visitedEdges seen instruction)

private def discover [DecidableEq Q] (M : Table Q) (start : Q) (finite : Bounded M start)
    (visited pending : List Q) (valid : Frontier M start finite.choose visited pending) :
    LabelList M start :=
  match pending with
  | [] =>
    ⟨visited, by simpa using valid.starts, fun hq h => by simpa using valid.visitedEdges hq h⟩
  | q :: rest =>
    if seen : q ∈ visited then
      discover M start finite visited rest (Frontier.skip valid seen)
    else
      discover M start finite (q :: visited) (rest ++ successors M q)
        (Frontier.visit valid finite.choose_spec.2)
termination_by (finite.choose.card - visited.toFinset.card, pending.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp only [List.length_cons, Nat.lt_succ_self])
  · apply Prod.Lex.left
    have within : (q :: visited).toFinset ⊆ finite.choose := by
      intro a h
      apply valid.bounded a
      rcases List.mem_cons.mp (List.mem_toFinset.mp h) with same | already
      · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl same))
      · exact List.mem_append_left _ already
    have cap := Finset.card_le_card within
    have fresh : q ∉ visited.toFinset := by simpa using seen
    rw [List.toFinset_cons, Finset.card_insert_of_notMem fresh] at cap ⊢
    omega

private def nativeStart (u : ToPartrec.Code) : NativeLabel :=
  (some (BiTagUniversalSource.singleProgram (.normal (trNormal u .halt))), none)

private theorem native_bounded (u : ToPartrec.Code) :
    Bounded (BiTagUniversalSource.sourceMachine u) (nativeStart u) := by
  letI : Inhabited Λ' := ⟨trNormal u .halt⟩
  refine ⟨BiTagUniversalSource.support u, ?_⟩
  have support := TM1to0.tr_supports BiTagUniversalSource.singleProgram
    (TM2to1.tr_supports BiTagUniversalSource.stackProgram (PartrecToTM2.tr_supports u Cont'.halt))
  exact ⟨support.1, fun hq transition => support.2 transition hq⟩

/-- Discover a closed list by reading the actual native table with all
possible letters. Each discovered label is expanded once. -/
def closedLabels (u : ToPartrec.Code) :
    LabelList (BiTagUniversalSource.sourceMachine u) (nativeStart u) :=
  discover _ _ (native_bounded u) [] [nativeStart u] (by
    refine ⟨?_, by simp, ?_⟩
    · intro q h
      have same : q = nativeStart u := by simpa using h
      subst q
      exact (native_bounded u).choose_spec.1
    · simp)

private def decodeAlphabet : PointedMap (Fin 1250) Alphabet :=
  ⟨alphabetIndex.symm, by
    change alphabetIndex.symm 0 = default
    rw [← BiTagUniversalNumbering.alphabet_blank, Equiv.symm_apply_apply]⟩

/-- Decode the inclusive right tape, preserving trailing blank equivalence. -/
def decodeRight (tape : ListBlank (Fin 1250)) : ListBlank Alphabet :=
  tape.map decodeAlphabet

theorem decode_right_list (letters : List (Fin 1250)) :
    decodeRight (ListBlank.mk letters) = ListBlank.mk (letters.map alphabetIndex.symm) :=
  rfl

private def decodeTape (T : _root_.Turing.Tape (Fin 1250)) : _root_.Turing.Tape Alphabet :=
  T.map decodeAlphabet

private theorem decode_tape_right (T : _root_.Turing.Tape (Fin 1250)) :
    (decodeTape T).right₀ = T.right₀.map decodeAlphabet := by
  simp only [decodeTape, _root_.Turing.Tape.map, _root_.Turing.Tape.right₀, ListBlank.map_cons]

private theorem decode_tape_initial (input : List Alphabet) :
    decodeTape (_root_.Turing.Tape.mk₁ (input.map alphabetIndex)) = _root_.Turing.Tape.mk₁ input := by
  have same : decodeAlphabet ∘ alphabetIndex = id := by
    funext a
    exact alphabetIndex.symm_apply_apply a
  change (_root_.Turing.Tape.mk₁ (input.map alphabetIndex)).map decodeAlphabet = _
  simp only [_root_.Turing.Tape.map_mk₁, List.map_map, same, List.map_id]

private def decodeOp : TM0.Stmt (Fin 1250) → TM0.Stmt Alphabet
  | .move d => .move d
  | .write a => .write (decodeAlphabet a)

private def perform {Γ : Type*} [Inhabited Γ] (T : _root_.Turing.Tape Γ) :
    TM0.Stmt Γ → _root_.Turing.Tape Γ
  | .move d => T.move d
  | .write a => T.write a

private theorem decode_perform (T : _root_.Turing.Tape (Fin 1250)) (op : TM0.Stmt (Fin 1250)) :
    decodeTape (perform T op) = perform (decodeTape T) (decodeOp op) := by
  cases op with
  | write a => exact _root_.Turing.Tape.map_write decodeAlphabet a T
  | move dir => exact _root_.Turing.Tape.map_move decodeAlphabet T dir

private def decodeConfig {M : Table Q} {start : Q} (labels : LabelList M start)
    (c : TM0.Cfg (Fin 1250) (Fin labels.states.length)) : TM0.Cfg Alphabet Q :=
  ⟨labels.states[c.q.val], decodeTape c.Tape⟩

private theorem decode_step [Inhabited Q] [DecidableEq Q] {M : Table Q} {start : Q}
    (labels : LabelList M start) [Inhabited (Fin labels.states.length)]
    (c : TM0.Cfg (Fin 1250) (Fin labels.states.length)) :
    (TM0.step labels.numberedMachine c).map (decodeConfig labels) =
      TM0.step M (decodeConfig labels c) := by
  rcases c with ⟨q, T⟩
  have row := labels.step_exactly q (alphabetIndex.symm T.head)
  rw [Equiv.apply_symm_apply] at row
  have back (s : TM0.Stmt Alphabet) :
      decodeOp (match s with
        | .move d => .move d
        | .write a => .write (alphabetIndex a)) = s := by
    cases s with
    | move d => rfl
    | write a => exact congrArg TM0.Stmt.write (alphabetIndex.symm_apply_apply a)
  change (labels.numberedMachine q T.head).map (fun (j, op) => (labels.states[j.val], op)) =
    (M labels.states[q.val] (decodeAlphabet T.head)).map (fun (next, op) => (next,
      match op with | .move d => .move d | .write a => .write (alphabetIndex a))) at row
  have plain : (labels.numberedMachine q T.head).map
      (fun p => (labels.states[p.1.val], decodeOp p.2)) =
        M labels.states[q.val] (decodeAlphabet T.head) := by
    cases instruction : M labels.states[q.val] (decodeAlphabet T.head) with
    | none =>
      cases numbered : labels.numberedMachine q T.head with
      | none => rfl
      | some pair => simp [instruction, numbered] at row
    | some pair =>
      obtain ⟨target, op⟩ := pair
      cases numbered : labels.numberedMachine q T.head with
      | none => simp [instruction, numbered] at row
      | some pair =>
        obtain ⟨index, numberedOp⟩ := pair
        simp only [numbered, instruction, Option.map_some, Option.some.injEq, Prod.mk.injEq] at row
        simp only [Option.map_some, row.1, row.2, back]
  let finish (p : Q × TM0.Stmt Alphabet) : TM0.Cfg Alphabet Q :=
    ⟨p.1, perform (decodeTape T) p.2⟩
  have full := congrArg (Option.map finish) plain
  change ((labels.numberedMachine q T.head).map (fun p => TM0.Cfg.mk p.1 (perform T p.2))).map
      (decodeConfig labels) =
    (M labels.states[q.val] (decodeAlphabet T.head)).map
      (fun p => TM0.Cfg.mk p.1 (perform (decodeTape T) p.2))
  simpa only [finish, decodeConfig, Option.map_map, Function.comp_def, decode_perform] using full

private theorem decode_respects [Inhabited Q] [DecidableEq Q] {M : Table Q} {start : Q}
    (labels : LabelList M start) [Inhabited (Fin labels.states.length)] :
    StateTransition.Respects (TM0.step labels.numberedMachine) (TM0.step M)
      (fun a b => decodeConfig labels a = b) := by
  apply StateTransition.fun_respects.mpr
  intro a
  have row := decode_step labels a
  cases move : TM0.step labels.numberedMachine a with
  | none =>
    simp only [move, StateTransition.FRespects, Option.map_none] at row ⊢
    exact row.symm
  | some next =>
    simp only [move, StateTransition.FRespects, Option.map_some] at row ⊢
    apply Relation.TransGen.single
    change TM0.step M (decodeConfig labels a) = some (decodeConfig labels next)
    exact row.symm

/-- Reading the same native labels and the same alphabet yields the
complete original right-hand tape, with the same domain of termination. -/
theorem numbered_evaluation (u : ToPartrec.Code) (e : Nat) :
    let labels := closedLabels u
    letI : Inhabited (Fin labels.states.length) := ⟨labels.numberedStart⟩
    (TM0.eval labels.numberedMachine (BiTagUniversalNumbering.numberedInput e)).map decodeRight =
      BiTagUniversalSource.evaluate u e := by
  letI : Inhabited Λ' := ⟨trNormal u .halt⟩
  let labels := closedLabels u
  letI : Inhabited (Fin labels.states.length) := ⟨labels.numberedStart⟩
  let input := BiTagUniversalSource.inputTape e
  have initial : decodeConfig labels
      (TM0.init (Λ := Fin labels.states.length) (input.map alphabetIndex)) =
      TM0.init (Λ := NativeLabel) input := by
    have start : labels.states.get labels.numberedStart = nativeStart u :=
      labels.starts_exactly
    exact (congrArg (fun q : NativeLabel =>
      TM0.Cfg.mk q (decodeTape (_root_.Turing.Tape.mk₁ (input.map alphabetIndex)))) start).trans
        (congrArg (TM0.Cfg.mk (nativeStart u)) (decode_tape_initial input))
  have eval := StateTransition.tr_eval' _ _ _ (decode_respects labels)
    (TM0.init (input.map alphabetIndex))
  rw [initial] at eval
  let numbered := StateTransition.eval (TM0.step labels.numberedMachine)
    (TM0.init (input.map alphabetIndex))
  let native := StateTransition.eval (TM0.step (BiTagUniversalSource.sourceMachine u)) (TM0.init input)
  have related : native = numbered.map (decodeConfig labels) := eval
  change (numbered.map (fun c => c.Tape.right₀)).map decodeRight = native.map (fun c => c.Tape.right₀)
  rw [related, Part.map_map, Part.map_map]
  have reads : decodeRight ∘ (fun c : TM0.Cfg (Fin 1250) (Fin labels.states.length) => c.Tape.right₀) =
      (fun c : TM0.Cfg Alphabet NativeLabel => c.Tape.right₀) ∘ decodeConfig labels := by
    funext c
    exact (decode_tape_right c.Tape).symm
  rw [reads]

end D5.S0.Computability.WordNetwork.BiTagUniversalClosure
