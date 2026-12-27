/- GID: D5/S0/Computability/WordNetwork/BiTagUniversalReduction
   generality: G
   mirror-B: none(waiver:unbounded-symbolic-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.TuringMachine.ToPartrec]
   utility: none
   digest: One fixed effective bi-tag source preserves the exact output of the numerical universal interpreter. -/

import D5.S0.Computability.WordNetwork.BiTagConcreteEvaln
import D5.S0.Computability.WordNetwork.BiTagSourceAdapter
import D5.S0.Computability.WordNetwork.BiTagUniversalClosure

namespace D5.S0.Computability.WordNetwork.BiTagUniversalReduction

open Turing PartrecToTM2
open BiTagUniversalSource (PartrecCode query)
open BiTagUniversalNumbering (alphabetIndex numberedInput readNumbered)
open BiTagUniversalClosure (closedLabels decodeRight)
open BiTagTM0Ring (TapeLists)

private def interpreter := BiTagConcreteEvaln.concreteInterpreter
private def labels := closedLabels interpreter
private abbrev alphabetSize := BiTagTM0Ring.letters 1250
private abbrev controlSize := BiTagTM0Ring.controls 1250 labels.states.length

/-- The finite production table is independent of the program and value
supplied on the input tape. -/
def productions : BiTagClockwise.Table alphabetSize controlSize :=
  labels.clockwiseTable

/-- Alphabet size of the fixed source table. -/
abbrev sourceLetters : Nat := alphabetSize

/-- The finite state indices of the native interpreter. -/
abbrev sourceNativeStates : Nat := labels.states.length

/-- Number of working-state slots before the two reserved tag offsets. -/
abbrev sourceControl : Nat := controlSize

private def initial (p : PartrecCode) (x : Nat) : BiTagClockwise.Config alphabetSize controlSize :=
  labels.loadQuery (query p x)

/-- Translate only the submitted syntax and argument. The initial tape
contains the encoded query and the fixed table. -/
def translate (p : PartrecCode) (x : Nat) : BiTagInput.Input alphabetSize (controlSize + 2) :=
  BiTagClockwise.encode productions (initial p x)

/-- Consume the original source transition and recover the actual halting
ring as an inclusive native tape. -/
def execute (fuel : Nat) (p : PartrecCode) (x : Nat) : Option (TapeLists (Fin 1250)) :=
  ((BiTagClockwise.runSource BiTagSource.sourceStep fuel (translate p x)).bind
    BiTagClockwise.decodeHalt).bind BiTagTM0Ring.decodeClockwise

private theorem native_run_iff (p : PartrecCode) (x : Nat) (right : ListBlank (Fin 1250)) :
    letI : Inhabited (Fin labels.states.length) := ⟨labels.numberedStart⟩
    right ∈ TM0.eval labels.numberedMachine (numberedInput (query p x)) ↔
      ∃ fuel tape, execute fuel p x = some tape ∧ right = ListBlank.mk (tape.head :: tape.right) := by
  letI : Inhabited (Fin labels.states.length) := ⟨labels.numberedStart⟩
  have blank : alphabetIndex (default : BiTagUniversalSource.Alphabet) = (default : Fin 1250) :=
    BiTagUniversalNumbering.alphabet_blank
  have tableDefault : productions = BiTagTM0Ring.table default labels.numberedMachine := by
    simp only [productions, BiTagUniversalNumbering.LabelList.clockwiseTable, blank]
  have loadDefault : initial p x =
      BiTagTM0Ring.load default default (numberedInput (query p x)) := by
    change BiTagTM0Ring.load (alphabetIndex default) labels.numberedStart (numberedInput (query p x)) =
      BiTagTM0Ring.load (default : Fin 1250) labels.numberedStart (numberedInput (query p x))
    rw [blank]
  rw [show execute = fun fuel p x =>
      ((BiTagClockwise.runSource BiTagSource.sourceStep fuel (translate p x)).bind
        BiTagClockwise.decodeHalt).bind BiTagTM0Ring.decodeClockwise by rfl]
  simp only [translate, tableDefault, loadDefault]
  exact BiTagTM0Ring.source_eval_iff labels.numberedMachine (numberedInput (query p x)) right
    (BiTagSourceAdapter.source_rules (BiTagTM0Ring.table default labels.numberedMachine))

private theorem decode_terminal (tape : TapeLists (Fin 1250)) (value : Nat)
    (track : BiTagUniversalSource.mainTrack (decodeRight (ListBlank.mk (tape.head :: tape.right))) =
      ListBlank.mk ((trList [value]).map some).reverse) :
    readNumbered tape = some value := by
  rw [BiTagUniversalClosure.decode_right_list] at track
  exact BiTagUniversalSource.decode_output track

-- Connect this particular executable interpreter to the public stack and
-- tape compilers. Both the value and the domain of the partial output matter.
private theorem interpreter_observation (p : PartrecCode) (x : Nat) :
    (BiTagUniversalSource.evaluate interpreter (query p x)).map BiTagUniversalSource.mainTrack =
      (fun y => ListBlank.mk ((trList [y]).map some).reverse) <$> p.eval x := by
  letI : Inhabited Λ' := ⟨trNormal interpreter Cont'.halt⟩
  let e := query p x
  let stack := BiTagUniversalSource.stackProgram
  let single := BiTagUniversalSource.singleProgram
  let input := BiTagUniversalSource.inputTape e
  let S := TM2.eval stack K'.main (trList [e])
  let N := BiTagUniversalSource.evaluate interpreter e
  let output := fun y : Nat => ListBlank.mk ((trList [y]).map some).reverse
  have queryValue : (Nat.Partrec.Code.ofNatCode e).eval 0 = p.eval x := by
    dsimp only [e]
    rw [← Nat.Partrec.Code.ofNatCode_eq]
    simp [query, Nat.Partrec.Code.eval]
    change (Part.some x).bind p.eval = p.eval x
    exact Part.bind_some x p.eval
  have codeValue : interpreter.eval [e] = List.singleton <$> p.eval x :=
    (BiTagConcreteEvaln.concrete_interpreter_correct e).trans
      (congrArg (fun value : Part Nat => List.singleton <$> value) queryValue)
  have stackValue : S = (fun y => trList [y]) <$> p.eval x := by
    have start : TM2.init K'.main (trList [e]) = PartrecToTM2.init interpreter [e] := by
      simp only [TM2.init, PartrecToTM2.init]
      congr 1 with k : 1
      cases k <;> rfl
    change (StateTransition.eval (TM2.step stack)
      (TM2.init K'.main (trList [e]))).map (fun c => c.stk K'.main) = _
    rw [start]
    have compiled := PartrecToTM2.tr_eval interpreter [e]
    change StateTransition.eval (TM2.step stack) (PartrecToTM2.init interpreter [e]) = _
      at compiled
    rw [compiled, codeValue]
    simp only [Part.map_eq_map, Part.map_map] <;> rfl
  have nativeSingle : N = TM1.eval single input :=
    TM1to0.tr_eval single input
  have domains : N.Dom ↔ S.Dom := by
    rw [nativeSingle]
    exact TM2to1.tr_eval_dom stack K'.main (trList [e])
  have stackMember (y : Nat) (h : y ∈ p.eval x) : trList [y] ∈ S := by
    rw [stackValue, Part.map_eq_map, Part.mem_map_iff]
    exact ⟨y, h, rfl⟩
  have trackValue (tape : ListBlank BiTagUniversalSource.Alphabet) (y : Nat)
      (native : tape ∈ N) (answer : y ∈ p.eval x) :
      BiTagUniversalSource.mainTrack tape = output y := by
    have singleRun : tape ∈ TM1.eval single input := by
      rw [← nativeSingle]
      exact native
    obtain ⟨_, rails, tapeEq, tracks, result⟩ :=
      TM2to1.tr_eval stack K'.main (trList [e]) singleRun (stackMember y answer)
    have mainEq : BiTagUniversalSource.mainTrack (TM2to1.addBottom rails) =
        rails.map (Turing.proj K'.main) := by
      apply ListBlank.ext
      intro i
      rw [BiTagUniversalSource.mainTrack, ListBlank.nth_map, ListBlank.nth_map]
      change ((TM2to1.addBottom rails).nth i).2 K'.main = rails.nth i K'.main
      rw [TM2to1.addBottom_nth_snd]
    rw [← tapeEq, mainEq, tracks K'.main, result] <;> rfl
  change N.map BiTagUniversalSource.mainTrack = output <$> p.eval x
  apply Part.ext
  intro observed
  simp only [Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨tape, native, rfl⟩
    have domain := domains.mp (Part.dom_iff_mem.mpr ⟨tape, native⟩)
    obtain ⟨stackResult, evaluated⟩ := Part.dom_iff_mem.mp domain
    rw [stackValue, Part.map_eq_map, Part.mem_map_iff] at evaluated
    obtain ⟨y, answer, _⟩ := evaluated
    exact ⟨y, answer, (trackValue tape y native answer).symm⟩
  · rintro ⟨y, answer, rfl⟩
    have domain := domains.mpr (Part.dom_iff_mem.mpr ⟨trList [y], stackMember y answer⟩)
    exact ⟨N.get domain, Part.get_mem domain, trackValue _ y (Part.get_mem domain) answer⟩

private theorem exact_eval (p : PartrecCode) (x : Nat) :
    letI : Inhabited (Fin labels.states.length) := ⟨labels.numberedStart⟩
    ((TM0.eval labels.numberedMachine (numberedInput (query p x))).map decodeRight).map
        BiTagUniversalSource.mainTrack =
      (fun y => ListBlank.mk ((trList [y]).map some).reverse) <$> p.eval x := by
  letI : Inhabited (Fin labels.states.length) := ⟨labels.numberedStart⟩
  have native : (TM0.eval labels.numberedMachine (numberedInput (query p x))).map decodeRight =
      BiTagUniversalSource.evaluate interpreter (query p x) :=
    BiTagUniversalClosure.numbered_evaluation interpreter (query p x)
  exact (congrArg (fun t : Part (ListBlank BiTagUniversalSource.Alphabet) =>
    t.map BiTagUniversalSource.mainTrack) native).trans
      (interpreter_observation p x)

/-- Every translation satisfies the chosen source loader's domain. It
has a nonempty word and an initial right tape that decodes to that word. -/
theorem translate_admitted (p : PartrecCode) (x : Nat) :
    2 ≤ controlSize + 2 ∧ (translate p x).afterTag ≠ [] ∧
    BiTagSource.loadInitial (translate p x) = some (BiTagInput.load (translate p x)) ∧
    BiTagSource.decodeRight alphabetSize (controlSize + 2) (BiTagInput.load (translate p x)).tape.right =
      some ([], (initial p x).state, (initial p x).ring) :=
  BiTagSourceAdapter.admitted_input productions (initial p x)

/-- Partial evaluation and actual terminating bi-tag runs have exactly
the same values. The value is decoded solely from the resulting tape. -/
theorem source_value_iff (p : PartrecCode) (x value : Nat) :
    value ∈ p.eval x ↔ ∃ fuel tape, execute fuel p x = some tape ∧ readNumbered tape = some value := by
  letI : Inhabited (Fin labels.states.length) := ⟨labels.numberedStart⟩
  let E := TM0.eval labels.numberedMachine (numberedInput (query p x))
  let track := fun y => ListBlank.mk ((trList [y]).map some).reverse
  have observation : (E.map decodeRight).map BiTagUniversalSource.mainTrack =
      (p.eval x).map track := exact_eval p x
  constructor
  · intro result
    have fromNative : track value ∈ (E.map decodeRight).map BiTagUniversalSource.mainTrack := by
      rw [observation, Part.mem_map_iff track]
      exact ⟨value, result, rfl⟩
    obtain ⟨decoded, hDecoded, hTrack⟩ :=
      (Part.mem_map_iff BiTagUniversalSource.mainTrack).mp fromNative
    obtain ⟨right, hRight, rfl⟩ := (Part.mem_map_iff decodeRight).mp hDecoded
    obtain ⟨fuel, tape, run, equal⟩ := (native_run_iff p x right).mp hRight
    rw [equal] at hTrack
    exact ⟨fuel, tape, run, decode_terminal tape value hTrack⟩
  · rintro ⟨fuel, tape, run, read⟩
    let right := ListBlank.mk (tape.head :: tape.right)
    have hRight : right ∈ E := (native_run_iff p x right).mpr ⟨fuel, tape, run, rfl⟩
    have fromNative : BiTagUniversalSource.mainTrack (decodeRight right) ∈
        (E.map decodeRight).map BiTagUniversalSource.mainTrack :=
      (Part.mem_map_iff BiTagUniversalSource.mainTrack).mpr
        ⟨decodeRight right, (Part.mem_map_iff decodeRight).mpr ⟨right, hRight, rfl⟩, rfl⟩
    rw [observation, Part.mem_map_iff track] at fromNative
    obtain ⟨answer, result, hTrack⟩ := fromNative
    have actual := decode_terminal tape answer hTrack.symm
    have same : answer = value := Option.some.inj (actual.symm.trans read)
    simpa only [same] using result

/-- A terminating source observation always has a numerical result,
and a diverging query has no such source observation. -/
theorem source_terminates_iff (p : PartrecCode) (x : Nat) :
    (p.eval x).Dom ↔ ∃ fuel tape, execute fuel p x = some tape := by
  letI : Inhabited (Fin labels.states.length) := ⟨labels.numberedStart⟩
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨value, evaluated⟩
    obtain ⟨fuel, tape, run, _⟩ := (source_value_iff p x value).mp evaluated
    exact ⟨fuel, tape, run⟩
  · rintro ⟨fuel, tape, run⟩
    let right := ListBlank.mk (tape.head :: tape.right)
    have hRight := (native_run_iff p x right).mpr ⟨fuel, tape, run, rfl⟩
    have observed : BiTagUniversalSource.mainTrack (decodeRight right) ∈
        ((TM0.eval labels.numberedMachine (numberedInput (query p x))).map decodeRight).map
          BiTagUniversalSource.mainTrack :=
      (Part.mem_map_iff BiTagUniversalSource.mainTrack).mpr
        ⟨decodeRight right, (Part.mem_map_iff decodeRight).mpr ⟨right, hRight, rfl⟩, rfl⟩
    rw [exact_eval p x, Part.map_eq_map, Part.mem_map_iff] at observed
    obtain ⟨value, result, _⟩ := observed
    exact ⟨value, result⟩

/-- Every raw terminal word from the translated input has a numerical
readout. The existence of a decoded result is not a premise. -/
theorem source_halt_yields_value (p : PartrecCode) (x fuel : Nat)
    (word : BiTagClockwise.TagWord sourceLetters (sourceControl + 2))
    (raw : BiTagClockwise.runSource BiTagSource.sourceStep fuel (translate p x) = some word) :
    ∃ output value, execute fuel p x = some output ∧ readNumbered output = some value := by
  have encoding := BiTagClockwise.run_encode (BiTagSourceAdapter.source_rules productions) fuel
    (initial p x)
  change BiTagClockwise.runSource BiTagSource.sourceStep fuel
    (BiTagClockwise.encode productions (initial p x)) = some word at raw
  rw [encoding.1] at raw
  cases halted : BiTagClockwise.runClockwise productions fuel (initial p x) with
  | none => simp only [halted, Option.map_none, reduceCtorEq] at raw
  | some out =>
    obtain ⟨tape, _, decoded⟩ :=
      BiTagTM0Ring.table_halt_output (alphabetIndex default) labels.numberedMachine _ _ fuel out halted
    have observed : execute fuel p x = some tape := by
      unfold execute translate
      rw [encoding.2, halted, Option.bind_some]
      exact decoded
    let right := ListBlank.mk (tape.head :: tape.right)
    letI : Inhabited (Fin labels.states.length) := ⟨labels.numberedStart⟩
    have hRight := (native_run_iff p x right).mpr ⟨fuel, tape, observed, rfl⟩
    have track : BiTagUniversalSource.mainTrack (decodeRight right) ∈
        ((TM0.eval labels.numberedMachine (numberedInput (query p x))).map decodeRight).map
          BiTagUniversalSource.mainTrack :=
      (Part.mem_map_iff BiTagUniversalSource.mainTrack).mpr
        ⟨decodeRight right, (Part.mem_map_iff decodeRight).mpr ⟨right, hRight, rfl⟩, rfl⟩
    rw [exact_eval p x, Part.map_eq_map, Part.mem_map_iff] at track
    obtain ⟨value, _, projected⟩ := track
    exact ⟨tape, value, observed, decode_terminal tape value projected.symm⟩

private theorem count_native_instructions {g k : Nat} {blank : Fin g}
    {M : BiTagTM0Ring.Source (Fin g) (Fin k)} {q : Fin k} {start out : TapeLists (Fin g)}
    (run : BiTagTM0Ring.Halts blank M q start out) :
    ∃ moves, BiTagTM0Ring.NativeHalt blank M moves q start out := by
  induction run with
  | here stopped => exact ⟨0, stopped, rfl⟩
  | next step _ rest =>
    obtain ⟨moves, trace⟩ := rest
    exact ⟨moves + 1, _, _, step, trace⟩

/-- A native run counted in moves and writes yields a bi-tag fuel bound
for the actual source interpreter, including the final tag observation. -/
theorem source_budget (p : PartrecCode) (x steps : Nat)
    (out : TapeLists (Fin 1250))
    (run : BiTagTM0Ring.NativeHalt (alphabetIndex default) labels.numberedMachine steps
      labels.numberedStart (TapeLists.load (alphabetIndex default) (numberedInput (query p x))) out) :
    let cells := (TapeLists.load (alphabetIndex default) (numberedInput (query p x))).cells
    let turns := steps * (2 * (cells + steps + 2) + 1) + 1
    ∃ fuel, fuel ≤ turns * (cells + turns + 4) + 1 ∧ execute fuel p x = some out := by
  obtain ⟨fuel, final, bound, clock, decoded⟩ :=
    BiTagTM0Ring.table_halt_budget _ _ steps _ _ out run
  refine ⟨fuel, bound, ?_⟩
  unfold execute translate
  rw [(BiTagClockwise.run_encode (BiTagSourceAdapter.source_rules productions) fuel
    (initial p x)).2]
  change (BiTagClockwise.runClockwise productions fuel (initial p x)).bind
    BiTagTM0Ring.decodeClockwise = some out
  change BiTagClockwise.runClockwise productions fuel (initial p x) = some final at clock
  rw [clock]
  exact decoded

/-- The complete source reduction gives a bounded replay for each value
returned by the pinned partial interpreter. The budget is expressed in
the explicit starting tape and the number of native instructions. -/
theorem source_value_within_budget (p : PartrecCode) (x value : Nat)
    (computed : value ∈ p.eval x) :
    let cells := (TapeLists.load (alphabetIndex default) (numberedInput (query p x))).cells
    ∃ steps fuel tape,
      BiTagTM0Ring.NativeHalt (alphabetIndex default) labels.numberedMachine steps
        labels.numberedStart (TapeLists.load (alphabetIndex default) (numberedInput (query p x))) tape ∧
      (let turns := steps * (2 * (cells + steps + 2) + 1) + 1
       fuel ≤ turns * (cells + turns + 4) + 1) ∧
      execute fuel p x = some tape ∧ readNumbered tape = some value := by
  obtain ⟨fuel, tape, observed, valueRead⟩ := (source_value_iff p x value).mp computed
  have clock := observed
  unfold execute translate at clock
  rw [(BiTagClockwise.run_encode (BiTagSourceAdapter.source_rules productions) fuel
    (initial p x)).2] at clock
  change (BiTagClockwise.runClockwise productions fuel (initial p x)).bind
    BiTagTM0Ring.decodeClockwise = some tape at clock
  cases ran : BiTagClockwise.runClockwise productions fuel (initial p x) with
  | none => simp only [ran, Option.bind_none, reduceCtorEq] at clock
  | some out =>
    rw [ran, Option.bind_some] at clock
    have stops :=
      (BiTagTM0Ring.table_halts_iff (alphabetIndex default) labels.numberedMachine labels.numberedStart
        (TapeLists.load (alphabetIndex default) (numberedInput (query p x))) tape).mp
        ⟨fuel, out, ran, clock⟩
    obtain ⟨steps, run⟩ := count_native_instructions stops
    obtain ⟨fuel', bound, evaluated⟩ := source_budget p x steps tape run
    exact ⟨steps, fuel', tape, run, bound, evaluated, valueRead⟩

-- Closed numerical examples share the exact same source production table.
example :
    ∃ fuel tape, execute fuel Nat.Partrec.Code.zero 0 = some tape ∧
      readNumbered tape = some 0 := by
  apply (source_value_iff .zero 0 0).mp
  change (0 : Nat) ∈ Part.some 0
  exact Part.mem_some 0

example :
    ∃ fuel tape, execute fuel Nat.Partrec.Code.succ 0 = some tape ∧
      readNumbered tape = some 1 := by
  exact (source_value_iff .succ 0 1).mp (by
    change (1 : Nat) ∈ Part.some 1
    exact Part.mem_some 1)

-- Minimizing the successor function at offset zero has no successful test.
-- The same fixed source table used above therefore never yields an output.
example (fuel : Nat) : execute fuel (.rfind' .succ) 0 = none := by
  have diverges : ¬ (Nat.Partrec.Code.eval (.rfind' .succ) 0).Dom := by
    rw [Part.dom_iff_mem]
    rintro ⟨value, ran⟩
    let test (n : Nat) : Part Bool :=
      (Part.some (Nat.pair (0 : Nat).unpair.1 (n + (0 : Nat).unpair.2)).succ).map
        (fun m => decide (m = 0))
    have search : value ∈ (Nat.rfind test).map (· + (0 : Nat).unpair.2) := ran
    obtain ⟨n, found, _⟩ := (Part.mem_map_iff _).mp search
    have yes : true ∈ test n := Nat.rfind_spec found
    have alwaysFalse : test n = Part.some false := by
      simp [test]
    rw [alwaysFalse] at yes
    exact Bool.noConfusion (Part.mem_some_iff.mp yes)
  cases observed : execute fuel (.rfind' .succ) 0 with
  | none => rfl
  | some tape =>
    exact False.elim (diverges
      ((source_terminates_iff (.rfind' .succ) 0).mpr ⟨fuel, tape, observed⟩))

end D5.S0.Computability.WordNetwork.BiTagUniversalReduction
