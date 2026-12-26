/- GID: D5/S0/Computability/WordNetwork/BiTagUniversalSource
   generality: G
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagUniversalSource
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.TuringMachine.ToPartrec]
   utility: none
   digest: A fixed universal code has a finite-support single-tape realization preserving its complete output track. -/

import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec

namespace D5.S0.Computability.WordNetwork.BiTagUniversalSource

open Turing PartrecToTM2

abbrev PartrecCode := Nat.Partrec.Code
abbrev Track := fun _ : K' => Γ'
abbrev Store := Option Γ'
abbrev Alphabet := TM2to1.Γ' K' Track
abbrev SingleLabel := TM2to1.Λ' K' Track Λ' Store

/-- The query fixes both the submitted program and its argument using syntax
only. Its numerical code is the input to a single fixed interpreter. -/
def query (program : PartrecCode) (argument : Nat) : Nat :=
  Encodable.encode (Nat.Partrec.Code.comp program (Nat.Partrec.Code.const argument))

def Universal (u : ToPartrec.Code) : Prop :=
  ∀ e, u.eval [e] = List.singleton <$> (Nat.Partrec.Code.ofNatCode e).eval 0

private theorem exact_query (program : PartrecCode) (argument : Nat) :
    (Nat.Partrec.Code.ofNatCode (query program argument)).eval 0 = program.eval argument := by
  rw [← Nat.Partrec.Code.ofNatCode_eq]
  simp [query, Nat.Partrec.Code.eval]
  change (Part.some argument).bind program.eval = program.eval argument
  exact Part.bind_some argument program.eval

private theorem fixed_code : ∃ u : ToPartrec.Code, Universal u := by
  have evaluator : Partrec (fun e => (Nat.Partrec.Code.ofNatCode e).eval 0) :=
    Nat.Partrec.Code.eval_part.comp
      ((Computable.ofNat PartrecCode).of_eq (fun _ => rfl)) (Computable.const 0)
  obtain ⟨u, eval⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr evaluator)
  refine ⟨u, fun e => ?_⟩
  have singleton : (pure : Nat → List Nat) = List.singleton := funext List.pure_def
  simpa only [List.Vector.head, singleton, Part.map_eq_map] using
    eval (⟨[e], rfl⟩ : List.Vector Nat 1)

def stackProgram : Λ' → TM2.Stmt Track Λ' Store :=
  PartrecToTM2.tr

def singleProgram : SingleLabel → TM1.Stmt Alphabet SingleLabel Store :=
  TM2to1.tr stackProgram

abbrev NativeLabel := TM1to0.Λ' singleProgram

private def stackStart (u : ToPartrec.Code) : Inhabited Λ' :=
  ⟨trNormal u Cont'.halt⟩

/-- The compiler procedures are fixed. The chosen interpreter supplies the
start procedure, and the encoded query is tape input. -/
def sourceMachine (u : ToPartrec.Code) :
    letI := stackStart u
    TM0.Machine Alphabet NativeLabel := by
  letI := stackStart u
  exact TM1to0.tr singleProgram

def inputTape (e : Nat) : List Alphabet :=
  TM2to1.trInit K'.main (trList [e])

def evaluate (u : ToPartrec.Code) (e : Nat) : Part (ListBlank Alphabet) :=
  letI := stackStart u
  TM0.eval (sourceMachine u) (inputTape e)

noncomputable def support (u : ToPartrec.Code) : Finset NativeLabel :=
  letI := stackStart u
  TM1to0.trStmts singleProgram (TM2to1.trSupp stackProgram (codeSupp u Cont'.halt))

private theorem source_support (u : ToPartrec.Code) :
    letI := stackStart u
    TM0.Supports (sourceMachine u) (support u : Set NativeLabel) := by
  letI := stackStart u
  exact TM1to0.tr_supports singleProgram
    (TM2to1.tr_supports stackProgram (PartrecToTM2.tr_supports u Cont'.halt))

def mainCell (a : Alphabet) : Option Γ' := a.2 K'.main

def mainTrack (cells : ListBlank Alphabet) : ListBlank (Option Γ') :=
  cells.map ⟨mainCell, rfl⟩

private theorem mainTrack_bottom (cells : ListBlank (∀ k : K', Option (Track k))) :
    mainTrack (TM2to1.addBottom cells) = cells.map (Turing.proj K'.main) := by
  apply ListBlank.ext
  intro i
  rw [mainTrack, ListBlank.nth_map, ListBlank.nth_map]
  change ((TM2to1.addBottom cells).nth i).2 K'.main = cells.nth i K'.main
  rw [TM2to1.addBottom_nth_snd]

private def stkEval (u : ToPartrec.Code) (e : Nat) : Part (List Γ') :=
  letI := stackStart u
  TM2.eval stackProgram K'.main (trList [e])

private theorem stkEval_spec {u : ToPartrec.Code} (hu : Universal u) (e : Nat) :
    stkEval u e = (fun y => trList [y]) <$> (Nat.Partrec.Code.ofNatCode e).eval 0 := by
  letI := stackStart u
  have initial : TM2.init K'.main (trList [e]) = PartrecToTM2.init u [e] := by
    simp only [TM2.init, PartrecToTM2.init]
    congr 1 with k : 1
    cases k <;> rfl
  change (StateTransition.eval (TM2.step stackProgram)
    (TM2.init K'.main (trList [e]))).map (fun c => c.stk K'.main) = _
  rw [initial]
  have simulation := PartrecToTM2.tr_eval u [e]
  change StateTransition.eval (TM2.step stackProgram) (PartrecToTM2.init u [e]) = _
    at simulation
  rw [simulation, hu e]
  simp only [Part.map_eq_map, Part.map_map] <;> rfl

private theorem eval_eq_single (u : ToPartrec.Code) (e : Nat) :
    letI := stackStart u
    evaluate u e = TM1.eval singleProgram (inputTape e) := by
  letI := stackStart u
  exact TM1to0.tr_eval singleProgram (inputTape e)

private theorem native_observation {u : ToPartrec.Code} (hu : Universal u) (e : Nat) :
    (evaluate u e).map mainTrack =
      (fun y => ListBlank.mk ((trList [y]).map some).reverse) <$>
        (Nat.Partrec.Code.ofNatCode e).eval 0 := by
  letI := stackStart u
  have domains : (evaluate u e).Dom ↔ (stkEval u e).Dom := by
    rw [eval_eq_single]
    exact TM2to1.tr_eval_dom stackProgram K'.main (trList [e])
  have stackOutput := stkEval_spec hu e
  apply Part.ext
  intro observed
  simp only [Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨native, hNative, rfl⟩
    have stackDomain : (stkEval u e).Dom :=
      domains.mp (Part.dom_iff_mem.mpr ⟨native, hNative⟩)
    obtain ⟨stack, hStack⟩ := Part.dom_iff_mem.mp stackDomain
    have stackResult := hStack
    rw [stackOutput, Part.map_eq_map, Part.mem_map_iff] at stackResult
    obtain ⟨y, answer, rfl⟩ := stackResult
    have hSingle : native ∈ TM1.eval singleProgram (inputTape e) := by
      simpa only [eval_eq_single] using hNative
    obtain ⟨_, _, right, rails, main⟩ :=
      TM2to1.tr_eval stackProgram K'.main (trList [e]) hSingle hStack
    refine ⟨y, answer, ?_⟩
    rw [← right, mainTrack_bottom, rails, main]
  · rintro ⟨y, answer, rfl⟩
    have hStack : trList [y] ∈ stkEval u e := by
      rw [stackOutput, Part.map_eq_map, Part.mem_map_iff]
      exact ⟨y, answer, rfl⟩
    have domNative := domains.mpr (Part.dom_iff_mem.mpr ⟨trList [y], hStack⟩)
    have hNative := Part.get_mem domNative
    have hSingle : (evaluate u e).get domNative ∈ TM1.eval singleProgram (inputTape e) := by
      rw [← eval_eq_single]
      exact hNative
    obtain ⟨_, _, right, rails, main⟩ :=
      TM2to1.tr_eval stackProgram K'.main (trList [e]) hSingle hStack
    refine ⟨(evaluate u e).get domNative, hNative, ?_⟩
    rw [← right, mainTrack_bottom, rails, main]

/-- There is a fixed code with a finite closed set of single-tape control
labels. On each encoded program and argument its terminal main track is
exactly the encoding of the source output. The equality of partial results
also preserves divergence. -/
theorem fixed_single_tape :
    ∃ u : ToPartrec.Code,
      (letI := stackStart u
       TM0.Supports (sourceMachine u) (support u : Set NativeLabel)) ∧
      ∀ (program : PartrecCode) (argument : Nat),
        (evaluate u (query program argument)).map mainTrack =
          (fun y => ListBlank.mk ((trList [y]).map some).reverse) <$>
            program.eval argument := by
  obtain ⟨u, universal⟩ := fixed_code
  refine ⟨u, source_support u, ?_⟩
  intro program argument
  simpa only [exact_query] using native_observation universal (query program argument)

private def readPresent : List (Option Γ') → List Γ'
  | some a :: rest => a :: readPresent rest
  | _ => []

private theorem readPresent_spec {cells : List (Option Γ')} {symbols : List Γ'}
    (h : ListBlank.mk cells = ListBlank.mk (symbols.map some)) :
    readPresent cells = symbols := by
  induction symbols generalizing cells with
  | nil =>
    cases cells with
    | nil => rfl
    | cons a cells =>
      have first : a = none := congrArg ListBlank.head h
      rw [first]
      rfl
  | cons a symbols ih =>
    cases cells with
    | nil =>
      have first : none = some a := congrArg ListBlank.head h
      cases first
    | cons cell cells =>
      have first : cell = some a := congrArg ListBlank.head h
      have rest : ListBlank.mk cells = ListBlank.mk (symbols.map some) :=
        congrArg ListBlank.tail h
      simp only [first, readPresent, ih rest]

private def decodeDigits : List Γ' → Option Nat
  | [.cons] => some 0
  | .bit0 :: rest => (decodeDigits rest).map fun n => n + n
  | .bit1 :: rest => (decodeDigits rest).map fun n => n + n + 1
  | _ => none

private theorem decode_positive (p : PosNum) :
    decodeDigits (trPosNum p ++ [.cons]) = some (p : Nat) := by
  induction p with
  | one => rfl
  | bit0 p ih => simp [trPosNum, decodeDigits, ih]
  | bit1 p ih => simp [trPosNum, decodeDigits, ih]

private theorem decode_number (y : Nat) : decodeDigits (trList [y]) = some y := by
  have h (number : Num) :
      decodeDigits (trNum number ++ [.cons]) = some (number : Nat) := by
    cases number with
    | zero => rfl
    | pos p => simpa only [trNum, Num.cast_pos] using decode_positive p
  simpa only [trList, List.append_nil, trNat, Num.to_of_nat] using h (y : Num)

/-- Decode the main track from a finite head-relative list. The bottom cell
can carry data, so the projection includes it. -/
def decodeOutput (right : List Alphabet) : Option Nat :=
  decodeDigits (readPresent (right.map mainCell)).reverse

theorem decode_output {right : List Alphabet} {y : Nat}
    (h : mainTrack (ListBlank.mk right) = ListBlank.mk ((trList [y]).map some).reverse) :
    decodeOutput right = some y := by
  have projected : ListBlank.mk (right.map mainCell) =
      ListBlank.mk ((trList [y]).reverse.map some) := by
    simpa only [mainTrack, ListBlank.map_mk, List.map_reverse] using h
  simpa only [decodeOutput, readPresent_spec projected, List.reverse_reverse] using decode_number y

end D5.S0.Computability.WordNetwork.BiTagUniversalSource
