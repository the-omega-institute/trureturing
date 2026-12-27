/- GID: D5/S0/Computability/WordNetwork/BiTagBoundedProbe
   generality: G
   mirror-B: none(waiver:unbounded-symbolic-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.PartrecCode]
   utility: none
   digest: Numeric bounded-evaluation results drive a concrete universal search instruction. -/

import D5.S0.Computability.WordNetwork.BiTagUniversalSearch

/-! Evaluate the original bounded probe with typed equations for each code application. -/

namespace D5.S0.Computability.WordNetwork.BiTagBoundedProbe

open Turing.ToPartrec

/-- Reserve zero for an exhausted bound, and use a successor for a value.
There is no lookup in an unbounded computation. -/
def boundedResult (k e : Nat) : Nat :=
  ((Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode e) 0).map Nat.succ).getD 0

/-- The scalar target uses the pinned option and code numberings. This
property specifies its complexity class independently of its code syntax. -/
theorem bounded_result_primrec : Primrec₂ boundedResult := by
  have arguments : Primrec (fun p : Nat × Nat =>
      ((p.1, Nat.Partrec.Code.ofNatCode p.2), (0 : Nat))) := by
    have decode : Primrec Nat.Partrec.Code.ofNatCode := Primrec.ofNat Nat.Partrec.Code
    exact (Primrec.fst.pair (decode.comp Primrec.snd)).pair (Primrec.const 0)
  have evaluated := Nat.Partrec.Code.primrec_evaln.comp arguments
  refine (Primrec.encode_iff.mpr evaluated).of_eq ?_
  intro p
  change Encodable.encode (Nat.Partrec.Code.evaln p.1 (Nat.Partrec.Code.ofNatCode p.2) 0) =
    boundedResult p.1 p.2
  unfold boundedResult
  cases Nat.Partrec.Code.evaln p.1 (Nat.Partrec.Code.ofNatCode p.2) 0 <;>
    simp [Encodable.encode_none, Encodable.encode_some, Encodable.encode_nat]

/-- The remaining compiler target is a concrete code that computes the
bounded result on the two input registers. -/
def ComputesBounded (body : Code) : Prop :=
  ∀ k e, body.eval [k, e] = Part.some [boundedResult k e]

private def incrementHead : Code := .cons Code.succ Code.tail

private theorem incrementHead_eval (a : Nat) (rest : List Nat) :
    incrementHead.eval (a :: rest) = Part.some ((a + 1) :: rest) := by
  simp only [incrementHead, Code.cons_eval, Code.succ_eval, Code.tail_eval,
    Part.bind_eq_bind, Part.pure_eq_some, Part.bind_some] <;> rfl

private def resumeCode : Code :=
  .comp (.comp incrementHead Code.zero') incrementHead

private theorem eval_comp (left right : Code) (input : List Nat) :
    (Code.comp left right).eval input =
      (right.eval input).bind (fun value : List Nat => left.eval value) :=
  congrFun (Code.comp_eval left right) input

private theorem resumeCode_eval (k e : Nat) :
    resumeCode.eval [k, e] = Part.some [1, k + 1, e] := by
  calc
    _ = (incrementHead.eval [k, e]).bind
        (fun value : List Nat => (incrementHead.comp Code.zero').eval value) :=
      eval_comp (.comp incrementHead Code.zero') incrementHead [k, e]
    _ = (incrementHead.comp Code.zero').eval [k + 1, e] := by
      rw [incrementHead_eval, Part.bind_some]
    _ = (Code.zero'.eval [k + 1, e]).bind (fun value : List Nat => incrementHead.eval value) :=
      eval_comp incrementHead Code.zero' [k + 1, e]
    _ = _ := by
      simp only [Code.zero'_eval, Part.pure_eq_some, Part.bind_some, incrementHead_eval]

private def stopCode : Code := .comp Code.zero' Code.head

private theorem stopCode_eval (y : Nat) (rest : List Nat) :
    stopCode.eval (y :: rest) = Part.some [0, y] := by
  simp only [stopCode, Code.comp_eval, Code.head_eval, Code.zero'_eval, List.headI_cons,
    Part.pure_eq_some, Part.bind_eq_bind, Part.bind_some]

/-- Preserve the input behind the bounded result. The zero case increments
the fuel. The successor case strips the tag and emits the exact result. -/
def probe (body : Code) : Code :=
  .comp (.case resumeCode stopCode) (.cons body Code.id)

theorem probe_spec {body : Code} (h : ComputesBounded body) :
    BiTagUniversalSearch.ProbeSpec (probe body) := by
  intro k e
  change (probe body).eval [k, e] = Part.some
    (match Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode e) 0 with
    | none => [1, k + 1, e]
    | some y => [0, y])
  have input : (Code.cons body Code.id).eval [k, e] =
      Part.some [boundedResult k e, k, e] := by
    simp only [Code.cons_eval, h k e, Code.id_eval, Part.pure_eq_some,
      Part.bind_eq_bind, Part.bind_some, List.headI_cons]
  have step : (probe body).eval [k, e] =
      (Code.case resumeCode stopCode).eval [boundedResult k e, k, e] := by
    calc
      _ = ((Code.cons body Code.id).eval [k, e]).bind
          (fun value : List Nat => (Code.case resumeCode stopCode).eval value) :=
        eval_comp (.case resumeCode stopCode) (.cons body Code.id) [k, e]
      _ = _ := by rw [input, Part.bind_some]
  rw [step]
  cases outcome : Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode e) 0 with
  | none =>
    have tag : boundedResult k e = 0 := by simp [boundedResult, outcome]
    rw [tag, Code.case_eval]
    change resumeCode.eval [k, e] = Part.some [1, k + 1, e]
    exact resumeCode_eval k e
  | some y =>
    have tag : boundedResult k e = y + 1 := by simp [boundedResult, outcome]
    rw [tag, Code.case_eval]
    change stopCode.eval (y :: [k, e]) = Part.some [0, y]
    exact stopCode_eval y [k, e]

/-- The concrete interpreter expression is assembled from a concrete bounded
body. Correctness supplies both values and divergence for the chosen body. -/
def interpreter (body : Code) : Code :=
  BiTagUniversalSearch.fromProbe (probe body)

theorem interpreter_correct {body : Code} (h : ComputesBounded body) :
    BiTagUniversalSource.Universal (interpreter body) :=
  BiTagUniversalSearch.from_probe_universal (probe_spec h)

end D5.S0.Computability.WordNetwork.BiTagBoundedProbe
