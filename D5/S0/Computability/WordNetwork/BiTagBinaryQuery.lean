/- GID: D5/S0/Computability/WordNetwork/BiTagBinaryQuery
   generality: G
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagBinaryQuery
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.PartrecCode]
   utility: none
   digest: A balanced binary query wrapper preserves partial evaluation with a logarithmic argument syntax depth. -/

import D5.S0.Computability.WordNetwork.BiTagUniversalSource
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.BiTagBinaryQuery

open Nat.Partrec (Code)

private def doubleCode : Code :=
  .comp (.prec Code.id (.comp .succ (.comp .right .right))) (.pair Code.id Code.id)

private theorem double_eval (x : Nat) : doubleCode.eval x = Part.some (x + x) := by
  have step (n : Nat) :
      Code.eval (.prec Code.id (.comp .succ (.comp .right .right))) (Nat.pair x n) =
        Part.some (x + n) := by
    induction n with
    | zero => simp [Code.eval_id]
    | succ n ih =>
      rw [Code.eval_prec_succ, ih]
      simp only [Part.bind_eq_bind, Part.bind_some]
      change ((Part.some (Nat.pair x (Nat.pair n (x + n))).unpair.2).bind
        (fun y => Part.some y.unpair.2)).bind (fun z => Part.some (z + 1)) = _
      simp only [Part.bind_some, Nat.unpair_pair]
      rw [Nat.add_assoc]
  simpa [doubleCode, Code.eval, Code.eval_id, Seq.seq, Part.map_eq_map] using step x

private def bitCode (b : Bool) : Code :=
  if b then .comp .succ doubleCode else doubleCode

private theorem bit_eval (b : Bool) (x : Nat) :
    (bitCode b).eval x = Part.some (Nat.bit b x) := by
  cases b with
  | false => simpa [bitCode, Nat.bit_val, Nat.two_mul] using double_eval x
  | true =>
    change (doubleCode.eval x).bind (fun y => Part.some (y + 1)) = _
    rw [double_eval, Part.bind_some, Nat.bit_val, Nat.two_mul]
    rfl

/-- Compile the higher bits first, then apply the lower bits to their result. -/
private def compileBits : Nat → List Bool → Code
  | _, [] => Code.id
  | _, [b] => bitCode b
  | 0, _ => Code.id
  | levels + 1, b :: c :: rest =>
    let bits := b :: c :: rest
    let mid := bits.length / 2
    .comp (compileBits levels (bits.take mid)) (compileBits levels (bits.drop mid))

private theorem compile_eval (levels : Nat) (bits : List Bool)
    (capacity : bits.length ≤ 2 ^ levels) (x : Nat) :
    (compileBits levels bits).eval x = Part.some (bits.foldr Nat.bit x) := by
  induction levels generalizing bits x with
  | zero =>
    rcases bits with _ | ⟨b, _ | ⟨c, rest⟩⟩
    · exact Code.eval_id x
    · exact bit_eval b x
    · simp at capacity
  | succ levels ih =>
    rcases bits with _ | ⟨b, _ | ⟨c, rest⟩⟩
    · exact Code.eval_id x
    · exact bit_eval b x
    · let bits := b :: c :: rest
      let mid := bits.length / 2
      have half : mid ≤ 2 ^ levels := by
        change bits.length ≤ _ at capacity
        rw [Nat.pow_succ] at capacity
        omega
      have right : bits.length - mid ≤ 2 ^ levels := by
        change bits.length ≤ _ at capacity
        rw [Nat.pow_succ] at capacity
        omega
      have take := ih (bits.take mid) (by simp only [List.length_take]; omega)
      have drop := ih (bits.drop mid) (by simpa only [List.length_drop] using right)
      change ((compileBits levels (bits.drop mid)).eval x).bind
        (fun y => (compileBits levels (bits.take mid)).eval y) = _
      rw [drop, Part.bind_some, take]
      exact congrArg Part.some (by rw [← List.foldr_append, List.take_append_drop])

private theorem digits_recover (n : Nat) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n valid ih => rw [Nat.bits_append_bit n b valid, List.foldr_cons, ih]

private def literal (n : Nat) : Code :=
  .comp (compileBits (Nat.clog 2 n.bits.length) n.bits) .zero

/-- Keep the submitted program intact. The old loader receives this wrapper and argument zero. -/
def applyArgument (program : Code) (argument : Nat) : Code :=
  .comp program (literal argument)

/-- The compact syntactic application returns the same partial value for all programs. -/
theorem exact_application (program : Code) (argument : Nat) :
    (Code.ofNatCode (BiTagUniversalSource.query (applyArgument program argument) 0)).eval 0 =
      program.eval argument := by
  rw [BiTagUniversalSource.exact_query]
  change ((Part.some 0).bind (fun y =>
    (compileBits (Nat.clog 2 argument.bits.length) argument.bits).eval y)).bind
    (fun y => program.eval y) = _
  have applied := compile_eval (Nat.clog 2 argument.bits.length) argument.bits
    (Nat.le_pow_clog (by decide) _) 0
  rw [Part.bind_some, applied,
    digits_recover, Part.bind_some]

/-- Depth of numerical code syntax, counting constructor edges. -/
def depth : Code → Nat
  | .zero | .succ | .left | .right => 0
  | .pair a b | .comp a b | .prec a b => max (depth a) (depth b) + 1
  | .rfind' a => depth a + 1

private theorem digit_depth (b : Bool) : depth (bitCode b) ≤ 5 := by
  cases b <;> decide

private theorem compile_depth (levels : Nat) (bits : List Bool)
    (capacity : bits.length ≤ 2 ^ levels) :
    depth (compileBits levels bits) ≤ 5 + levels := by
  induction levels generalizing bits with
  | zero =>
    rcases bits with _ | ⟨b, _ | ⟨c, rest⟩⟩
    · decide
    · cases b <;> decide
    · simp at capacity
  | succ levels ih =>
    rcases bits with _ | ⟨b, _ | ⟨c, rest⟩⟩
    · change 1 ≤ 5 + (levels + 1)
      omega
    · exact (digit_depth b).trans (Nat.le_add_right 5 (levels + 1))
    · let bits := b :: c :: rest
      let mid := bits.length / 2
      have half : mid ≤ 2 ^ levels := by
        change bits.length ≤ _ at capacity
        rw [Nat.pow_succ] at capacity
        omega
      have right : bits.length - mid ≤ 2 ^ levels := by
        change bits.length ≤ _ at capacity
        rw [Nat.pow_succ] at capacity
        omega
      have take := ih (bits.take mid) (by simp only [List.length_take]; omega)
      have drop := ih (bits.drop mid) (by simpa only [List.length_drop] using right)
      change max (depth (compileBits levels (bits.take mid)))
        (depth (compileBits levels (bits.drop mid))) + 1 ≤ _
      omega

/-- The argument contributes at most a constant plus log of its bit length to syntax depth. -/
theorem application_depth (program : Code) (argument : Nat) :
    depth (applyArgument program argument) ≤
      max (depth program) (6 + Nat.clog 2 argument.bits.length) + 1 := by
  have bound := compile_depth (Nat.clog 2 argument.bits.length) argument.bits
    (Nat.le_pow_clog (by decide) _)
  change max (depth program)
    (max (depth (compileBits (Nat.clog 2 argument.bits.length) argument.bits)) 0 + 1) + 1 ≤ _
  omega



example : depth (applyArgument .left 0) = 3 := by decide
example : depth (applyArgument .left 213) = 10 := by decide

end D5.S0.Computability.WordNetwork.BiTagBinaryQuery
