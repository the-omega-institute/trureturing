/- GID: D5/S0/Computability/BinaryMachine/SATBounds
   generality: G
   mirror-B: D5/B/S0/Computability/BinaryMachine/SATBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cook–Levin finite-machine SAT hardness supply from Complexity/SATBounds.lean. -/
module

/- Source: RBarish-UTokyo/NPCompleteness-Lean4, Complexity/SATBounds.lean,
revision 3e603e795b44fedcf7d6dd65b7d1e30547ead925. Apache-2.0.
See docs/reports/licenses/RBarishBinaryMachine.md and RBarishBinaryMachine-LICENSE.txt. -/

public import D5.S0.Computability.BinaryMachine.SAT
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Complexity.SATBounds
open Complexity.SAT

@[simp] theorem encodeLiteral_length (l : Literal) :
    (encodeLiteral l).length = l.var + 2 := by
  simp [encodeLiteral, Nat.add_assoc]

@[simp] theorem encodeClause_nil_length : (encodeClause []).length = 1 := rfl

theorem encodeClause_cons_length (l : Literal) (c : Clause) :
    (encodeClause (l :: c)).length = l.var + 3 + (encodeClause c).length := by
  simp [encodeClause, writeList, writeValues, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]
  omega

@[simp] theorem encode_nil_length : (encode []).length = 1 := rfl

theorem encode_cons_length (c : Clause) (f : CNF) :
    (encode (c :: f)).length = (encodeClause c).length + 1 + (encode f).length := by
  simp [encode, writeList, writeValues, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]
  omega

end Complexity.SATBounds
