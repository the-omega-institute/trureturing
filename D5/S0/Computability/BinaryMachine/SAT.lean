/- GID: D5/S0/Computability/BinaryMachine/SAT
   generality: G
   mirror-B: D5/B/S0/Computability/BinaryMachine/SAT
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cook–Levin finite-machine SAT hardness supply from Complexity/SAT.lean. -/
module

/- Source: RBarish-UTokyo/NPCompleteness-Lean4, Complexity/SAT.lean,
revision 3e603e795b44fedcf7d6dd65b7d1e30547ead925. Apache-2.0.
See docs/reports/licenses/RBarishBinaryMachine.md and RBarishBinaryMachine-LICENSE.txt. -/

public import D5.S0.Computability.BinaryMachine.LiteralListSAT

@[expose] public section
namespace Complexity.SAT

@[simp] theorem evalLiteral_positive (a : Assignment) (v : Nat) :
    evalLiteral a ⟨v, true⟩ = a v := rfl

@[simp] theorem evalLiteral_negative (a : Assignment) (v : Nat) :
    evalLiteral a ⟨v, false⟩ = !(a v) := rfl

@[simp] theorem evalClause_nil (a : Assignment) : evalClause a [] = false := rfl

@[simp] theorem evalClause_cons (a : Assignment) (l : Literal) (c : Clause) :
    evalClause a (l :: c) = (evalLiteral a l || evalClause a c) := rfl

@[simp] theorem evalCNF_nil (a : Assignment) : evalCNF a [] = true := rfl

@[simp] theorem evalCNF_cons (a : Assignment) (c : Clause) (f : CNF) :
    evalCNF a (c :: f) = (evalClause a c && evalCNF a f) := rfl

theorem evalClause_append (a : Assignment) (c d : Clause) :
    evalClause a (c ++ d) = (evalClause a c || evalClause a d) := by
  simp [evalClause, List.any_append]

theorem evalCNF_append (a : Assignment) (f g : CNF) :
    evalCNF a (f ++ g) = (evalCNF a f && evalCNF a g) := by
  simp [evalCNF, List.all_append]

theorem encode_injective (f g : CNF) (h : encode f = encode g) : f = g := by
  have h' := congrArg decode h
  simpa using h'

@[simp] theorem SAT_encode_iff (f : CNF) : SAT (encode f) ↔ Satisfiable f := by
  constructor
  · rintro ⟨g, hg, hs⟩
    rwa [encode_injective g f hg] at hs
  · exact fun hs => ⟨f, rfl, hs⟩

end Complexity.SAT
