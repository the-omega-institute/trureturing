/- GID: D5/S0/Computability/BinaryMachine/NPCompleteness
   generality: G
   mirror-B: D5/B/S0/Computability/BinaryMachine/NPCompleteness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Licensed Cook–Levin and 3-SAT hardness supply. -/

module

/-
Licensed content port from RBarish-UTokyo/NPCompleteness-Lean4,
immutable revision 3e603e795b44fedcf7d6dd65b7d1e30547ead925, Complexity/NPCompleteness.lean.
Apache-2.0. See docs/reports/licenses/RBarishBinaryMachine.md and
RBarishBinaryMachine-LICENSE.txt. Retained proof bodies are preserved.
-/

public import D5.S0.Computability.BinaryMachine.CookLevinEmitter
public import D5.S0.Computability.BinaryMachine.StackTableauMachineBounds
public import D5.S0.Computability.BinaryMachine.StackThreeSATReduction
public import D5.S0.Computability.BinaryMachine.Reductions

/-!
Cook–Levin and 3-SAT hardness for the concrete binary-word languages.
The reduction computes an explicit finite computation tableau using the
verified polynomial-time emitter compiler. All reductions use
the original finite single-tape machine model in `Complexity.Classes`.
-/

@[expose] public section

namespace Complexity

/-- Every machine-defined NP language admits a total polynomial-time
many-one reduction to the specified encoding of CNF satisfiability. -/
theorem InNP.polyRed_sat {L : Language} (hL : InNP L) : PolyRed L SAT.SAT := by
  obtain ⟨program, hprogram⟩ := CookLevinEmitter.inNP_emitter hL
  refine ⟨fun input => SAT.encode (program.emit input (fun _ => input.length)),
    StackTableauEmitter.polyTime_emitter program, ?_⟩
  intro input
  exact hprogram input

/-- Every machine-defined NP language reduces in polynomial time to encoded
3-CNF satisfiability, with clauses containing at most three literals. -/
theorem InNP.polyRed_threeSAT {L : Language} (hL : InNP L) :
    PolyRed L SAT.ThreeSAT :=
  hL.polyRed_sat.trans sat_polyRed_threeSAT

theorem threeSAT_np_hard : NPHard SAT.ThreeSAT := by
  intro L hL
  exact hL.polyRed_threeSAT

end Complexity
