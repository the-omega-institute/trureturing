/- GID: D5/S0/Computability/BinaryMachine/SATHardness
   generality: G
   mirror-B: D5/B/S0/Computability/BinaryMachine/SATHardness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cook–Levin finite-machine SAT hardness supply from Complexity/NPCompleteness.lean. -/
module

/- Source: RBarish-UTokyo/NPCompleteness-Lean4, Complexity/NPCompleteness.lean,
revision 3e603e795b44fedcf7d6dd65b7d1e30547ead925. Apache-2.0.
See docs/reports/licenses/RBarishBinaryMachine.md and RBarishBinaryMachine-LICENSE.txt. -/

public import D5.S0.Computability.BinaryMachine.CookLevinEmitter
public import D5.S0.Computability.BinaryMachine.StackTableauMachineBounds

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

/-- Cook–Levin hardness, with actual polynomial-time tableau construction. -/
theorem sat_np_hard : NPHard SAT.SAT := by
  intro L hL
  exact hL.polyRed_sat

end Complexity
