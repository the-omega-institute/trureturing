/- GID: D5/S0/Computability/BinaryMachine/StackThreeSATReduction
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Licensed Cook–Levin and 3-SAT hardness supply. -/

module

/-
Licensed content port from RBarish-UTokyo/NPCompleteness-Lean4,
immutable revision 3e603e795b44fedcf7d6dd65b7d1e30547ead925, Complexity/StackThreeSATReduction.lean.
Apache-2.0. See docs/reports/licenses/RBarishBinaryMachine.md and
RBarishBinaryMachine-LICENSE.txt. Retained proof bodies are preserved.
-/

public import D5.S0.Computability.BinaryMachine.StackCompile
public import D5.S0.Computability.BinaryMachine.StackThreeSATSemantics

/-! A total polynomial-time Karp reduction from SAT to 3-SAT, implemented by
an explicit finite one-tape transducer through the checked stack compiler. -/

@[expose] public section
namespace Complexity

/-- Polynomial runtime of the complete finite reduction program, on every word. -/
theorem stackThreeSAT_polyTime : PolyTime StackThreeSAT.reduceWord := by
  apply StackCompile.polyTime_of_stack StackThreeSAT.machine (powerBound 4096 4)
    (PolynomialBound.power 4096 4)
  intro input
  obtain ⟨out, hr, ho⟩ := StackThreeSAT.machine_runs input
  exact ⟨4096 * (input.length + 1) ^ 4, out, Nat.le_refl _, hr, ho⟩

/-- The independent implication-chain function is computed in polynomial time. -/
theorem chainThreeSAT_polyTime : PolyTime ChainThreeSAT.reduceWord :=
  polyTime_congr StackThreeSATSemantics.reduceWord_eq stackThreeSAT_polyTime

/-- A total Karp reduction, including all malformed encodings. -/
theorem sat_polyRed_threeSAT : PolyRed SAT.SAT SAT.ThreeSAT :=
  ⟨ChainThreeSAT.reduceWord, chainThreeSAT_polyTime, ChainThreeSAT.reduceWord_correct⟩

end Complexity
