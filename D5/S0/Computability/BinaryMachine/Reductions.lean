/- GID: D5/S0/Computability/BinaryMachine/Reductions
   generality: G
   mirror-B: D5/B/S0/Computability/BinaryMachine/Reductions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Licensed finite binary machine Reductions supply. -/

module

/-
Licensed content port from RBarish-UTokyo/NPCompleteness-Lean4,
immutable revision 3e603e795b44fedcf7d6dd65b7d1e30547ead925, Complexity/Reductions.lean.
Apache-2.0; full license and finite replacement contract:
docs/reports/licenses/RBarishBinaryMachine.md and RBarishBinaryMachine-LICENSE.txt.
The machine composition theorem supplies the map closure used by OmegaMath.
-/

public import D5.S0.Computability.BinaryMachine.Composition
import OmegaMath.Computability.ManyOne

/-!
Many-one reductions compose through actual polynomial-time transducers. The
hardness transfer theorems quantify over the original machine-based NP class.
-/

@[expose] public section

namespace Complexity

open Omega.Computability.ManyOne

-- Both encodings use the very same transducer and language predicates.
private theorem polyRed_iff {A B : Language} : PolyRed A B ↔ Reduces PolyTime A B :=
  ⟨fun h => Exists.elim h fun f hf =>
    Omega.Exists.intro f (Omega.And.intro hf.1 fun x =>
      Omega.Iff.intro (hf.2 x).mp (hf.2 x).mpr),
   fun h => Omega.Exists.elim h fun f hf =>
    ⟨f, hf.left, fun x => ⟨(hf.right x).mp, (hf.right x).mpr⟩⟩⟩

private theorem npHard_iff {A : Language} : NPHard A ↔ Hard PolyTime InNP A :=
  ⟨fun h L hL => polyRed_iff.mp (h L hL), fun h L hL => polyRed_iff.mpr (h L hL)⟩

/-- Transitivity of polynomial-time many-one reductions. -/
theorem PolyRed.trans {A B C : Language} (hAB : PolyRed A B) (hBC : PolyRed B C) :
    PolyRed A C :=
  polyRed_iff.mpr (Omega.Computability.ManyOne.trans PolyTime polyTime_comp
    (polyRed_iff.mp hAB) (polyRed_iff.mp hBC))

theorem polyRed_trans {A B C : Language} (hAB : PolyRed A B) (hBC : PolyRed B C) :
    PolyRed A C := hAB.trans hBC

/-- Reduce a known NP-hard language to the target. -/
theorem NPHard.of_reduction {A B : Language} (hA : NPHard A) (hAB : PolyRed A B) :
    NPHard B :=
  npHard_iff.mpr (hard_of_reduction PolyTime polyTime_comp
    (npHard_iff.mp hA) (polyRed_iff.mp hAB))

/-- NP membership plus a reduction from any NP-hard language gives completeness. -/
theorem NPComplete.of_reduction {A B : Language} (hA : NPHard A)
    (hAB : PolyRed A B) (hB : InNP B) : NPComplete B :=
  let result := complete_of_reduction PolyTime polyTime_comp
    (npHard_iff.mp hA) (polyRed_iff.mp hAB) hB
  ⟨result.left, npHard_iff.mpr result.right⟩

theorem NPComplete.npHard {L : Language} (hL : NPComplete L) : NPHard L := hL.2

theorem NPComplete.inNP {L : Language} (hL : NPComplete L) : InNP L := hL.1

/-- Transfer completeness along a polynomial reduction, when the destination's
NP verifier has separately been established. -/
theorem NPComplete.transfer {A B : Language} (hA : NPComplete A)
    (hAB : PolyRed A B) (hB : InNP B) : NPComplete B :=
  NPComplete.of_reduction hA.2 hAB hB

end Complexity
