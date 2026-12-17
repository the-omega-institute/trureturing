/- GID: D5/S0/Computability/WordRam/Machine
   generality: G
   mirror-B: D5/B/S0/Computability/WordRam/Machine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Intrinsic bounded-word RAM instructions, states and execution. -/
import OmegaMath.Computability.WordRam
/-!
Source: lax-archive/lax-submissions, word-ram, commit
92ae2d6275d09b856c02d6f851755590fdcb30ed, concepts/Lax13/Ram.lean.
Authors: Jan Dreier and Claude Fable 5 (upstream manifest). Apache-2.0;
source and license mapping: Library/Computability/lax2026wordram.md.
The execution model and its composition theorem are imported from OmegaMath.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lax13.Ram

export Omega.WordRam (Instr Program State setCell step run initState)

namespace Instr
export Omega.WordRam.Instr (set load store add sub mul div and shiftl not jump jzero halt read write effect)
end Instr

namespace State
export Omega.WordRam.State (mk pc mem inp out)
end State

/-- Halt after exactly the specified number of successful steps. -/
abbrev RunsTo (w : Nat) (p : Program) (x y : List Nat) (t : Nat) : Prop :=
  Omega.WordRam.RunsTo w p x y t

end Lax13.Ram
