/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalFiber
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalFiber
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sixteen-vertex parity class with distance-four adjacency and distance-two moves. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Prod

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber

open RendezvousClassicalSearch
open Finset
open scoped BigOperators

/-- The low four bits determine a vertex once its parity is fixed. -/
abbrev V := Fin 16

def adjacent (x y : V) : Bool :=
  [7, 11, 13, 14, 15].contains (x.val ^^^ y.val)

def legal (x z : V) : Bool :=
  x != z && !adjacent x z

def winPairs (f g : V → V) : Finset (V × V) :=
  univ.filter fun p => adjacent p.1 p.2 = true ∧ f p.1 = g p.2

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
