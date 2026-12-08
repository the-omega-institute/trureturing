/- GID: D5/S3/Geometry/AngularReadouts/BinaryTableCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BinaryTableCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A shared cubic-size and-inverter circuit decides a binary Boolean table on a fixed list of vertices. -/
import D5.S3.Geometry.AngularReadouts.SharedAIGLayers
import D5.S3.Geometry.AngularReadouts.BinaryTableElimination
import Mathlib.Tactic.Linarith

namespace D5.S3.Geometry.AngularReadouts.BinaryTableCircuit
open BinaryTableElimination SharedAIGLayers
set_option autoImplicit false
variable {I : Type} [DecidableEq I] [Hashable I] {n : ℕ}

private theorem cell_cost (p : Cell (n+1) → Signal I) (j : Cell n) :
    builds p (fun x => drop (fun i => p i x) j) 12 := by
  have near (v : Fin n) (y b : Bool) : builds p (fun x => neighbor (fun i => p i x) v y b) 2 :=
    ((use ((0,b),(0,b))).conj (use ((0,b),(v.succ,y)))).conj (use ((v.succ,y),(0,b)))
  obtain ⟨⟨v,y⟩,u,z⟩ := j
  exact (use ((v.succ,y),(u.succ,z))).conj
    (((near v y false).conj (near u z false)).disj ((near v y true).conj (near u z true)))

theorem compile (p : Cell (n+1) → Signal I) :
    builds p (fun x => solve n (fun i => p i x)) (48*n^3+1) := by
  induction n with
  | zero => exact (use ((0,false),(0,false))).disj (use ((0,true),(0,true)))
  | succ n ih =>
    intro a ha
    let next (j : Cell (n+1)) (x : I → Bool) := drop (fun i => p i x) j
    obtain ⟨b,kb,sb,hb⟩ := layer next 12 (cell_cost p) a ha
    obtain ⟨c,kc,sc,hc⟩ := ih next b hb
    refine ⟨c,fun u hu => kc u (kb u hu),?_,hc⟩
    simp [Cell] at sb
    nlinarith [Nat.zero_le (n^2)]

end D5.S3.Geometry.AngularReadouts.BinaryTableCircuit
