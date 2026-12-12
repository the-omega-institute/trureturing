/- GID: D5/S3/Geometry/Gluing/CubeSphereWedge
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/CubeSphereWedge
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.Homotopy.HomotopyGroup]
   utility: none
   digest: Based maps act by postcomposition on the second homotopy group. -/
import Mathlib.Topology.Homotopy.HomotopyGroup

set_option autoImplicit false

noncomputable section

open scoped ContinuousMap Topology

namespace D5.S3.Geometry.CubeSphereWedge

section Postcomposition

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- The class of a square loop in the second homotopy group. -/
def loopClass (p : GenLoop (Fin 2) X x) : HomotopyGroup.Pi 2 X x :=
  Quotient.mk' p

/-- Postcompose a square loop by a continuous map preserving the basepoint. -/
def postcomposeLoop (f : C(X, Y)) (hf : f x = y) (p : GenLoop (Fin 2) X x) :
    GenLoop (Fin 2) Y y :=
  ⟨f.comp p.1, fun z hz => (congrArg f (GenLoop.boundary p z hz)).trans hf⟩

private theorem postcomposeLoop_transAt (f : C(X, Y)) (hf : f x = y)
    (i : Fin 2) (p q : GenLoop (Fin 2) X x) :
    postcomposeLoop f hf (GenLoop.transAt i p q) =
      GenLoop.transAt i (postcomposeLoop f hf p) (postcomposeLoop f hf q) := by
  apply GenLoop.ext
  intro z
  change f (GenLoop.transAt i p q z) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- The induced group homomorphism on the second homotopy group. -/
def postcompose (f : C(X, Y)) (hf : f x = y) :
    HomotopyGroup.Pi 2 X x →* HomotopyGroup.Pi 2 Y y where
  toFun := Quotient.map (postcomposeLoop f hf) (by
    intro p q hpq
    change GenLoop.Homotopic p q at hpq
    exact hpq.map (·.compContinuousMap f))
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ (fun _ => hf)
  map_mul' := by
    intro a b
    induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        simp only [HomotopyGroup.mul_spec (i := (0 : Fin 2))]
        change loopClass (postcomposeLoop f hf (GenLoop.transAt 0 q p)) =
          loopClass (postcomposeLoop f hf p) * loopClass (postcomposeLoop f hf q)
        rw [postcomposeLoop_transAt]
        exact (HomotopyGroup.mul_spec (i := (0 : Fin 2))).symm

@[simp] theorem postcompose_loopClass (f : C(X, Y)) (hf : f x = y)
    (p : GenLoop (Fin 2) X x) :
    postcompose f hf (loopClass p) = loopClass (postcomposeLoop f hf p) :=
  rfl

end Postcomposition

end D5.S3.Geometry.CubeSphereWedge
