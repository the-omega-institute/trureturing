import D5.S3.Topology.QuantitativeFillings.ChamberConeRepair
import Mathlib.GroupTheory.Perm.Fin

set_option Elab.async false
namespace ChamberConeRepairCheck
open D5.S3.Topology.QuantitativeFillings
open D5.S3.Topology.QuantitativeFillings.ChamberConeRepair
open D5.S3.Topology.BarycentricGraphDistance (Vertex oneSkeleton)
open Quiver
universe u v w
noncomputable section
local instance classicalEq (α : Type*) : DecidableEq α := Classical.decEq α
local instance classicalProp (p : Prop) : Decidable p := Classical.propDecidable p
def sampleK : PreAbstractSimplicialComplex (ULift.{u} (Fin 3)) := ⊤
abbrev SampleVertex := Vertex sampleK.{u}

local instance : DecidableEq (ULift.{u} (Fin 3)) := Classical.decEq _
local instance : DecidableEq SampleVertex.{u} := Classical.decEq _

def point (i : Fin 3) : SampleVertex.{u} := ⟨⟨i⟩,Finset.singleton_nonempty _⟩

instance : Nonempty SampleVertex.{u} := ⟨point 0⟩

instance : Fintype SampleVertex.{u} := Fintype.ofFinite _

def vertexEquiv : SampleVertex.{u} ≃ ULift.{u} (Fin 3) where
  toFun := Subtype.val
  invFun x := ⟨x,Finset.singleton_nonempty _⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sample_vertices_card : Fintype.card SampleVertex.{u} = 3 := by
  rw [Fintype.card_congr vertexEquiv]
  simp

def chamber : Faces sampleK.{u} 3 := ⟨Finset.univ,
  Finset.image_nonempty.mpr Finset.univ_nonempty, by simpa using sample_vertices_card⟩

instance : Unique (Faces sampleK.{u} 3) where
  default := chamber
  uniq s := Subtype.ext (Finset.eq_univ_of_card s.val
    (s.property.2.trans sample_vertices_card.symm))

instance sampleAction : MulAction (ULift.{w} Unit) SampleVertex.{u} where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def symmetry : SimplicialAction sampleK.{u} (ULift.{w} Unit) := by
  constructor
  intro a s hs
  simpa [Finset.smul_finset_def, sampleAction] using hs

theorem sample_pure : Pure sampleK.{u} 2 := by
  intro s _
  exact ⟨chamber, Finset.subset_univ _⟩

theorem sample_transitive : ∀ c c' : Faces sampleK.{u} 3,
    ∃ a : ULift.{w} Unit, symmetry.onFaces a 3 c = c' := by
  intro c c'
  exact ⟨1,Subsingleton.elim _ _⟩

def arrow (a b : SampleVertex.{u}) : a ⟶ b := ⟨Finset.insert_nonempty _ _⟩

instance arrowSubsingleton (a b : SampleVertex.{u}) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (PLift _))

def paths (x : SampleVertex.{u}) : FacePath sampleK (point 0) x :=
  if h : x = point 0 then h.symm ▸ Path.nil else (arrow (point 0) x).toPath

def cone : Cone sampleK.{u} 1 where
  base := point 0
  path := paths
  at_base := by simp [paths]
  fills := by
    intro a b e hab
    by_cases ha : a = point 0
    · subst a
      have hb : b ≠ point 0 := hab.symm
      refine ⟨0,by omega,?_⟩
      have he : e = arrow (point 0) b := Subsingleton.elim _ _
      subst e
      simpa [paths,hb] using Deformation.cancel (arrow (point 0) b).toPath
    · by_cases hb : b = point 0
      · subst b
        refine ⟨0,by omega,?_⟩
        have he : e = reverse (arrow (point 0) a) := Subsingleton.elim _ _
        subst e
        simpa [paths,ha] using Deformation.backtrack (arrow (point 0) a)
      · refine ⟨1,le_rfl,?_⟩
        have h := (Deformation.triangle (arrow (point 0) a) e (arrow (point 0) b)
          (Ne.symm ha) hab (Ne.symm hb) (Finset.insert_nonempty _ _)).append_right
            (arrow (point 0) b).toPath.reverse
        have hc := h.trans (Deformation.cancel (arrow (point 0) b).toPath)
        simpa [paths,ha,hb] using hc

example (H : Type v) [Group H] (g : EdgeLabeling sampleK.{u} H) :
    ∃ φ, error 2 g.extend φ ≤ defect 2 g.extend := by
  have h := exists_weighted_common_potential 2 (by omega) symmetry.{u,0} sample_pure
    sample_transitive.{u,0} 1 cone H g
  simpa using h

example : let a := Equiv.swap (0 : Fin 3) 1
    let b := Equiv.swap (1 : Fin 3) 2
    let c := (a * b)⁻¹
    a * b * c = 1 ∧ c * b * a ≠ 1 := by
  dsimp only
  constructor
  · exact mul_inv_cancel _
  · intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
    norm_num [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0

end
end ChamberConeRepairCheck
