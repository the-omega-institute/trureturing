import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.QuantitativeFillings.ChamberConeRepair
import Mathlib.GroupTheory.Perm.Fin

/-! The dependent audit retains arbitrary actual complexes and arbitrary coefficient groups. -/

namespace Reg.D5.S3.Topology.QuantitativeFillings.ChamberConeRepair

open _root_.D5.S3.Topology.QuantitativeFillings
open _root_.D5.S3.Topology.QuantitativeFillings.ChamberConeRepair
open _root_.D5.S3.Topology.BarycentricGraphDistance (Vertex oneSkeleton)
open _root_.D5.S3.ConceptDynamics.InformationEscape
open Quiver
open scoped BigOperators

universe u v w
noncomputable section
local instance classicalEq (α : Type*) : DecidableEq α := Classical.decEq α
local instance classicalProp (p : Prop) : Decidable p := Classical.propDecidable p

structure Inputs where
  V : Type u
  K : PreAbstractSimplicialComplex V
  Γ : Type w
  group : Group Γ
  action : @MulAction Γ (Vertex K) group.toMonoid
  vertices : Fintype (Vertex K)
  finiteGroup : Finite Γ
  d : ℕ
  dimension : 2 ≤ d
  symmetry : @SimplicialAction V K Γ group action
  pure : Pure K d
  chambers : Nonempty (Faces K (d + 1))
  transitive : ∀ c c' : Faces K (d + 1), ∃ a : Γ, symmetry.onFaces a (d + 1) c = c'
  R : ℕ
  cone : Cone K R
  H : Type v
  coefficients : Group H

attribute [instance] Inputs.group Inputs.action Inputs.vertices Inputs.finiteGroup
  Inputs.chambers Inputs.coefficients

def signature : DependentFamily.Signature where
  Params := Inputs.{u,v,w}
  State := fun P => @EdgeLabeling P.V P.K P.H P.coefficients
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature.{u,v,w} :=
  DependentFamily.realize signature (fun _ P g =>
    letI := P.vertices
    letI := P.coefficients
    defect P.d g.extend) (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature.{u,v,w}
  Law := fun r => ∀ P,
    letI := P.vertices
    letI := P.coefficients
    ∀ g, ∃ φ : Vertex P.K → P.H,
      error P.d g.extend φ ≤ ((P.d + 1).choose 3 : ℚ) * P.R * r.readout () P g

def sourceScope : Prop :=
  type_of% (@_root_.D5.S3.Topology.QuantitativeFillings.ChamberConeRepair.exists_weighted_common_potential.{u,v,w})

theorem bridge : sourceScope.{u,v,w} ↔ arena.{u,v,w}.Law actual := by
  constructor
  · intro h P g
    exact @h P.V P.K P.Γ P.group P.action P.vertices P.finiteGroup P.d P.dimension
      P.symmetry P.pure P.chambers P.transitive P.R P.cone P.H P.coefficients g
  · intro h V K Γ group action vertices finiteGroup d hd symmetry pure chambers transitive R C H groupH g
    exact h ⟨V,K,Γ,group,action,vertices,finiteGroup,d,hd,symmetry,pure,chambers,
      transitive,R,C,H,groupH⟩ g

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
    a * b * c = 1 ∧ c * b * a ≠ 1 := by decide

end
end Reg.D5.S3.Topology.QuantitativeFillings.ChamberConeRepair
