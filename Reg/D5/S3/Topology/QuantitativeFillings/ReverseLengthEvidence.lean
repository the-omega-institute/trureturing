import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.QuantitativeFillings.CountedDeformation

/-! Reverse length is observed on the full family of actual face paths. -/

namespace Reg.D5.S3.Topology.QuantitativeFillings.CountedDeformation
open _root_.D5.S3.Topology.QuantitativeFillings
open _root_.D5.S3.Topology.BarycentricGraphDistance (Vertex)
open _root_.D5.S3.ConceptDynamics.InformationEscape
open Quiver
universe u
noncomputable section

namespace ReverseLength

structure Inputs where
  V : Type u
  K : PreAbstractSimplicialComplex V
  x : Vertex K
  y : Vertex K

def signature : DependentFamily.Signature where
  Params := Inputs.{u}
  State := fun P => FacePath P.K P.x P.y
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature (fun _ _ p => p.reverse.length) (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature.{u}
  Law := fun r => ∀ P p, r.readout () P p = p.length

def sourceScope : Prop := type_of% (@_root_.D5.S3.Topology.QuantitativeFillings.length_reverse.{u})

theorem bridge : sourceScope.{u} ↔ arena.{u}.Law actual := by
  constructor
  · intro h P p
    exact @h P.V P.K P.x P.y p
  · intro h V K x y p
    exact h ⟨V, K, x, y⟩ p

def pointComplex : PreAbstractSimplicialComplex (ULift.{u} Unit) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩

def point : Vertex pointComplex.{u} := ⟨ULift.up (), Finset.singleton_nonempty _⟩
def sample : Inputs.{u} := ⟨ULift.{u} Unit, pointComplex, point, point⟩

def erased : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature (fun _ _ _ => (0 : ℕ)) (fun a => nomatch a)

theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have hz := h sample (stay point).toPath
  change (0 : ℕ) = 1 at hz
  exact Nat.zero_ne_one hz

def family : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@_root_.D5.S3.Topology.QuantitativeFillings.length_reverse.{u}),
    erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit _ j i)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    refine ⟨sample, .nil, (stay point).toPath, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

#print axioms family
end ReverseLength
end
end Reg.D5.S3.Topology.QuantitativeFillings.CountedDeformation
