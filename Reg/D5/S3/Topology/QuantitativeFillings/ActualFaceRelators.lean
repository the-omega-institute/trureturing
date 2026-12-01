import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.QuantitativeFillings.ActualFaceRelators

/-! The observation keeps the complete signed-certificate proposition on each list.
The existential law retains all coefficient groups after the same free list. -/
namespace Reg.D5.S3.Topology.QuantitativeFillings.ActualFaceRelators
open _root_.D5.S3.Topology.QuantitativeFillings
open _root_.D5.S3.Topology.QuantitativeFillings.ActualFaceRelators
open _root_.D5.S3.Topology.BarycentricGraphDistance (Vertex oneSkeleton)
open _root_.D5.S3.ConceptDynamics.InformationEscape
open Quiver
universe u v
noncomputable section
local instance actualFaceDecidableEq (W : Type*) : DecidableEq W := Classical.decEq W

structure Inputs where
  V : Type u
  order : LinearOrder V
  K : PreAbstractSimplicialComplex V
  x : Vertex K
  y : Vertex K
  p : FacePath K x y
  q : FacePath K x y
  n : ℕ

def certificate (P : Inputs.{u})
    (L : @List (@Occurrence P.V P.order P.K)) : Prop :=
  letI := P.order
  L.length = P.n ∧ (L.map factor).prod = word P.p * (word P.q)⁻¹ ∧
    ∀ (H : Type v) [Group H] (g : Vertex P.K → Vertex P.K → H),
      (∀ a, g a a = 1) →
      (∀ a b, (oneSkeleton P.K).Adj a b → g b a = (g a b)⁻¹) →
      (L.map (evaluatedFactor g)).prod =
        P.p.weightOfEPs g * (P.q.weightOfEPs g)⁻¹

def signature : DependentFamily.Signature where
  Params := Inputs.{u}
  State := fun P => @List (@Occurrence P.V P.order P.K)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature
    (fun _ P L => @decide (certificate.{u,v} P L) (Classical.propDecidable _))
    (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature.{u}
  Law := fun r => ∀ P, Deformation P.p P.q P.n → ∃ L, r.readout () P L = true

def sourceScope : Prop :=
  type_of% (@ActualFaceRelators.signed_actual_face_factorization.{u,v})

theorem bridge : sourceScope.{u,v} ↔ arena.{u}.Law actual.{u,v} := by
  classical
  constructor
  · intro h P hd
    let _ := P.order
    obtain ⟨L, hL⟩ := @h P.V P.order P.K P.x P.y P.p P.q P.n hd
    exact ⟨L, decide_eq_true hL⟩
  · intro h V inst K x y p q n hd
    obtain ⟨L, hL⟩ := h ⟨V, inst, K, x, y, p, q, n⟩ hd
    have hc : certificate.{u,v} ⟨V, inst, K, x, y, p, q, n⟩ L :=
      @of_decide_eq_true _ (Classical.propDecidable _) hL
    exact ⟨L, hc⟩

/-- The actual positive law uses the original complete theorem telescope. -/
theorem actual_law : arena.{u}.Law actual.{u,v} :=
  bridge.mp (@ActualFaceRelators.signed_actual_face_factorization.{u,v})

#print axioms ActualFaceRelators.signed_actual_face_factorization
#print axioms bridge
#print axioms actual_law

end
end Reg.D5.S3.Topology.QuantitativeFillings.ActualFaceRelators
