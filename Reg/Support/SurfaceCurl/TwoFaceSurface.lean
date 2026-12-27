import OmegaMath.Topology.Surface.FaceRemoval
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! One edge between two faces and the group with two elements, in every universe. These data refute
the rejected realizations in the registrations of surface theorems. -/

compile_only_with_mathlib

namespace Reg.Support.SurfaceCurl.TwoFaceSurface

open Omega (Enumeration EqTest GroupOps Multigraph)

noncomputable section

universe u v w

/-- The two bits with exclusive or. -/
abbrev bits : GroupOps (ULift.{w} Bool) Eq :=
  ⟨fun _ => ⟨false⟩, fun a b => ⟨Bool.xor a.down b.down⟩, fun a => a⟩

theorem bits_laws : bits.{w}.CommLaws := by
  refine ⟨⟨⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h g => h.trans g⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ _ _ _ rfl rfl; rfl
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl
  · rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl

/-- The nonzero element of the group. -/
abbrev one : ULift.{w} Bool := ⟨true⟩

/-- The equality test for the two faces. -/
abbrev test : EqTest (ULift.{v} Bool) where
  same a b := Bool.xor a.down (!b.down)
  same_iff := by
    rintro ⟨a⟩ ⟨b⟩
    cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

/-- The two faces. -/
abbrev faces : Enumeration (ULift.{v} Bool) where
  test := test
  list := [⟨false⟩, ⟨true⟩]
  once := by rintro ⟨a⟩; cases a <;> rfl

/-- One edge whose left face is `false` and whose right face is `true`. -/
abbrev surface : Multigraph PUnit.{u + 1} (ULift.{v} Bool) where
  edges := ⟨⟨fun _ _ => true, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩, [⟨⟩], fun _ => rfl⟩
  test := test
  source _ := ⟨false⟩
  target _ := ⟨true⟩

/-- The two faces are linked. -/
theorem linked (f g : ULift.{v} Bool) : surface.{u, v}.Linked f g := by
  have h : surface.{u, v}.Linked ⟨false⟩ ⟨true⟩ := .edge PUnit.unit
  rcases f with ⟨_ | _⟩ <;> rcases g with ⟨_ | _⟩
  · exact .refl _
  · exact h
  · exact h.symm
  · exact .refl _

/-- The curl of the function with value one on the edge is one at both faces. -/
theorem curl_one (f : ULift.{v} Bool) :
    surface.{u, v}.curl bits.{w} (fun _ => one) f = one := by
  rcases f with ⟨_ | _⟩ <;> rfl

/-- The function with value one at both faces sums to zero over every linked class. -/
theorem classSum_one (f : ULift.{v} Bool) :
    surface.{u, v}.classSum bits.{w} faces f (fun _ => one) = bits.{w}.zero := by
  rcases f with ⟨_ | _⟩ <;> rfl

theorem bit_ne_zero : one.{w} ≠ bits.{w}.zero := by
  intro h; cases h

end

end Reg.Support.SurfaceCurl.TwoFaceSurface
