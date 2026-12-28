import OmegaMath.Algebra.Ring.Division
import OmegaMath.Algebra.Ring.Idempotent
import OmegaMath.Data.Finite.Functions
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! The ring with two elements and the type with one point, in every universe. These data refute the
rejected realizations in registrations of statements about finite rings and finite sets of axes. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.Support.FiniteRings.TwoElementRing

open Omega (AxisChoice FiniteIndex RingOps)
open Omega.FiniteCount

noncomputable section

universe u v w

/-- A bit in the universe `u`. -/
abbrev Bit : Type u := ULift.{u} Bool

/-- The type with one point in the universe `v`. -/
abbrev Point : Type v := PUnit.{v + 1}

/-- The bits with exclusive or and conjunction. -/
abbrev ring : RingOps Bit.{u} Eq :=
  ⟨fun b => ⟨b⟩, fun a b => ⟨Bool.xor a.down b.down⟩, fun a b => ⟨a.down && b.down⟩, fun a => a⟩

theorem laws : ring.{u}.Laws := by
  refine ⟨⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h g => h.trans g⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ _ _ _ rfl rfl; rfl
  · rintro _ _ _ _ rfl rfl; rfl
  · rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl

theorem zero_ne_one : ¬ (⟨false⟩ : Bit.{u}) = ⟨true⟩ := fun h =>
  Bool.noConfusion (congrArg ULift.down h)

theorem division : ring.{u}.IsDivision := by
  refine ⟨fun h => zero_ne_one h.symm, ?_⟩
  rintro ⟨a⟩ nonzero
  cases a
  · exact absurd rfl nonzero
  · exact ⟨⟨true⟩, rfl⟩

theorem only_trivial : ring.{u}.OnlyTrivialIdempotents := by
  rintro ⟨a⟩ _
  cases a
  · exact .inl rfl
  · exact .inr rfl

theorem central : ring.{u}.CentralIdempotents := by
  rintro ⟨a⟩ _ ⟨b⟩
  cases a <;> cases b <;> rfl

/-- Both bits are idempotent. -/
theorem idempotent_count : HasCount ring.{u}.eqv ring.{u}.IsIdempotent 2 := by
  refine ⟨[⟨false⟩, ⟨true⟩], ⟨?_, ?_, ?_⟩, rfl⟩
  · rintro ⟨a⟩ _
    cases a <;> rfl
  · exact ⟨fun b m => by rcases List.mem_singleton.1 m with rfl; exact zero_ne_one,
      fun _ m => absurd m List.not_mem_nil, trivial⟩
  · rintro ⟨a⟩ _
    cases a
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

theorem numbering : HasNumbering ring.{u}.eqv 2 := by
  refine ⟨fun a => bif a.down then .succ .zero else .zero,
    fun i => match i with
      | .zero => ⟨false⟩
      | .succ _ => ⟨true⟩, ?_, ?_, ?_⟩
  · rintro _ _ rfl; rfl
  · rintro ⟨a⟩; cases a <;> rfl
  · intro i
    match i with
    | .zero => rfl
    | .succ .zero => rfl

theorem point_numbering : HasNumbering (@Eq Point.{v}) 1 := by
  refine ⟨fun _ => .zero, fun _ => ⟨⟩, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
  intro i
  match i with
  | .zero => rfl

theorem point_choice {B : Type w} : AxisChoice Point.{v} B := fun _ h =>
  let ⟨b, hb⟩ := h ⟨⟩
  ⟨fun _ => b, fun _ => hb⟩

end

end Reg.Support.FiniteRings.TwoElementRing
