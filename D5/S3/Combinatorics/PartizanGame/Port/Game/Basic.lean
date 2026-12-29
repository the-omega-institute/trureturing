/- GID: D5/S3/Combinatorics/PartizanGame/Port/Game/Basic
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ported combinatorial-game quotient and ordered-group foundations. -/

/- Ported from vihdzp/combinatorial-games at immutable commit dc11058704f15d954193ec8d778d0bc67b6c839d.
   Modified by trureturing on 2026-12-29 for the D5/S3/Combinatorics/PartizanGame route and the pinned repository toolchain.
   Modified to retain the additive order, with unused multiplicative and classification material omitted.
   Retirement condition: when this repository's pinned mathlib revision directly provides the equivalent Conway game quotient and the imported declarations used by LiangOctal.heap_even, retire this port and replace its imports with that pinned declaration.
   Copyright (c) 2025 upstream contributors. All rights reserved.
   Released under the Apache License, Version 2.0.
-/

/-
Copyright (c) 2025 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios, Reid Barton, Mario Carneiro, Isabel Longbottom, Kim Morrison,
Apurva Nakade, Yuyang Zhao
-/
module

public import D5.S3.Combinatorics.PartizanGame.Port.Game.IGame
public import Mathlib.Algebra.Order.Monoid.Defs


/-!
# Combinatorial games

The Conway equivalence quotient of well-founded pre-games carries an ordered additive group.
-/

universe u

@[expose] public noncomputable section

open IGame Set Pointwise

/-- Games up to equivalence.

If `x` and `y` are combinatorial games (`IGame`), we say that `x ≈ y` when both `x ≤ y` and `y ≤ x`.
Broadly, this means neither player has a preference in playing either game, as a component of a
larger game. This is the standard meaning of `x = y` in the literature, though it is not a strict
equality, e.g. `{0, 1 | 0}` and `{1 | 0}` are equivalent, but not identical as the former has an
extra move for Left.

In particular, note that a `Game` has no well-defined notion of left and right options. This means
you should prefer `IGame` when analyzing specific games. -/
def Game : Type (u + 1) :=
  Antisymmetrization IGame (· ≤ ·)

namespace Game

/-- The quotient map from `IGame` into `Game`. -/
def mk (x : IGame) : Game := Quotient.mk _ x
theorem mk_eq_mk {x y : IGame} : mk x = mk y ↔ x ≈ y := Quotient.eq

alias ⟨_, mk_eq⟩ := mk_eq_mk

@[cases_eliminator]
theorem ind {motive : Game → Prop} (mk : ∀ y, motive (mk y)) (x : Game) : motive x :=
  Quotient.ind mk x

/-- Choose an element of the equivalence class using the axiom of choice. -/
@[no_expose] def out (x : Game) : IGame := Quotient.out x
@[simp] theorem out_eq (x : Game) : mk x.out = x := Quotient.out_eq x

theorem mk_out_equiv (x : IGame) : (mk x).out ≈ x := Quotient.mk_out (s := AntisymmRel.setoid ..) x
theorem equiv_mk_out (x : IGame) : x ≈ (mk x).out := (mk_out_equiv x).symm

/-- Construct a `Game` from its left and right sets.

Note that although this function is well-defined, this function isn't injective, nor do equivalence
classes in `Game` have a canonical representative. -/
instance : OfSets Game.{u} fun _ ↦ True where
  ofSets st _ := mk !{fun p ↦ out '' (st p)}

theorem mk_ofSets' (st : Player → Set IGame.{u}) [Small.{u} (st left)] [Small.{u} (st right)] :
    mk !{st} = !{fun p ↦ mk '' st p} := by
  refine mk_eq <| IGame.equiv_of_exists ?_ ?_ ?_ ?_ <;>
    simpa using fun a ha ↦ ⟨a, ha, equiv_mk_out a⟩

@[simp]
theorem mk_ofSets (s t : Set IGame.{u}) [Small.{u} s] [Small.{u} t] :
    mk !{s | t} = !{mk '' s | mk '' t} := by
  rw [mk_ofSets']
  simp_rw [Player.apply_cases]

private theorem ofSets_cases (s t : Set Game.{u}) [Small.{u} s] [Small.{u} t] :
    !{s | t} = mk !{out '' s | out '' t} := by
  simp [mk_ofSets, image_image]

instance : Zero Game := ⟨mk 0⟩
instance : Add Game := ⟨Quotient.map₂ (· + ·) @add_congr⟩
instance : Neg Game := ⟨Quotient.map (-·) @neg_congr⟩
instance : Sub Game := ⟨Quotient.map₂ (· - ·) @sub_congr⟩
instance : PartialOrder Game := inferInstanceAs (PartialOrder (Antisymmetrization ..))
instance : Inhabited Game := ⟨0⟩
instance : NSMul Game := ⟨fun n => Quotient.map (n • ·) (@nsmul_congr n)⟩
instance : ZSMul Game := ⟨fun n => Quotient.map (n • ·) (@zsmul_congr n)⟩

instance : AddCommGroup Game where
  zero_add := by rintro ⟨x⟩; exact congr(mk $(zero_add _))
  add_zero := by rintro ⟨x⟩; exact congr(mk $(add_zero _))
  add_comm := by rintro ⟨x⟩ ⟨y⟩; exact congr(mk $(add_comm _ _))
  add_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact congr(mk $(add_assoc _ _ _))
  neg_add_cancel := by rintro ⟨a⟩; exact mk_eq (neg_add_equiv _)
  nsmul_zero := by rintro ⟨a⟩; rfl
  nsmul_succ := by rintro n ⟨a⟩; rfl
  zsmul_zero' := by rintro ⟨a⟩; rfl
  zsmul_succ' := by rintro n ⟨a⟩; rfl
  zsmul_neg' := by rintro n ⟨a⟩; rfl
  sub_eq_add_neg := by rintro ⟨a⟩ ⟨b⟩; rfl

instance : IsOrderedAddMonoid Game where
  add_le_add_left := by rintro ⟨a⟩ ⟨b⟩ h ⟨c⟩; exact add_le_add_left (α := IGame) h _

@[simp] theorem mk_zero : mk 0 = 0 := rfl
@[simp] theorem mk_add (x y : IGame) : mk (x + y) = mk x + mk y := rfl
@[simp] theorem mk_neg (x : IGame) : mk (-x) = -mk x := rfl
@[simp] theorem mk_sub (x y : IGame) : mk (x - y) = mk x - mk y := rfl
@[simp] theorem mk_nsmul (n : Nat) (x : IGame) : mk (n • x) = n • mk x := rfl
@[simp] theorem mk_zsmul (n : Int) (x : IGame) : mk (n • x) = n • mk x := rfl

@[simp] theorem mk_le_mk {x y : IGame} : mk x ≤ mk y ↔ x ≤ y := .rfl
@[simp] theorem mk_lt_mk {x y : IGame} : mk x < mk y ↔ x < y := .rfl
@[simp] theorem mk_fuzzy_mk {x y : IGame} : mk x ‖ mk y ↔ x ‖ y := .rfl




theorem zero_def : (0 : Game) = !{fun _ ↦ ∅} := by apply (mk_ofSets' ..).trans; simp

@[simp] theorem mk_eq_zero {x : IGame} : mk x = 0 ↔ x ≈ 0 := mk_eq_mk
@[simp] theorem zero_eq_mk {x : IGame} : 0 = mk x ↔ 0 ≈ x := mk_eq_mk

theorem lf_ofSets_of_mem_left {s t : Set Game.{u}} [Small.{u} s] [Small.{u} t] {x : Game.{u}}
    (h : x ∈ s) : x ⧏ !{s | t} := by
  rw [ofSets_cases]
  have : x.out ∈ !{out '' s | out '' t}ᴸ := by simpa using mem_image_of_mem _ h
  simpa [← mk_le_mk] using left_lf this

theorem ofSets_lf_of_mem_right {s t : Set Game.{u}} [Small.{u} s] [Small.{u} t] {x : Game.{u}}
    (h : x ∈ t) : !{s | t} ⧏ x := by
  rw [ofSets_cases]
  have : x.out ∈ !{out '' s | out '' t}ᴿ := by simpa using mem_image_of_mem _ h
  simpa [← mk_le_mk] using lf_right this

theorem ofSets_le_ofSets_iff {s₁ t₁ s₂ t₂ : Set Game.{u}}
    [Small.{u} s₁] [Small.{u} t₁] [Small.{u} s₂] [Small.{u} t₂] :
    !{s₁ | t₁} ≤ !{s₂ | t₂} ↔ (∀ z ∈ s₁, z ⧏ !{s₂ | t₂}) ∧ (∀ z ∈ t₂, !{s₁ | t₁} ⧏ z) := by
  apply IGame.le_iff_forall_lf.trans
  simp_rw [moves_ofSets, forall_mem_image]
  congr! <;>
  · rw [← Game.mk_le_mk, out_eq]
    rfl

theorem ofSets_lf_ofSets_iff {s₁ t₁ s₂ t₂ : Set Game.{u}}
    [Small.{u} s₁] [Small.{u} t₁] [Small.{u} s₂] [Small.{u} t₂] :
    !{s₁ | t₁} ⧏ !{s₂ | t₂} ↔ (∃ z ∈ s₂, !{s₁ | t₁} ≤ z) ∨ (∃ z ∈ t₁, z ≤ !{s₂ | t₂}) := by
  rw [ofSets_le_ofSets_iff]
  push +distrib Not
  rfl

end Game
end
