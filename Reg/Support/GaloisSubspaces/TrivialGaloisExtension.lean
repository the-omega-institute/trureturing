import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Trace.Basic

/-! The field with two elements in two arbitrary universes, as a Galois extension of degree one.
Several registrations use it as a concrete instance of a cyclic extension. -/

set_option autoImplicit false

namespace Reg.Support.GaloisSubspaces.TrivialGaloisExtension

universe u v

/-- The field with two elements in an arbitrary universe. -/
def F2 : Type u := ULift.{u} (ZMod 2)

noncomputable instance : Field F2.{u} := inferInstanceAs (Field (ULift.{u} (ZMod 2)))

instance : Finite F2.{u} := inferInstanceAs (Finite (ULift.{u} (ZMod 2)))

instance charP : CharP F2.{u} 2 :=
  charP_of_injective_ringHom
    (f := (ULift.ringEquiv.symm : ZMod 2 ≃+* ULift.{u} (ZMod 2)).toRingHom)
    (ULift.ringEquiv.symm : ZMod 2 ≃+* ULift.{u} (ZMod 2)).injective 2

instance expChar : ExpChar F2.{u} 2 := ExpChar.prime Nat.prime_two

theorem natCard : Nat.card F2.{u} = 2 := by
  rw [show Nat.card F2.{u} = Nat.card (ZMod 2) from Nat.card_congr Equiv.ulift, Nat.card_zmod]

theorem eq_zero_or_one (x : F2.{u}) : x = 0 ∨ x = 1 := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact (h x.down).imp (fun h => congrArg ULift.up h) fun h => congrArg ULift.up h

/-- The field with two elements in one universe as an algebra over itself in another one.  The low
priority keeps the usual structure when the two universes agree. -/
noncomputable instance (priority := 100) algebra : Algebra F2.{u} F2.{v} :=
  RingHom.toAlgebra ((ULift.ringEquiv.symm : ZMod 2 ≃+* ULift.{v} (ZMod 2)).toRingHom.comp
    (ULift.ringEquiv : ULift.{u} (ZMod 2) ≃+* ZMod 2).toRingHom)

theorem algebraMap_apply (x : F2.{u}) : algebraMap F2.{u} F2.{v} x = ULift.up x.down := rfl

theorem algebraMap_bijective : Function.Bijective (algebraMap F2.{u} F2.{v}) :=
  ⟨(algebraMap F2.{u} F2.{v}).injective, fun y => ⟨ULift.up y.down, rfl⟩⟩

/-- The structure map is an isomorphism. -/
noncomputable def algEquiv : F2.{u} ≃ₐ[F2.{u}] F2.{v} :=
  AlgEquiv.ofBijective (Algebra.ofId F2.{u} F2.{v}) algebraMap_bijective

instance isGalois : IsGalois F2.{u} F2.{v} := IsGalois.of_algEquiv algEquiv.{u, v}

theorem finrank_eq_one : Module.finrank F2.{u} F2.{v} = 1 := by
  rw [← algEquiv.{u, v}.toLinearEquiv.finrank_eq, Module.finrank_self]

instance : Module.Finite F2.{u} F2.{v} :=
  Module.finite_of_finrank_pos (finrank_eq_one.{u, v} ▸ Nat.one_pos)

universe w

instance : IsScalarTower F2.{u} F2.{w} F2.{v} := IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The Galois group is trivial. -/
theorem eq_one (τ : Gal(F2.{v}/F2.{u})) : τ = 1 := by
  ext y
  obtain ⟨x, rfl⟩ := algebraMap_bijective.{u, v}.2 y
  rw [AlgEquiv.commutes, AlgEquiv.commutes]

theorem mem_zpowers (τ : Gal(F2.{v}/F2.{u})) :
    τ ∈ Subgroup.zpowers (1 : Gal(F2.{v}/F2.{u})) := by
  rw [eq_one τ]
  exact one_mem _

theorem sub_one : (1 : Gal(F2.{v}/F2.{u})).toLinearMap - 1 = 0 := by
  refine LinearMap.ext fun x => ?_
  exact sub_self x

theorem ker_pow_zero :
    LinearMap.ker (((1 : Gal(F2.{v}/F2.{u})).toLinearMap - 1) ^ 0) = ⊥ := by
  rw [pow_zero]
  exact LinearMap.ker_id

theorem ker_pow_one :
    LinearMap.ker (((1 : Gal(F2.{v}/F2.{u})).toLinearMap - 1) ^ 1) = ⊤ := by
  rw [pow_one, sub_one]
  exact LinearMap.ker_zero

theorem finrank_ker_pow_zero :
    Module.finrank F2.{u} (LinearMap.ker (((1 : Gal(F2.{v}/F2.{u})).toLinearMap - 1) ^ 0)) = 0 := by
  rw [ker_pow_zero, finrank_bot]

theorem finrank_ker_pow_one :
    Module.finrank F2.{u} (LinearMap.ker (((1 : Gal(F2.{v}/F2.{u})).toLinearMap - 1) ^ 1)) = 1 := by
  rw [ker_pow_one, finrank_top, finrank_eq_one]

theorem eq_top_of_one_mem {V : Submodule F2.{u} F2.{v}} (h : (1 : F2.{v}) ∈ V) : V = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rcases eq_zero_or_one x with rfl | rfl
  exacts [V.zero_mem, h]

/-- Replacing the identity by the constant function `1` changes the number of invariant
subspaces. -/
theorem card_subspaces_ne {f : F2.{v} → F2.{v}} (hf : ∀ x, f x = x) :
    Nat.card {V : Submodule F2.{u} F2.{v} // ∀ x ∈ V, (1 : F2.{v}) ∈ V} ≠
      Nat.card {V : Submodule F2.{u} F2.{v} // ∀ x ∈ V, f x ∈ V} := by
  have : Finite (Submodule F2.{u} F2.{v}) := Finite.of_injective _ SetLike.coe_injective
  have h1 : Subsingleton {V : Submodule F2.{u} F2.{v} // ∀ x ∈ V, (1 : F2.{v}) ∈ V} :=
    ⟨fun V W => Subtype.ext ((eq_top_of_one_mem (V.2 0 V.1.zero_mem)).trans
      (eq_top_of_one_mem (W.2 0 W.1.zero_mem)).symm)⟩
  have h2 : Nontrivial {V : Submodule F2.{u} F2.{v} // ∀ x ∈ V, f x ∈ V} :=
    ⟨⟨⊥, fun x hx => (hf x).symm ▸ hx⟩, ⟨⊤, fun _ _ => Submodule.mem_top⟩,
      fun h => bot_ne_top (congrArg Subtype.val h)⟩
  exact ((Finite.card_le_one_iff_subsingleton.2 h1).trans_lt Finite.one_lt_card).ne

theorem pow_two_eq (x : F2.{u}) : x ^ 2 = x := by
  rcases eq_zero_or_one x with rfl | rfl <;> simp

theorem pow_natCard_eq (x : F2.{v}) : x ^ Nat.card F2.{u} = x := by
  rw [natCard, pow_two_eq]

/-- The coordinate of a word of length `k` at position `i`. -/
noncomputable def coord {k : ℕ} (i : Fin k) : (Fin k → F2.{u}) →ₗ[F2.{u}] F2.{v} :=
  (Algebra.linearMap F2.{u} F2.{v}).comp (LinearMap.proj i)

theorem coord_apply {k : ℕ} (i : Fin k) (w : Fin k → F2.{u}) :
    coord.{u, v} i w = algebraMap F2.{u} F2.{v} (w i) := rfl

theorem coord_injective : Function.Injective (coord.{u, v} (0 : Fin 1)) := fun w v h => by
  funext i
  rw [Subsingleton.elim i 0]
  exact algebraMap_bijective.1 h

theorem coord_bijective : Function.Bijective (coord.{u, v} (0 : Fin 1)) := by
  refine ⟨coord_injective, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := algebraMap_bijective.{u, v}.2 y
  exact ⟨fun _ => x, rfl⟩

/-! The same field over the integers modulo two. -/

noncomputable instance algebraZMod : Algebra (ZMod 2) F2.{v} :=
  inferInstanceAs (Algebra (ZMod 2) (ULift.{v} (ZMod 2)))

noncomputable def equivZMod : ZMod 2 ≃ₗ[ZMod 2] F2.{v} :=
  (ULift.moduleEquiv : ULift.{v} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).symm

theorem finrank_zmod : Module.finrank (ZMod 2) F2.{v} = 1 := by
  rw [← equivZMod.finrank_eq, Module.finrank_self]

/-- The digit of a word of length one. -/
noncomputable def digit : (Fin 1 → ZMod 2) →ₗ[ZMod 2] F2.{v} :=
  equivZMod.toLinearMap.comp (LinearMap.proj 0)

theorem digit_bijective : Function.Bijective digit.{v} := by
  refine ⟨fun w v h => ?_, fun y => ?_⟩
  · funext i
    rw [Subsingleton.elim i 0]
    exact equivZMod.injective h
  · obtain ⟨x, rfl⟩ := equivZMod.surjective y
    exact ⟨fun _ => x, rfl⟩

end Reg.Support.GaloisSubspaces.TrivialGaloisExtension
