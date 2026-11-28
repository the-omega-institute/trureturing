/- GID: D5/S3/Arith/ResidueRings/MesyanPrimeQuantale
   generality: I
   mirror-B: D5/B/S3/Arith/ResidueRings/MesyanPrimeQuantale
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Classifies additive-submonoid quantales of unital rings of prime characteristic in every dimension. -/

import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Submonoid.Pointwise
import Mathlib.Data.Fintype.Option
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import OmegaBuild.Commands

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Additive-submonoid quantales in prime characteristic

This is the prime-characteristic classification for Question 33 of Mesyan's
*Quantales Arising From Rings*. A multiplicative order isomorphism preserves
the joins and the product of Definition 4. A projective line recovers the
prime when the additive-submonoid lattice has more than one atom. Dimension
one accounts for the prime-field exception, while in dimension two the
products of atoms distinguish the three algebra models. In rank at least
three, the order isomorphism lifts to a linear equivalence, and normalization
at the unit recovers ring multiplication. This last argument covers infinite
rank.
-/

open scoped LinearAlgebra.Projectivization Pointwise
open Module Submodule

namespace D5.S3.Arith.ResidueRings.MesyanPrimeQuantale

local instance (priority := low) primeAlgebra {n : ℕ} {R : Type*} [Ring R] [CharP R n] :
    Algebra (ZMod n) R := ZMod.algebra R n

/-! ## Additive submonoids and scalar spans -/

private def addSubmonoidToAddSubgroup
    {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module (ZMod n) M]
    (P : AddSubmonoid M) : AddSubgroup M where
  __ := P
  neg_mem' := by
    intro x hx
    have hn : n • x = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (R := ZMod n), ZMod.natCast_self, zero_smul]
    have hpred : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
    have hsum : (n - 1) • x + x = 0 := by
      calc
        _ = (n - 1 + 1) • x := by rw [add_nsmul, one_nsmul]
        _ = 0 := hpred ▸ hn
    rw [← eq_neg_of_add_eq_zero_left hsum]
    change (n - 1) • x ∈ P
    exact nsmul_mem (show x ∈ P from hx) (n - 1)

/-- This order isomorphism works for every positive modulus. -/
private def addSubmonoidZModOrderIso (n : ℕ) [NeZero n]
    (M : Type*) [AddCommGroup M] [Module (ZMod n) M] :
    AddSubmonoid M ≃o Submodule (ZMod n) M :=
  (show AddSubmonoid M ≃o AddSubgroup M from
    { toFun := addSubmonoidToAddSubgroup (n := n)
      invFun := AddSubgroup.toAddSubmonoid
      left_inv := fun _ => rfl
      right_inv := fun _ => SetLike.ext fun _ => Iff.rfl
      map_rel_iff' := Iff.rfl }).trans (AddSubgroup.toZModSubmodule n)

private theorem addSubmonoidZModOrderIso_closure (n : ℕ) [NeZero n]
    {M : Type*} [AddCommGroup M] [Module (ZMod n) M] (s : Set M) :
    addSubmonoidZModOrderIso n M (AddSubmonoid.closure s) = Submodule.span (ZMod n) s := by
  apply le_antisymm
  · change AddSubmonoid.closure s ≤ (Submodule.span (ZMod n) s).toAddSubmonoid
    exact AddSubmonoid.closure_le.mpr Submodule.subset_span
  · exact Submodule.span_le.mpr AddSubmonoid.subset_closure

section Ring

variable (n : ℕ) [NeZero n] {R : Type*} [Ring R] [CharP R n]

private theorem addSubmonoidZModOrderIso_mul (P Q : AddSubmonoid R) :
    addSubmonoidZModOrderIso n R (P * Q) =
      addSubmonoidZModOrderIso n R P * addSubmonoidZModOrderIso n R Q := by
  apply (addSubmonoidZModOrderIso n R).symm.injective
  rw [OrderIso.symm_apply_apply]
  change P * Q = (addSubmonoidZModOrderIso n R P * addSubmonoidZModOrderIso n R Q).toAddSubmonoid
  rw [Submodule.mul_toAddSubmonoid]
  rfl

private theorem addSubmonoidZModOrderIso_one :
    addSubmonoidZModOrderIso n R (1 : AddSubmonoid R) = Submodule.span (ZMod n) {(1 : R)} := by
  rw [AddSubmonoid.one_eq_closure, addSubmonoidZModOrderIso_closure]

end Ring

/-! ## Recovering multiplication from a projective lift -/

private theorem proportional_of_pointwise_span_le
    {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (f g : E →ₗ[K] F)
    (h : ∀ x, g x ∈ Submodule.span K {f x}) :
    ∃ c : K, g = c • f := by
  classical
  have hzero (x : E) (hx : f x = 0) : g x = 0 := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h x)
    simpa [hx] using ha.symm
  by_cases hf : ∃ u, f u ≠ 0
  · obtain ⟨u, hu⟩ := hf
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h u)
    refine ⟨c, LinearMap.ext fun x => ?_⟩
    change g x = c • f x
    by_cases hx : f x ∈ Submodule.span K {f u}
    · obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hx
      have hg : g (x - d • u) = 0 := hzero _ (by simp [map_sub, map_smul, hd])
      have hg' : g x = d • g u := sub_eq_zero.mp (by simpa only [map_sub, map_smul] using hg)
      rw [hg', ← hc, ← hd, smul_smul, smul_smul, mul_comm d c]
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h x)
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (h (x + u))
      have hsum : a • f x + c • f u = b • f x + b • f u := by
        rw [ha, hc]
        simpa only [map_add, smul_add] using hb.symm
      have hd : (a - b) • f x = (b - c) • f u := calc
        _ = (a • f x + c • f u) - (b • f x + c • f u) := by rw [sub_smul]; abel
        _ = _ := by rw [hsum, sub_smul]; abel
      have hab : a - b = 0 := by
        by_contra hne
        apply hx
        refine Submodule.mem_span_singleton.mpr ⟨(a - b)⁻¹ * (b - c), ?_⟩
        rw [← smul_smul, ← hd, smul_smul, inv_mul_cancel₀ hne, one_smul]
      have hbc : b - c = 0 :=
        (smul_eq_zero.mp (by simpa [hab] using hd.symm)).resolve_right hu
      rw [← ha, sub_eq_zero.mp hab, sub_eq_zero.mp hbc]
  · refine ⟨0, LinearMap.ext fun x => ?_⟩
    have hx : f x = 0 := by
      by_contra hne
      exact hf ⟨x, hne⟩
    simpa using hzero x hx

private theorem eq_of_pointwise_span_eq_of_agree
    {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (f g : E →ₗ[K] F)
    (h : ∀ x, Submodule.span K {g x} = Submodule.span K {f x})
    {u : E} (hu : f u ≠ 0) (he : g u = f u) : g = f := by
  obtain ⟨c, rfl⟩ := proportional_of_pointwise_span_le f g
    (fun x => h x ▸ Submodule.mem_span_singleton_self (R := K) (g x))
  change c • f u = f u at he
  have hz : (c - 1) • f u = 0 := by rw [sub_smul, one_smul, he, sub_self]
  have hc : c = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hu)
  rw [hc, one_smul]

private theorem normalize_linear_equiv_at_point
    {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (e : E ≃ₗ[K] F)
    {u : E} {v : F}
    (h : e u ∈ Submodule.span K {v}) (he : e u ≠ 0) :
    ∃ f : E ≃ₗ[K] F, f u = v ∧
      ∀ x, Submodule.span K {f x} = Submodule.span K {e x} := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  have ha0 : a ≠ 0 := by
    intro h0
    exact he (by simpa [h0] using ha.symm)
  let f := e.trans (LinearEquiv.smulOfNeZero K F a⁻¹ (inv_ne_zero ha0))
  have hf (x : E) : f x = a⁻¹ • e x := rfl
  refine ⟨f, ?_, fun x => ?_⟩
  · rw [hf, ← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  · rw [hf, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero ha0))]

section Rings

variable {p : ℕ} [Fact p.Prime] {R S : Type*}
  [Ring R] [Ring S] [CharP R p] [CharP S p] [Nontrivial R]

private theorem normalize_ring_one (e : R ≃ₗ[ZMod p] S)
    (h : Submodule.span (ZMod p) {e 1} = Submodule.span (ZMod p) {(1 : S)}) :
    ∃ f : R ≃ₗ[ZMod p] S, f 1 = 1 ∧
      ∀ x, Submodule.span (ZMod p) {f x} = Submodule.span (ZMod p) {e x} := by
  exact normalize_linear_equiv_at_point e
    (h ▸ Submodule.mem_span_singleton_self (R := ZMod p) (e 1))
    (fun h0 => one_ne_zero (e.injective (h0.trans (map_zero e).symm)))

omit [Nontrivial R] in
/-- The exact multiplicativity step once there is a linear lift of the point map. -/
private theorem ringEquiv_of_normalized_pointwise_product
    (f : R ≃ₗ[ZMod p] S) (hOne : f 1 = 1)
    (hPoint : ∀ x y : R, Submodule.span (ZMod p) {f (x * y)} =
      Submodule.span (ZMod p) {f x * f y}) :
    ∃ e : R ≃+* S, ∀ x, e x = f x := by
  have hMul (x y : R) : f (x * y) = f x * f y := by
    let g := f.toLinearMap.comp (LinearMap.mulLeft (ZMod p) x)
    let h := (LinearMap.mulLeft (ZMod p) (f x)).comp f.toLinearMap
    by_cases hx : x = 0
    · simp [hx]
    · have h₀ : h 1 ≠ 0 := by
        change f x * f 1 ≠ 0
        rw [hOne, mul_one]
        exact fun h0 => hx (f.injective (h0.trans (map_zero f).symm))
      have h₁ : g 1 = h 1 := by
        change f (x * 1) = f x * f 1
        simp [hOne]
      have he : g = h := eq_of_pointwise_span_eq_of_agree h g (hPoint x) h₀ h₁
      exact DFunLike.congr_fun he y
  exact ⟨{ f.toAddEquiv with map_mul' := hMul }, fun _ => rfl⟩

/-- Before normalizing, pointwise products are transported by span, including at zero. -/
private theorem ringEquiv_of_pointwise_linear_lift
    (e : R ≃ₗ[ZMod p] S)
    (hOne : Submodule.span (ZMod p) {e 1} = Submodule.span (ZMod p) {(1 : S)})
    (hPoint : ∀ x y : R, Submodule.span (ZMod p) {e (x * y)} =
      Submodule.span (ZMod p) {e x * e y}) :
    ∃ f : R ≃+* S, ∀ x, Submodule.span (ZMod p) {f x} =
      Submodule.span (ZMod p) {e x} := by
  obtain ⟨f, hf, hspan⟩ := normalize_ring_one e hOne
  have hMultiply (x y : R) : Submodule.span (ZMod p) {f (x * y)} =
      Submodule.span (ZMod p) {f x * f y} := by
    rw [hspan, hPoint]
    apply le_antisymm
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
        ((hspan x).symm ▸ Submodule.mem_span_singleton_self (R := ZMod p) (e x))
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
        ((hspan y).symm ▸ Submodule.mem_span_singleton_self (R := ZMod p) (e y))
      exact Submodule.mem_span_singleton.mpr ⟨a * b, by
        rw [← ha, ← hb, smul_mul_smul_comm]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
        (hspan x ▸ Submodule.mem_span_singleton_self (R := ZMod p) (f x))
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
        (hspan y ▸ Submodule.mem_span_singleton_self (R := ZMod p) (f y))
      exact Submodule.mem_span_singleton.mpr ⟨a * b, by
        rw [← ha, ← hb, smul_mul_smul_comm]⟩
  obtain ⟨g, hg⟩ := ringEquiv_of_normalized_pointwise_product f hf hMultiply
  exact ⟨g, fun x => by rw [hg, hspan]⟩

/-- A ring equivalence induces the specified order isomorphism once its point map lifts. -/
private theorem ringEquiv_of_lifted_submodule_iso
    (φ : Submodule (ZMod p) R ≃o Submodule (ZMod p) S)
    (hOne : φ (Submodule.span (ZMod p) {(1 : R)}) = Submodule.span (ZMod p) {(1 : S)})
    (hMul : ∀ P Q, φ (P * Q) = φ P * φ Q)
    (e : R ≃ₗ[ZMod p] S)
    (hLift : ∀ x : R, φ (Submodule.span (ZMod p) {x}) = Submodule.span (ZMod p) {e x}) :
    ∃ g : R ≃+* S,
      ∀ P, φ P = P.map (g.toAddMonoidHom.toZModLinearMap p) := by
  have hPoint (x y : R) : Submodule.span (ZMod p) {e (x * y)} =
      Submodule.span (ZMod p) {e x * e y} := calc
    _ = φ (Submodule.span (ZMod p) {x * y}) := (hLift _).symm
    _ = φ (Submodule.span (ZMod p) {x} * Submodule.span (ZMod p) {y}) := by
      rw [Submodule.span_mul_span, Set.singleton_mul_singleton]
    _ = Submodule.span (ZMod p) {e x} * Submodule.span (ZMod p) {e y} := by
      rw [hMul, hLift, hLift]
    _ = _ := by rw [Submodule.span_mul_span, Set.singleton_mul_singleton]
  obtain ⟨g, hg⟩ := ringEquiv_of_pointwise_linear_lift e ((hLift 1).symm.trans hOne) hPoint
  refine ⟨g, fun P => SetLike.ext fun z => ?_⟩
  obtain ⟨x, rfl⟩ := g.surjective z
  have hm : g x ∈ P.map (g.toAddMonoidHom.toZModLinearMap p) ↔ x ∈ P := by
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hey⟩
      exact (g.injective hey) ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  calc
    g x ∈ φ P ↔ Submodule.span (ZMod p) {g x} ≤ φ P :=
      (Submodule.span_singleton_le_iff_mem ..).symm
    _ ↔ Submodule.span (ZMod p) {x} ≤ P := by rw [hg, ← hLift, φ.le_iff_le]
    _ ↔ _ := (Submodule.span_singleton_le_iff_mem ..).trans hm.symm

end Rings

/-! ## Dimension two -/

namespace DimTwo

section CentralBasis

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

/-- Every nonscalar element completes the unit to a basis. -/
private noncomputable def basisOne (hd : Module.finrank K R = 2) {x : R}
    (hx : x ∉ span K {(1 : R)}) : Basis (Fin 2) K R := by
  haveI : FiniteDimensional K R := Module.finite_of_finrank_pos (by rw [hd]; decide)
  have hOne : (1 : R) ≠ 0 := by
    intro h
    have hzero : x = 0 := by rw [← one_mul x, h, zero_mul]
    exact hx (hzero ▸ (span K {(1 : R)}).zero_mem)
  have hi : LinearIndependent K ![(1 : R), x] :=
    (LinearIndependent.pair_iff' hOne).2 fun a ha =>
      hx (mem_span_singleton.mpr ⟨a, ha⟩)
  exact basisOfLinearIndependentOfCardEqFinrank hi (by simp [hd])

@[simp] private theorem basisOne_apply_zero (hd : Module.finrank K R = 2) {x : R}
    (hx : x ∉ span K {(1 : R)}) : basisOne hd hx 0 = 1 := by
  simp [basisOne, coe_basisOfLinearIndependentOfCardEqFinrank]

@[simp] private theorem basisOne_apply_one (hd : Module.finrank K R = 2) {x : R}
    (hx : x ∉ span K {(1 : R)}) : basisOne hd hx 1 = x := by
  simp [basisOne, coe_basisOfLinearIndependentOfCardEqFinrank]

private theorem basisOne_coords (hd : Module.finrank K R = 2) {x : R}
    (hx : x ∉ span K {(1 : R)}) (y : R) :
    ∃ a b : K, a • (1 : R) + b • x = y := by
  let B := basisOne hd hx
  exact ⟨B.repr y 0, B.repr y 1, by
    simpa only [Fin.sum_univ_two, B, basisOne_apply_zero, basisOne_apply_one] using B.sum_repr y⟩

private theorem basisOne_coords_injective (hd : Module.finrank K R = 2) {x : R}
    (hx : x ∉ span K {(1 : R)}) {a b c d : K}
    (h : a • (1 : R) + b • x = c • 1 + d • x) : a = c ∧ b = d := by
  let B := basisOne hd hx
  have h' : a • B 0 + b • B 1 = c • B 0 + d • B 1 := by simpa [B] using h
  exact ⟨by simpa using congrArg (fun y => B.repr y 0) h',
    by simpa using congrArg (fun y => B.repr y 1) h'⟩

private theorem mul_comm_of_finrank_two [Nontrivial R] (hd : Module.finrank K R = 2)
    (u v : R) : u * v = v * u := by
  have hproper : span K {(1 : R)} ≠ ⊤ := by
    intro h
    have hOne := finrank_span_singleton (K := K) (one_ne_zero : (1 : R) ≠ 0)
    rw [h, finrank_top, hd] at hOne
    exact (by decide : (2 : ℕ) ≠ 1) hOne
  obtain ⟨x, _, hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hproper)
  obtain ⟨a, b, rfl⟩ := basisOne_coords hd hx u
  obtain ⟨c, d, rfl⟩ := basisOne_coords hd hx v
  have hc (k : K) (y : R) : Commute (k • (1 : R)) y := by
    rw [Algebra.smul_def, mul_one]
    exact Algebra.commute_algebraMap_left k y
  exact ((hc a _).add_right <| hc a _).add_left <|
    (hc c _).symm.add_right <| by
      change (b • x) * (d • x) = (d • x) * (b • x)
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm b d]

/-- A nonzero element annihilating a nonzero element lies outside the scalar line. -/
private theorem zeroDivisor_outside_scalar {x y : R} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x * y = 0) : x ∉ span K {(1 : R)} := by
  intro h
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp h
  rw [smul_mul_assoc, one_mul] at hxy
  rcases smul_eq_zero.mp hxy with ha | h
  · exact hx (by simp [ha])
  · exact hy h

/-- The constant coordinate of the square of a nonzero zero divisor vanishes. -/
private theorem zeroDivisor_square_coords (hd : Module.finrank K R = 2) {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x * y = 0) :
    ∃ b : K, x * x = b • x := by
  have hn := zeroDivisor_outside_scalar (K := K) hx hy hxy
  obtain ⟨a, b, hab⟩ := basisOne_coords hd hn (x * x)
  refine ⟨b, ?_⟩
  have hz := congrArg (fun z : R => z * y) hab
  rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hxy, smul_zero, add_zero,
    mul_assoc, hxy, mul_zero] at hz
  have ha := (smul_eq_zero.mp hz).resolve_right hy
  simpa [ha] using hab.symm

private noncomputable def quadraticEquiv (hd : Module.finrank K R = 2) {x : R}
    (hx : x ∉ span K {(1 : R)}) {a b : K} (h : x * x = a • 1 + b • x) :
    QuadraticAlgebra K a b ≃ₐ[K] R := by
  let f := QuadraticAlgebra.lift (R := K) (a := a) (b := b) ⟨x, h⟩
  apply AlgEquiv.ofBijective f
  constructor
  · intro z w he
    have hc := basisOne_coords_injective hd hx (show
      z.re • (1 : R) + z.im • x = w.re • 1 + w.im • x from he)
    exact QuadraticAlgebra.ext hc.1 hc.2
  · intro y
    obtain ⟨c, d, hcd⟩ := basisOne_coords hd hx y
    exact ⟨⟨c, d⟩, hcd⟩

private noncomputable def quadraticDualEquiv : QuadraticAlgebra K (0 : K) 0 ≃ₐ[K] DualNumber K := by
  let f := QuadraticAlgebra.lift (R := K) (a := (0 : K)) (b := 0)
    (A := DualNumber K) ⟨DualNumber.eps, by simp⟩
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro z w h
    have he (v : QuadraticAlgebra K (0 : K) 0) : f v = (v.re, v.im) := by
      apply TrivSqZeroExt.ext <;> simp [f, QuadraticAlgebra.lift]
    rw [he, he] at h
    exact QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · intro y
    refine ⟨⟨y.fst, y.snd⟩, ?_⟩
    apply TrivSqZeroExt.ext <;> simp [f, QuadraticAlgebra.lift]

private noncomputable def quadraticSplitEquiv :
    QuadraticAlgebra K (0 : K) 1 ≃ₐ[K] (K × K) := by
  let f := QuadraticAlgebra.lift (R := K) (a := (0 : K)) (b := 1)
    (A := K × K) ⟨(0, 1), by ext <;> simp⟩
  have hf (z : QuadraticAlgebra K (0 : K) 1) : f z = (z.re, z.re + z.im) := by
    ext <;> simp [f, QuadraticAlgebra.lift]
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro z w h
    rw [hf, hf] at h
    have hre : z.re = w.re := congrArg Prod.fst h
    have him := congrArg Prod.snd h
    change z.re + z.im = w.re + w.im at him
    rw [hre] at him
    exact QuadraticAlgebra.ext hre (add_left_cancel him)
  · rintro ⟨c, d⟩
    exact ⟨⟨c, d - c⟩, by rw [hf]; simp [add_sub_cancel]⟩

private theorem split_or_dual_of_zeroDivisor (hd : Module.finrank K R = 2) {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x * y = 0) :
    Nonempty (R ≃ₐ[K] (K × K)) ∨ Nonempty (R ≃ₐ[K] DualNumber K) := by
  obtain ⟨b, hb⟩ := zeroDivisor_square_coords (K := K) hd hx hy hxy
  have hn := zeroDivisor_outside_scalar (K := K) hx hy hxy
  by_cases h : b = 0
  · have he : x * x = (0 : K) • 1 + (0 : K) • x := by simp_all
    exact Or.inr ⟨(quadraticEquiv hd hn he).symm.trans quadraticDualEquiv⟩
  · let e := b⁻¹ • x
    have he : e * e = (0 : K) • 1 + (1 : K) • e := by
      dsimp [e]
      rw [smul_mul_smul_comm, hb, smul_smul, mul_assoc, inv_mul_cancel₀ h, mul_one]
      simp
    have hen : e ∉ span K {(1 : R)} := by
      intro he'
      apply hn
      simpa [e, smul_smul, mul_inv_cancel₀ h] using (span K {(1 : R)}).smul_mem b he'
    exact Or.inl ⟨(quadraticEquiv hd hen he).symm.trans quadraticSplitEquiv⟩

end CentralBasis

section PrimeField

variable {p : ℕ} [Fact p.Prime] {R : Type*} [Ring R] [CharP R p]

/-- The field case is the actual Galois field of order p squared. -/
private theorem galoisField_of_noZeroDivisors [Nontrivial R] [NoZeroDivisors R]
    (hd : Module.finrank (ZMod p) R = 2) : Nonempty (R ≃ₐ[ZMod p] GaloisField p 2) := by
  have : FiniteDimensional (ZMod p) R := Module.finite_of_finrank_pos (by rw [hd]; decide)
  have hf : IsField R := {
    exists_pair_ne := Nontrivial.exists_pair_ne
    mul_comm := mul_comm_of_finrank_two hd
    mul_inv_cancel := by
      intro x hx
      exact (LinearMap.mulLeft (ZMod p) x).surjective_of_injective (mul_right_injective₀ hx) (1 : R) }
  let _ : Field R := hf.toField
  have : Finite R := Finite.of_injective _ (Module.Free.chooseBasis (ZMod p) R).equivFun.injective
  exact ⟨GaloisField.algEquivGaloisField p 2
    (by rw [← FiniteField.pow_finrank_eq_natCard p R, hd])⟩

private theorem classify [Nontrivial R] (hd : Module.finrank (ZMod p) R = 2) :
    Nonempty (R ≃ₐ[ZMod p] GaloisField p 2) ∨
    Nonempty (R ≃ₐ[ZMod p] (ZMod p × ZMod p)) ∨
    Nonempty (R ≃ₐ[ZMod p] DualNumber (ZMod p)) := by
  classical
  by_cases h : NoZeroDivisors R
  · have := h
    exact Or.inl (galoisField_of_noZeroDivisors hd)
  · right
    have hz : ∃ x y : R, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 := by
      by_contra! hz
      exact h ⟨fun {x y} hxy => by
        by_cases hx : x = 0
        · exact Or.inl hx
        · exact Or.inr (not_ne_iff.mp (fun hy => hz x y hx hy hxy))⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := hz
    exact split_or_dual_of_zeroDivisor hd hx hy hxy

end PrimeField

section AtomSignatures

/-- Some product of two atoms is bottom. The two atoms are allowed to coincide. -/
private def HasZeroAtomProduct (A : Type*) [PartialOrder A] [OrderBot A] [Mul A] : Prop :=
  ∃ P Q : A, IsAtom P ∧ IsAtom Q ∧ P * Q = ⊥

private def HasSquareZeroAtom (A : Type*) [PartialOrder A] [OrderBot A] [Mul A] : Prop :=
  ∃ P : A, IsAtom P ∧ P * P = ⊥

private theorem HasSquareZeroAtom.hasZeroAtomProduct {A : Type*} [PartialOrder A] [OrderBot A] [Mul A]
    (h : HasSquareZeroAtom A) : HasZeroAtomProduct A := by
  obtain ⟨P, hP, h⟩ := h
  exact ⟨P, P, hP, hP, h⟩

section AtomTransport

variable {A B : Type*} [PartialOrder A] [OrderBot A] [Mul A]
  [PartialOrder B] [OrderBot B] [Mul B]

private theorem atomSignatures_orderIso (f : A ≃o B) (hm : ∀ P Q, f (P * Q) = f P * f Q) :
    (HasZeroAtomProduct A ↔ HasZeroAtomProduct B) ∧
    (HasSquareZeroAtom A ↔ HasSquareZeroAtom B) := by
  have hmul (P Q : A) : f P * f Q = ⊥ ↔ P * Q = ⊥ := by
    rw [← hm, ← f.map_bot, f.injective.eq_iff]
  constructor
  · constructor
    · rintro ⟨P, Q, hP, hQ, h⟩
      exact ⟨f P, f Q, (f.isAtom_iff P).2 hP, (f.isAtom_iff Q).2 hQ, (hmul P Q).2 h⟩
    · rintro ⟨P, Q, hP, hQ, h⟩
      obtain ⟨P, rfl⟩ := f.surjective P
      obtain ⟨Q, rfl⟩ := f.surjective Q
      exact ⟨P, Q, (f.isAtom_iff P).1 hP, (f.isAtom_iff Q).1 hQ, (hmul P Q).1 h⟩
  · constructor
    · rintro ⟨P, hP, h⟩
      exact ⟨f P, (f.isAtom_iff P).2 hP, (hmul P P).2 h⟩
    · rintro ⟨P, hP, h⟩
      obtain ⟨P, rfl⟩ := f.surjective P
      exact ⟨P, (f.isAtom_iff P).1 hP, (hmul P P).1 h⟩

end AtomTransport

section SubmoduleSignatures

variable {K R S : Type*} [Field K] [Ring R] [Ring S] [Algebra K R] [Algebra K S]

private theorem atomOfSpan {x : R} (hx : x ≠ 0) : IsAtom (span K {x}) :=
  Submodule.isAtom_iff_finrank_eq_one.mpr (finrank_span_singleton hx)

private theorem spanOfAtom {P : Submodule K R} (hP : IsAtom P) :
    ∃ x : R, x ≠ 0 ∧ P = span K {x} := by
  obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff P).mp hP.ne_bot
  exact ⟨x, hn, eq_span_singleton_of_mem_of_finrank_eq_one
    (Submodule.isAtom_iff_finrank_eq_one.mp hP) hx hn⟩

private theorem spanProduct_eq_bot (x y : R) :
    span K {x} * span K {y} = ⊥ ↔ x * y = 0 := by
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton, Submodule.span_singleton_eq_bot]

private theorem atomSignatures_algEquiv (e : R ≃ₐ[K] S) :
    (HasZeroAtomProduct (Submodule K R) ↔ HasZeroAtomProduct (Submodule K S)) ∧
    (HasSquareZeroAtom (Submodule K R) ↔ HasSquareZeroAtom (Submodule K S)) :=
  atomSignatures_orderIso (Submodule.orderIsoMapComap e.toLinearEquiv)
    (fun P Q => Submodule.map_mul P Q e.toAlgHom)

private theorem field_atomSignature [NoZeroDivisors R] :
    ¬ HasZeroAtomProduct (Submodule K R) := by
  rintro ⟨P, Q, hP, hQ, h⟩
  exact (Submodule.mul_eq_bot.mp h).elim hP.ne_bot hQ.ne_bot

private theorem split_atomSignatures :
    (∃ P Q : Submodule K (K × K), P ≠ Q ∧ IsAtom P ∧ IsAtom Q ∧ P * Q = ⊥) ∧
    ¬ HasSquareZeroAtom (Submodule K (K × K)) := by
  have hsquare : ¬ HasSquareZeroAtom (Submodule K (K × K)) := by
    rintro ⟨P, hP, h⟩
    obtain ⟨⟨a, b⟩, hn, rfl⟩ := spanOfAtom hP
    have h' := (spanProduct_eq_bot (K := K) ((a, b) : K × K) (a, b)).mp h
    have ha : a * a = 0 := congrArg Prod.fst h'
    have hb : b * b = 0 := congrArg Prod.snd h'
    exact hn (Prod.ext ((mul_eq_zero.mp ha).elim id id) ((mul_eq_zero.mp hb).elim id id))
  refine ⟨?_, hsquare⟩
  let P := span K {((1, 0) : K × K)}
  let Q := span K {((0, 1) : K × K)}
  have hP : IsAtom P := atomOfSpan (fun h => one_ne_zero (congrArg Prod.fst h))
  have hQ : IsAtom Q := atomOfSpan (fun h => one_ne_zero (congrArg Prod.snd h))
  have h : P * Q = ⊥ := (spanProduct_eq_bot (K := K) _ _).2 (by ext <;> simp)
  exact ⟨P, Q, fun he => hsquare ⟨P, hP, he ▸ h⟩, hP, hQ, h⟩

/-- In the dual numbers, the only ordered pair of atoms with zero product is
the epsilon line paired with itself. -/
private theorem dual_atomSignature (P Q : Submodule K (DualNumber K)) (hP : IsAtom P) (hQ : IsAtom Q) :
    P * Q = ⊥ ↔ P = span K {DualNumber.eps} ∧ Q = span K {DualNumber.eps} := by
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := spanOfAtom hP
    obtain ⟨v, hv, rfl⟩ := spanOfAtom hQ
    have huv := (spanProduct_eq_bot (K := K) u v).mp h
    have hfst : u.fst * v.fst = 0 := congrArg Prod.fst huv
    have hsnd : u.fst * v.snd + u.snd * v.fst = 0 := congrArg Prod.snd huv
    have coeff (z : DualNumber K) (hz : z ≠ 0) (h : z.fst = 0) : z.snd ≠ 0 :=
      fun h' => hz (TrivSqZeroExt.ext h h')
    have ⟨huf, hvf⟩ : u.fst = 0 ∧ v.fst = 0 := by
      rcases mul_eq_zero.mp hfst with hf | hf
      · have h' : u.snd * v.fst = 0 := by simpa [hf] using hsnd
        exact ⟨hf, (mul_eq_zero.mp h').resolve_left (coeff u hu hf)⟩
      · have h' : u.fst * v.snd = 0 := by simpa [hf] using hsnd
        exact ⟨(mul_eq_zero.mp h').resolve_right (coeff v hv hf), hf⟩
    have epsLine (z : DualNumber K) (hz : z ≠ 0) (h : z.fst = 0) :
        span K {z} = span K {DualNumber.eps} := by
      have he : z = z.snd • (DualNumber.eps : DualNumber K) := by
        apply TrivSqZeroExt.ext <;> simp [h]
      calc
        span K {z} = span K {z.snd • (DualNumber.eps : DualNumber K)} :=
          congrArg (fun a : DualNumber K => span K {a}) he
        _ = _ := Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (coeff z hz h)) DualNumber.eps
    exact ⟨epsLine u hu huf, epsLine v hv hvf⟩
  · rintro ⟨rfl, rfl⟩
    exact (spanProduct_eq_bot (K := K) _ _).2 DualNumber.eps_mul_eps

private theorem dual_hasSquareZeroAtom : HasSquareZeroAtom (Submodule K (DualNumber K)) := by
  have hAtom : IsAtom (span K {DualNumber.eps}) :=
    atomOfSpan fun h => one_ne_zero (congrArg (fun x : DualNumber K => x.snd) h)
  exact ⟨_, hAtom, (dual_atomSignature _ _ hAtom hAtom).mpr ⟨rfl, rfl⟩⟩

end SubmoduleSignatures
end AtomSignatures

section Reconstruction

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [Ring R] [Ring S] [CharP R p] [CharP S p]

private theorem classify_by_atomSignatures [Nontrivial R] (hd : Module.finrank (ZMod p) R = 2) :
    (¬ HasZeroAtomProduct (Submodule (ZMod p) R) ∧ Nonempty (R ≃ₐ[ZMod p] GaloisField p 2)) ∨
    ((HasZeroAtomProduct (Submodule (ZMod p) R) ∧ ¬ HasSquareZeroAtom (Submodule (ZMod p) R)) ∧
      Nonempty (R ≃ₐ[ZMod p] (ZMod p × ZMod p))) ∨
    (HasSquareZeroAtom (Submodule (ZMod p) R) ∧ Nonempty (R ≃ₐ[ZMod p] DualNumber (ZMod p))) := by
  rcases classify hd with h | h | h <;> obtain ⟨e⟩ := h
  · exact Or.inl ⟨fun h => field_atomSignature ((atomSignatures_algEquiv e).1.mp h), ⟨e⟩⟩
  · obtain ⟨⟨P, Q, _, hP, hQ, hPQ⟩, hSq⟩ := split_atomSignatures (K := ZMod p)
    have hE := atomSignatures_algEquiv e
    exact Or.inr (Or.inl ⟨⟨hE.1.mpr ⟨P, Q, hP, hQ, hPQ⟩, fun hs => hSq (hE.2.mp hs)⟩, ⟨e⟩⟩)
  · exact Or.inr (Or.inr ⟨(atomSignatures_algEquiv e).2.mpr dual_hasSquareZeroAtom, ⟨e⟩⟩)

private theorem reconstruct_of_matching_atomSignatures [Nontrivial R] [Nontrivial S]
    (hdR : Module.finrank (ZMod p) R = 2) (hdS : Module.finrank (ZMod p) S = 2)
    (hz : HasZeroAtomProduct (Submodule (ZMod p) R) ↔ HasZeroAtomProduct (Submodule (ZMod p) S))
    (hs : HasSquareZeroAtom (Submodule (ZMod p) R) ↔ HasSquareZeroAtom (Submodule (ZMod p) S)) :
    Nonempty (R ≃ₐ[ZMod p] S) := by
  rcases classify_by_atomSignatures hdR with ⟨hR, ⟨e⟩⟩ | ⟨⟨hzR, hsR⟩, ⟨e⟩⟩ | ⟨hR, ⟨e⟩⟩ <;>
    rcases classify_by_atomSignatures hdS with ⟨hS, ⟨f⟩⟩ | ⟨⟨hzS, hsS⟩, ⟨f⟩⟩ | ⟨hS, ⟨f⟩⟩
  all_goals
    first
    | exact ⟨e.trans f.symm⟩
    | exact (hR (hz.mpr hzS)).elim
    | exact (hR (hz.mpr hS.hasZeroAtomProduct)).elim
    | exact (hS (hz.mp hzR)).elim
    | exact (hsR (hs.mpr hS)).elim
    | exact (hS (hz.mp hR.hasZeroAtomProduct)).elim
    | exact (hsS (hs.mp hR)).elim

private theorem reconstruct_of_submodule_iso [Nontrivial R] [Nontrivial S]
    (hdR : Module.finrank (ZMod p) R = 2) (hdS : Module.finrank (ZMod p) S = 2)
    (f : Submodule (ZMod p) R ≃o Submodule (ZMod p) S)
    (hm : ∀ P Q, f (P * Q) = f P * f Q) : Nonempty (R ≃+* S) := by
  obtain ⟨hz, hs⟩ := atomSignatures_orderIso f hm
  obtain ⟨e⟩ := reconstruct_of_matching_atomSignatures hdR hdS hz hs
  exact ⟨e.toRingEquiv⟩

end Reconstruction

section Dimension

variable {K L V W : Type*} [Field K] [Field L] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module L W]

private theorem exists_distinct_atoms_of_finrank_two (hd : finrank K V = 2) :
    ∃ P Q : Submodule K V, IsAtom P ∧ IsAtom Q ∧ P ≠ Q ∧ P ⊔ Q = ⊤ := by
  have : Nontrivial V := nontrivial_of_finrank_eq_succ hd
  have : FiniteDimensional K V := .of_finrank_eq_succ hd
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  let P := span K {x}
  have hPdim : finrank K P = 1 := finrank_span_singleton hx
  have hPproper : P ≠ ⊤ := by
    intro h
    rw [h, finrank_top, hd] at hPdim
    exact (by decide : (2 : ℕ) ≠ 1) hPdim
  obtain ⟨y, _, hy⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hPproper)
  let Q := span K {y}
  have hy0 : y ≠ 0 := fun h => hy (h ▸ P.zero_mem)
  have hQdim : finrank K Q = 1 := finrank_span_singleton hy0
  have hP : IsAtom P := Submodule.isAtom_iff_finrank_eq_one.mpr hPdim
  have hQ : IsAtom Q := Submodule.isAtom_iff_finrank_eq_one.mpr hQdim
  have hPQ : P ≠ Q := fun he => hy (he ▸ mem_span_singleton_self y)
  exact ⟨P, Q, hP, hQ, hPQ, Submodule.eq_top_of_disjoint P Q
    (by rw [hd, hPdim, hQdim]) (hP.disjoint_of_ne hQ hPQ)⟩

/-- The dimension-two case is recognized by the submodule lattice. -/
private theorem finrank_two_of_submodule_orderIso (hd : finrank K V = 2)
    (f : Submodule K V ≃o Submodule L W) : finrank L W = 2 := by
  obtain ⟨P, Q, hP, hQ, hne, htop⟩ := exists_distinct_atoms_of_finrank_two hd
  have hP' := (f.isAtom_iff P).2 hP
  have hQ' := (f.isAtom_iff Q).2 hQ
  have hPdim := Submodule.isAtom_iff_finrank_eq_one.mp hP'
  have hQdim := Submodule.isAtom_iff_finrank_eq_one.mp hQ'
  have : FiniteDimensional L (f P) := .of_finrank_eq_succ hPdim
  have : FiniteDimensional L (f Q) := .of_finrank_eq_succ hQdim
  have hinf := (hP'.disjoint_of_ne hQ' (fun h => hne (f.injective h))).eq_bot
  have hsup : f P ⊔ f Q = ⊤ := by rw [← f.map_sup, htop, f.map_top]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (f P) (f Q)
  rwa [hinf, hsup, finrank_bot, finrank_top, add_zero, hPdim, hQdim] at h

end Dimension

section AddSubmonoids

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [Ring R] [Ring S] [CharP R p] [CharP S p]

/-- At a common prime characteristic, a multiplicative order isomorphism of
additive submonoids reconstructs a ring whenever the source has dimension two. -/
private theorem reconstruct_of_addSubmonoid_iso
    (hdR : Module.finrank (ZMod p) R = 2)
    (f : AddSubmonoid R ≃o AddSubmonoid S)
    (hm : ∀ P Q, f (P * Q) = f P * f Q) : Nonempty (R ≃+* S) := by
  let eR := addSubmonoidZModOrderIso p R
  let eS := addSubmonoidZModOrderIso p S
  let g := (eR.symm.trans f).trans eS
  have hdS := finrank_two_of_submodule_orderIso hdR g
  have : Nontrivial R := nontrivial_of_finrank_eq_succ hdR
  have : Nontrivial S := nontrivial_of_finrank_eq_succ hdS
  apply reconstruct_of_submodule_iso hdR hdS g
  intro P Q
  obtain ⟨P, rfl⟩ := eR.surjective P
  obtain ⟨Q, rfl⟩ := eR.surjective Q
  have hg (T : AddSubmonoid R) : g (eR T) = eS (f T) := by
    change eS (f (eR.symm (eR T))) = eS (f T)
    rw [eR.symm_apply_apply]
  rw [← addSubmonoidZModOrderIso_mul p, hg, hg, hg, hm, addSubmonoidZModOrderIso_mul]

end AddSubmonoids

end DimTwo

/-! ## Recovering the characteristic -/

section Order

variable {A B : Type*} [PartialOrder A] [OrderBot A] [PartialOrder B] [OrderBot B]

/-- An order isomorphism preserves the atoms below each lattice element. -/
private def atomsBelowEquiv (f : A ≃o B) (a : A) :
    {x : A // IsAtom x ∧ x ≤ a} ≃ {y : B // IsAtom y ∧ y ≤ f a} :=
  f.toEquiv.subtypeEquiv fun x => (f.isAtom_iff x).symm.and f.le_iff_le.symm

end Order

section Plane

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The finite slopes are represented by `(1, t)` and the point at infinity by `(0, 1)`. -/
private def slopePoint (K : Type*) [Field K] : Option K → ℙ K (K × K)
  | none => Projectivization.mk K (0, 1) (by simp)
  | some t => Projectivization.mk K (1, t) (by simp)

private noncomputable def slopeEquiv (K : Type*) [Field K] : Option K ≃ ℙ K (K × K) := by
  apply Equiv.ofBijective (slopePoint K)
  constructor
  · intro a b hab
    cases a <;> cases b
    · rfl
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K ..).mp hab
      have hc₀ : c = 0 := by simpa using congrArg Prod.fst hc
      have := congrArg Prod.snd hc
      simp [hc₀] at this
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K ..).mp hab
      have := congrArg Prod.fst hc
      simp at this
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K ..).mp hab
      have hc₁ : c = 1 := by simpa using congrArg Prod.fst hc
      simpa [hc₁] using (congrArg Prod.snd hc).symm
  · intro z
    induction z using Projectivization.ind with
    | h v hv =>
      obtain ⟨a, b⟩ := v
      by_cases ha : a = 0
      · subst a
        exact ⟨none, ((Projectivization.mk_eq_mk_iff' K ..).mpr
          ⟨b, by ext <;> simp⟩).symm⟩
      · refine ⟨some (b / a), ((Projectivization.mk_eq_mk_iff' K ..).mpr ⟨a, ?_⟩).symm⟩
        ext
        · simp
        · change a * (b / a) = b
          rw [mul_comm, div_mul_cancel₀ _ ha]

private noncomputable def projectiveAtoms :
    ℙ K V ≃ {P : Submodule K V // IsAtom P} :=
  (Projectivization.equivSubmodule K V).trans
    (Equiv.subtypeEquivRight fun _ => Submodule.isAtom_iff_finrank_eq_one.symm)

private noncomputable def atomsOfSubmodule (U : Submodule K V) :
    {Q : Submodule K U // IsAtom Q} ≃ {P : Submodule K V // IsAtom P ∧ P ≤ U} := by
  let e : Submodule K U ≃o Set.Iic U := Submodule.MapSubtype.orderIso U
  refine (e.toEquiv.subtypeEquiv fun Q => (e.isAtom_iff Q).symm).trans ?_
  exact
    { toFun := fun ⟨⟨P, hle⟩, hP⟩ => ⟨P, hP.of_isAtom_coe_Iic, hle⟩
      invFun := fun ⟨P, hP, hle⟩ => ⟨⟨P, hle⟩, hP.Iic hle⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem finrank_sup_of_distinct_atoms {P Q : Submodule K V}
    (hP : IsAtom P) (hQ : IsAtom Q) (hne : P ≠ Q) :
    finrank K (P ⊔ Q : Submodule K V) = 2 := by
  have hPdim := Submodule.isAtom_iff_finrank_eq_one.mp hP
  have hQdim := Submodule.isAtom_iff_finrank_eq_one.mp hQ
  have : FiniteDimensional K P := .of_finrank_eq_succ hPdim
  have : FiniteDimensional K Q := .of_finrank_eq_succ hQdim
  have hd := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rwa [(hP.disjoint_of_ne hQ hne).eq_bot, finrank_bot, add_zero, hPdim, hQdim] at hd

/-- Every two-dimensional submodule has one atom for each slope and one at infinity. -/
private theorem card_atoms_below_of_finrank_two [Fintype K] {U : Submodule K V}
    (hU : finrank K U = 2) :
    Nat.card {P : Submodule K V // IsAtom P ∧ P ≤ U} = Fintype.card K + 1 := by
  have : FiniteDimensional K U := .of_finrank_eq_succ hU
  let e : U ≃ₗ[K] K × K := LinearEquiv.ofFinrankEq _ _ (by simpa using hU)
  let f := Submodule.orderIsoMapComap e
  let a := f.toEquiv.subtypeEquiv fun P => (f.isAtom_iff P).symm
  let chart := (slopeEquiv K).trans (projectiveAtoms (K := K) (V := K × K))
  let points := (atomsOfSubmodule U).symm.trans (a.trans chart.symm)
  rw [Nat.card_congr points, Nat.card_eq_fintype_card, Fintype.card_option]

private theorem card_atoms_below_sup [Fintype K] {P Q : Submodule K V}
    (hP : IsAtom P) (hQ : IsAtom Q) (hne : P ≠ Q) :
    Nat.card {X : Submodule K V // IsAtom X ∧ X ≤ P ⊔ Q} = Fintype.card K + 1 :=
  card_atoms_below_of_finrank_two (finrank_sup_of_distinct_atoms hP hQ hne)

end Plane

section Rings

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {R S : Type*}
  [Ring R] [Ring S] [CharP R p] [CharP S q]

private theorem card_atoms_below_addSubmonoid_sup {P Q : AddSubmonoid R}
    (hP : IsAtom P) (hQ : IsAtom Q) (hne : P ≠ Q) :
    Nat.card {X : AddSubmonoid R // IsAtom X ∧ X ≤ P ⊔ Q} = p + 1 := by
  let e := addSubmonoidZModOrderIso p R
  rw [Nat.card_congr (atomsBelowEquiv e (P ⊔ Q)), e.map_sup,
    card_atoms_below_sup ((e.isAtom_iff P).mpr hP) ((e.isAtom_iff Q).mpr hQ)
      (e.injective.ne hne), ZMod.card]

/-- Two distinct atoms suffice to identify the prime characteristic using only the order. -/
private theorem prime_eq_of_two_atoms (f : AddSubmonoid R ≃o AddSubmonoid S)
    {P Q : AddSubmonoid R} (hP : IsAtom P) (hQ : IsAtom Q) (hne : P ≠ Q) :
    p = q := by
  have h := Nat.card_congr (atomsBelowEquiv f (P ⊔ Q))
  rw [card_atoms_below_addSubmonoid_sup hP hQ hne, f.map_sup,
    card_atoms_below_addSubmonoid_sup ((f.isAtom_iff P).mpr hP)
      ((f.isAtom_iff Q).mpr hQ) (f.injective.ne hne)] at h
  exact Nat.add_right_cancel h

/-- Dimension one can be read from the top element of the additive-submonoid lattice. -/
private theorem finrank_one_iff_isAtom_top :
    finrank (ZMod p) R = 1 ↔ IsAtom (⊤ : AddSubmonoid R) := by
  let e := addSubmonoidZModOrderIso p R
  rw [← e.isAtom_iff, e.map_top, Submodule.isAtom_iff_finrank_eq_one, finrank_top]

/-- The canonical map from the prime field is a ring equivalence in dimension one. -/
private theorem primeField_iff_finrank_one :
    Nonempty (ZMod p ≃+* R) ↔ finrank (ZMod p) R = 1 := by
  rw [← Module.nonempty_algEquiv_iff_finrank_eq_one]
  constructor
  · rintro ⟨e⟩
    exact ⟨{ toRingEquiv := e
             commutes' := fun a => DFunLike.congr_fun
               (Subsingleton.elim e.toRingHom (algebraMap (ZMod p) R)) a }⟩
  · exact fun ⟨e⟩ => ⟨e.toRingEquiv⟩

private theorem finrank_one_iff_of_orderIso (f : AddSubmonoid R ≃o AddSubmonoid S) :
    finrank (ZMod p) R = 1 ↔ finrank (ZMod q) S = 1 := by
  rw [finrank_one_iff_isAtom_top, finrank_one_iff_isAtom_top, ← f.map_top, f.isAtom_iff]

private theorem addSubmonoid_top_mul_top {A : Type*} [Ring A] :
    (⊤ : AddSubmonoid A) * ⊤ = ⊤ := by
  apply top_unique
  intro a _
  simpa only [mul_one] using
    (AddSubmonoid.mul_mem_mul (AddSubmonoid.mem_top a) (AddSubmonoid.mem_top (1 : A)))

/-- In dimension one the only submonoids are zero and the whole ring. Their product
is bottom if either factor is bottom, and top otherwise. -/
private theorem exists_multiplicative_orderIso_of_finrank_one
    (hR : finrank (ZMod p) R = 1) (hS : finrank (ZMod q) S = 1) :
    ∃ f : AddSubmonoid R ≃o AddSubmonoid S, ∀ P Q, f (P * Q) = f P * f Q := by
  classical
  have : IsSimpleOrder (AddSubmonoid R) :=
    isSimpleOrder_iff_isAtom_top.mpr (finrank_one_iff_isAtom_top.mp hR)
  have : IsSimpleOrder (AddSubmonoid S) :=
    isSimpleOrder_iff_isAtom_top.mpr (finrank_one_iff_isAtom_top.mp hS)
  let f : AddSubmonoid R ≃o AddSubmonoid S :=
    IsSimpleOrder.orderIsoBool.trans IsSimpleOrder.orderIsoBool.symm
  refine ⟨f, fun P Q => ?_⟩
  rcases eq_bot_or_eq_top P with rfl | rfl <;>
    rcases eq_bot_or_eq_top Q with rfl | rfl <;>
    simp [addSubmonoid_top_mul_top]

/-- In a prime-characteristic ring of dimension other than one, the span of one
and the span of any vector outside it give two distinct atoms. -/
private theorem exists_two_atoms_of_finrank_ne_one (h : finrank (ZMod p) R ≠ 1) :
    ∃ P Q : AddSubmonoid R, IsAtom P ∧ IsAtom Q ∧ P ≠ Q := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  let P := span (ZMod p) {(1 : R)}
  have hP : IsAtom P := Submodule.isAtom_iff_finrank_eq_one.mpr
    (finrank_span_singleton one_ne_zero)
  have hPtop : P ≠ ⊤ := fun ht => h ((finrank_eq_one_iff_of_nonzero 1 one_ne_zero).mpr ht)
  obtain ⟨y, _, hy⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hPtop)
  let Q := span (ZMod p) {y}
  have hy₀ : y ≠ 0 := fun hz => hy (hz ▸ P.zero_mem)
  have hQ : IsAtom Q := Submodule.isAtom_iff_finrank_eq_one.mpr (finrank_span_singleton hy₀)
  let e := (addSubmonoidZModOrderIso p R).symm
  exact ⟨e P, e Q, (e.isAtom_iff P).mpr hP, (e.isAtom_iff Q).mpr hQ,
    e.injective.ne (fun he => hy (he ▸ mem_span_singleton_self y))⟩

private theorem prime_eq_of_finrank_ne_one (f : AddSubmonoid R ≃o AddSubmonoid S)
    (h : finrank (ZMod p) R ≠ 1) : p = q := by
  obtain ⟨P, Q, hP, hQ, hne⟩ := exists_two_atoms_of_finrank_ne_one h
  exact prime_eq_of_two_atoms f hP hQ hne

end Rings

/-! ## Lifting the submodule order isomorphism -/

namespace AffineChart

section Chart

variable {K : Type*} [Field K]
variable {H J : Type*} [AddCommGroup H] [Module K H] [AddCommGroup J] [Module K J]

private abbrev point (x : H) : Submodule K (K × H) :=
  span K {(1, x)}

private abbrev direction (v : H) : Submodule K (K × H) :=
  span K {(0, v)}

private abbrev horizon (K : Type*) [Field K] (H : Type*) [AddCommGroup H] [Module K H] :
    Submodule K (K × H) :=
  (LinearMap.fst K K H).ker

private theorem point_injective :
    Function.Injective (point (K := K) (H := H)) := by
  intro x y h
  have hm : ((1 : K), x) ∈ point y := h ▸ mem_span_singleton_self ((1 : K), x)
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hm
  have hc1 : c = 1 := by simpa using congrArg Prod.fst hc
  simpa [hc1] using (congrArg Prod.snd hc).symm

private theorem point_spec (x : H) :
    IsAtom (point (K := K) x) ∧ ¬point x ≤ horizon K H := by
  constructor
  · apply Submodule.isAtom_iff_finrank_eq_one.mpr (finrank_span_singleton ?_)
    simp
  · rw [span_singleton_le_iff_mem]
    change ¬(1 : K) = 0
    exact one_ne_zero

private theorem exists_point {P : Submodule K (K × H)} (hP : IsAtom P)
    (horizon_free : ¬P ≤ horizon K H) : ∃ x : H, point x = P := by
  obtain ⟨⟨a, x⟩, hx, ha⟩ := IsConcreteLE.not_le_iff_exists.mp horizon_free
  change ¬a = 0 at ha
  have hnormalize : a⁻¹ • (a, x) = ((1 : K), a⁻¹ • x) := by
    ext
    · change a⁻¹ * a = 1
      exact inv_mul_cancel₀ ha
    · rfl
  have hle : point (a⁻¹ • x) ≤ P := by
    rw [span_singleton_le_iff_mem, ← hnormalize]
    exact P.smul_mem _ hx
  exact ⟨_, (hP.le_iff_eq (by simp [point])).mp hle⟩

private noncomputable def chart (K : Type*) [Field K] (H : Type*) [AddCommGroup H]
    [Module K H] :
    H ≃ {P : Submodule K (K × H) // IsAtom P ∧ ¬P ≤ horizon K H} :=
  Equiv.ofBijective (fun x => ⟨point x, point_spec x⟩) ⟨
    fun _ _ h => point_injective (congrArg Subtype.val h),
    fun ⟨_P, hAtom, hHorizon⟩ =>
      let ⟨x, hx⟩ := exists_point hAtom hHorizon
      ⟨x, Subtype.ext hx⟩⟩

variable (φ : Submodule K (K × H) ≃o Submodule K (K × J))
    (hHorizon : φ (horizon K H) = horizon K J)

private noncomputable def chartMap : H ≃ J :=
  ((chart K H).trans (φ.toEquiv.subtypeEquiv fun P => by
    change IsAtom P ∧ ¬P ≤ horizon K H ↔ IsAtom (φ P) ∧ ¬φ P ≤ horizon K J
    rw [← hHorizon, φ.le_iff_le, φ.isAtom_iff])).trans (chart K J).symm

private theorem map_point (x : H) : φ (point x) = point (chartMap φ hHorizon x) := by
  change φ (point x) = ((chart K J) (chartMap φ hHorizon x)).val
  simp [chartMap]
  rfl

private theorem mem_point_sup_direction (a : K) (x z v : H) :
    (a, z) ∈ point x ⊔ direction v ↔ z - a • x ∈ span K {v} := by
  rw [← span_insert, mem_span_pair, mem_span_singleton]
  constructor
  · rintro ⟨b, c, h⟩
    have hb : b = a := by simpa using congrArg Prod.fst h
    have hs : b • x + c • v = z := congrArg Prod.snd h
    exact ⟨c, eq_sub_of_add_eq (by simpa [hb, add_comm] using hs)⟩
  · rintro ⟨c, hc⟩
    refine ⟨a, c, Prod.ext ?_ ?_⟩
    · change a * 1 + c * 0 = a
      simp
    · change a • x + c • v = z
      simp [hc]

private theorem point_le_parallel_iff (x z v : H) :
    point (K := K) z ≤ point x ⊔ direction v ↔ z - x ∈ span K {v} := by
  rw [span_singleton_le_iff_mem, mem_point_sup_direction, one_smul]

private theorem point_sup_point (x y : H) :
    point (K := K) x ⊔ point y = point x ⊔ direction (y - x) := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    exact (point_le_parallel_iff x y (y - x)).mpr (mem_span_singleton_self _)
  · refine sup_le le_sup_left ?_
    rw [span_singleton_le_iff_mem]
    have h := (point (K := K) x ⊔ point y).sub_mem
      ((le_sup_right : point y ≤ point x ⊔ point y) (mem_span_singleton_self ((1 : K), y)))
      ((le_sup_left : point x ≤ point x ⊔ point y) (mem_span_singleton_self ((1 : K), x)))
    change ((1 - 1 : K), y - x) ∈ point x ⊔ point y at h
    simpa only [sub_self] using h

private theorem mem_direction (a : K) (z v : H) :
    (a, z) ∈ direction v ↔ a = 0 ∧ z ∈ span K {v} := by
  change (a, z) ∈ span K {((0 : K), v)} ↔ _
  rw [mem_span_singleton, mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨by simpa using (congrArg Prod.fst hc).symm, c, congrArg Prod.snd hc⟩
  · rintro ⟨rfl, c, hc⟩
    exact ⟨c, Prod.ext (mul_zero c) hc⟩

/-- The meet with the horizon retains the displacement ray, also when the endpoints coincide. -/
private theorem direction_eq_inf (x y : H) :
    (point (K := K) x ⊔ point y) ⊓ horizon K H = direction (y - x) := by
  rw [point_sup_point]
  ext ⟨a, z⟩
  rw [mem_inf, mem_point_sup_direction, mem_direction]
  change z - a • x ∈ span K {y - x} ∧ a = 0 ↔ a = 0 ∧ z ∈ span K {y - x}
  constructor
  · rintro ⟨hz, rfl⟩
    exact ⟨rfl, by simpa only [zero_smul, sub_zero] using hz⟩
  · rintro ⟨rfl, hz⟩
    exact ⟨by simpa only [zero_smul, sub_zero] using hz, rfl⟩

private theorem map_direction_of_difference (x y : H) :
    φ (direction (y - x)) = direction (chartMap φ hHorizon y - chartMap φ hHorizon x) := by
  rw [← direction_eq_inf, φ.map_inf, φ.map_sup, hHorizon, map_point φ hHorizon,
    map_point φ hHorizon, direction_eq_inf]

private theorem chartMap_zero (hOrigin : φ (point (0 : H)) = point (0 : J)) :
    chartMap φ hHorizon 0 = 0 :=
  point_injective ((map_point φ hHorizon 0).symm.trans hOrigin)

private theorem map_direction (hOrigin : φ (point (0 : H)) = point (0 : J)) (v : H) :
    φ (direction v) = direction (chartMap φ hHorizon v) := by
  simpa only [chartMap_zero φ hHorizon hOrigin, sub_zero] using
    map_direction_of_difference φ hHorizon 0 v

private theorem direction_disjoint_iff (x y : H) :
    Disjoint (direction (K := K) x) (direction y) ↔ Disjoint (span K {x}) (span K {y}) := by
  simp only [disjoint_iff_inf_le]
  constructor
  · intro h v hv
    have hz := h (x := ((0 : K), v))
      ⟨(mem_direction 0 v x).mpr ⟨rfl, hv.1⟩, (mem_direction 0 v y).mpr ⟨rfl, hv.2⟩⟩
    exact (mem_bot K).mpr (congrArg Prod.snd ((mem_bot K).mp hz))
  · rintro h ⟨a, v⟩ hv
    obtain ⟨rfl, hx⟩ := (mem_direction a v x).mp hv.1
    have hz := (mem_bot K).mp (h (x := v) ⟨hx, (mem_direction 0 v y).mp hv.2 |>.2⟩)
    exact (mem_bot K).mpr (Prod.ext rfl hz)

private theorem chartMap_add_of_disjoint
    (hOrigin : φ (point (0 : H)) = point (0 : J)) (x y : H)
    (hxy : Disjoint (span K {x}) (span K {y})) :
    chartMap φ hHorizon (x + y) = chartMap φ hHorizon x + chartMap φ hHorizon y := by
  let g := chartMap φ hHorizon
  have hD : Disjoint (span K {g x}) (span K {g y}) := by
    apply (direction_disjoint_iff (g x) (g y)).mp
    rw [← map_direction φ hHorizon hOrigin, ← map_direction φ hHorizon hOrigin]
    exact ((direction_disjoint_iff x y).mpr hxy).map_orderIso φ
  have hdiff (a b : H) : g b - g a ∈ span K {g (b - a)} := by
    have he := (map_direction φ hHorizon hOrigin (b - a)).symm.trans
      (map_direction_of_difference φ hHorizon a b)
    have hm : ((0 : K), g b - g a) ∈ direction (g (b - a)) :=
      he.symm ▸ mem_span_singleton_self ((0 : K), g b - g a)
    exact ((mem_direction 0 _ _).mp hm).2
  have hy : g (x + y) - g x ∈ span K {g y} := by
    simpa only [add_sub_cancel_left] using hdiff x (x + y)
  have hx : g (x + y) - g y ∈ span K {g x} := by
    simpa only [add_sub_cancel_right] using hdiff y (x + y)
  -- Subtract the candidate fourth corner. The residual belongs to both direction lines.
  have hsum : g (x + y) - (g x + g y) = g (x + y) - g x - g y := by abel
  have hsum' : g (x + y) - (g x + g y) = g (x + y) - g y - g x := by abel
  have hd := (disjoint_iff_inf_le.mp hD)
    (x := g (x + y) - (g x + g y)) ⟨hsum' ▸ (span K {g x}).sub_mem hx
      (mem_span_singleton_self _), hsum ▸ (span K {g y}).sub_mem hy
      (mem_span_singleton_self _)⟩
  exact sub_eq_zero.mp ((mem_bot K).mp hd)

private theorem chartMap_add
    (hOrigin : φ (point (0 : H)) = point (0 : J))
    (hRank : 1 < Module.rank K H) (x y : H) :
    chartMap φ hHorizon (x + y) = chartMap φ hHorizon x + chartMap φ hHorizon y := by
  let g := chartMap φ hHorizon
  by_cases hy : y ∈ span K {x}
  · have hz : ∃ z : H, z ∉ span K {x} := by
      by_contra! hall
      exact (not_le_of_gt hRank) (rank_le_one_iff.mpr
        ⟨x, fun v => mem_span_singleton.mp (hall v)⟩)
    obtain ⟨z, hz⟩ := hz
    -- Translate the dependent pair by a vector outside the shared line.
    have add_z (w : H) (hw : w ∈ span K {x}) : g (w + z) = g w + g z :=
      chartMap_add_of_disjoint φ hHorizon hOrigin w z
        (disjoint_span_singleton_of_notMem (fun hz' => hz ((span_singleton_le_iff_mem _ _).mpr
          hw hz')))
    have hyz : y + z ∉ span K {x} := by
      intro hyz
      exact hz (((span K {x}).add_mem_iff_right hy).mp hyz)
    have hxyz : g (x + (y + z)) = g x + g (y + z) :=
      chartMap_add_of_disjoint φ hHorizon hOrigin x (y + z)
        (disjoint_span_singleton_of_notMem hyz)
    apply add_right_cancel (b := g z)
    calc
      g (x + y) + g z = g (x + y + z) :=
        (add_z (x + y) ((span K {x}).add_mem (mem_span_singleton_self x) hy)).symm
      _ = g (x + (y + z)) := by rw [add_assoc]
      _ = g x + (g y + g z) := by rw [hxyz, add_z y hy]
      _ = g x + g y + g z := (add_assoc _ _ _).symm
  · exact chartMap_add_of_disjoint φ hHorizon hOrigin x y
      (disjoint_span_singleton_of_notMem hy)

end Chart
section PrimeField

variable {p : ℕ} [Fact p.Prime]
variable {H J : Type*} [AddCommGroup H] [Module (ZMod p) H]
  [AddCommGroup J] [Module (ZMod p) J]

private noncomputable def chartLinearEquiv
    (φ : Submodule (ZMod p) (ZMod p × H) ≃o Submodule (ZMod p) (ZMod p × J))
    (hHorizon : φ (horizon (ZMod p) H) = horizon (ZMod p) J)
    (hOrigin : φ (point (0 : H)) = point (0 : J))
    (hRank : 1 < Module.rank (ZMod p) H) : H ≃ₗ[ZMod p] J := by
  let g := chartMap φ hHorizon
  let a : H →+ J :=
    { toFun := g
      map_zero' := chartMap_zero φ hHorizon hOrigin
      map_add' := chartMap_add φ hHorizon hOrigin hRank }
  exact LinearEquiv.ofBijective
    { toFun := a
      map_add' := a.map_add
      map_smul' := by
        intro c x
        obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective (n := p) c
        change a ((n : ZMod p) • x) = (n : ZMod p) • a x
        rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul] }
    g.bijective

/-- In split coordinates, the linear lift uses the identity on the first coordinate. -/
private theorem lift_product
    (φ : Submodule (ZMod p) (ZMod p × H) ≃o Submodule (ZMod p) (ZMod p × J))
    (hHorizon : φ (horizon (ZMod p) H) = horizon (ZMod p) J)
    (hOrigin : φ (point (0 : H)) = point (0 : J))
    (hRank : 1 < Module.rank (ZMod p) H) :
    ∃ e : (ZMod p × H) ≃ₗ[ZMod p] (ZMod p × J),
      ∀ x, φ (span (ZMod p) {x}) = span (ZMod p) {e x} := by
  let l := chartLinearEquiv φ hHorizon hOrigin hRank
  let e := (LinearEquiv.refl (ZMod p) (ZMod p)).prodCongr l
  refine ⟨e, fun ⟨a, x⟩ => ?_⟩
  by_cases ha : a = 0
  · subst a
    exact map_direction φ hHorizon hOrigin x
  · have hnormal : a • ((1 : ZMod p), a⁻¹ • x) = (a, x) := by
      ext
      · change a * 1 = a
        exact mul_one a
      · change a • (a⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
    rw [← hnormal, e.map_smul, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha),
      span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha)]
    exact map_point φ hHorizon (a⁻¹ • x)

end PrimeField

section Complement

variable {K : Type*} [Field K] {V W : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private noncomputable def fromChart (v : V) (hv : v ≠ 0) (H : Submodule K V)
    (hH : IsCompl (span K {v}) H) : (K × H) ≃ₗ[K] V :=
  ((LinearEquiv.toSpanNonzeroSingleton K V v hv).prodCongr (LinearEquiv.refl K H)).trans
    (Submodule.prodEquivOfIsCompl _ _ hH)

private theorem fromChart_apply (v : V) (hv : v ≠ 0) (H : Submodule K V)
    (hH : IsCompl (span K {v}) H) (a : K) (x : H) :
    fromChart v hv H hH (a, x) = a • v + (x : V) := rfl

private theorem map_ray (e : V ≃ₗ[K] W) (x : V) :
    orderIsoMapComap e (span K {x}) = span K {e x} := by
  change map e.toLinearMap (span K {x}) = _
  rw [map_span, Set.image_singleton]
  rfl

private theorem fromChart_horizon (v : V) (hv : v ≠ 0) (H : Submodule K V)
    (hH : IsCompl (span K {v}) H) :
    orderIsoMapComap (fromChart v hv H hH) (horizon K H) = H := by
  change map (fromChart v hv H hH).toLinearMap (horizon K H) = H
  ext z
  constructor
  · rintro ⟨⟨a, x⟩, ha, rfl⟩
    change a = 0 at ha
    subst a
    simp [fromChart_apply]
  · intro hz
    exact ⟨(0, ⟨z, hz⟩), rfl, by simp [fromChart_apply]⟩

private theorem fromChart_origin (v : V) (hv : v ≠ 0) (H : Submodule K V)
    (hH : IsCompl (span K {v}) H) :
    orderIsoMapComap (fromChart v hv H hH) (point (0 : H)) = span K {v} := by
  rw [map_ray]
  simp [fromChart_apply]

private theorem complement_rank (v : V) (hv : v ≠ 0) (H : Submodule K V)
    (hH : IsCompl (span K {v}) H) (hRank : 3 ≤ Module.rank K V) :
    1 < Module.rank K H := by
  by_contra! h
  have hr := (Submodule.prodEquivOfIsCompl _ _ hH).rank_eq
  have hLine : Module.rank K (span K {v}) = 1 :=
    rank_eq_one_iff_finrank_eq_one.mpr (finrank_span_singleton hv)
  rw [rank_prod', hLine] at hr
  have h₂ : Module.rank K V ≤ 2 := calc
    Module.rank K V = 1 + Module.rank K H := hr.symm
    _ ≤ 1 + 1 := add_le_add_right h 1
    _ = 2 := by norm_num
  exact (not_le_of_gt (by norm_num : (2 : Cardinal) < 3)) (hRank.trans h₂)

end Complement

/-- A rank-at-least-three prime-field submodule order isomorphism lifts on every singleton span. -/
private theorem lift {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (hRank : 3 ≤ Module.rank (ZMod p) V) (v : V) (hv : v ≠ 0)
    (φ : Submodule (ZMod p) V ≃o Submodule (ZMod p) W) :
    ∃ e : V ≃ₗ[ZMod p] W, ∀ x, φ (span (ZMod p) {x}) = span (ZMod p) {e x} := by
  let K := ZMod p
  have hvAtom : IsAtom (span K {v}) :=
    isAtom_iff_finrank_eq_one.mpr (finrank_span_singleton hv)
  have hwAtom : IsAtom (φ (span K {v})) := (φ.isAtom_iff _).mpr hvAtom
  obtain ⟨w, hwMem, hw⟩ := exists_mem_ne_zero_of_ne_bot hwAtom.ne_bot
  have hwSpan : span K {w} = φ (span K {v}) :=
    (hwAtom.le_iff_eq (fun h => hw (span_singleton_eq_bot.mp h))).mp
      ((span_singleton_le_iff_mem _ _).mpr hwMem)
  obtain ⟨H, hH⟩ := (span K {v}).exists_isCompl
  have hW : IsCompl (span K {w}) (φ H) := hwSpan.symm ▸ φ.isCompl hH
  let u := fromChart v hv H hH
  let t := fromChart w hw (φ H) hW
  let U := orderIsoMapComap u
  let T := orderIsoMapComap t
  let θ := (U.trans φ).trans T.symm
  have hHorizon : θ (horizon K H) = horizon K (φ H) := by
    apply T.injective
    change T (T.symm (φ (U (horizon K H)))) = T (horizon K (φ H))
    rw [T.apply_symm_apply, fromChart_horizon v hv H hH, fromChart_horizon w hw (φ H) hW]
  have hOrigin : θ (point (0 : H)) = point (0 : φ H) := by
    apply T.injective
    change T (T.symm (φ (U (point (0 : H))))) = T (point (0 : φ H))
    rw [T.apply_symm_apply, fromChart_origin v hv H hH, fromChart_origin w hw (φ H) hW, hwSpan]
  obtain ⟨e, he⟩ := lift_product θ hHorizon hOrigin (complement_rank v hv H hH hRank)
  refine ⟨(u.symm.trans e).trans t, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := u.surjective x
  change φ (span K {u y}) = span K {t (e (u.symm (u y)))}
  rw [u.symm_apply_apply, ← map_ray u, ← map_ray t, ← he]
  exact (T.apply_symm_apply _).symm

end AffineChart

/-! ## Prime-characteristic classification -/

section Converse

variable {R S : Type*} [Ring R] [Ring S]

private def addSubmonoidOrderIso (e : R ≃+* S) : AddSubmonoid R ≃o AddSubmonoid S where
  toFun P := P.map e.toAddMonoidHom
  invFun Q := Q.comap e.toAddMonoidHom
  left_inv := AddSubmonoid.comap_map_eq_of_injective e.injective
  right_inv _ := AddSubmonoid.map_comap_eq_self_of_surjective e.surjective
  map_rel_iff' := AddSubmonoid.map_le_map_iff_of_injective e.injective

private theorem exists_multiplicative_orderIso_of_ringEquiv (e : R ≃+* S) :
    ∃ f : AddSubmonoid R ≃o AddSubmonoid S, ∀ P Q, f (P * Q) = f P * f Q := by
  refine ⟨addSubmonoidOrderIso e, fun P Q => ?_⟩
  change (P * Q).map e.toAddMonoidHom = P.map e.toAddMonoidHom * Q.map e.toAddMonoidHom
  apply le_antisymm
  · rw [AddSubmonoid.map_le_iff_le_comap, AddSubmonoid.mul_le]
    intro a ha b hb
    change e (a * b) ∈ P.map e.toAddMonoidHom * Q.map e.toAddMonoidHom
    rw [map_mul]
    exact AddSubmonoid.mul_mem_mul (AddSubmonoid.mem_map_of_mem _ ha)
      (AddSubmonoid.mem_map_of_mem _ hb)
  · rw [AddSubmonoid.mul_le]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact AddSubmonoid.mem_map.mpr ⟨a * b, AddSubmonoid.mul_mem_mul ha hb, e.map_mul a b⟩

end Converse

section Reconstruction

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {R S : Type*}
  [Ring R] [Ring S] [CharP R p] [CharP S q]

private theorem three_le_rank_of_finrank_ne_one_two
    (h₁ : finrank (ZMod p) R ≠ 1) (h₂ : finrank (ZMod p) R ≠ 2) :
    3 ≤ Module.rank (ZMod p) R := by
  by_contra! h
  have hn := finrank_lt_of_rank_lt (n := 3) h
  have hz : finrank (ZMod p) R = 0 := by omega
  rcases Cardinal.toNat_eq_zero.mp hz with hr | hi
  · have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
    exact (ne_of_gt (Module.rank_pos_of_free (R := ZMod p) (M := R))) hr
  · exact (not_lt_of_ge hi) (h.trans Cardinal.ofNat_lt_aleph0)

section CommonPrime

variable {T : Type*} [Ring T] [CharP T p]

private theorem reconstruct_of_rank_ge_three
    (hr : 3 ≤ Module.rank (ZMod p) R)
    (f : AddSubmonoid R ≃o AddSubmonoid T)
    (hm : ∀ P Q, f (P * Q) = f P * f Q) :
    Nonempty (R ≃+* T) := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  let eR := addSubmonoidZModOrderIso p R
  let eT := addSubmonoidZModOrderIso p T
  let φ := (eR.symm.trans f).trans eT
  have he (P : AddSubmonoid R) : φ (eR P) = eT (f P) := by
    change eT (f (eR.symm (eR P))) = eT (f P)
    rw [eR.symm_apply_apply]
  have hfOne : f 1 = 1 := by
    obtain ⟨Q, hQ⟩ := f.surjective 1
    calc
      f 1 = f 1 * f Q := by rw [hQ, mul_one]
      _ = f (1 * Q) := (hm 1 Q).symm
      _ = 1 := by rw [one_mul, hQ]
  have hOne : φ (span (ZMod p) {(1 : R)}) = span (ZMod p) {(1 : T)} := by
    rw [← addSubmonoidZModOrderIso_one p, he, hfOne, addSubmonoidZModOrderIso_one]
  have hMul (P Q : Submodule (ZMod p) R) : φ (P * Q) = φ P * φ Q := by
    obtain ⟨P, rfl⟩ := eR.surjective P
    obtain ⟨Q, rfl⟩ := eR.surjective Q
    rw [← addSubmonoidZModOrderIso_mul p, he, he, he, hm, addSubmonoidZModOrderIso_mul]
  obtain ⟨e, he⟩ := AffineChart.lift hr (1 : R) one_ne_zero φ
  obtain ⟨g, _⟩ := ringEquiv_of_lifted_submodule_iso φ hOne hMul e he
  exact ⟨g⟩

end CommonPrime

/-- The classification at prime characteristics when the source has dimension one or two. -/
private theorem classify_of_finrank_one_or_two
    (hd : finrank (ZMod p) R = 1 ∨ finrank (ZMod p) R = 2) :
    (∃ f : AddSubmonoid R ≃o AddSubmonoid S, ∀ P Q, f (P * Q) = f P * f Q) ↔
      Nonempty (R ≃+* S) ∨ (Nonempty (ZMod p ≃+* R) ∧ Nonempty (ZMod q ≃+* S)) := by
  constructor
  · rintro ⟨f, hm⟩
    rcases hd with h₁ | h₂
    · exact Or.inr ⟨primeField_iff_finrank_one.mpr h₁,
        primeField_iff_finrank_one.mpr ((finrank_one_iff_of_orderIso f).mp h₁)⟩
    · have hpq : p = q := prime_eq_of_finrank_ne_one f (by rw [h₂]; decide)
      subst q
      exact Or.inl (DimTwo.reconstruct_of_addSubmonoid_iso h₂ f hm)
  · rintro (hIso | ⟨hR, hS⟩)
    · obtain ⟨e⟩ := hIso
      exact exists_multiplicative_orderIso_of_ringEquiv e
    · exact exists_multiplicative_orderIso_of_finrank_one
        (primeField_iff_finrank_one.mp hR) (primeField_iff_finrank_one.mp hS)

/-- The additive-submonoid quantales of two unital rings of prime characteristic
are isomorphic exactly when the rings are isomorphic or both are prime fields. -/
theorem classify_prime :
    (∃ f : AddSubmonoid R ≃o AddSubmonoid S, ∀ P Q, f (P * Q) = f P * f Q) ↔
      Nonempty (R ≃+* S) ∨ (Nonempty (ZMod p ≃+* R) ∧ Nonempty (ZMod q ≃+* S)) := by
  by_cases hd : finrank (ZMod p) R = 1 ∨ finrank (ZMod p) R = 2
  · exact classify_of_finrank_one_or_two hd
  push Not at hd
  constructor
  · rintro ⟨f, hm⟩
    have hpq : p = q := prime_eq_of_finrank_ne_one f hd.1
    subst q
    exact Or.inl (reconstruct_of_rank_ge_three
      (three_le_rank_of_finrank_ne_one_two hd.1 hd.2) f hm)
  · rintro (hIso | ⟨hR, _⟩)
    · obtain ⟨e⟩ := hIso
      exact exists_multiplicative_orderIso_of_ringEquiv e
    · exact (hd.1 (primeField_iff_finrank_one.mp hR)).elim

end Reconstruction

end D5.S3.Arith.ResidueRings.MesyanPrimeQuantale
