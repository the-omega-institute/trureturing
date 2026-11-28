/- GID: D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Algebra/DramburgSplitIdealRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Algebra.DualNumber, mathlib/module/Mathlib.RingTheory.GradedAlgebra.Basic]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.claim; result=D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.result; claim=D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.claim
   digest: A dual-number product refutes the splitting assertion in Dramburg Question 6.1. -/

/-
result
  proof_shape: content
  escape_witness: The two-component grading on DualNumber k × k has a nonzero
    degree-zero idempotent in the kernel of the canonical quotient composite,
    while the degree-zero algebra and the quotient both have scalar rank two.
  admission_basis: open-problem-resolution
  Direct frozen dependencies: none.
-/

import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import OmegaBuild.Commands

/-! A counterexample to Dramburg's Question 6.1 on split ideals. -/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S0.Certificates.Algebra.DramburgSplitIdealRefutation

open DirectSum
open TrivSqZeroExt

universe u

private abbrev A (k : Type u) := DualNumber k × k

variable (k : Type u) [Field k]

private abbrev constPart : Submodule k (A k) :=
  LinearMap.ker ((sndHom k k).comp (AlgHom.fst k (DualNumber k) k).toLinearMap)

private abbrev nilPart : Submodule k (A k) :=
  LinearMap.ker ((fstHom k k k).toLinearMap.comp (LinearMap.fst k (DualNumber k) k)) ⊓
    LinearMap.ker (LinearMap.snd k (DualNumber k) k)

private def pieces (i : ℤ) : Submodule k (A k) :=
  if i = 0 then constPart k else if i = 1 then nilPart k else ⊥

@[simp] private theorem mem_zero (x : A k) : x ∈ pieces k 0 ↔ x.1.snd = 0 := by
  simp [pieces, constPart, LinearMap.mem_ker]

@[simp] private theorem mem_one (x : A k) : x ∈ pieces k 1 ↔ x.1.fst = 0 ∧ x.2 = 0 := by
  simp [pieces, nilPart, LinearMap.mem_ker]

private theorem piece_eq_bot (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) : pieces k i = ⊥ := by
  simp [pieces, h0, h1]

private instance : SetLike.GradedMonoid (pieces k) where
  one_mem := (mem_zero k _).2 rfl
  mul_mem := by
    intro i j a b ha hb
    by_cases hi0 : i = 0
    · subst i
      rw [zero_add]
      have ha := (mem_zero k a).1 ha
      by_cases hj0 : j = 0
      · subst j
        have hb := (mem_zero k b).1 hb
        exact (mem_zero k _).2 (by simp [ha, hb])
      by_cases hj1 : j = 1
      · subst j
        have hb := (mem_one k b).1 hb
        exact (mem_one k _).2 (by simp [hb.1, hb.2])
      rw [piece_eq_bot k j hj0 hj1, Submodule.mem_bot] at hb
      simp [hb]
    by_cases hi1 : i = 1
    · subst i
      have ha := (mem_one k a).1 ha
      by_cases hj0 : j = 0
      · subst j
        rw [add_zero]
        exact (mem_one k _).2 (by simp [ha.1, ha.2])
      by_cases hj1 : j = 1
      · subst j
        have hb := (mem_one k b).1 hb
        rw [piece_eq_bot k (1 + 1) (by decide) (by decide), Submodule.mem_bot]
        exact Prod.ext (TrivSqZeroExt.ext (by simp [ha.1])
          (by simp [ha.1, hb.1])) (by simp [ha.2])
      rw [piece_eq_bot k j hj0 hj1, Submodule.mem_bot] at hb
      simp [hb]
    rw [piece_eq_bot k i hi0 hi1, Submodule.mem_bot] at ha
    simp [ha]

private def constCoord : A k →ₗ[k] pieces k 0 :=
  ((inlAlgHom k k k).toLinearMap.comp (fstHom k k k).toLinearMap |>.comp
    (LinearMap.fst k (DualNumber k) k)).prod (LinearMap.snd k (DualNumber k) k)
  |>.codRestrict (pieces k 0) (fun _ => (mem_zero k _).2 rfl)

private def nilCoord : A k →ₗ[k] pieces k 1 :=
  ((TrivSqZeroExt.inrHom k k).comp (sndHom k k) |>.comp
    (LinearMap.fst k (DualNumber k) k)).prod (0 : A k →ₗ[k] k)
  |>.codRestrict (pieces k 1) (fun _ => (mem_one k _).2 ⟨rfl, rfl⟩)

private def components : A k →ₗ[k] ⨁ i, pieces k i :=
  (lof k ℤ (fun i => pieces k i) 0).comp (constCoord k) +
    (lof k ℤ (fun i => pieces k i) 1).comp (nilCoord k)

private theorem coord_sum (x : A k) : (constCoord k x : A k) + nilCoord k x = x := by
  exact Prod.ext x.1.inl_fst_add_inr_snd_eq (add_zero x.2)

private instance : GradedAlgebra (pieces k) where
  toGradedMonoid := inferInstance
  toDecomposition :=
    Decomposition.ofLinearMap (pieces k) (components k)
      (by
        apply LinearMap.ext
        intro x
        simpa [components] using coord_sum k x)
      (by
        apply DirectSum.linearMap_ext
        intro i
        apply LinearMap.ext
        intro x
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
        change components k (x : A k) = _
        by_cases h0 : i = 0
        · subst i
          have hx := (mem_zero k x).1 x.property
          have hz : nilCoord k x = 0 := Subtype.ext (Prod.ext
            (by change inr ((x : A k).1.snd) = 0; simp [hx]) rfl)
          have hc : constCoord k x = x := Subtype.ext (by simpa [hz] using coord_sum k x)
          simp [components, hz, hc]
        by_cases h1 : i = 1
        · subst i
          have hx := (mem_one k x).1 x.property
          have hz : constCoord k x = 0 := Subtype.ext (Prod.ext
            (by change inl ((x : A k).1.fst) = 0; simp [hx.1]) hx.2)
          have hc : nilCoord k x = x := Subtype.ext (by simpa [hz] using coord_sum k x)
          simp [components, hz, hc]
        have hx : (x : A k) = 0 := by
          simpa only [piece_eq_bot k i h0 h1, Submodule.mem_bot] using x.property
        have hx' : x = 0 := Subtype.ext hx
        simp [hx'])

private def zeroEquiv : pieces k 0 ≃ₐ[k] k × k where
  toFun x := (x.val.1.fst, x.val.2)
  invFun x := ⟨(inl x.1, x.2), (mem_zero k _).2 rfl⟩
  left_inv x := Subtype.ext <|
    Prod.ext (TrivSqZeroExt.ext rfl ((mem_zero k x).1 x.property).symm) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def dualLinearEquiv : DualNumber k ≃ₗ[k] k × k where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev J : Ideal (A k) := RingHom.ker (AlgHom.fst k (DualNumber k) k).toRingHom

private noncomputable def quotientEquiv : (A k ⧸ J k) ≃ₐ[k] DualNumber k :=
  Ideal.quotientKerAlgEquivOfSurjective (f := AlgHom.fst k (DualNumber k) k)
    (fun x => ⟨(x, 0), rfl⟩)

private def claimAt : Prop :=
  ∀ (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (g : ℤ → Submodule k A) [GradedAlgebra g],
    (∀ i < 0, g i = ⊥) →
    IsSemisimpleRing (g 0) →
    Algebra.adjoin k ((g 0 : Set A) ∪ (g 1 : Set A)) = ⊤ →
    (∀ i, Module.Finite k (g i)) →
    ∀ (J : Ideal A) [J.IsTwoSided],
      Module.rank k (A ⧸ J) = Module.rank k (g 0) →
      Function.Bijective ((Ideal.Quotient.mkₐ k J).comp (SetLike.GradeZero.subalgebra g).val)

/-- The assertion of Question 6.1 with carriers in Type 0. -/
def claim : Prop := claimAt.{0}

private theorem both_ranks :
    Module.rank k (A k ⧸ J k) = 2 ∧ Module.rank k (pieces k 0) = 2 := by
  have prodRank : Module.rank k (k × k) = 2 := by
    rw [← Module.finrank_eq_rank, Module.finrank_prod, Module.finrank_self]
    norm_num
  exact ⟨((quotientEquiv k).toLinearEquiv.trans (dualLinearEquiv k)).rank_eq.trans prodRank,
    (zeroEquiv k).toLinearEquiv.rank_eq.trans prodRank⟩

private def killedIdempotent : pieces k 0 := ⟨(0, 1), (mem_zero k _).2 rfl⟩

private theorem killed_idempotent :
    killedIdempotent k ≠ 0 ∧ IsIdempotentElem (killedIdempotent k) ∧
      ((Ideal.Quotient.mkₐ k (J k)).comp (SetLike.GradeZero.subalgebra (pieces k)).val)
        (killedIdempotent k) = 0 := by
  refine ⟨fun h => one_ne_zero (congrArg (fun x : pieces k 0 => x.val.2) h), ?_, ?_⟩
  · exact Subtype.ext (Prod.ext (zero_mul _) (one_mul _))
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr rfl)

private theorem refuteAt (k : Type u) [Field k] : ¬ claimAt.{u} := by
  intro h
  have finiteDual : Module.Finite k (DualNumber k) :=
    Module.Finite.of_injective (dualLinearEquiv k).toLinearMap (dualLinearEquiv k).injective
  let : Module.Finite k (DualNumber k) := finiteDual
  have hgen : Algebra.adjoin k ((pieces k 0 : Set (A k)) ∪ (pieces k 1 : Set (A k))) = ⊤ := by
    apply top_unique
    intro x _
    rw [← coord_sum k x]
    apply Subalgebra.add_mem
    · exact Algebra.subset_adjoin (Or.inl (constCoord k x).property)
    · exact Algebra.subset_adjoin (Or.inr (nilCoord k x).property)
  have hb := h k (A k) (pieces k)
    (fun i hi => piece_eq_bot k i (by omega) (by omega))
    ((zeroEquiv k).symm.toRingEquiv.isSemisimpleRing)
    hgen (fun _ => inferInstance) (J k) ((both_ranks k).1.trans (both_ranks k).2.symm)
  exact (killed_idempotent k).1
    (hb.1 ((killed_idempotent k).2.2.trans (map_zero _).symm))

theorem result : ¬ claim := refuteAt ℚ

end D5.S0.Certificates.Algebra.DramburgSplitIdealRefutation
