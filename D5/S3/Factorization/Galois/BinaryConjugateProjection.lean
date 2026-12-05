/- GID: D5/S3/Factorization/Galois/BinaryConjugateProjection
   generality: G
   mirror-B: D5/B/S3/Factorization/Galois/BinaryConjugateProjection
   mirror-E: none(waiver:registration-template-not-established)
   anchors: []
   utility: none
   digest: A binary rank-one quadratic operator forces the conjugate rank obstruction. -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
The polynomial `H² + H + 1` acts identically on its one-dimensional binary
image. Its annihilation relations with `D` and `DB` therefore identify a
projection and force preservation of rank under the sandwich `DBD`.
-/

namespace D5.S3.Factorization.Galois.BinaryConjugateProjection

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]

/-- The rank-one quadratic operator is the projection onto `ker(DB)` along
`range(D)`, and the sandwich `DBD` has the same rank as `D`. -/
theorem conjugate_projection (H D : Module.End (ZMod 2) V) (B : V ≃ₗ[ZMod 2] V)
    (hF : finrank (ZMod 2) (range (H ^ 2 + H + 1)) = 1)
    (hFD : (H ^ 2 + H + 1) * D = 0)
    (hDBF : (D * B.toLinearMap) * (H ^ 2 + H + 1) = 0)
    (hD : finrank (ZMod 2) (range D) = finrank (ZMod 2) V - 1) :
    let F := H ^ 2 + H + 1
    IsIdempotentElem F ∧ ker F = range D ∧
      range F = ker (D * B.toLinearMap) ∧
      finrank (ZMod 2) (range (D * B.toLinearMap * D)) =
        finrank (ZMod 2) (range D) := by
  classical
  let F := H ^ 2 + H + 1
  change finrank (ZMod 2) (range F) = 1 at hF
  change F * D = 0 at hFD
  change (D * B.toLinearMap) * F = 0 at hDBF
  change IsIdempotentElem F ∧ _
  have hcomm : H * F = F * H := by dsimp [F]; noncomm_ring
  have hdouble (v : V) : v + v = 0 := by
    simpa only [show (2 : ZMod 2) = 0 from rfl, zero_smul] using
      (two_smul (ZMod 2) v).symm
  have hfix (u : range F) : F (u : V) = u := by
    by_cases hu : u = 0
    · simp [hu]
    have hHu : H (u : V) ∈ range F := by
      obtain ⟨v, hv⟩ := u.property
      refine ⟨H v, ?_⟩
      have hc := congrArg (fun f : Module.End (ZMod 2) V => f v) hcomm
      simpa only [Module.End.mul_apply, hv] using hc.symm
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hF ⟨H u, hHu⟩
    have hscalar : c • (u : V) = H u := congrArg Subtype.val hc
    have hc01 : c = 0 ∨ c = 1 := by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hc01 with rfl | rfl
    · have hz : H (u : V) = 0 := by simpa using hscalar.symm
      simp [F, pow_two, Module.End.mul_apply, hz]
    · have ho : H (u : V) = u := by simpa using hscalar.symm
      simp [F, pow_two, Module.End.mul_apply, ho, hdouble]
  have hid : IsIdempotentElem F := by
    ext x
    exact hfix ⟨F x, mem_range_self F x⟩
  have hdimF := F.finrank_range_add_finrank_ker
  have hker : ker F = range D := by
    apply (Submodule.eq_of_le_of_finrank_eq
      (range_le_ker_iff.mpr hFD) (by omega)).symm
  have hDBrange : range (D * B.toLinearMap) = range D :=
    range_comp_of_range_eq_top D B.range
  have hdimDB := (D * B.toLinearMap).finrank_range_add_finrank_ker
  rw [hDBrange] at hdimDB
  have him : range F = ker (D * B.toLinearMap) :=
    Submodule.eq_of_le_of_finrank_eq (range_le_ker_iff.mpr hDBF) (by omega)
  have hkernel : ker (D * B.toLinearMap * D) = ker D := by
    ext x
    constructor
    · intro hx
      have hDx : D x ∈ range F := by
        rw [him]
        exact hx
      have hz : F (D x) = 0 := by
        exact congrArg (fun f : Module.End (ZMod 2) V => f x) hFD
      exact (hid.mem_range_iff.mp hDx).symm.trans hz
    · intro hx
      change D (B (D x)) = 0
      rw [mem_ker.mp hx, map_zero, map_zero]
  have hdimD := D.finrank_range_add_finrank_ker
  have hdimDBD := (D * B.toLinearMap * D).finrank_range_add_finrank_ker
  rw [hkernel] at hdimDBD
  exact ⟨hid, hker, him, by omega⟩

end D5.S3.Factorization.Galois.BinaryConjugateProjection
