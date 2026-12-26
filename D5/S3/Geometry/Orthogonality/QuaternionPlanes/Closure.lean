/- GID: D5/S3/Geometry/Orthogonality/QuaternionPlanes/Closure
   generality: G
   mirror-B: D5/B/S3/Geometry/Orthogonality/QuaternionPlanes/Closure
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Quaternion, mathlib/module/Mathlib.LinearAlgebra.BilinearForm.Orthogonal]
   utility: none
   digest: Quaternion subspaces of dimension at most two are closed under the conjugated ternary product. -/
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Ternary closure of Hamilton quaternion planes

A quaternion subspace of dimension at most two is closed under multiplication
with conjugation in the middle argument. This construction works over any
field. The coefficient pairing is nondegenerate even when some nonzero
quaternions have zero norm square.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Quaternion
open Quaternion Submodule

namespace D5.S3.Geometry.Orthogonality.QuaternionPlanes

variable {R : Type*} [CommRing R]

/-- The Hamilton coefficient pairing. -/
def pairing : LinearMap.BilinForm R ℍ[R] :=
  LinearMap.mk₂ R (fun q x => (star q * x).re)
    (by intros; rw [star_add, add_mul, re_add])
    (by intros; rw [Quaternion.star_smul, Algebra.smul_mul_assoc, re_smul])
    (by intros; rw [mul_add, re_add])
    (by intros; rw [Algebra.mul_smul_comm, re_smul])

private theorem pairing_apply (q x : ℍ[R]) : pairing q x = (star q * x).re := rfl

private theorem pairing_coords (q x : ℍ[R]) :
    pairing q x = q.re * x.re + q.imI * x.imI + q.imJ * x.imJ + q.imK * x.imK := by
  simp only [pairing_apply, re_mul, re_star, imI_star, imJ_star, imK_star]
  ring

private theorem pairing_nondegenerate : (pairing : LinearMap.BilinForm R ℍ[R]).Nondegenerate := by
  have left : ∀ q : ℍ[R], (∀ x : ℍ[R], pairing q x = 0) → q = 0 := by
    intro q h
    apply Quaternion.ext
    · simpa [pairing_coords] using h ⟨1, 0, 0, 0⟩
    · simpa [pairing_coords] using h ⟨0, 1, 0, 0⟩
    · simpa [pairing_coords] using h ⟨0, 0, 1, 0⟩
    · simpa [pairing_coords] using h ⟨0, 0, 0, 1⟩
  exact ⟨left, fun q h => left q fun x => by
    rw [pairing_coords, mul_comm q.re, mul_comm q.imI, mul_comm q.imJ, mul_comm q.imK]
    exact (pairing_coords x q).symm.trans (h x)⟩

private theorem repeated_outer (a b : ℍ[R]) :
    a * star b * a = (2 * (a * star b).re) • a - normSq a • b := by
  have e := Quaternion.star_add_self' (a * star b)
  rw [star_mul, star_star] at e
  calc
    a * star b * a = ((b * star a + a * star b) - b * star a) * a := by
      rw [add_sub_cancel_left]
    _ = _ := by
      rw [e, sub_mul, mul_assoc b, star_mul_self, Quaternion.coe_mul_eq_smul,
        ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]

private theorem triple_mem_span_pair (a b x y z : ℍ[R])
    (hx : x ∈ span R {a, b}) (hy : y ∈ span R {a, b}) (hz : z ∈ span R {a, b}) :
    x * star y * z ∈ span R {a, b} := by
  let U := span R {a, b}
  have ha : a ∈ U := subset_span (by simp)
  have hb : b ∈ U := subset_span (by simp)
  have first (c d : ℍ[R]) (hd : d ∈ U) : c * star c * d ∈ U := by
    rw [self_mul_star, Quaternion.coe_mul_eq_smul]
    exact U.smul_mem _ hd
  have last (c d : ℍ[R]) (hc : c ∈ U) : c * star d * d ∈ U := by
    rw [mul_assoc, star_mul_self, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]
    exact U.smul_mem _ hc
  have outer (c d : ℍ[R]) (hc : c ∈ U) (hd : d ∈ U) : c * star d * c ∈ U := by
    rw [repeated_outer]
    exact U.sub_mem (U.smul_mem _ hc) (U.smul_mem _ hd)
  obtain ⟨p, q, rfl⟩ := mem_span_pair.mp hx
  obtain ⟨r, s, rfl⟩ := mem_span_pair.mp hy
  obtain ⟨t, u, rfl⟩ := mem_span_pair.mp hz
  change _ ∈ U
  simp only [star_add, Quaternion.star_smul, add_mul, mul_add, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm]
  repeat first
    | apply U.add_mem
    | apply U.smul_mem
    | exact first a a ha
    | exact first a b hb
    | exact outer a b ha hb
    | exact last a b ha
    | exact last b a hb
    | exact outer b a hb ha
    | exact first b a ha
    | exact first b b hb

section Field
variable {K : Type*} [Field K]

private theorem exists_span_pair (U : Submodule K ℍ[K]) (hU : Module.finrank K U ≤ 2) :
    ∃ a b : ℍ[K], U = span K {a, b} := by
  have sizes : Module.finrank K U = 0 ∨ Module.finrank K U = 1 ∨
      Module.finrank K U = 2 := by omega
  rcases sizes with hzero | hone | htwo
  · let b := Module.finBasisOfFinrankEq K U hzero
    refine ⟨0, 0, le_antisymm ?_ ?_⟩
    · intro x hx
      have h := b.sum_repr ⟨x,hx⟩
      rw [Fin.sum_univ_zero] at h
      have e : 0 = x := congrArg Subtype.val h
      rw [← e]
      exact zero_mem _
    · exact span_le.mpr (by simp)
  · let b := Module.finBasisOfFinrankEq K U hone
    refine ⟨b 0, 0, le_antisymm ?_ ?_⟩
    · intro x hx
      have h := b.sum_repr ⟨x,hx⟩
      rw [Fin.sum_univ_one] at h
      exact mem_span_pair.mpr ⟨_, 0, by simpa using congrArg Subtype.val h⟩
    · apply span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact (b 0).2
      · exact zero_mem _
  · let b := Module.finBasisOfFinrankEq K U htwo
    refine ⟨b 0, b 1, le_antisymm ?_ ?_⟩
    · intro x hx
      have h := b.sum_repr ⟨x,hx⟩
      rw [Fin.sum_univ_two] at h
      exact mem_span_pair.mpr ⟨_, _, congrArg Subtype.val h⟩
    · apply span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact (b 0).2
      · exact (b 1).2

/-- Quaternion subspaces of dimension at most two are closed under the ternary product. -/
theorem triple_mem_of_finrank_le_two (U : Submodule K ℍ[K]) (hU : Module.finrank K U ≤ 2)
    {x y z : ℍ[K]} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) : x * star y * z ∈ U := by
  obtain ⟨a, b, rfl⟩ := exists_span_pair U hU
  exact triple_mem_span_pair a b x y z hx hy hz

/-- Dimension of the orthogonal complement in the Hamilton coefficient pairing. -/
theorem finrank_orthogonal (U : Submodule K ℍ[K]) :
    Module.finrank K (pairing.orthogonal U) = 4 - Module.finrank K U := by
  rw [LinearMap.BilinForm.finrank_orthogonal pairing_nondegenerate]
  have h := (QuaternionAlgebra.linearEquivTuple (-1 : K) 0 (-1)).finrank_eq
  have hn : Module.finrank K ℍ[K] = 4 := by simpa using h
  rw [hn]
end Field

end D5.S3.Geometry.Orthogonality.QuaternionPlanes
