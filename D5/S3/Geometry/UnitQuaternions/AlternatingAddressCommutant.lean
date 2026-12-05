/- GID: D5/S3/Geometry/UnitQuaternions/AlternatingAddressCommutant
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/AlternatingAddressCommutant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.GroupTheory.SpecificGroups.Alternating]
   utility: none
   digest: Even permutations of four corners impose the full permutation commutant on a single rational eight-address register. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace D5.S3.Geometry.UnitQuaternions.AlternatingAddressCommutant

open ConeAddressCommutants

noncomputable section
set_option autoImplicit false

private theorem spare_corners (x y : Corner) :
    ∃ u v : Corner, u ≠ v ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v := by
  revert x y
  decide

private theorem even_agrees_on_pair (p : Equiv.Perm Corner) (x y : Corner) :
    ∃ q : alternatingGroup Corner, (q : Equiv.Perm Corner) x = p x ∧
      (q : Equiv.Perm Corner) y = p y := by
  by_cases hp : p ∈ alternatingGroup Corner
  · exact ⟨⟨p, hp⟩, rfl, rfl⟩
  · obtain ⟨u, v, huv, hxu, hxv, hyu, hyv⟩ := spare_corners x y
    refine ⟨⟨p * Equiv.swap u v, ?_⟩, ?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup] at hp ⊢
      rw [map_mul, (Int.units_eq_one_or p.sign).resolve_left hp, Equiv.Perm.sign_swap huv, Int.units_mul_self]
    · simpa using congrArg p (Equiv.swap_apply_of_ne_of_ne hxu hxv)
    · simpa using congrArg p (Equiv.swap_apply_of_ne_of_ne hyu hyv)


/-- A rational operator on the two marked copies commutes with all even
corner relabellings exactly when it commutes with every corner permutation. -/
theorem alternating_commutes_iff (A : Operator) :
    A ∈ fixedAlgebra (fun q : alternatingGroup Corner => (q : Equiv.Perm Corner)) ↔
    ∀ p : Equiv.Perm Corner, (transport p).permMatrix ℚ * A = A * (transport p).permMatrix ℚ := by
  rw [fixedAlgebra, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h p
    change (transport p).toPEquiv.toMatrix * A = A * (transport p).toPEquiv.toMatrix
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext ⟨i,x⟩ ⟨j,y⟩
    obtain ⟨q, hx, hy⟩ := even_agrees_on_pair p x (p.symm y)
    have eq := h _ ⟨q, rfl⟩
    change (transport q.val).toPEquiv.toMatrix * A = A * (transport q.val).toPEquiv.toMatrix at eq
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at eq
    have hy' : q.val.symm y = p.symm y := q.val.symm_apply_eq.mpr (by simpa using hy.symm)
    simpa [Matrix.submatrix, transport, hx, hy'] using congrFun (congrFun eq (i,x)) (j,y)
  · rintro h _ ⟨q, rfl⟩
    exact h q.val

end
end D5.S3.Geometry.UnitQuaternions.AlternatingAddressCommutant
