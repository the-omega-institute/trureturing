/- GID: D5/S3/Zeros/GRH/New/Core/IndexIntersection
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/New/Core/IndexIntersection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Zeros/GRH/New/Core/IndexIntersection.claim; result=D5/S3/Zeros/GRH/New/Core/IndexIntersection.result; claim=D5/S3/Zeros/GRH/New/Core/IndexIntersection.claim
   digest: Exact image-lattice determinant divisibility and a sharp intersection obstruction. -/

import D5.S3.Zeros.GRH.New.Core.ModuleIndex
import Mathlib.NumberTheory.Padics.PadicIntegers
import OmegaBuild.Commands

/-! Exact coordinate index divisibility and the obstruction to exchanging a
family of clearing matrices for one common matrix at the same divisor. -/

compile_only_with_mathlib

set_option autoImplicit false

namespace GRHIndexIntersection

open Matrix Submodule

/-- The coordinate lattice with the j-th coordinate divisible by d j. -/
def coordinateLattice {O : Type*} [CommRing O] {n : ℕ} (d : Fin n → O) :
    Submodule O (Fin n → O) :=
  Submodule.pi Set.univ (fun j ↦ Ideal.span {d j})

/-- A square image lattice has an index certificate with divisor z exactly
when the determinant of its defining matrix divides z. Singular matrices and
zero-dimensional matrices are included. -/
theorem indexDvd_matrix_range_iff {O : Type*} [CommRing O] [IsDomain O]
    [ValuationRing O] {n : ℕ} (A : Matrix (Fin n) (Fin n) O) (z : O) :
    IndexDvd (⊤ : Submodule O (Fin n → O)) A.mulVecLin.range z ↔ A.det ∣ z := by
  classical
  constructor
  · intro h
    obtain ⟨u, hu, hmem⟩ := h n (fun k ↦ (1 : Matrix (Fin n) (Fin n) O) k)
      (fun _ ↦ Submodule.mem_top)
    have images (i : Fin n) : ∃ v, A *ᵥ v = u i := by
      obtain ⟨v, hv⟩ := hmem i
      refine ⟨v, ?_⟩
      ext j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply,
        Matrix.mulVecLin_apply] using congrFun hv j
    choose v hv using images
    have hu_eq : uᵀ = A * vᵀ := by
      ext i j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
        (congrFun (hv j) i).symm
    have hdet : A.det ∣ u.det := by
      rw [← Matrix.det_transpose u, hu_eq, Matrix.det_mul]
      exact dvd_mul_right _ _
    exact hdet.trans hu
  · intro h
    exact IndexDvd.of_det_dvd h (by rw [LinearMap.range_eq_map])

private theorem indexDvd_coordinate_lattice_iff {O : Type*} [CommRing O] [IsDomain O]
    [ValuationRing O] {n : ℕ} (d : Fin n → O) (z : O) :
    IndexDvd (⊤ : Submodule O (Fin n → O)) (coordinateLattice d) z ↔
      (∏ j, d j) ∣ z := by
  classical
  have hrange : (Matrix.diagonal d).mulVecLin.range = coordinateLattice d := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      simp [coordinateLattice, Submodule.mem_pi, Ideal.mem_span_singleton]
    · intro hv
      have hd : ∀ j, d j ∣ v j := fun j ↦
        Ideal.mem_span_singleton.mp ((Submodule.mem_pi.mp hv) j (Set.mem_univ j))
      choose w hw using hd
      refine ⟨w, ?_⟩
      ext j
      simpa [Matrix.mulVecLin_apply] using (hw j).symm
  rw [← hrange, indexDvd_matrix_range_iff, Matrix.det_diagonal]

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Separate index-divisibility certificates with divisor 2 over the 2-adic
integers always admit their intersection with divisor 2. -/
def claim : Prop :=
  ∀ (M N : Submodule ℤ_[2] (Fin 2 → ℤ_[2])),
    IndexDvd ⊤ M 2 → IndexDvd ⊤ N 2 → IndexDvd ⊤ (M ⊓ N) 2

/-- Each coordinate condition has index dividing 2, whereas their common
full-rank coordinate lattice requires a divisor divisible by 4. -/
theorem result : ¬ claim := by
  intro h
  let M : Submodule ℤ_[2] (Fin 2 → ℤ_[2]) := coordinateLattice ![2, 1]
  let N : Submodule ℤ_[2] (Fin 2 → ℤ_[2]) := coordinateLattice ![1, 2]
  have hM : IndexDvd ⊤ M 2 :=
    (indexDvd_coordinate_lattice_iff ![2, 1] (2 : ℤ_[2])).2 (by simp)
  have hN : IndexDvd ⊤ N 2 :=
    (indexDvd_coordinate_lattice_iff ![1, 2] (2 : ℤ_[2])).2 (by simp)
  have hMN : M ⊓ N = coordinateLattice (![2, 2] : Fin 2 → ℤ_[2]) := by
    ext v
    simp [M, N, coordinateLattice, Submodule.mem_pi, Ideal.mem_span_singleton,
      Fin.forall_fin_two]
  have bad := (indexDvd_coordinate_lattice_iff (![2, 2] : Fin 2 → ℤ_[2]) 2).1
    (hMN ▸ h M N hM hN)
  have : (2 : ℤ_[2]) ^ 2 ∣ (2 : ℤ_[2]) := by simpa [pow_two] using bad
  have : (2 ^ 2 : ℤ) ∣ (2 : ℤ) := (PadicInt.pow_p_dvd_int_iff 2 2).1 this
  norm_num at this

end GRHIndexIntersection
