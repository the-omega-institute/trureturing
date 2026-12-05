/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.ToLinearEquiv]
   utility: none
   digest: The torus kernel of an integral matrix has order equal to the absolute determinant. -/

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic

/-!
For an integral square matrix, the kernel of its action on the real torus
parametrizes the integer points in the half-open fundamental parallelepiped.
For lifted simplex vertices the first matrix row consists of ones, so the
first lattice coordinate is the sum of the representatives.
-/

noncomputable section
open Finset
open scoped BigOperators
namespace D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup

abbrev Circle := AddCircle (1 : ℝ)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def rep (x : Circle) : ℝ := AddCircle.equivIco (1 : ℝ) 0 x

theorem rep_mem (x : Circle) : rep x ∈ Set.Ico (0 : ℝ) 1 := by
  simpa [rep] using (AddCircle.equivIco (1 : ℝ) 0 x).property

@[simp] theorem circle_rep (x : Circle) : (rep x : Circle) = x :=
  AddCircle.coe_equivIco

theorem rep_unique {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) : rep (x : Circle) = x := by
  apply AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0)
  simpa using hx

@[simp] private theorem rep_zero : rep 0 = 0 := by
  simpa only [AddCircle.coe_zero] using rep_unique (x := 0) (by simp)

theorem rep_cast (x : ℝ) : rep (x : Circle) = Int.fract x := by
  apply congrArg rep (AddCircle.coe_fract x).symm |>.trans
  exact rep_unique ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private theorem circle_eq_zero_iff {x : ℝ} : (x : Circle) = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  rw [AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

private def circleMap : ℝ →+ Circle := QuotientAddGroup.mk' _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def castVector (z : ι → ℤ) : ι → ℝ := fun i => z i

def torusMap (A : Matrix ι ι ℤ) : (ι → Circle) →+ (ι → Circle) where
  toFun x i := ∑ j, A i j • x j
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [sum_add_distrib]

abbrev Group (A : Matrix ι ι ℤ) := (torusMap A).ker

def coordinates (A : Matrix ι ι ℤ) (i : ι) : Group A →+ Circle :=
  (Pi.evalAddMonoidHom (fun _ : ι => Circle) i).comp (torusMap A).ker.subtype

def modOne : (ι → ℝ) →+ (ι → Circle) where
  toFun x i := x i
  map_zero' := by ext i; exact AddCircle.coe_zero (1 : ℝ)
  map_add' x y := by ext i; exact AddCircle.coe_add (1 : ℝ) (x i) (y i)

omit [Fintype ι] [DecidableEq ι] in
theorem modOne_zero_iff (x : ι → ℝ) : modOne x = 0 ↔ ∃ z : ι → ℤ, castVector z = x := by
  constructor
  · intro hx
    have h i := circle_eq_zero_iff.mp (congrFun hx i)
    choose z hz using h
    exact ⟨z, funext hz⟩
  · rintro ⟨z, rfl⟩
    ext i
    exact circle_eq_zero_iff.mpr ⟨z i, rfl⟩

def realMatrix (A : Matrix ι ι ℤ) : Matrix ι ι ℝ := A.map (Int.castRingHom ℝ)

omit [DecidableEq ι] in
theorem realMatrix_mulVec_cast (A : Matrix ι ι ℤ) (z : ι → ℤ) :
    (realMatrix A).mulVec (castVector z) = castVector (A.mulVec z) := by
  ext i
  simp [realMatrix, castVector, Matrix.mulVec, dotProduct, Int.cast_sum]

omit [DecidableEq ι] in
theorem torusMap_modOne (A : Matrix ι ι ℤ) (x : ι → ℝ) :
    torusMap A (modOne x) = modOne ((realMatrix A).mulVec x) := by
  ext i
  change ∑ j, A i j • (x j : Circle) = circleMap (∑ j, (A i j : ℝ) * x j)
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [← zsmul_eq_mul, map_zsmul]
  rfl

def representative (A : Matrix ι ι ℤ) (g : Group A) : ι → ℝ := fun i => rep (g.val i)

omit [DecidableEq ι] in
@[simp] theorem modOne_representative (A : Matrix ι ι ℤ) (g : Group A) :
    modOne (representative A g) = g.val := funext fun i => circle_rep (g.val i)

def realEquiv (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  (realMatrix A).toLinearEquiv (Pi.basisFun ℝ ι) <| isUnit_iff_ne_zero.mpr <| by
    simpa [realMatrix, ← Int.cast_det] using (show (A.det : ℝ) ≠ 0 by exact_mod_cast hA)

theorem realEquiv_apply (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) (x : ι → ℝ) :
    realEquiv A hA x = (realMatrix A).mulVec x := by
  change Matrix.toLin (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι) (realMatrix A) x = _
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]

/-- The lattice points of the half-open fundamental parallelepiped. -/
def Parallelepiped (A : Matrix ι ι ℤ) :=
  {z : ι → ℤ // ∃ x : ι → ℝ, (∀ i, x i ∈ Set.Ico 0 1) ∧
    (realMatrix A).mulVec x = castVector z}

omit [DecidableEq ι] in
theorem representative_integral (A : Matrix ι ι ℤ) (g : Group A) :
    ∃ z : ι → ℤ, castVector z = (realMatrix A).mulVec (representative A g) := by
  apply (modOne_zero_iff _).mp
  rw [← torusMap_modOne, modOne_representative]
  exact g.property

/-- Batyrev–Hofscheier, Remark 2.2. -/
def parallelepipedEquiv (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    Group A ≃ Parallelepiped A :=
  Equiv.ofBijective
    (fun g => ⟨(representative_integral A g).choose,
      ⟨representative A g, fun i => rep_mem _, (representative_integral A g).choose_spec.symm⟩⟩)
    (by
      constructor
      · intro g h heq
        apply Subtype.ext
        rw [← modOne_representative A g, ← modOne_representative A h]
        congr 1
        apply (realEquiv A hA).injective
        rw [realEquiv_apply, realEquiv_apply, ← (representative_integral A g).choose_spec,
          ← (representative_integral A h).choose_spec]
        exact congrArg castVector (congrArg Subtype.val heq)
      · rintro ⟨z, x, hx, he⟩
        have hg : modOne x ∈ (torusMap A).ker := by
          rw [AddMonoidHom.mem_ker, torusMap_modOne, he]
          exact (modOne_zero_iff _).mpr ⟨z, rfl⟩
        let g : Group A := ⟨modOne x, hg⟩
        have hr : representative A g = x := funext fun i => rep_unique (hx i)
        refine ⟨g, Subtype.ext (funext fun i => ?_)⟩
        apply Int.cast_injective (α := ℝ)
        exact congrFun ((representative_integral A g).choose_spec.trans (hr ▸ he)) i)

private def fromLattice (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    (ι → ℤ) →+ Group A where
  toFun z := ⟨modOne ((realEquiv A hA).symm (castVector z)), by
    rw [AddMonoidHom.mem_ker, torusMap_modOne, ← realEquiv_apply A hA,
      LinearEquiv.apply_symm_apply]
    exact (modOne_zero_iff _).mpr ⟨z, rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    change modOne ((realEquiv A hA).symm (castVector 0)) = 0
    have hz : castVector (0 : ι → ℤ) = 0 := by ext i; simp [castVector]
    rw [hz, map_zero, map_zero]
  map_add' z w := by
    apply Subtype.ext
    change modOne ((realEquiv A hA).symm (castVector (z + w))) =
      modOne ((realEquiv A hA).symm (castVector z)) +
        modOne ((realEquiv A hA).symm (castVector w))
    have e : castVector (z + w) = castVector z + castVector w := by
      ext i
      exact Int.cast_add (z i) (w i)
    rw [e, map_add, map_add]

private theorem fromLattice_surjective (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    Function.Surjective (fromLattice A hA) := by
  intro g
  obtain ⟨z, hz⟩ := representative_integral A g
  use z
  apply Subtype.ext
  change modOne ((realEquiv A hA).symm (castVector z)) = g.val
  rw [hz, ← realEquiv_apply A hA, LinearEquiv.symm_apply_apply, modOne_representative]

private theorem fromLattice_ker (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    (fromLattice A hA).ker = (LinearMap.range (Matrix.toLin' A)).toAddSubgroup := by
  ext z
  change fromLattice A hA z = 0 ↔ ∃ w, Matrix.toLin' A w = z
  rw [← Subtype.coe_inj]
  change modOne ((realEquiv A hA).symm (castVector z)) = 0 ↔ _
  rw [modOne_zero_iff]
  apply exists_congr
  intro w
  rw [← (realEquiv A hA).injective.eq_iff, LinearEquiv.apply_symm_apply,
    realEquiv_apply, realMatrix_mulVec_cast, Matrix.toLin'_apply]
  constructor
  · intro he
    exact funext fun i => Int.cast_injective (α := ℝ) (congrFun he i)
  · exact congrArg castVector

/-- The height group has order equal to the absolute determinant of the lift. -/
theorem card_group (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    Nat.card (Group A) = A.det.natAbs := by
  let f : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := Matrix.toLin' A
  let e := LinearEquiv.ofInjective f (by
    intro x y hxy
    exact A.mulVec_injective_of_det_ne_zero hA (by simpa only [f, Matrix.toLin'_apply] using hxy))
  have hd := Submodule.natAbs_det_equiv (LinearMap.range f) e.toAddEquiv
  change (LinearMap.det f).natAbs = Nat.card ((ι → ℤ) ⧸ LinearMap.range f) at hd
  rw [LinearMap.det_toLin'] at hd
  have hq := QuotientAddGroup.quotientKerEquivOfSurjective (fromLattice A hA)
    (fromLattice_surjective A hA)
  calc
    Nat.card (Group A) = Nat.card ((ι → ℤ) ⧸ (fromLattice A hA).ker) :=
      (Nat.card_congr hq.toEquiv).symm
    _ = Nat.card ((ι → ℤ) ⧸ (LinearMap.range f).toAddSubgroup) :=
      congrArg (fun H : AddSubgroup (ι → ℤ) => Nat.card ((ι → ℤ) ⧸ H)) (fromLattice_ker A hA)
    _ = A.det.natAbs := hd.symm

theorem finite_group (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) : Finite (Group A) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_group A hA]
    simpa using hA)

end D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup
