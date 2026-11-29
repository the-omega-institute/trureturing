/- GID: D5/S3/VertexAlgebra/StateField/C48MixedPrimaryExterior
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:internal-proof-component)
   anchors: []
   utility: none
   digest: Exterior-square operators for the mixed primary OPE and Jacobi reconstruction. -/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.ExteriorPower.BilinForm
import all Mathlib.LinearAlgebra.ExteriorPower.BilinForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

/-! The mixed primary OPE and its Jacobi reconstruction share the wedge,
commutator, and bilinear-form action on the exterior square. -/

compile_only_with_mathlib

public section

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE

noncomputable section

variable {P : Type*} [AddCommGroup P] [Module ℂ P]

/-- The exterior product of two vectors. -/
@[expose] def wedge (a b : P) : (⋀[ℂ]^2 P) := exteriorPower.ιMulti ℂ 2 ![a, b]

/-- Linear maps on the exterior square are determined by decomposable wedges. -/
theorem wedge_ext {N : Type*} [AddCommGroup N] [Module ℂ N]
    {f g : (⋀[ℂ]^2 P) →ₗ[ℂ] N} (h : ∀ a b, f (wedge a b) = g (wedge a b)) : f = g := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  have hv : ![v 0, v 1] = v := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  simpa only [wedge, hv, LinearMap.compAlternatingMap_apply] using h (v 0) (v 1)

private def exteriorSquareLift {N : Type*} [AddCommGroup N] [Module ℂ N]
    (f : P →ₗ[ℂ] P →ₗ[ℂ] N) (h : ∀ a, f a a = 0) : (⋀[ℂ]^2 P) →ₗ[ℂ] N :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v => f (v 0) (v 1)
      map_update_add' := by
        intro _ v i x y
        fin_cases i <;> simp [LinearMap.add_apply]
      map_update_smul' := by
        intro _ v i c x
        fin_cases i <;> simp [LinearMap.smul_apply]
      map_eq_zero_of_eq' := by
        intro v i j hij hne
        fin_cases i <;> fin_cases j <;> simp_all }

@[simp] private theorem exteriorSquareLift_wedge {N : Type*} [AddCommGroup N] [Module ℂ N]
    (f : P →ₗ[ℂ] P →ₗ[ℂ] N) (h : ∀ a, f a a = 0) (a b : P) :
    exteriorSquareLift f h (wedge a b) = f a b := by
  rw [wedge, exteriorSquareLift, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private def endCommutator : Module.End ℂ P →ₗ[ℂ] Module.End ℂ P →ₗ[ℂ] Module.End ℂ P :=
  LinearMap.mul ℂ _ - (LinearMap.mul ℂ _).flip

/-- The commutator of the projected weight-three modes on the exterior square. -/
def commutator (A : P →ₗ[ℂ] Module.End ℂ P) : (⋀[ℂ]^2 P) →ₗ[ℂ] Module.End ℂ P :=
  exteriorSquareLift ((endCommutator.compl₂ A).comp A) (by
    intro a
    change A a * A a - A a * A a = 0
    exact sub_self _)

/-- Evaluate the exterior-square commutator on a decomposable wedge. -/
@[simp] theorem commutator_wedge (A : P →ₗ[ℂ] Module.End ℂ P) (a b : P) :
    commutator A (wedge a b) = A a * A b - A b * A a := by
  rw [commutator, exteriorSquareLift_wedge]
  rfl

/-- The operator x ↦ s(b,x)a − s(a,x)b on a decomposable exterior product. -/
def W (s : LinearMap.BilinForm ℂ P) : (⋀[ℂ]^2 P) →ₗ[ℂ] Module.End ℂ P :=
  let f := (LinearMap.smulRightₗ (R := ℂ) (M := P) (M₂ := P)).comp s
  exteriorSquareLift (f.flip - f) (by
    intro a
    change f a a - f a a = 0
    exact sub_self _)

@[simp] theorem W_wedge_apply (s : LinearMap.BilinForm ℂ P) (a b x : P) :
    W s (wedge a b) x = s b x • a - s a x • b := by
  rw [W, exteriorSquareLift_wedge]
  rfl

/-- Pairing the image of W with s recovers the negative determinant form. -/
theorem W_pairing (s : LinearMap.BilinForm ℂ P) (u : ⋀[ℂ]^2 P) (x y : P) :
    s (W s u x) y = -s.exteriorPower 2 u (wedge x y) := by
  have pair (x y : P) :
      ((s.flip y).comp ((LinearMap.applyₗ (R := ℂ)) x)).comp (W s) =
        -((s.exteriorPower 2).flip (wedge x y)) := by
    apply wedge_ext
    intro a b
    change s (W s (wedge a b) x) y = -s.exteriorPower 2 (wedge a b) (wedge x y)
    rw [W_wedge_apply, wedge, wedge, LinearMap.BilinForm.bilinForm_ιMulti_ιMulti,
      Matrix.det_fin_two]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  exact LinearMap.congr_fun (pair x y) u

namespace LocalOPE

/-- Interchanging the two entries of a wedge negates it. -/
theorem wedge_swap (a b : P) : wedge b a = -wedge a b := by
  change exteriorPower.ιMulti ℂ 2 ![b, a] = -exteriorPower.ιMulti ℂ 2 ![a, b]
  have h := (exteriorPower.ιMulti ℂ 2 (M := P)).map_swap ![a, b]
    (i := (0 : Fin 2)) (j := 1) (by decide)
  rw [show ![a, b] ∘ Equiv.swap 0 1 = ![b, a] from
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)] at h
  exact h

end LocalOPE

end

end D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
