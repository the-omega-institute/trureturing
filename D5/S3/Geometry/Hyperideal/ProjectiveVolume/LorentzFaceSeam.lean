/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam
   mirror-E: none(waiver:paired-lorentz-face-and-polar-seam)
   anchors: []
   utility: none
   digest: Matched face Gram frames have a unique Lorentz gluing isometry reversing the unit outward normal and preserving normalized polar pairings. -/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.LorentzFaceSeam

noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

abbrev face (B : LinearMap.BilinForm ℝ V) (n : V) : Submodule ℝ V :=
  (B n).ker

def tangent (B : LinearMap.BilinForm ℝ V) (n : V) (h : B n n = 1) :
    V →ₗ[ℝ] face B n :=
  (LinearMap.id - (B n).smulRight n).codRestrict _ (fun x => by
    change B n (x - B n x • n) = 0
    simp [h, smul_eq_mul])

@[simp] theorem tangent_coe (B : LinearMap.BilinForm ℝ V) (n : V) (h : B n n = 1)
    (x : V) : (tangent B n h x : V) = x - B n x • n := rfl

@[simp] theorem normal_tangent (B : LinearMap.BilinForm ℝ V) (n : V)
    (h : B n n = 1) (x : V) : B n (tangent B n h x : V) = 0 :=
  (tangent B n h x).property

@[simp] theorem normal_face (B : LinearMap.BilinForm ℝ V) (n : V)
    (x : face B n) : B n (x : V) = 0 := x.property

theorem split (B : LinearMap.BilinForm ℝ V) (n : V) (h : B n n = 1)
    (x : V) : (tangent B n h x : V) + B n x • n = x := by simp

@[simp] theorem tangent_face (B : LinearMap.BilinForm ℝ V) (n : V) (h : B n n = 1)
    (x : face B n) : tangent B n h (x : V) = x := by
  apply Subtype.ext
  simp

@[simp] theorem tangent_normal (B : LinearMap.BilinForm ℝ V) (n : V) (h : B n n = 1) :
    tangent B n h n = 0 := by
  apply Subtype.ext
  simp [h]

def glue (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W)
    (n : V) (m : W) (h : B n n = 1) (f : face B n →ₗ[ℝ] face C m) :
    V →ₗ[ℝ] W :=
  (face C m).subtype.comp (f.comp (tangent B n h)) - (B n).smulRight m

variable {B : LinearMap.BilinForm ℝ V} {C : LinearMap.BilinForm ℝ W}
variable {n : V} {m : W} (h : B n n = 1) (k : C m m = 1)
variable (f : face B n →ₗ[ℝ] face C m)

@[simp] theorem glue_apply (x : V) :
    glue B C n m h f x = (f (tangent B n h x) : W) - B n x • m := rfl

@[simp] theorem glue_face (x : face B n) : glue B C n m h f x = (f x : W) := by
  simp

@[simp] theorem glue_normal : glue B C n m h f n = -m := by simp [h]

include k in
theorem signed_normal (x : V) : C m (glue B C n m h f x) = -B n x := by
  simp [k, smul_eq_mul]

@[simp] theorem tangent_glue (x : V) :
    tangent C m k (glue B C n m h f x) = f (tangent B n h x) := by
  simp [map_sub, map_smul]

theorem unique (A : V →ₗ[ℝ] W) (hf : ∀ x : face B n, A x = (f x : W))
    (hn : A n = -m) : A = glue B C n m h f := by
  ext x
  calc
    A x = A ((tangent B n h x : V) + B n x • n) := by rw [split]
    _ = glue B C n m h f x := by
      rw [map_add, map_smul, hf, hn, glue_apply, smul_neg, sub_eq_add_neg]

theorem glue_inverse (e : face B n ≃ₗ[ℝ] face C m) (x : V) :
    glue C B m n k e.symm.toLinearMap (glue B C n m h e.toLinearMap x) = x := by
  rw [glue_apply, tangent_glue h k, signed_normal h k]
  simp [sub_eq_add_neg]

def glueEquiv (e : face B n ≃ₗ[ℝ] face C m) : V ≃ₗ[ℝ] W :=
  { glue B C n m h e.toLinearMap with
    invFun := glue C B m n k e.symm.toLinearMap
    left_inv := glue_inverse h k e
    right_inv := fun x => glue_inverse k h e.symm x }

theorem form_expand (B : LinearMap.BilinForm ℝ V) (n : V) (h : B n n = 1)
    (hs : ∀ x y, B x y = B y x) (x y : V) :
    B x y = B (tangent B n h x) (tangent B n h y) + B n x * B n y := by
  calc
    B x y = B ((tangent B n h x : V) + B n x • n)
        ((tangent B n h y : V) + B n y • n) := by rw [split, split]
    _ = _ := by
      have z : B (tangent B n h x : V) n = 0 := by
        rw [hs]; exact normal_tangent B n h x
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        normal_tangent, h, z, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
      rw [mul_comm (B n y) (B n x)]

include k in
theorem isometry (hs : ∀ x y, B x y = B y x) (ht : ∀ x y, C x y = C y x)
    (hf : ∀ x y : face B n, C (f x : W) (f y : W) = B x y) (x y : V) :
    C (glue B C n m h f x) (glue B C n m h f y) = B x y := by
  rw [form_expand C m k ht, tangent_glue h k, tangent_glue h k,
    signed_normal h k, signed_normal h k, hf, neg_mul_neg]
  exact (form_expand B n h hs x y).symm

include k in
theorem polar_pairing (hs : ∀ x y, B x y = B y x) (ht : ∀ x y, C x y = C y x)
    (hf : ∀ x y : face B n, C (f x : W) (f y : W) = B x y)
    (v : face B n) (x : V) : C (f v : W) (glue B C n m h f x) = B v x := by
  rw [← glue_face h f v, isometry h k f hs ht hf]

include k in
/-- Actual paired polar cuts are transported after timelike unit normalization. -/
theorem normalized_polar (hs : ∀ x y, B x y = B y x) (ht : ∀ x y, C x y = C y x)
    (hf : ∀ x y : face B n, C (f x : W) (f y : W) = B x y)
    (v : face B n) (x : V) :
    C (f v : W) ((Real.sqrt (-C (glue B C n m h f x) (glue B C n m h f x)))⁻¹ •
        glue B C n m h f x) = B v ((Real.sqrt (-B x x))⁻¹ • x) := by
  rw [isometry h k f hs ht hf]
  simp only [map_smul, smul_eq_mul, polar_pairing h k f hs ht hf]

section Frame

open scoped BigOperators

variable {I : Type*} [Fintype I] (a : Module.Basis I ℝ (face B n)) (b : Module.Basis I ℝ (face C m))

def matchedFace : face B n ≃ₗ[ℝ] face C m := a.equiv b (Equiv.refl I)

omit [Fintype I] in
@[simp] theorem matchedFace_apply (i : I) : matchedFace a b (a i) = b i := by
  simp [matchedFace]

theorem matchedForm (H : ∀ i j, C (b i : W) (b j : W) = B (a i : V) (a j : V))
    (x y : face B n) :
    C ((matchedFace a b x : face C m) : W) ((matchedFace a b y : face C m) : W) =
      B (x : V) (y : V) := by
  let f := matchedFace a b
  have repr_target (z : face B n) : (↑(f z) : W) = ∑ i, a.repr z i • (b i : W) := by
    let g := (face C m).subtype.comp f.toLinearMap
    have hg := congrArg g (a.sum_repr z).symm
    simp only [map_sum, map_smul] at hg
    change (↑(matchedFace a b z) : W) = _ at hg
    simpa [f, g] using hg
  have repr_source (z : face B n) : (z : V) = ∑ i, a.repr z i • (a i : V) := by
    have hg := congrArg (face B n).subtype (a.sum_repr z).symm
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using hg
  change C (↑(f x)) (↑(f y)) = B (x : V) (y : V)
  rw [repr_target x, repr_target y, repr_source x, repr_source y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, H]

/-- Paired Gram frames yield the unique orientation-reversing normal extension,
and it preserves every matched polar pairing on the actual normalized rays. -/
theorem face_seam
    (hs : ∀ x y, B x y = B y x) (ht : ∀ x y, C x y = C y x)
    (H : ∀ i j, C (b i : W) (b j : W) = B (a i : V) (a j : V)) :
    let A := glueEquiv h k (matchedFace a b)
    (∀ v : face B n, A v = (matchedFace a b v : W)) ∧
    A n = -m ∧
    (∀ x, C m (A x) = -B n x) ∧
    (∀ x y, C (A x) (A y) = B x y) ∧
    (∀ i x,
      C (b i : W) ((Real.sqrt (-C (A x) (A x)))⁻¹ • A x) =
        B (a i : V) ((Real.sqrt (-B x x))⁻¹ • x)) ∧
    (∀ T : V →ₗ[ℝ] W, (∀ v : face B n, T v = (matchedFace a b v : W)) →
      T n = -m → T = A.toLinearMap) := by
  let e := matchedFace a b
  refine ⟨glue_face h e.toLinearMap, glue_normal h e.toLinearMap,
    signed_normal h k e.toLinearMap, isometry h k e.toLinearMap hs ht (matchedForm a b H),
    ?_, fun T hf hn => unique h e.toLinearMap T hf hn⟩
  intro i x
  change C (b i : W)
    ((Real.sqrt (-C (glue B C n m h e.toLinearMap x) (glue B C n m h e.toLinearMap x)))⁻¹ •
      glue B C n m h e.toLinearMap x) = _
  have w := normalized_polar h k e.toLinearMap hs ht (matchedForm a b H) (a i) x
  change C (↑(e (a i))) _ = _ at w
  rw [show e (a i) = b i from matchedFace_apply a b i] at w
  exact w

end Frame

end
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.LorentzFaceSeam
