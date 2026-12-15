/- GID: D5/S3/Geometry/Projective/CevaCrossRatio
   generality: G
   mirror-B: D5/B/S3/Geometry/Projective/CevaCrossRatio
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Projectivization.Basic]
   utility: none
   digest: Common quotient pencils factor real affine Ceva's coeff. into projective cross-ratios. -/

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Ring.Basic

/-!
# Cross-ratios for the Ceva coefficient

Karpenkov and Schulze, *Phantoms of frameworks and their stressability*,
Definitions 2.1–2.4 and Problem 2.11 (https://arxiv.org/abs/2612.13977v1).
There are `m + 3` cycle vertices and `d` frame points at each vertex. The paper assumes
affine dimension `d + 1 ≥ 2`. Remark 2.2 supplies the homogeneous lifts.
-/

open scoped BigOperators

set_option autoImplicit false

noncomputable section

namespace CevaCrossRatio

variable {K : Type*} [Field K]

/-- The determinant with columns given by the two vertices followed by the frame points. -/
def bracket {d : ℕ} (a b : Fin (d + 2) → K) (q : Fin d → Fin (d + 2) → K) : K :=
  (Pi.basisFun K (Fin (d + 2))).det (Matrix.vecCons a (Matrix.vecCons b q))

private theorem bracket_swap {d : ℕ} (a b : Fin (d + 2) → K)
    (q : Fin d → Fin (d + 2) → K) :
    bracket a b q = -bracket b a q := by
  have h : (0 : Fin (d + 2)) ≠ 1 := Fin.zero_ne_one
  simpa only [bracket, Matrix.cons_cons_comp_swap_zero_one] using
    (Pi.basisFun K (Fin (d + 2))).det.map_swap (Matrix.vecCons b (Matrix.vecCons a q)) h

/-- The covector `F_i` given by putting its argument in the first bracket slot. -/
def frameCovector {d : ℕ} (p : Fin (d + 2) → K)
    (q : Fin d → Fin (d + 2) → K) : (Fin (d + 2) → K) →ₗ[K] K :=
  (Pi.basisFun K (Fin (d + 2))).det.toMultilinearMap.toLinearMap
    (Matrix.vecCons 0 (Matrix.vecCons p q)) 0

@[simp] private theorem frameCovector_apply {d : ℕ} (p : Fin (d + 2) → K)
    (q : Fin d → Fin (d + 2) → K) (x : Fin (d + 2) → K) :
    frameCovector p q x = bracket x p q := by
  change (Pi.basisFun K (Fin (d + 2))).det
    (Function.update (Matrix.vecCons 0 (Matrix.vecCons p q)) 0 x) = _
  simp only [bracket, Matrix.vecCons, Fin.update_cons_zero]

private theorem frameCovector_self {d : ℕ} (p : Fin (d + 2) → K)
    (q : Fin d → Fin (d + 2) → K) :
    frameCovector p q p = 0 := by
  rw [frameCovector_apply, bracket]
  exact (Pi.basisFun K (Fin (d + 2))).det.map_eq_zero_of_eq
    (Matrix.vecCons p (Matrix.vecCons p q)) (i := 0) (j := 1)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]) Fin.zero_ne_one

/-- The two homogeneous coordinates `(h(x), F(x))` of the pencil. -/
def pencilMap {V : Type*} [AddCommGroup V] [Module K V] (h F : V →ₗ[K] K) :
    V →ₗ[K] K × K :=
  h.prod F

private theorem pencilMap_surjective {V : Type*} [AddCommGroup V] [Module K V]
    (h F : V →ₗ[K] K) {a b : V} (ha : h a ≠ 0) (hFa : F a = 0) (hb : F b ≠ 0) :
    Function.Surjective (pencilMap h F) := by
  intro z
  let t := z.2 / F b
  let s := (z.1 - t * h b) / h a
  refine ⟨s • a + t • b, Prod.ext ?_ ?_⟩
  · change h (s • a + t • b) = z.1
    simp only [map_add, map_smul, smul_eq_mul, s, div_mul_cancel₀ _ ha, sub_add_cancel]
  · change F (s • a + t • b) = z.2
    simp only [map_add, map_smul, smul_eq_mul, hFa, mul_zero, zero_add, t,
      div_mul_cancel₀ _ hb]

/-- The determinant of two columns in the quotient coordinates. -/
private def det2 (u v : K × K) : K :=
  (Matrix.det !![u.1, v.1; u.2, v.2])

private theorem det2_apply (u v : K × K) : det2 u v = u.1 * v.2 - v.1 * u.2 :=
  Matrix.det_fin_two_of _ _ _ _

private theorem mk_eq_mk_iff_det2_eq_zero (u v : K × K) (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk K u hu = Projectivization.mk K v hv ↔ det2 u v = 0 := by
  rw [Projectivization.mk_eq_mk_iff' K, det2_apply]
  constructor
  · rintro ⟨a, rfl⟩
    change (a * v.1) * v.2 - v.1 * (a * v.2) = 0
    ring
  · intro h
    by_cases hv₁ : v.1 = 0
    · have hv₂ : v.2 ≠ 0 := fun hv₂ => hv (Prod.ext hv₁ hv₂)
      rw [hv₁, zero_mul, sub_zero] at h
      have hu₁ : u.1 = 0 := (mul_eq_zero.mp h).resolve_right hv₂
      refine ⟨u.2 / v.2, Prod.ext ?_ ?_⟩
      · change u.2 / v.2 * v.1 = u.1
        rw [hv₁, mul_zero, hu₁]
      · exact div_mul_cancel₀ _ hv₂
    · refine ⟨u.1 / v.1, Prod.ext (div_mul_cancel₀ _ hv₁) ?_⟩
      change u.1 / v.1 * v.2 = u.2
      rw [div_mul_eq_mul_div₀]
      exact (div_eq_iff hv₁).2 (by
        simpa only [mul_comm v.1 u.2] using sub_eq_zero.mp h)

/-- These six minors express pairwise distinctness of the four projective points. -/
private def FourDistinct (o i r s : K × K) : Prop :=
  det2 o i ≠ 0 ∧ det2 o r ≠ 0 ∧ det2 o s ≠ 0 ∧
    det2 i r ≠ 0 ∧ det2 i s ≠ 0 ∧ det2 r s ≠ 0

private theorem fourDistinct_iff_projective {o i r s : K × K}
    (ho : o ≠ 0) (hi : i ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    FourDistinct o i r s ↔
      Projectivization.mk K o ho ≠ Projectivization.mk K i hi ∧
      Projectivization.mk K o ho ≠ Projectivization.mk K r hr ∧
      Projectivization.mk K o ho ≠ Projectivization.mk K s hs ∧
      Projectivization.mk K i hi ≠ Projectivization.mk K r hr ∧
      Projectivization.mk K i hi ≠ Projectivization.mk K s hs ∧
      Projectivization.mk K r hr ≠ Projectivization.mk K s hs := by
  simp only [FourDistinct, Ne, mk_eq_mk_iff_det2_eq_zero]

/-- The homogeneous determinant quotient for the ordered quadruple `(o, i; r, s)`. -/
private def crossRatio (o i r s : K × K) : K :=
  (det2 o r * det2 i s) / (det2 i r * det2 o s)

private theorem det2_smul_smul (a b : K) (u v : K × K) :
    det2 (a • u) (b • v) = (a * b) * det2 u v := by
  rw [det2_apply, det2_apply]
  change a * u.1 * (b * v.2) - b * v.1 * (a * u.2) =
    (a * b) * (u.1 * v.2 - v.1 * u.2)
  ring

/-- The quotient depends only on the projective points represented by its four columns. -/
private theorem crossRatio_rescale (o i r s : K × K) {a b c d : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    crossRatio (a • o) (b • i) (c • r) (d • s) = crossRatio o i r s := by
  simp only [crossRatio, det2_smul_smul]
  calc
    _ = (a * b * c * d) * (det2 o r * det2 i s) /
          ((a * b * c * d) * (det2 i r * det2 o s)) := by
      exact congrArg₂ (· / ·) (by ac_rfl) (by ac_rfl)
    _ = _ := mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd)

/-- The quotient on the projective line, evaluated through any choice of lifts. -/
def projectiveCrossRatio (o i r s : Projectivization K (K × K)) : K :=
  crossRatio o.rep i.rep r.rep s.rep

private theorem projectiveCrossRatio_mk {o i r s : K × K}
    (ho : o ≠ 0) (hi : i ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    projectiveCrossRatio (Projectivization.mk K o ho) (Projectivization.mk K i hi)
      (Projectivization.mk K r hr) (Projectivization.mk K s hs) = crossRatio o i r s := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K o ho
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep K i hi
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K r hr
  obtain ⟨d, hd⟩ := Projectivization.exists_smul_eq_mk_rep K s hs
  rw [projectiveCrossRatio, ← ha, ← hb, ← hc, ← hd]
  simpa only [Units.smul_def] using
    (crossRatio_rescale o i r s a.ne_zero b.ne_zero c.ne_zero d.ne_zero)

def lineZero : K × K := (1, 0)

def lineInfinity : K × K := (0, 1)

/-- The harmonic reflection fixing zero and infinity in projective coordinates. -/
private def reflect (u : K × K) : K × K := (u.1, -u.2)

private theorem crossRatio_on_axes (r s : K × K) :
    crossRatio lineZero lineInfinity r s = r.2 * s.1 / (r.1 * s.2) := by
  simp only [crossRatio, det2_apply, lineZero, lineInfinity, one_mul, mul_one,
    zero_mul, mul_zero, sub_zero, zero_sub, mul_neg, neg_mul, neg_div_neg_eq]

private theorem axes_fourDistinct_iff {r s : K × K}
    (hr₁ : r.1 ≠ 0) (hr₂ : r.2 ≠ 0) (hs₁ : s.1 ≠ 0) (hs₂ : s.2 ≠ 0) :
    FourDistinct lineZero lineInfinity r s ↔ det2 r s ≠ 0 := by
  simp [FourDistinct, det2_apply, lineZero, lineInfinity, hr₁, hr₂, hs₁, hs₂]

private theorem crossRatio_on_axes_eq_one_iff {r s : K × K} (hr₁ : r.1 ≠ 0) (hs₂ : s.2 ≠ 0) :
    crossRatio lineZero lineInfinity r s = 1 ↔ det2 r s = 0 := by
  rw [crossRatio_on_axes, div_eq_one_iff_eq (mul_ne_zero hr₁ hs₂), det2_apply, sub_eq_zero]
  rw [mul_comm r.2 s.1]
  exact eq_comm

section Cycle

variable {m d : ℕ}

local notation "σ" => (finRotate _)
local notation "τ" => (Equiv.symm (finRotate _))

/-- Definition 2.4 with its original order of numerator and denominator brackets. -/
def cevaCoefficient (p : Fin (m + 3) → Fin (d + 2) → K)
    (q : Fin (m + 3) → Fin d → Fin (d + 2) → K) : K :=
  ∏ i : Fin (m + 3), bracket (p i) (p (σ i)) (q (σ i)) / bracket (p i) (p (σ i)) (q i)

def reflectedPredecessor (p : Fin (m + 3) → Fin (d + 2) → K)
    (q : Fin (m + 3) → Fin d → Fin (d + 2) → K)
    (h : (Fin (d + 2) → K) →ₗ[K] K) (i : Fin (m + 3)) : K × K :=
  reflect (pencilMap h (frameCovector (p i) (q i)) (p (τ i)))

def projectedSuccessor (p : Fin (m + 3) → Fin (d + 2) → K)
    (q : Fin (m + 3) → Fin d → Fin (d + 2) → K)
    (h : (Fin (d + 2) → K) →ₗ[K] K) (i : Fin (m + 3)) : K × K :=
  pencilMap h (frameCovector (p i) (q i)) (p (σ i))

/-- The reflected predecessor and the successor are projected through the same pencil. -/
def vertexFactor (p : Fin (m + 3) → Fin (d + 2) → K)
    (q : Fin (m + 3) → Fin d → Fin (d + 2) → K)
    (h : (Fin (d + 2) → K) →ₗ[K] K) (i : Fin (m + 3)) : K :=
  crossRatio lineZero lineInfinity
    (reflectedPredecessor p q h i) (projectedSuccessor p q h i)

/-- Vertices whose ordered quadruple consists of four distinct points. -/
def crossRatioVertices (p : Fin (m + 3) → Fin (d + 2) → K)
    (q : Fin (m + 3) → Fin d → Fin (d + 2) → K)
    (h : (Fin (d + 2) → K) →ₗ[K] K) : Finset (Fin (m + 3)) := by
  classical
  exact (Finset.univ : Finset (Fin (m + 3))).filter fun (i : Fin (m + 3)) =>
    FourDistinct (lineZero : K × K) lineInfinity
      (reflectedPredecessor p q h i) (projectedSuccessor p q h i)

variable (p : Fin (m + 3) → Fin (d + 2) → K)
  (q : Fin (m + 3) → Fin d → Fin (d + 2) → K)
  (h : (Fin (d + 2) → K) →ₗ[K] K)

private theorem vertexFactor_eq_projectiveCrossRatio (i : Fin (m + 3))
    (ho : (lineZero : K × K) ≠ 0) (hinfinity : (lineInfinity : K × K) ≠ 0)
    (hr : reflectedPredecessor p q h i ≠ 0) (hs : projectedSuccessor p q h i ≠ 0) :
    vertexFactor p q h i =
      projectiveCrossRatio (Projectivization.mk K lineZero ho)
        (Projectivization.mk K lineInfinity hinfinity)
        (Projectivization.mk K (reflectedPredecessor p q h i) hr)
        (Projectivization.mk K (projectedSuccessor p q h i) hs) :=
  (projectiveCrossRatio_mk ho hinfinity hr hs).symm

private theorem vertexFactor_eq (i : Fin (m + 3)) :
    vertexFactor p q h i =
      (-frameCovector (p i) (q i) (p (τ i)) /
        frameCovector (p i) (q i) (p (σ i))) *
      (h (p (σ i)) / h (p (τ i))) := by
  rw [vertexFactor, crossRatio_on_axes, div_mul_div_comm]
  change (-frameCovector (p i) (q i) (p (τ i)) * h (p (σ i))) /
      (h (p (τ i)) * frameCovector (p i) (q i) (p (σ i))) = _
  rw [mul_comm (h (p (τ i))) (frameCovector (p i) (q i) (p (σ i)))]

private theorem predecessor_ne_zero
    (hnum : ∀ i : Fin (m + 3), bracket (p i) (p (σ i)) (q (σ i)) ≠ 0) (i : Fin (m + 3)) :
    frameCovector (p i) (q i) (p (τ i)) ≠ 0 := by
  simpa only [Equiv.apply_symm_apply, frameCovector_apply] using hnum (τ i)

private theorem successor_ne_zero
    (hden : ∀ i : Fin (m + 3), bracket (p i) (p (σ i)) (q i) ≠ 0) (i : Fin (m + 3)) :
    frameCovector (p i) (q i) (p (σ i)) ≠ 0 := by
  rw [frameCovector_apply, bracket_swap (p (σ i)) (p i) (q i)]
  exact neg_ne_zero.mpr (hden i)

private theorem vertexPencil_surjective (hh : ∀ i : Fin (m + 3), h (p i) ≠ 0)
    (hden : ∀ i : Fin (m + 3), bracket (p i) (p (σ i)) (q i) ≠ 0) (i : Fin (m + 3)) :
    Function.Surjective (pencilMap h (frameCovector (p i) (q i))) :=
  pencilMap_surjective h _ (hh i) (frameCovector_self (p i) (q i))
    (successor_ne_zero p q hden i)

private theorem vertexFactor_eq_one_iff
    (hh : ∀ i : Fin (m + 3), h (p i) ≠ 0)
    (hnum : ∀ i : Fin (m + 3), bracket (p i) (p (σ i)) (q (σ i)) ≠ 0)
    (hden : ∀ i : Fin (m + 3), bracket (p i) (p (σ i)) (q i) ≠ 0) (i : Fin (m + 3)) :
    vertexFactor p q h i = 1 ↔ i ∉ crossRatioVertices p q h := by
  let r := reflectedPredecessor p q h i
  let s := projectedSuccessor p q h i
  have hr₁ : r.1 ≠ 0 := hh (τ i)
  have hr₂ : r.2 ≠ 0 := neg_ne_zero.mpr (predecessor_ne_zero p q hnum i)
  have hs₁ : s.1 ≠ 0 := hh (σ i)
  have hs₂ : s.2 ≠ 0 := successor_ne_zero p q hden i
  have hmem : i ∈ crossRatioVertices p q h ↔ FourDistinct lineZero lineInfinity r s := by
    simp only [crossRatioVertices, Finset.mem_filter, Finset.mem_univ, true_and, r, s]
  change crossRatio lineZero lineInfinity r s = 1 ↔ _
  rw [hmem, axes_fourDistinct_iff hr₁ hr₂ hs₁ hs₂, crossRatio_on_axes_eq_one_iff hr₁ hs₂]
  exact not_not.symm

/-- The common covector contributes a product of ratios equal to one by cyclic reindexing. -/
private theorem ceva_eq_prod_vertexFactor (hh : ∀ i : Fin (m + 3), h (p i) ≠ 0) :
    cevaCoefficient p q = ∏ i : Fin (m + 3), vertexFactor p q h i := by
  let e := finRotate (m + 3)
  let H : Fin (m + 3) → K := fun i => h (p i)
  have hprod : (∏ i : Fin (m + 3), H i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hh i
  have hcancel : (∏ i : Fin (m + 3), h (p (σ i)) / h (p (τ i))) = 1 := by
    change (∏ i : Fin (m + 3), H (e i) / H (e.symm i)) = 1
    rw [Finset.prod_div_distrib]
    exact (congrArg₂ (fun a b : K => a / b)
      (Equiv.prod_comp e H) (Equiv.prod_comp e.symm H)).trans (div_self hprod)
  have hvertex (i : Fin (m + 3)) :
      vertexFactor p q h i =
        (bracket (p (τ i)) (p i) (q i) / bracket (p i) (p (σ i)) (q i)) *
          (h (p (σ i)) / h (p (τ i))) := by
    simp only [vertexFactor_eq, frameCovector_apply]
    rw [bracket_swap (p (σ i)) (p i) (q i), neg_div_neg_eq]
  calc
    cevaCoefficient p q =
        ∏ i : Fin (m + 3), bracket (p (τ i)) (p i) (q i) / bracket (p i) (p (σ i)) (q i) := by
      have hreindex :
          (∏ i : Fin (m + 3), bracket (p i) (p (σ i)) (q (σ i))) =
            ∏ i : Fin (m + 3), bracket (p (τ i)) (p i) (q i) := by
        simpa only [Equiv.apply_symm_apply] using
          (Equiv.prod_comp (finRotate (m + 3)).symm
            (fun j : Fin (m + 3) =>
              bracket (p j) (p (σ j)) (q (σ j)))).symm
      simp only [cevaCoefficient, Finset.prod_div_distrib, hreindex]
    _ = ∏ i : Fin (m + 3), vertexFactor p q h i := by
      simp only [hvertex, Finset.prod_mul_distrib, hcancel, mul_one]

/-- The Ceva coefficient as a product of ordinary, four-distinct-point cross-ratios. -/
private theorem ceva_eq_prod_crossRatios
    (hh : ∀ i : Fin (m + 3), h (p i) ≠ 0)
    (hnum : ∀ i : Fin (m + 3), bracket (p i) (p (σ i)) (q (σ i)) ≠ 0)
    (hden : ∀ i : Fin (m + 3), bracket (p i) (p (σ i)) (q i) ≠ 0) :
    cevaCoefficient p q = ∏ i ∈ crossRatioVertices p q h, vertexFactor p q h i := by
  rw [ceva_eq_prod_vertexFactor p q h hh]
  symm
  have hsubset : crossRatioVertices p q h ⊆ Finset.univ := Finset.subset_univ _
  exact Finset.prod_subset hsubset
    (fun i _ hi => (vertexFactor_eq_one_iff p q h hh hnum hden i).2 hi)

/-- The full product is independent of the choice of the common covector. -/
private theorem prod_crossRatios_independent (h' : (Fin (d + 2) → K) →ₗ[K] K)
    (hh : ∀ i : Fin (m + 3), h (p i) ≠ 0) (hh' : ∀ i : Fin (m + 3), h' (p i) ≠ 0)
    (hnum : ∀ i : Fin (m + 3), bracket (p i) (p (σ i)) (q (σ i)) ≠ 0)
    (hden : ∀ i : Fin (m + 3), bracket (p i) (p (σ i)) (q i) ≠ 0) :
    (∏ i ∈ crossRatioVertices p q h, vertexFactor p q h i) =
      ∏ i ∈ crossRatioVertices p q h', vertexFactor p q h' i :=
  (ceva_eq_prod_crossRatios p q h hh hnum hden).symm.trans
    (ceva_eq_prod_crossRatios p q h' hh' hnum hden)

private theorem bracket_map (A : (Fin (d + 2) → K) ≃ₗ[K] (Fin (d + 2) → K))
    (a b : Fin (d + 2) → K) (frame : Fin d → Fin (d + 2) → K) :
    bracket (A a) (A b) (A ∘ frame) =
      LinearMap.det A.toLinearMap * bracket a b frame := by
  simpa only [bracket, Matrix.vecCons, Fin.comp_cons, LinearEquiv.coe_coe] using
    (Pi.basisFun K (Fin (d + 2))).det_comp A.toLinearMap
      (Matrix.vecCons a (Matrix.vecCons b frame))

/-- Transporting the same covector by `A⁻¹` preserves each vertex cross-ratio. -/
private theorem vertexFactor_transport (A : (Fin (d + 2) → K) ≃ₗ[K] (Fin (d + 2) → K))
    (i : Fin (m + 3)) :
    vertexFactor (A ∘ p) (fun j => A ∘ q j) (h.comp A.symm.toLinearMap) i =
      vertexFactor p q h i := by
  have hdet : LinearMap.det A.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det A).ne_zero
  have hquot (a b : K) :
      -(LinearMap.det A.toLinearMap * a) / (LinearMap.det A.toLinearMap * b) =
        (-a) / b := by
    rw [← mul_neg (LinearMap.det A.toLinearMap) a]
    exact mul_div_mul_left (-a) b hdet
  simp only [vertexFactor_eq, frameCovector_apply, Function.comp_apply, bracket_map,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hquot]

end Cycle

local notation "snocReal" => (Fin.snoc (α := fun _ => ℝ))

/-- The real affine coefficient of Definition 2.4 is a filtered product of projective
cross-ratios. The last coordinate gives the affine formula. For any admissible common
covector the product agrees, the pencils have rank two, and the omitted factors are
exactly those equal to 1. Transporting the common covector preserves the factors and their support. -/
theorem affine_ceva_eq_prod_crossRatios {m d : ℕ}
    (_hd : 1 ≤ d)
    (p : Fin (m + 3) → Fin (d + 1) → ℝ)
    (q : Fin (m + 3) → Fin d → Fin (d + 1) → ℝ)
    (hnum : ∀ i : Fin (m + 3),
      bracket (snocReal (p i) 1) (snocReal (p (finRotate (m + 3) i)) 1)
        (fun j : Fin d => snocReal (q (finRotate (m + 3) i) j) 1) ≠ 0)
    (hden : ∀ i : Fin (m + 3),
      bracket (snocReal (p i) 1) (snocReal (p (finRotate (m + 3) i)) 1)
        (fun j : Fin d => snocReal (q i j) 1) ≠ 0) :
    let P : Fin (m + 3) → Fin (d + 2) → ℝ := fun i => snocReal (p i) 1
    let Q : Fin (m + 3) → Fin d → Fin (d + 2) → ℝ := fun i j => snocReal (q i j) 1
    let hInfinity : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Fin.last (d + 1))
    (cevaCoefficient P Q = ∏ i ∈ crossRatioVertices P Q hInfinity, vertexFactor P Q hInfinity i) ∧
      ∀ (h : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ), (∀ i, h (P i) ≠ 0) →
        (∏ i ∈ crossRatioVertices P Q h, vertexFactor P Q h i) =
          (∏ i ∈ crossRatioVertices P Q hInfinity, vertexFactor P Q hInfinity i) ∧
        (∀ i : Fin (m + 3),
          Function.Surjective (pencilMap h (frameCovector (P i) (Q i))) ∧
          (vertexFactor P Q h i = 1 ↔ i ∉ crossRatioVertices P Q h) ∧
          let r := reflectedPredecessor P Q h i
          let s := projectedSuccessor P Q h i
          ∃ (ho : (lineZero : ℝ × ℝ) ≠ 0) (hinfinity : (lineInfinity : ℝ × ℝ) ≠ 0)
              (hr : r ≠ 0) (hs : s ≠ 0),
            let O := Projectivization.mk ℝ lineZero ho
            let I := Projectivization.mk ℝ lineInfinity hinfinity
            let R := Projectivization.mk ℝ r hr
            let S := Projectivization.mk ℝ s hs
            vertexFactor P Q h i = projectiveCrossRatio O I R S ∧
              (i ∈ crossRatioVertices P Q h ↔
                O ≠ I ∧ O ≠ R ∧ O ≠ S ∧ I ≠ R ∧ I ≠ S ∧ R ≠ S)) ∧
        ∀ (A : (Fin (d + 2) → ℝ) ≃ₗ[ℝ] (Fin (d + 2) → ℝ)) (i : Fin (m + 3)),
          let P' := A ∘ P
          let Q' := fun j => A ∘ Q j
          let h' := h.comp A.symm.toLinearMap
          (vertexFactor P' Q' h' i = vertexFactor P Q h i) ∧
            (i ∈ crossRatioVertices P' Q' h' ↔ i ∈ crossRatioVertices P Q h) := by
  let P : Fin (m + 3) → Fin (d + 2) → ℝ := fun i => snocReal (p i) 1
  let Q : Fin (m + 3) → Fin d → Fin (d + 2) → ℝ := fun i j => snocReal (q i j) 1
  let hInfinity : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Fin.last (d + 1))
  have hInfinityNonzero (i : Fin (m + 3)) : hInfinity (P i) ≠ 0 := by
    change snocReal (p i) 1 (Fin.last (d + 1)) ≠ 0
    rw [Fin.snoc_last]
    exact one_ne_zero
  refine ⟨ceva_eq_prod_crossRatios P Q hInfinity hInfinityNonzero hnum hden, ?_⟩
  intro h hh
  refine ⟨prod_crossRatios_independent P Q h hInfinity hh hInfinityNonzero hnum hden, ?_, ?_⟩
  · intro i
    refine ⟨vertexPencil_surjective P Q h hh hden i,
      vertexFactor_eq_one_iff P Q h hh hnum hden i, ?_⟩
    have ho : (lineZero : ℝ × ℝ) ≠ 0 := by
      intro hz
      exact one_ne_zero (congrArg Prod.fst hz)
    have hinfinity : (lineInfinity : ℝ × ℝ) ≠ 0 := by
      intro hz
      exact one_ne_zero (congrArg Prod.snd hz)
    have hr : reflectedPredecessor P Q h i ≠ 0 := by
      intro hz
      exact hh ((finRotate (m + 3)).symm i) (congrArg Prod.fst hz)
    have hs : projectedSuccessor P Q h i ≠ 0 := by
      intro hz
      exact hh (finRotate (m + 3) i) (congrArg Prod.fst hz)
    refine ⟨ho, hinfinity, hr, hs, vertexFactor_eq_projectiveCrossRatio P Q h i ho hinfinity hr hs,
      ?_⟩
    change i ∈ crossRatioVertices P Q h ↔ _
    rw [show (i ∈ crossRatioVertices P Q h) ↔ FourDistinct lineZero lineInfinity
        (reflectedPredecessor P Q h i) (projectedSuccessor P Q h i) by
      simp only [crossRatioVertices, Finset.mem_filter, Finset.mem_univ, true_and]]
    exact fourDistinct_iff_projective ho hinfinity hr hs
  · intro A i
    let P' := A ∘ P
    let Q' := fun j => A ∘ Q j
    let h' := h.comp A.symm.toLinearMap
    have hfactor : vertexFactor P' Q' h' i = vertexFactor P Q h i :=
      vertexFactor_transport P Q h A i
    refine ⟨hfactor, ?_⟩
    have hh' (j : Fin (m + 3)) : h' (P' j) ≠ 0 := by
      simpa only [h', P', Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply] using hh j
    have hdet : LinearMap.det A.toLinearMap ≠ 0 := by
      rw [← LinearEquiv.coe_det]
      exact (LinearEquiv.det A).ne_zero
    let e := finRotate (m + 3)
    have hnum' (j : Fin (m + 3)) : bracket (P' j) (P' (e j)) (Q' (e j)) ≠ 0 := by
      simpa only [P', Q', e, Function.comp_apply, bracket_map] using mul_ne_zero hdet (hnum j)
    have hden' (j : Fin (m + 3)) : bracket (P' j) (P' (e j)) (Q' j) ≠ 0 := by
      simpa only [P', Q', e, Function.comp_apply, bracket_map] using mul_ne_zero hdet (hden j)
    have homit : (i ∉ crossRatioVertices P' Q' h') ↔ i ∉ crossRatioVertices P Q h := by
      rw [← vertexFactor_eq_one_iff P' Q' h' hh' hnum' hden' i, hfactor,
        vertexFactor_eq_one_iff P Q h hh hnum hden i]
    simpa only [not_not] using not_congr homit

end CevaCrossRatio
