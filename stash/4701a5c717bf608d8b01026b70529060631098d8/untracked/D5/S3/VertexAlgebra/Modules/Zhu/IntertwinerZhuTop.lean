/- GID: D5/S3/VertexAlgebra/Modules/Zhu/IntertwinerZhuTop
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/Zhu/IntertwinerZhuTop
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Zhu residue products and graded top evaluation for mixed Jacobi. -/

import D5.S3.VertexAlgebra.Modules.MixedBorcherds
import D5.S3.VertexAlgebra.StateFieldResidueReconstruction
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic

/-! Finite mixed-Jacobi coefficients for the Frenkel–Zhu top evaluation.
The products are the Zhu residue sums with kernels `(1+z)^k/z`,
`(1+z)^k/z²`, and `(1+z)^(k-1)/z`, respectively. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.IntertwinerZhuTop

open StateFieldResidueReconstruction (integerBinomial epsilon)
open scoped BigOperators DirectSum

noncomputable section

variable {V U Y X : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup X] [Module ℂ X]

/-- Degree covariance in offsets from the three lowest weights. -/
def Shifts (F : Modes V Y X)
    (GV : ℤ → Submodule ℂ V) (GY : ℤ → Submodule ℂ Y) (GX : ℤ → Submodule ℂ X) : Prop :=
  ∀ ⦃d b n : ℤ⦄ ⦃u : V⦄ ⦃w : Y⦄, u ∈ GV d → w ∈ GY b →
    F n u w ∈ GX (d + b - n - 1)

def Nonnegative {M : Type*} [AddCommGroup M] [Module ℂ M]
    (G : ℤ → Submodule ℂ M) : Prop :=
  ∀ n : ℤ, n < 0 → G n = ⊥

private theorem mode_eq_zero_of_negative
    {F : Modes V Y X} {GV : ℤ → Submodule ℂ V} {GY : ℤ → Submodule ℂ Y}
    {GX : ℤ → Submodule ℂ X} (hF : Shifts F GV GY GX) (hX : Nonnegative GX)
    {d b n : ℤ} {u : V} {w : Y} (hu : u ∈ GV d) (hw : w ∈ GY b)
    (hn : d + b - n - 1 < 0) : F n u w = 0 := by
  have h := hF (n := n) hu hw
  rw [hX _ hn, Submodule.mem_bot] at h
  exact h

/-- Actual finite residue product on the first-input module. -/
def residueProduct (A : Modes V U U) (m : ℕ) (r : ℤ) (a : V) : Module.End ℂ U :=
  ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) • A (r + j) a

abbrev leftStar (A : Modes V U U) (k : ℕ) := residueProduct A k (-1)
abbrev circle (A : Modes V U U) (k : ℕ) := residueProduct A k (-2)
abbrev rightStar (A : Modes V U U) (k : ℕ) := residueProduct A (k - 1) (-1)

/-- Projection to the degree-zero summand in the given grading. -/
def topProjection (G : ℤ → Submodule ℂ X) [DirectSum.Decomposition G] :
    X →ₗ[ℂ] G 0 :=
  (DirectSum.component ℂ ℤ (fun d => G d) 0).comp
    (DirectSum.decomposeLinearEquiv G).toLinearMap

/-- On the summand of degree d, use mode d-1. Extend linearly across the
actual grading of the first argument and project the value to the output top. -/
def topMode (F : Modes V Y X) (GV : ℤ → Submodule ℂ V)
    (GY : ℤ → Submodule ℂ Y) (GX : ℤ → Submodule ℂ X)
    [DirectSum.Decomposition GV] [DirectSum.Decomposition GX] :
    V →ₗ[ℂ] GY 0 →ₗ[ℂ] GX 0 :=
  (DirectSum.toModule ℂ ℤ (GY 0 →ₗ[ℂ] GX 0) (fun d =>
    ((F (d - 1)).compl₁₂ (GV d).subtype (GY 0).subtype).compr₂ (topProjection GX))).comp
    (DirectSum.decomposeLinearEquiv GV).toLinearMap

theorem topMode_homogeneous
    {F : Modes V Y X} {GV : ℤ → Submodule ℂ V} {GY : ℤ → Submodule ℂ Y}
    {GX : ℤ → Submodule ℂ X} [DirectSum.Decomposition GV] [DirectSum.Decomposition GX]
    (hF : Shifts F GV GY GX) {d : ℤ} {u : V} (hu : u ∈ GV d) (w : GY 0) :
    (topMode F GV GY GX u w : X) = F (d - 1) u w := by
  have ht : F (d - 1) u w ∈ GX 0 := by
    simpa only [show d + 0 - (d - 1) - 1 = 0 by omega] using hF (n := d - 1) hu w.property
  change (((DirectSum.toModule ℂ ℤ (GY 0 →ₗ[ℂ] GX 0) _) (DirectSum.decompose GV u)) w : X)
    = _
  rw [DirectSum.decompose_of_mem GV hu]
  change (((DirectSum.toModule ℂ ℤ (GY 0 →ₗ[ℂ] GX 0) _)
    (DirectSum.lof ℂ ℤ (fun n => GV n) d ⟨u, hu⟩)) w : X) = _
  rw [DirectSum.toModule_lof]
  exact DirectSum.decompose_of_mem_same GX ht

variable {GV : ℤ → Submodule ℂ V} {GU : ℤ → Submodule ℂ U}
  {GY : ℤ → Submodule ℂ Y} {GX : ℤ → Submodule ℂ X}
  [DirectSum.Decomposition GV] [DirectSum.Decomposition GU]
  [DirectSum.Decomposition GY] [DirectSum.Decomposition GX]
  {A : Modes V U U} {C : Modes V Y Y} {B : Modes V X X} {I : Modes U Y X}

private theorem nat_left_sum (a : V) (u : U) (w : Y) (m : ℕ) (q r : ℤ) :
    (∑ᶠ j, iterateTerm A I a u w m q r j) =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) • I (m + q - j) (A (r + j) a u) w := by
  simp only [iterateTerm, integerBinomial, Ring.choose_natCast, Int.cast_natCast]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  by_contra h
  have hlt : m < j := by
    have := Finset.mem_range.not.mp h
    omega
  exact hj (by dsimp only; rw [Nat.choose_eq_zero_of_lt hlt]; simp)

omit [DirectSum.Decomposition GV] [DirectSum.Decomposition GY] in
/-- Matching m+q with k+d-r-2 makes each constituent of the residue
product evaluate at its own zero mode, even when the product is inhomogeneous. -/
private theorem eval_residue (hA : Shifts A GV GU GU) (hI : Shifts I GU GY GX)
    {k d : ℤ} {a : V} {u : U} (ha : a ∈ GV k) (hu : u ∈ GU d)
    (w : GY 0) (m : ℕ) (q r : ℤ) (hindex : (m : ℤ) + q = k + d - r - 2) :
    (topMode I GU GY GX (residueProduct A m r a u) w : X) =
      ∑ᶠ j, iterateTerm A I a u w m q r j := by
  rw [nat_left_sum]
  simp only [residueProduct, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Submodule.coe_sum, Submodule.coe_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [topMode_homogeneous hI (hA (n := r + j) ha hu)]
  rw [show k + d - (r + (j : ℤ)) - 1 - 1 = (m : ℤ) + q - j by omega]

omit [DirectSum.Decomposition GV] [DirectSum.Decomposition GU]
  [DirectSum.Decomposition GY] [DirectSum.Decomposition GX] in
private theorem first_vanish (hI : Shifts I GU GY GX) (hX : Nonnegative GX)
    {d : ℤ} {a : V} {u : U} (hu : u ∈ GU d) (w : GY 0)
    (m q r : ℤ) (j : ℕ) (h : d - 1 < q + (j : ℤ)) :
    firstTerm B I a u w m q r j = 0 := by
  simp [firstTerm, mode_eq_zero_of_negative hI hX hu w.property
    (n := q + j) (by omega)]

omit [DirectSum.Decomposition GV] [DirectSum.Decomposition GU]
  [DirectSum.Decomposition GY] [DirectSum.Decomposition GX] in
private theorem second_vanish (hC : Shifts C GV GY GY) (hY : Nonnegative GY)
    {k : ℤ} {a : V} (ha : a ∈ GV k) (u : U) (w : GY 0)
    (m q r : ℤ) (j : ℕ) (h : k - 1 < m + (j : ℤ)) :
    secondTerm C I a u w m q r j = 0 := by
  simp [secondTerm, mode_eq_zero_of_negative hC hY ha w.property
    (n := m + j) (by omega)]

omit [DirectSum.Decomposition GY] in
/-- Use (m,r,q) = (k,-1,d-1) in offset mode labels. -/
theorem eval_leftStar (jacobi : Borcherds A C B I)
    (hA : Shifts A GV GU GU) (hC : Shifts C GV GY GY) (hB : Shifts B GV GX GX)
    (hI : Shifts I GU GY GX) (hY : Nonnegative GY) (hX : Nonnegative GX)
    {k : ℕ} {d : ℤ} {a : V} {u : U} (ha : a ∈ GV k) (hu : u ∈ GU d) :
    topMode I GU GY GX (leftStar A k a u) =
      (topMode B GV GX GX a).comp (topMode I GU GY GX u) := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  change (topMode I GU GY GX (leftStar A k a u) w : X) =
    (topMode B GV GX GX a (topMode I GU GY GX u w) : X)
  rw [topMode_homogeneous hB ha, topMode_homogeneous hI hu,
    eval_residue hA hI ha hu w k (d - 1) (-1) (by omega)]
  rw [(jacobi a u w k (d - 1) (-1)).2.2.2]
  have hsecond (j : ℕ) : secondTerm C I a u w k (d - 1) (-1) j = 0 :=
    second_vanish hC hY ha u w k (d - 1) (-1) j (by omega)
  have hsum : (∑ᶠ j, secondTerm C I a u w k (d - 1) (-1) j) = 0 := by
    simp only [hsecond, finsum_zero]
  rw [hsum, sub_zero, finsum_eq_single _ 0]
  · simp [firstTerm, integerBinomial, sub_eq_add_neg]
  · intro j hj
    exact first_vanish hI hX hu w _ _ _ _ (by omega)

omit [DirectSum.Decomposition GV] [DirectSum.Decomposition GY] in
/-- Use (m,r,q) = (k,-2,d). Both ordered families vanish on the top input. -/
theorem eval_circle (jacobi : Borcherds A C B I)
    (hA : Shifts A GV GU GU) (hC : Shifts C GV GY GY) (hI : Shifts I GU GY GX)
    (hY : Nonnegative GY) (hX : Nonnegative GX)
    {k : ℕ} {d : ℤ} {a : V} {u : U} (ha : a ∈ GV k) (hu : u ∈ GU d) :
    topMode I GU GY GX (circle A k a u) = 0 := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  change (topMode I GU GY GX (circle A k a u) w : X) = 0
  rw [eval_residue hA hI ha hu w k d (-2) (by omega), (jacobi a u w k d (-2)).2.2.2]
  have hfirst (j : ℕ) : firstTerm B I a u w k d (-2) j = 0 :=
    first_vanish hI hX hu w k d (-2) j (by omega)
  have hsecond (j : ℕ) : secondTerm C I a u w k d (-2) j = 0 :=
    second_vanish hC hY ha u w k d (-2) j (by omega)
  simp only [hfirst, hsecond, finsum_zero, sub_zero]

/-- Use (m,r,q) = (k-1,-1,d). The surviving second term has epsilon(-1) = -1. -/
theorem eval_rightStar (jacobi : Borcherds A C B I)
    (hA : Shifts A GV GU GU) (hC : Shifts C GV GY GY) (hI : Shifts I GU GY GX)
    (hY : Nonnegative GY) (hX : Nonnegative GX)
    {k : ℕ} {d : ℤ} {a : V} {u : U} (hk : 0 < k) (ha : a ∈ GV k) (hu : u ∈ GU d) :
    topMode I GU GY GX (rightStar A k a u) =
      (topMode I GU GY GX u).comp (topMode C GV GY GY a) := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  change (topMode I GU GY GX (rightStar A k a u) w : X) =
    (topMode I GU GY GX u (topMode C GV GY GY a w) : X)
  rw [topMode_homogeneous hI hu, topMode_homogeneous hC ha,
    eval_residue hA hI ha hu w (k - 1) d (-1) (by omega),
    (jacobi a u w (↑(k - 1 : ℕ)) d (-1)).2.2.2]
  have hfirst (j : ℕ) : firstTerm B I a u w (↑(k - 1 : ℕ)) d (-1) j = 0 :=
    first_vanish hI hX hu w (↑(k - 1 : ℕ)) d (-1) j (by omega)
  have hsum : (∑ᶠ j, firstTerm B I a u w (↑(k - 1 : ℕ)) d (-1) j) = 0 := by
    simp only [hfirst, finsum_zero]
  rw [hsum, finsum_eq_single _ 0]
  · simp [secondTerm, integerBinomial, epsilon, sub_eq_add_neg,
      show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega]
  · intro j hj
    exact second_vanish hC hY ha u w _ _ _ _ (by omega)

omit [DirectSum.Decomposition GV] [DirectSum.Decomposition GY] in
/-- Circle evaluation on the whole first-input module, by its internal direct sum. -/
theorem eval_circle_all (jacobi : Borcherds A C B I)
    (hA : Shifts A GV GU GU) (hC : Shifts C GV GY GY) (hI : Shifts I GU GY GX)
    (hY : Nonnegative GY) (hX : Nonnegative GX)
    {k : ℕ} {a : V} (ha : a ∈ GV k) :
    (topMode I GU GY GX).comp (circle A k a) = 0 := by
  apply DirectSum.decompose_lhom_ext GU
  intro d
  apply LinearMap.ext
  intro u
  exact eval_circle jacobi hA hC hI hY hX ha u.property

omit [DirectSum.Decomposition GV] [DirectSum.Decomposition GY] in
/-- The source circle span lies in the kernel of the actual linear top evaluation. -/
theorem circle_span_le_ker (jacobi : Borcherds A C B I)
    (hA : Shifts A GV GU GU) (hC : Shifts C GV GY GY) (hI : Shifts I GU GY GX)
    (hY : Nonnegative GY) (hX : Nonnegative GX) :
    Submodule.span ℂ {v | ∃ (k : ℕ) (a : V), a ∈ GV k ∧ ∃ u : U, circle A k a u = v}
      ≤ LinearMap.ker (topMode I GU GY GX) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, a, ha, u, rfl⟩
  exact DFunLike.congr_fun (eval_circle_all jacobi hA hC hI hY hX ha) u

section PhysicalIndices

variable (F : ℂ → U →ₗ[ℂ] Y →ₗ[ℂ] X) (sigma : ℂ)

/-- Algebraic balance between the physical weight shift and the integral degree shift. -/
theorem physical_weight_balance (hU y x : ℂ) (d b n : ℤ) :
    (hU + (d : ℂ)) + (y + (b : ℂ)) - (hU + y - x + (n : ℂ)) - 1 =
      x + ((d + b - n - 1 : ℤ) : ℂ) := by
  push_cast
  ring

/-- Ordinary L(0) covariance supplies the required degree shift on the weight
eigenspaces. The covariance equation only uses the physical coset of F. -/
theorem shiftedModes_shifts_of_l0 {hU y x : ℂ}
    (LU : Module.End ℂ U) (LY : Module.End ℂ Y) (LX : Module.End ℂ X)
    (covariance : ∀ (n : ℤ) (u : U) (w : Y),
      let p := hU + y - x + (n : ℂ)
      LX (F p u w) = F p (LU u) w + F p u (LY w) - (p + 1) • F p u w) :
    Shifts (shiftedModes F (hU + y - x))
      (fun d => LU.eigenspace (hU + (d : ℂ)))
      (fun b => LY.eigenspace (y + (b : ℂ)))
      (fun c => LX.eigenspace (x + (c : ℂ))) := by
  intro d b n u w hu hw
  have huEq := Module.End.mem_eigenspace_iff.mp hu
  have hwEq := Module.End.mem_eigenspace_iff.mp hw
  apply Module.End.mem_eigenspace_iff.mpr
  have hscale : (hU + (d : ℂ)) + (y + (b : ℂ)) - (hU + y - x + (n : ℂ) + 1) =
      x + ((d + b - n - 1 : ℤ) : ℂ) := by
    rw [sub_add_eq_sub_sub, physical_weight_balance]
  simpa only [shiftedModes, huEq, hwEq, map_smul, LinearMap.smul_apply,
    ← add_smul, ← sub_smul, hscale] using covariance n u w

/-- The same full coefficient Jacobi on the physical index coset sigma+ℤ.
This identifies all three terms, including both ordered supports. -/
theorem borcherds_iff_physical :
    Borcherds A C B (shiftedModes F sigma) ↔
      ∀ (a : V) (u : U) (w : Y) (m q r : ℤ),
        let qPhys := sigma + (q : ℂ)
        let lhs := fun j : ℕ =>
          integerBinomial m j • F (qPhys + ((m - (j : ℤ) : ℤ) : ℂ)) (A (r + j) a u) w
        let first := fun j : ℕ =>
          (((-1 : ℂ) ^ j) * integerBinomial r j) •
            B (m + r - j) a (F (qPhys + ((j : ℤ) : ℂ)) u w)
        let second := fun j : ℕ =>
          (((-1 : ℂ) ^ j) * integerBinomial r j) •
            (epsilon r • F (qPhys + ((r - (j : ℤ) : ℤ) : ℂ)) u (C (m + j) a w))
        Function.HasFiniteSupport lhs ∧ Function.HasFiniteSupport first ∧
        Function.HasFiniteSupport second ∧
          (∑ᶠ j, lhs j) = (∑ᶠ j, first j) - (∑ᶠ j, second j) := by

  have hl (a : V) (u : U) (w : Y) (m q r : ℤ) :
      iterateTerm A (shiftedModes F sigma) a u w m q r = fun j : ℕ =>
        integerBinomial m j •
          F (sigma + (q : ℂ) + ((m - (j : ℤ) : ℤ) : ℂ)) (A (r + j) a u) w := by
    funext j
    have h : sigma + ((m + q - (j : ℤ) : ℤ) : ℂ) =
        sigma + (q : ℂ) + ((m - (j : ℤ) : ℤ) : ℂ) := by
      push_cast
      ring
    rw [iterateTerm, shiftedModes, h]
  have hf (a : V) (u : U) (w : Y) (m q r : ℤ) :
      firstTerm B (shiftedModes F sigma) a u w m q r = fun j : ℕ =>
        (((-1 : ℂ) ^ j) * integerBinomial r j) •
          B (m + r - j) a (F (sigma + (q : ℂ) + ((j : ℤ) : ℂ)) u w) := by
    funext j
    rw [firstTerm, shiftedModes, Int.cast_add, add_assoc]
  have hs (a : V) (u : U) (w : Y) (m q r : ℤ) :
      secondTerm C (shiftedModes F sigma) a u w m q r = fun j : ℕ =>
        (((-1 : ℂ) ^ j) * integerBinomial r j) •
          (epsilon r • F (sigma + (q : ℂ) + ((r - (j : ℤ) : ℤ) : ℂ)) u (C (m + j) a w)) := by
    funext j
    have h : sigma + ((q + r - (j : ℤ) : ℤ) : ℂ) =
        sigma + (q : ℂ) + ((r - (j : ℤ) : ℤ) : ℂ) := by
      push_cast
      ring
    rw [secondTerm, shiftedModes, h]
  simp only [Borcherds, hl, hf, hs]

omit [DirectSum.Decomposition GV] [DirectSum.Decomposition GY] in
theorem topMode_physical_homogeneous {hU y x : ℂ}
    (hF : Shifts (shiftedModes F (hU + y - x)) GU GY GX)
    {d : ℤ} {u : U} (hu : u ∈ GU d) (w : GY 0) :
    (topMode (shiftedModes F (hU + y - x)) GU GY GX u w : X) =
      F ((hU + (d : ℂ)) + y - x - 1) u w := by
  have h : hU + y - x + ((d - 1 : ℤ) : ℂ) = (hU + (d : ℂ)) + y - x - 1 := by
    push_cast
    ring
  rw [topMode_homogeneous hF hu, shiftedModes, h]

end PhysicalIndices

end

end D5.S3.VertexAlgebra.IntertwinerZhuTop

#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.eval_leftStar
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.eval_circle
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.eval_rightStar
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.circle_span_le_ker
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.physical_weight_balance
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.borcherds_iff_physical
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.topMode_physical_homogeneous
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.shiftedModes_shifts_of_l0
