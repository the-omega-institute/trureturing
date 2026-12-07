/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/Kernel
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/Kernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Matrix.Spectrum]
   utility: none
   digest: The singular six-rotation readout has a three-dimensional kernel and scalar left stabilizers. -/

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Matrix Unitary Polynomial
open scoped Matrix

set_option autoImplicit false

noncomputable section

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Kernel

abbrev Axis := Fin 3
abbrev Frame := Matrix Axis Axis ℝ

def diagonalHalfTurn : Frame := !![1,0,0; 0,-1,0; 0,0,-1]
def edgeHalfTurn : Frame := !![0,1,0; 1,0,0; 0,0,-1]
def quarterTurn : Frame := !![1,0,0; 0,0,-1; 0,1,0]
def thirdTurn : Frame := !![0,0,1; 1,0,0; 0,1,0]

def xQuarter : Frame := quarterTurn
def yQuarter : Frame := !![0,0,1; 0,1,0; -1,0,0]
def zQuarter : Frame := !![0,-1,0; 1,0,0; 0,0,1]

def singularRead (A : Frame) : Frame := fun i j =>
  if i = j then (A i i + A.trace) / 4 else (A i j - A j i) / 4

def singularAverage (A : Frame) : Frame :=
  (1/4 : ℝ) • A + (1/8 : ℝ) •
    (xQuarterᵀ * A * xQuarter + xQuarter * A * xQuarterᵀ +
     yQuarterᵀ * A * yQuarter + yQuarter * A * yQuarterᵀ +
     zQuarterᵀ * A * zQuarter + zQuarter * A * zQuarterᵀ)

theorem singular_average_eq_read (A : Frame) : singularAverage A = singularRead A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [singularAverage, singularRead, xQuarter, yQuarter, zQuarter, quarterTurn,
      Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> ring

def kernelShape (a b c : ℝ) : Frame := !![0,a,c; a,0,b; c,b,0]

def InKernel (A : Frame) : Prop := (∀ i, A i i = 0) ∧ Aᵀ = A

theorem kernel_shape_iff (A : Frame) :
    InKernel A ↔ ∃ a b c, A = kernelShape a b c := by
  constructor
  · rintro ⟨diag, sym⟩
    have hs (i j : Axis) : A j i = A i j := congrFun (congrFun sym i) j
    refine ⟨A 0 1, A 1 2, A 0 2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [kernelShape, diag, hs 0 1, hs 0 2, hs 1 2]
  · rintro ⟨a,b,c,rfl⟩
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [kernelShape]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [kernelShape]

theorem read_eq_zero_iff (A : Frame) : singularRead A = 0 ↔ InKernel A := by
  constructor
  · intro h
    have diagTrace (i : Axis) : A i i = -A.trace := by
      have entry := congrFun (congrFun h i) i
      simp [singularRead] at entry
      linarith
    have tr0 : A.trace = 0 := by
      have traceEq : A.trace = A 0 0 + (A 1 1 + A 2 2) := by
        simp [Matrix.trace, Fin.sum_univ_succ]
      linarith [diagTrace 0, diagTrace 1, diagTrace 2]
    refine ⟨fun i => by rw [diagTrace i, tr0, neg_zero], ?_⟩
    ext i j
    by_cases eq : i = j
    · subst j
      rfl
    · have entry := congrFun (congrFun h i) j
      simp [singularRead, eq] at entry
      change A j i = A i j
      linarith
  · intro h
    have tr0 : A.trace = 0 := by simp [Matrix.trace, h.1]
    have hs (i j : Axis) : A j i = A i j := congrFun (congrFun h.2 i) j
    ext i j
    by_cases eq : i = j <;> simp [singularRead, eq, tr0, h.1, hs]

theorem read_sub (A B : Frame) : singularRead (A - B) = singularRead A - singularRead B := by
  ext i j
  by_cases h : i = j <;> simp [singularRead, h, Matrix.trace_sub] <;> ring

def PreservesObservedEquality (L : Frame) : Prop :=
  ∀ A B : Frame, singularRead A = singularRead B → singularRead (L * A) = singularRead (L * B)

private theorem scalar_of_preserves_kernel (L : Frame)
    (h : ∀ A : Frame, InKernel A → InKernel (L * A)) : ∃ r : ℝ, L = r • (1 : Frame) := by
  have basis (a b c : ℝ) : InKernel (kernelShape a b c) :=
    (kernel_shape_iff _).2 ⟨a,b,c,rfl⟩
  have h1 := h _ (basis 1 0 0)
  have h2 := h _ (basis 0 1 0)
  have h3 := h _ (basis 0 0 1)
  have diag1 (i : Axis) := h1.1 i
  have diag2 (i : Axis) := h2.1 i
  have diag3 (i : Axis) := h3.1 i
  have e1 := congrFun (congrFun h1.2 0) 1
  have e2 := congrFun (congrFun h2.2 1) 2
  have e01 := diag1 0
  have e10 := diag1 1
  have e12 := diag2 1
  have e21 := diag2 2
  have e02 := diag3 0
  have e20 := diag3 2
  norm_num [kernelShape, Matrix.mul_apply, Fin.sum_univ_succ] at e1 e2 e01 e10 e12 e21 e02 e20
  refine ⟨L 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [e01,e10,e12,e21,e02,e20,← e1,← e2]

theorem scalar_preserves_relation (L : Frame) :
    PreservesObservedEquality L ↔ ∃ r : ℝ, L = r • (1 : Frame) := by
  constructor
  · intro h
    apply scalar_of_preserves_kernel L
    intro A hA
    apply (read_eq_zero_iff _).1
    have rz : singularRead (0 : Frame) = 0 := by ext i j; by_cases eq : i = j <;> simp [singularRead, eq]
    have e := h A 0 ((read_eq_zero_iff A).2 hA |>.trans rz.symm)
    simpa [rz] using e
  · rintro ⟨r,rfl⟩ A B h
    have linear (X : Frame) : singularRead (r • X) = r • singularRead X := by
      ext i j
      by_cases eq : i = j <;> simp [singularRead, eq, Matrix.trace_smul] <;> ring
    simp [linear, h]


private theorem half_diagonal_parameters (a b c : ℝ) :
    InKernel (diagonalHalfTurn * kernelShape a b c) ↔ a = 0 ∧ c = 0 := by
  constructor
  · intro h
    have e1 := congrFun (congrFun h.2 0) 1
    have e2 := congrFun (congrFun h.2 0) 2
    norm_num [diagonalHalfTurn, kernelShape, Matrix.mul_apply, Fin.sum_univ_succ] at e1 e2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl,rfl⟩
    have eq : diagonalHalfTurn * kernelShape 0 b 0 = kernelShape 0 (-b) 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [diagonalHalfTurn, kernelShape, Matrix.mul_apply, Fin.sum_univ_succ]
    exact (kernel_shape_iff _).2 ⟨0,-b,0,eq⟩

private theorem half_edge_parameters (a b c : ℝ) :
    InKernel (edgeHalfTurn * kernelShape a b c) ↔ a = 0 ∧ b = -c := by
  constructor
  · intro h
    have e1 := h.1 0
    have e2 := congrFun (congrFun h.2 0) 2
    norm_num [edgeHalfTurn, kernelShape, Matrix.mul_apply, Fin.sum_univ_succ] at e1 e2
    exact ⟨e1, e2.symm⟩
  · rintro ⟨rfl,rfl⟩
    have eq : edgeHalfTurn * kernelShape 0 (-c) c = kernelShape 0 c (-c) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [edgeHalfTurn, kernelShape, Matrix.mul_apply, Fin.sum_univ_succ]
    exact (kernel_shape_iff _).2 ⟨0,c,-c,eq⟩

private theorem quarter_parameters (a b c : ℝ) :
    InKernel (quarterTurn * kernelShape a b c) ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have e0 := h.1 1
    have e1 := congrFun (congrFun h.2 0) 1
    have e2 := congrFun (congrFun h.2 0) 2
    norm_num [quarterTurn, kernelShape, Matrix.mul_apply, Fin.sum_univ_succ] at e0 e1 e2
    exact ⟨by linarith, e0, by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    have eq : kernelShape 0 0 0 = (0 : Frame) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [kernelShape]
    rw [eq, mul_zero]
    exact ⟨fun _ => rfl, by simp⟩

private theorem third_parameters (a b c : ℝ) :
    InKernel (thirdTurn * kernelShape a b c) ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have e0 := h.1 0
    have e1 := h.1 1
    have e2 := h.1 2
    norm_num [thirdTurn, kernelShape, Matrix.mul_apply, Fin.sum_univ_succ] at e0 e1 e2
    exact ⟨e1, e2, e0⟩
  · rintro ⟨rfl,rfl,rfl⟩
    have eq : kernelShape 0 0 0 = (0 : Frame) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [kernelShape]
    rw [eq, mul_zero]
    exact ⟨fun _ => rfl, by simp⟩


def readLinear : Frame →ₗ[ℝ] Frame where
  toFun := singularRead
  map_add' A B := by
    ext i j
    by_cases h : i = j <;> simp [singularRead, h, Matrix.trace_add] <;> ring
  map_smul' t A := by
    ext i j
    by_cases h : i = j <;> simp [singularRead, h, Matrix.trace_smul] <;> ring

def jointRead (R : Frame) : Frame →ₗ[ℝ] Frame × Frame where
  toFun A := (singularRead A, singularRead (R * A))
  map_add' A B := by
    change (readLinear (A + B), readLinear (R * (A + B))) =
      (readLinear A, readLinear (R * A)) + (readLinear B, readLinear (R * B))
    simp [mul_add]
  map_smul' t A := by
    change (readLinear (t • A), readLinear (R * (t • A))) = t •
      (readLinear A, readLinear (R * A))
    simp

def residual (R : Frame) : Submodule ℝ Frame := LinearMap.ker (jointRead R)

theorem residual_iff (R D : Frame) : D ∈ residual R ↔ InKernel D ∧ InKernel (R * D) := by
  rw [residual, LinearMap.mem_ker]
  change (singularRead D, singularRead (R * D)) = (0, 0) ↔ _
  rw [Prod.mk.injEq, read_eq_zero_iff, read_eq_zero_iff]

theorem kernelShape_zero : kernelShape 0 0 0 = (0 : Frame) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [kernelShape]

private def kernelParam : (Axis → ℝ) →ₗ[ℝ] Frame where
  toFun v := kernelShape (v 0) (v 1) (v 2)
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [kernelShape]
  map_smul' r v := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [kernelShape]

private theorem kernelParam_injective : Function.Injective kernelParam := by
  intro v w same
  have v0 := congrFun (congrFun same 0) 1
  have v1 := congrFun (congrFun same 1) 2
  have v2 := congrFun (congrFun same 0) 2
  funext i
  fin_cases i <;> assumption

private def kernelEquiv : (Axis → ℝ) ≃ₗ[ℝ] residual (1 : Frame) := by
  let f := kernelParam.codRestrict (residual (1 : Frame)) (fun v => by
    have h := (kernel_shape_iff _).2 ⟨v 0, v 1, v 2, rfl⟩
    apply (residual_iff _ _).2
    refine ⟨h, ?_⟩
    rw [one_mul]
    exact h)
  apply LinearEquiv.ofBijective f
  constructor
  · intro v w eq
    exact kernelParam_injective (congrArg Subtype.val eq)
  · intro Y
    obtain ⟨a,b,c,eq⟩ := (kernel_shape_iff Y.val).1 ((residual_iff _ _).1 Y.property).1
    refine ⟨![a,b,c], Subtype.ext ?_⟩
    exact eq.symm

private def halfLine (edge : Bool) (a : ℝ) : Frame :=
  kernelShape 0 a (if edge then -a else 0)

private def halfRep (edge : Bool) : Frame := if edge then edgeHalfTurn else diagonalHalfTurn

private def halfEquiv (edge : Bool) : ℝ ≃ₗ[ℝ] residual (halfRep edge) := by
  let g : ℝ →ₗ[ℝ] Frame :=
    { toFun := halfLine edge
      map_add' := fun a b => by
        ext i j
        cases edge <;> fin_cases i <;> fin_cases j <;> simp [halfLine, kernelShape, add_comm]
      map_smul' := fun t a => by
        ext i j
        cases edge <;> fin_cases i <;> fin_cases j <;> simp [halfLine, kernelShape] }
  let f := g.codRestrict (residual (halfRep edge)) (fun a => by
    apply (residual_iff _ _).2
    refine ⟨(kernel_shape_iff _).2 ⟨0,a,_,rfl⟩, ?_⟩
    change InKernel (halfRep edge * halfLine edge a)
    cases edge
    · exact (half_diagonal_parameters 0 a 0).2 ⟨rfl,rfl⟩
    · exact (half_edge_parameters 0 a (-a)).2 ⟨rfl, (neg_neg _).symm⟩)
  apply LinearEquiv.ofBijective f
  constructor
  · intro a b eq
    exact congrFun (congrFun (congrArg Subtype.val eq) 1) 2
  · intro Y
    obtain ⟨hY, hRY⟩ := (residual_iff _ _).1 Y.property
    obtain ⟨a,b,c,eq⟩ := (kernel_shape_iff Y.val).1 hY
    rw [eq] at hRY
    refine ⟨b, Subtype.ext ?_⟩
    change halfLine edge b = Y.val
    rw [eq]
    cases edge
    · obtain ⟨rfl,rfl⟩ := (half_diagonal_parameters a b c).1 hRY
      rfl
    · obtain ⟨rfl, rel⟩ := (half_edge_parameters a b c).1 hRY
      simp only [halfLine, ite_true]
      rw [rel, neg_neg]

theorem residual_dimensions :
    Module.finrank ℝ (residual (1 : Frame)) = 3 ∧
    Module.finrank ℝ (residual diagonalHalfTurn) = 1 ∧
    Module.finrank ℝ (residual edgeHalfTurn) = 1 ∧
    Module.finrank ℝ (residual quarterTurn) = 0 ∧
    Module.finrank ℝ (residual thirdTurn) = 0 := by
  have zero_all (R : Frame)
      (hR : ∀ a b c, InKernel (R * kernelShape a b c) → a = 0 ∧ b = 0 ∧ c = 0) :
      residual R = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro D hD
    obtain ⟨a,b,c,eq⟩ := (kernel_shape_iff D).1 ((residual_iff _ _).1 hD).1
    have h := ((residual_iff _ _).1 hD).2
    rw [eq] at h
    obtain ⟨rfl,rfl,rfl⟩ := hR a b c h
    simpa using eq.trans kernelShape_zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← kernelEquiv.finrank_eq]
    simp
  · exact (halfEquiv false).finrank_eq.symm.trans (Module.finrank_self ℝ)
  · exact (halfEquiv true).finrank_eq.symm.trans (Module.finrank_self ℝ)
  · rw [zero_all _ (fun a b c => (quarter_parameters a b c).1), finrank_bot]
  · rw [zero_all _ (fun a b c => (third_parameters a b c).1), finrank_bot]

end D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Kernel
