/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseSelfDual
   generality: G
   mirror-B: none(waiver:covered-by-q9-transverse-overlap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The transverse Huang code is self-dual for the parity pairing. -/

import D5.S3.LinearAlgebra.DiagonalCodeShortening
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeRowCovariance
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import OmegaBuild.Commands

/-! The signed transverse eigenspace is self-dual for the parity pairing.
The ordinary adjoint interchanges the parity signs of the four-cube. -/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TransverseSelfDual

open Finset Matrix
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
open Q9IsotropicHuang (flipSign)
open Q9ModThreeRowCovariance (huangRow)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (diagonalPairing diagonalPairing_apply)
open Q9MonochromaticProfiles (Mask cubeMask)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum

local notation "𝔽₃" => ZMod 3
local notation "Word" => Q 4
local notation "Vector" => (Word → 𝔽₃)
local notation "flip" => BalancedCriticalSpectrum.flip

private def huang : Matrix Word Word 𝔽₃ :=
  fun p q => ∑ i : Fin 4, if flip p i = q then (flipSign i p : 𝔽₃) else 0

/-- The transverse Huang matrix acts by the existing signed row formula. -/
private theorem huang_mulVec (x : Vector) (p : Word) : (huang *ᵥ x) p = huangRow x p := by
  classical
  unfold mulVec dotProduct huangRow
  simp only [huang, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

def paritySign (p : Word) : 𝔽₃ := if cubeParity p then -1 else 1

private def parityMatrix : Matrix Word Word 𝔽₃ := diagonal paritySign

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem huang_square : huang * huang = (1 : Matrix Word Word 𝔽₃) := by
  apply Matrix.ext
  intro p q
  obtain ⟨p, rfl⟩ := cubeMask.surjective p
  obtain ⟨q, rfl⟩ := cubeMask.surjective q
  exact (by decide +kernel : ∀ p q : Mask,
    (huang * huang) (cubeMask p) (cubeMask q) = (1 : Matrix Word Word 𝔽₃) (cubeMask p) (cubeMask q)) p q

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem huang_anti_adjoint : huangᵀ * parityMatrix = -(parityMatrix * huang) := by
  apply Matrix.ext
  intro p q
  obtain ⟨p, rfl⟩ := cubeMask.surjective p
  obtain ⟨q, rfl⟩ := cubeMask.surjective q
  exact (by decide +kernel : ∀ p q : Mask,
    (huangᵀ * parityMatrix) (cubeMask p) (cubeMask q) =
      (-(parityMatrix * huang)) (cubeMask p) (cubeMask q)) p q

set_option maxHeartbeats 3000000 in
private theorem parity_square : parityMatrix * parityMatrix = (1 : Matrix Word Word 𝔽₃) := by
  apply Matrix.ext
  intro p q
  obtain ⟨p, rfl⟩ := cubeMask.surjective p
  obtain ⟨q, rfl⟩ := cubeMask.surjective q
  exact (by decide +kernel : ∀ p q : Mask,
    (parityMatrix * parityMatrix) (cubeMask p) (cubeMask q) =
      (1 : Matrix Word Word 𝔽₃) (cubeMask p) (cubeMask q)) p q

/-- The signed coordinate pairing on transverse bank arrays. -/
def pairing : LinearMap.BilinForm 𝔽₃ Vector := parityMatrix.toBilin'

/-- The eigenvalue-one space of the transverse signed operator modulo three. -/
def code : Submodule 𝔽₃ Vector := LinearMap.ker (huang.toLin' - LinearMap.id)

theorem mem_code (x : Vector) : x ∈ code ↔ ∀ p, huangRow x p = x p := by
  simp only [code, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    Matrix.toLin'_apply]
  constructor
  · intro h p
    simpa only [huang_mulVec] using congrFun h p
  · intro h
    funext p
    rw [huang_mulVec, h p]

private theorem anti_adjoint (x y : Vector) :
    pairing (huang *ᵥ x) y = -pairing x (huang *ᵥ y) := by
  simp only [pairing, Matrix.toBilin'_apply']
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    huang_anti_adjoint, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_mulVec]

private theorem pairing_separates (x : Vector) (hx : ∀ y, pairing y x = 0) : x = 0 := by
  have hz : parityMatrix *ᵥ x = 0 := by
    apply dotProduct_eq_zero
    intro y
    rw [dotProduct_comm]
    simpa only [pairing, Matrix.toBilin'_apply'] using hx y
  have h := congrArg (fun v : Vector => parityMatrix *ᵥ v) hz
  simpa only [Matrix.mulVec_mulVec, parity_square, Matrix.one_mulVec, Matrix.mulVec_zero] using h

set_option maxHeartbeats 2000000 in
/-- The transverse code is its orthogonal complement for the parity pairing. -/
theorem code_orthogonal : pairing.orthogonal code = code := by
  apply le_antisymm
  · intro v hv
    have he : ∀ z, pairing z (v - huang *ᵥ v) = 0 := by
      intro z
      have hz : z + huang *ᵥ z ∈ code := by
        apply (mem_code _).mpr
        intro p
        rw [← huang_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, huang_square,
          Matrix.one_mulVec, add_comm]
      have h : pairing (z + huang *ᵥ z) v = 0 :=
        LinearMap.BilinForm.mem_orthogonal_iff.mp hv _ hz
      rw [map_add, LinearMap.add_apply, anti_adjoint] at h
      change (pairing z) (v - huang *ᵥ v) = 0
      rw [map_sub, sub_eq_add_neg]
      exact h
    have h := sub_eq_zero.mp (pairing_separates _ he)
    apply (mem_code v).mpr
    intro p
    rw [← huang_mulVec, ← h]
  · intro v hv
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro x hx
    have hxf : huang *ᵥ x = x := funext fun p => (huang_mulVec x p).trans ((mem_code x).mp hx p)
    have hvf : huang *ᵥ v = v := funext fun p => (huang_mulVec v p).trans ((mem_code v).mp hv p)
    have h := anti_adjoint x v
    rw [hxf, hvf] at h
    generalize hval : pairing x v = a at h ⊢
    fin_cases a
    · rfl
    · exact False.elim ((by decide : (1 : 𝔽₃) ≠ -1) h)
    · exact False.elim ((by decide : (2 : 𝔽₃) ≠ -2) h)

theorem paritySign_ne_zero (p : Word) : paritySign p ≠ 0 := by
  unfold paritySign
  split <;> decide

theorem pairing_eq_diagonal : pairing = diagonalPairing paritySign := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [diagonalPairing_apply]
  simp only [pairing, Matrix.toBilin'_apply', parityMatrix, Matrix.mulVec_diagonal, dotProduct]
  apply sum_congr rfl
  intro p _
  ring

#print axioms code_orthogonal

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TransverseSelfDual
