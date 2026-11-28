/- GID: D5/S3/VertexAlgebra/Lattice/Orbifold/Automorphisms/P48qNeighborTernaryCode
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Self-duality and systematic coordinates of the ternary odd neighbor code. -/

import D5.S3.VertexAlgebra.Lattice.Orbifold.Automorphisms.P48qOddNeighborCoordinates
import Mathlib.LinearAlgebra.Matrix.Rank
import OmegaBuild.Commands

/-! The integral frame identities determine the dual code. A checked left
inverse of the first twenty-four columns gives systematic coordinates. -/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48qNeighborTernaryCode

open Matrix
open scoped Matrix
open P48qGramCertificate (nebeGram nebeGramInverse)
open P48qSyndromeFrame (p48qPairingFrame)
open P48qOddNeighborCoordinates (ternaryCode)
open private dotOfFn_eq from D5.S3.VertexAlgebra.Lattice.Orbifold.P48qGramCertificate
open private p48qPairingFrame_mul_transpose from
  D5.S3.VertexAlgebra.Lattice.Orbifold.P48qSyndromeFrame
open private beta_matrix_pairings reduce3 reduce3_vecMul from
  D5.S3.VertexAlgebra.Lattice.Orbifold.Automorphisms.P48qOddNeighborCoordinates

local notation "Row" => (Fin 48 → ℤ)
local notation "Word" => (Fin 48 → ZMod 3)
local notation "P" => p48qPairingFrame
local notation "mod3" => (Int.castRingHom (ZMod 3))
local notation "P₃" => (Matrix.map p48qPairingFrame (Int.castRingHom (ZMod 3)))

private theorem pairing_mod3_mul_transpose : P₃ * P₃ᵀ = 0 := by
  rw [← Matrix.transpose_map, ← Matrix.map_mul, p48qPairingFrame_mul_transpose]
  ext i j
  change ((12 * nebeGram i j : ℤ) : ZMod 3) = 0
  rw [Int.cast_mul, show ((12 : ℤ) : ZMod 3) = 0 by decide, zero_mul]

private theorem mem_code_iff_annihilates (y : Word) : y ∈ ternaryCode ↔ y ᵥ* P₃ᵀ = 0 := by
  constructor
  · rw [ternaryCode, ← range_vecMulLinear]
    rintro ⟨c, rfl⟩
    rw [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, pairing_mod3_mul_transpose,
      Matrix.vecMul_zero]
  · intro hy
    let u : Row := fun j => (y j).val
    have hu : reduce3 u = y := funext fun j => by
      change (((y j).val : ℤ) : ZMod 3) = y j
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    let a : Row := fun j => (u ᵥ* Pᵀ) j / 3
    have ha : u ᵥ* Pᵀ = (3 : ℤ) • a := by
      funext j
      change (u ᵥ* Pᵀ) j = 3 * ((u ᵥ* Pᵀ) j / 3)
      symm
      apply Int.mul_ediv_cancel'
      have hZero : mod3 ((u ᵥ* Pᵀ) j) = 0 := by
        rw [RingHom.map_vecMul, Matrix.transpose_map]
        change (reduce3 u ᵥ* P₃ᵀ) j = 0
        rw [hu, hy]
        rfl
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 hZero
    let z : Row := a ᵥ* nebeGramInverseᵀ
    have hScaled : (3 : ℤ) • (z ᵥ* P) = (12 : ℤ) • u := calc
      _ = (((3 : ℤ) • a) ᵥ* nebeGramInverseᵀ) ᵥ* P := by
        rw [Matrix.smul_vecMul, Matrix.smul_vecMul]
      _ = _ := by
        rw [← ha, Matrix.vecMul_vecMul u Pᵀ nebeGramInverseᵀ, ← Matrix.transpose_mul,
          Matrix.vecMul_vecMul, beta_matrix_pairings, Matrix.vecMul_smul, Matrix.vecMul_one]
    have h : z ᵥ* P = (4 : ℤ) • u := by
      funext j
      have hj := congrFun hScaled j
      change 3 * (z ᵥ* P) j = 12 * u j at hj
      change _ = 4 * u j
      omega
    rw [ternaryCode, ← range_vecMulLinear]
    refine ⟨reduce3 z, ?_⟩
    change reduce3 z ᵥ* P₃ = y
    rw [← reduce3_vecMul, h, ← hu]
    funext j
    change ((4 * u j : ℤ) : ZMod 3) = (u j : ZMod 3)
    rw [Int.cast_mul, show ((4 : ℤ) : ZMod 3) = 1 by decide, one_mul]

/-- The actual ternary row span equals its dual for the standard dot product. -/
theorem ternaryCode_self_dual (y : Word) :
    y ∈ ternaryCode ↔ ∀ w ∈ ternaryCode, w ⬝ᵥ y = 0 := by
  rw [mem_code_iff_annihilates y, Matrix.vecMul_transpose]
  constructor
  · intro hy w hw
    rw [ternaryCode, ← range_vecMulLinear] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [Matrix.vecMulLinear_apply, ← Matrix.dotProduct_mulVec, hy, dotProduct_zero]
  · intro h
    funext i
    exact h (Matrix.row P₃ i) (Submodule.subset_span ⟨i, rfl⟩)

/-- The checked ternary code has dimension twenty-four. -/
theorem ternaryCode_finrank : Module.finrank (ZMod 3) ternaryCode = 24 := by
  have hKer : ternaryCode = LinearMap.ker (Matrix.mulVecLin P₃) := by
    ext y
    rw [mem_code_iff_annihilates, Matrix.vecMul_transpose, LinearMap.mem_ker]
    rfl
  have hRank : Matrix.rank P₃ = Module.finrank (ZMod 3) ternaryCode :=
    Matrix.rank_eq_finrank_span_row _
  have h := (Matrix.mulVecLin P₃).finrank_range_add_finrank_ker
  change Matrix.rank P₃ + Module.finrank (ZMod 3) (LinearMap.ker (Matrix.mulVecLin P₃)) =
    Module.finrank (ZMod 3) Word at h
  rw [hRank, ← hKer, Module.finrank_pi, Fintype.card_fin] at h
  omega

private def firstColumn : Fin 24 → Fin 48 := Fin.castLE (by decide)

/-- Row coefficients of a left inverse of the first twenty-four pairing
columns modulo three. Each natural number encodes one row in base three,
with the original row zero at the least significant digit. -/
private def leftInverseRows : Array ℕ := #[
  331722377198, 9253701802, 578523556006, 340987458762,
  7532017183, 325015574573, 77234350813, 73985703066,
  292745416139, 3827594124, 355159790307, 628301324406,
  286838778917, 28749607828, 622734196362, 356465042594,
  27334765584, 30233098069, 583749035610, 354095264827,
  289401752119, 85055697700, 317009500799, 582792006420
]

private def leftInverse : Matrix (Fin 24) (Fin 48) ℤ :=
  fun i k => (leftInverseRows[i.val]! / 3 ^ k.val % 3 : ℕ)

private def firstColumns : Matrix (Fin 48) (Fin 24) ℤ :=
  fun i j => P i (firstColumn j)

private def inverseProductRow (i : Fin 24) : List ℤ :=
  List.ofFn fun j : Fin 24 =>
    (List.zipWith (· * ·) (List.ofFn (leftInverse i))
      (List.ofFn fun k : Fin 48 => firstColumns k j)).sum % 3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
-- Verify the 24 rows of the modular matrix product in the kernel.
private theorem leftInverse_certificate :
    Matrix.map leftInverse mod3 * Matrix.map firstColumns mod3 = 1 := by
  have hRows (i : Fin 24) :
      inverseProductRow i = List.ofFn fun j => (1 : Matrix (Fin 24) (Fin 24) ℤ) i j % 3 := by
    fin_cases i <;> decide +kernel
  rw [← Matrix.map_mul]
  ext i j
  have h := congrFun (List.ofFn_injective (hRows i)) j
  change (List.zipWith (· * ·) (List.ofFn (leftInverse i))
    (List.ofFn fun k : Fin 48 => firstColumns k j)).sum % 3 = _ at h
  rw [dotOfFn_eq] at h
  have he : (((leftInverse * firstColumns) i j : ℤ) : ZMod 3) =
      (((1 : Matrix (Fin 24) (Fin 24) ℤ) i j : ℤ) : ZMod 3) :=
    (ZMod.intCast_eq_intCast_iff' _ _ 3).mpr h
  rw [← Matrix.map_one mod3 (map_zero mod3) (map_one mod3)]
  exact he

set_option maxRecDepth 4096 in
/-- Restriction to the original columns zero through twenty-three is a
bijection from the actual ternary code to all twenty-four ternary entries. -/
theorem ternaryCode_systematic :
    Function.Bijective (fun y : ternaryCode => fun j : Fin 24 => y.val (firstColumn j)) := by
  let restrict : ternaryCode →ₗ[ZMod 3] (Fin 24 → ZMod 3) :=
    LinearMap.pi fun j => (LinearMap.proj (firstColumn j)).comp ternaryCode.subtype
  change Function.Bijective restrict
  have hSurj : Function.Surjective restrict := by
    intro v
    let c := v ᵥ* Matrix.map leftInverse mod3
    have hCoordinates : c ᵥ* Matrix.map firstColumns mod3 = v := by
      change (v ᵥ* Matrix.map leftInverse mod3) ᵥ* Matrix.map firstColumns mod3 = v
      rw [Matrix.vecMul_vecMul, leftInverse_certificate, Matrix.vecMul_one]
    refine ⟨⟨c ᵥ* P₃, ?_⟩, ?_⟩
    · rw [ternaryCode, ← range_vecMulLinear]
      exact ⟨c, rfl⟩
    · funext j
      change (c ᵥ* P₃) (firstColumn j) = v j
      exact congrFun hCoordinates j
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := restrict) ?_).2
    hSurj, hSurj⟩
  rw [ternaryCode_finrank, Module.finrank_pi, Fintype.card_fin]

#print axioms ternaryCode_self_dual
#print axioms ternaryCode_finrank
#print axioms ternaryCode_systematic

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48qNeighborTernaryCode
