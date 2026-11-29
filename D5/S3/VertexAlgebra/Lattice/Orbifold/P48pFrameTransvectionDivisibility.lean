/- Signed transvection divisibility for the P48p catalogue lattice. -/

import D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameData
import D5.S3.VertexAlgebra.Lattice.Orbifold.P48pSyndromeFrame

/-! The matrices in the two finite checks are the frame rows acted on by the
signed transvections. Every entry of their products with the catalogue
pairing matrix is divisible by twelve. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option maxRecDepth 8192

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameLatticeAction

open scoped Matrix
open P48pSyndromeFrame (p48pFrameRows p48pPairingFrame)
open P48pSymmetricCommutantCertificate (signedFrameMatrix tFrameMatrix uFrameMatrix)
open private tIndex tSign uIndex uSign from D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameData
open private dotOfFn_eq from D5.S3.VertexAlgebra.Lattice.Orbifold.P48qGramCertificate

abbrev CatalogueMatrix := Matrix (Fin 48) (Fin 48) ℤ

local notation "F" => p48pFrameRows
local notation "P" => p48pPairingFrame

private theorem signed_mul_apply (p : Fin 48 → Fin 48) (s : Fin 48 → ℤ)
    (B : CatalogueMatrix) (i j : Fin 48) :
    (signedFrameMatrix p s * B) i j = s i * B (p i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (p i) (Finset.mem_univ _)]
  · simp [signedFrameMatrix]
  · intro k _ hk
    simp [signedFrameMatrix, Ne.symm hk]

private def signedRows (index : Fin 48 → Fin 48) (sign : Fin 48 → ℤ) : CatalogueMatrix :=
  fun i j => sign i * F (index i) j

private theorem signed_mul_frame (index : Fin 48 → Fin 48) (sign : Fin 48 → ℤ) :
    signedFrameMatrix index sign * F = signedRows index sign :=
  Matrix.ext (fun i j => signed_mul_apply index sign F i j)

private def reconstructionRemainders (B : CatalogueMatrix) (i : Fin 48) : List ℤ :=
  List.ofFn fun j : Fin 48 =>
    (List.zipWith (· * ·) (List.ofFn (P i)) (List.ofFn fun k : Fin 48 => B k j)).sum % 12

private theorem reconstruction_dvd {B : CatalogueMatrix}
    (h : ∀ i, reconstructionRemainders B i = List.ofFn (fun _ : Fin 48 => (0 : ℤ)))
    (i j : Fin 48) : (12 : ℤ) ∣ (P * B) i j := by
  have hrow := h i
  unfold reconstructionRemainders at hrow
  have hentry := congrFun (List.ofFn_injective hrow) j
  rw [Int.dvd_iff_emod_eq_zero, Matrix.mul_apply, ← dotOfFn_eq]
  exact hentry

/- Signed frame rows for the two divisibility computations. The rowwise
identities below check these tables against the original signed permutations. -/
private def tSignedRow0 : Array ℤ := #[1, 1, 3, -2, -1, 1, 0, 1, 2, 3, 0, 0, -4, 2, 1, -1, -2, 2, -1, 0, 2, -1, 1, -1, -1, -2, 1, 1, 1, -1, -1, -2, -2, 1, -1, 0, 1, 1, 1, 0, 1, -1, -2, 0, 0, 1, -1, 0]
private def tSignedRow1 : Array ℤ := #[1, -9, 7, -6, -1, 3, 2, -5, -2, 5, -6, 0, 0, 0, 3, 1, -2, 4, 5, 4, 4, 3, -1, -1, -1, 0, 1, -1, -1, -1, -5, -2, -2, 1, -1, 0, -1, -1, -1, 2, 1, 3, -2, 0, 2, 1, -1, -2]
private def tSignedRow2 : Array ℤ := #[5, 1, 13, -8, -7, 3, -2, 5, 2, 5, 4, 2, -10, -2, -1, -3, -4, 0, -1, 2, 2, 1, 3, 1, -1, -4, 3, 1, 1, -3, -1, -2, 0, 1, 1, -2, -1, 1, 1, 0, 1, -1, 0, -2, 0, 1, -1, 0]
private def tSignedRow3 : Array ℤ := #[-5, -3, -7, 2, 5, 3, 4, -5, -2, -3, -8, -2, 4, 0, -1, -1, 0, 6, 1, -2, 4, -1, -3, -7, -1, 0, -3, 3, -1, 1, 1, -2, -2, 1, -3, 0, 1, 1, 1, 0, 1, 1, 0, -2, 0, 1, -1, -2]
private def tSignedRow4 : Array ℤ := #[-1, -5, -7, 6, 7, -7, 0, -9, -2, 3, -2, 0, 6, 4, 5, 3, 0, -2, -1, -2, 0, -1, 1, -1, -1, -2, 1, -1, 3, -1, -1, -2, 2, -3, -1, 0, 1, -3, -3, 0, 1, -1, 0, 0, 2, -1, 1, 0]
private def tSignedRow5 : Array ℤ := #[9, -1, 1, -6, -3, 3, -2, -9, 0, 5, -4, 2, 2, 2, 5, 3, 0, 2, 3, 2, 2, 1, 1, -3, -3, -2, 1, -1, -1, -1, -1, 0, 0, -1, -1, 0, 1, -1, 1, 2, 1, 1, -2, 0, 2, 1, -1, 0]
private def tSignedRow6 : Array ℤ := #[-5, -9, 3, -2, 3, 5, 0, -3, -6, 3, -4, 0, -6, 0, 7, -1, -8, 4, 3, 4, 8, -1, 3, -1, -3, -2, 1, -1, -1, -3, -3, -2, -2, 1, -3, -2, -1, -1, 1, 2, 3, 3, -2, 0, 0, 1, 1, -2]
private def tSignedRow7 : Array ℤ := #[3, -1, -1, -2, 3, -3, 2, -3, 2, 3, -4, -2, 2, 2, 1, 1, 0, 2, 1, 0, 2, -1, -1, -3, -1, 0, -1, 1, 1, 1, -1, -2, -2, 1, -1, 0, 1, -1, -1, 0, -1, 1, -2, 0, 2, -1, -1, -2]
private def tSignedRow8 : Array ℤ := #[-5, 1, 1, 2, -3, -1, -4, 1, 0, 1, 4, 4, -4, 2, 1, -1, 0, -4, -1, -2, -2, 1, 3, 3, -1, -2, 3, -1, 1, -1, -1, 0, 2, -1, 1, 0, -1, 1, -1, 0, 1, -1, 0, 0, 0, 1, 1, 0]
private def tSignedRow9 : Array ℤ := #[-5, 3, -1, 4, 5, -3, 2, 9, 0, -7, 2, -4, 0, -4, -5, -3, 0, 0, -3, -2, -2, -1, -1, 1, 3, 2, -1, 1, 1, 3, 3, 0, 0, 1, 1, 0, 1, 1, -1, -2, -1, -1, 2, 0, -2, -1, 1, 0]
private def tSignedRow10 : Array ℤ := #[5, 3, 3, -2, -5, 1, -2, -1, 2, 1, 2, 2, 0, -2, -1, -1, 2, 0, 1, 0, -2, 1, -1, -1, 1, 0, 1, -1, -1, 1, -1, 0, 0, 1, 1, 0, -1, 1, 1, 0, 1, -1, 0, 0, 0, 1, 1, 0]
private def tSignedRow11 : Array ℤ := #[-3, 1, -1, 2, -5, 1, -4, -3, -2, 3, 2, 6, -4, 0, 1, -1, 0, -2, 1, 0, 2, 1, 3, 1, -1, -2, 1, -1, 1, -1, -1, 2, 0, -1, -1, 0, -1, 1, 1, 2, 1, 1, -2, 0, 0, 1, 1, -2]
private def tSignedRow12 : Array ℤ := #[-3, 7, 3, 8, -9, -3, -4, 5, -2, -3, 10, 8, 0, -4, -9, -1, 8, -8, -3, -2, -10, 3, 1, 7, 5, 6, 1, -3, -1, 3, 1, 4, 0, -1, 3, 4, 1, 1, 1, 0, -1, -1, 4, 2, -2, -1, 3, 2]
private def tSignedRow13 : Array ℤ := #[1, -1, -3, 0, -1, 3, -2, -7, -2, 3, -4, 0, 0, 0, 1, -1, 0, 2, 1, 2, 2, 1, -1, -3, 1, 0, -3, 1, -1, -1, -1, 0, -2, 1, -1, 2, 1, 1, 1, 2, 3, 1, -2, -2, 0, 1, -1, 0]
private def tSignedRow14 : Array ℤ := #[-11, -7, -3, 4, 3, 3, -2, -3, -6, 1, -2, 0, -2, 4, 3, 1, -4, 0, -1, 2, 2, -1, 3, 1, -1, 0, -1, -1, 1, -1, -1, -2, -2, -1, -1, 0, -1, -1, -1, 0, 1, 1, -2, 0, 0, -1, 1, 0]
private def tSignedRow15 : Array ℤ := #[7, -3, 3, -4, -5, 5, 0, -3, -2, -1, 0, 0, 4, -2, 1, 3, 2, 0, 3, 4, -2, 1, -1, 3, 1, 2, -1, -3, -1, 1, 1, 2, 0, 1, 3, 2, 1, -1, 1, 2, 1, 1, 2, 2, 0, -1, 1, 2]
private def tSignedRow16 : Array ℤ := #[3, -7, 5, -8, -5, 7, -2, -7, -2, 5, -4, 2, -2, 4, 5, 3, -2, 2, 1, 4, 2, 1, 3, -1, -5, -2, 1, -1, 1, -3, -1, -2, 0, -1, -1, 0, -1, -1, 1, 2, 1, 1, -2, 0, 2, 1, -1, 0]
private def tSignedRow17 : Array ℤ := #[-3, -9, 9, -2, -5, 3, -4, -3, -4, 9, 0, 4, -8, 0, 3, -1, -4, 0, 3, 6, 4, 3, 3, 3, 1, 0, 1, -1, -1, -5, -5, -2, -2, 3, -1, 0, -1, -1, 1, 2, 3, 3, -2, 0, 0, 1, 1, 0]
private def tSignedRow18 : Array ℤ := #[5, 7, 1, -4, -7, 1, -6, -3, 2, 7, 4, 4, -4, 0, 1, -1, 0, -2, 1, 0, 0, 1, 1, -1, -1, -4, 1, -1, 1, -1, -1, 0, 0, 1, 1, 0, -1, 1, 1, 0, 1, 1, -2, -2, 2, 1, -1, 0]
private def tSignedRow19 : Array ℤ := #[-7, -5, 5, 4, 1, -1, 4, 5, -2, -3, 0, 0, 0, -2, -5, -1, 0, 0, -1, 2, -2, 1, -1, 3, 3, 6, -1, -1, -1, 1, -1, 0, -2, 1, 1, 0, 1, -1, -1, 0, -1, 1, 2, 0, -2, -3, 1, 0]
private def tSignedRow20 : Array ℤ := #[-1, 3, -13, 6, 11, -5, 4, -1, 0, -7, -2, -6, 8, 2, 1, 3, 0, 2, -1, -4, 0, -5, -3, -3, -1, 0, -3, 1, 1, 3, 3, 2, 2, -3, -1, 0, 1, -1, -3, -2, -1, -1, 0, 2, 0, -1, -1, 0]
private def tSignedRow21 : Array ℤ := #[9, 9, 9, 6, -9, -13, -2, 7, 6, 1, 12, 8, 2, -4, -9, -1, 12, -12, -3, -2, -14, 5, -1, 9, 9, 6, 3, -3, -1, 3, -1, 4, 2, -1, 5, 4, 1, 1, -1, 0, -1, -3, 4, 4, 0, -1, 3, 2]
private def tSignedRow22 : Array ℤ := #[5, 5, -3, 10, -1, -13, 0, -3, 2, 1, 6, 4, 6, -4, -7, 1, 8, -6, -3, -4, -8, 3, -1, 1, 5, 2, -1, -1, 3, 3, 1, 0, 2, -1, 1, 2, 3, -1, -1, 0, 1, -1, 2, 0, 0, -1, 1, 0]
private def tSignedRow23 : Array ℤ := #[1, 1, -1, 0, 3, -1, 0, 5, 0, -5, 2, -4, 2, 0, 1, 1, 0, -2, -1, 0, -2, -1, -1, 3, 1, 2, 1, -1, -1, 1, 1, 2, 2, -1, 1, 0, -1, -1, -1, -2, -1, -1, 2, 2, 0, -1, 1, 2]
private def tSignedRow24 : Array ℤ := #[-11, -3, -11, 2, 3, 7, 0, -5, -4, -5, -6, -2, 4, 6, 3, 3, -2, 4, 1, -2, 2, -3, 1, -3, -5, -2, -1, -1, 1, 1, 1, 0, 0, -3, -1, 0, -1, 1, -1, 0, -1, 1, -2, 0, 0, 1, -1, 0]
private def tSignedRow25 : Array ℤ := #[-5, -3, -5, 6, 3, -1, 8, 1, 0, -7, -2, -2, 8, 0, -3, 3, 4, 2, 3, -2, -2, -1, -3, 1, 1, 4, -1, -1, -1, 3, 1, 2, 0, -1, 1, 0, 1, -1, -1, 0, -3, -1, 2, 2, -2, -1, 1, 0]
private def tSignedRow26 : Array ℤ := #[9, 5, 13, -6, -7, -1, -2, 7, 4, 3, 6, 2, -8, -4, -3, -5, 0, -2, -1, 2, -2, 1, -1, 3, 3, 0, 1, 1, -1, -1, -1, 0, 0, 1, 3, 0, -1, 1, 1, 0, 1, -1, 0, 0, 0, -1, -1, 0]
private def tSignedRow27 : Array ℤ := #[-17, -7, 1, 4, 9, 5, 2, 11, -6, -9, -2, -4, -6, 2, -1, -3, -6, 2, -5, 0, 2, -3, 3, 3, -1, 2, 1, 1, -1, -1, 1, -2, 0, -1, -1, -2, -1, 1, -1, -2, -1, -1, 2, 0, -2, -1, 1, 2]
private def tSignedRow28 : Array ℤ := #[-5, 3, -7, 0, 1, 5, -4, 1, -2, -3, 2, -2, -2, 4, 5, 1, -4, 0, -3, -2, 2, -3, 3, -1, -3, -4, 1, -1, 1, -1, 3, 0, 2, -1, -1, 0, -1, 1, 1, -2, 1, -1, 0, 0, -2, 1, 1, 2]
private def tSignedRow29 : Array ℤ := #[-5, -5, 3, 0, 9, -1, 4, 3, -2, 1, -6, -4, -6, -2, -1, -5, -6, 4, -3, 2, 6, -1, -1, -3, 1, 2, -3, 5, -1, -1, -1, -4, -4, 3, -3, -2, 1, -1, 1, 0, 1, 3, -2, -2, 0, -1, -1, -2]
private def tSignedRow30 : Array ℤ := #[-19, 1, -17, 10, 15, -1, 4, 5, -2, -11, -2, -8, 4, 6, 3, 1, -6, 2, -3, -6, 4, -7, 1, -1, -3, -2, -1, 1, 1, 3, 3, 0, 2, -3, -3, -2, -1, 1, -3, -4, -3, -1, 0, 0, -2, -1, 1, 0]
private def tSignedRow31 : Array ℤ := #[-3, -5, 7, -2, 7, 1, 4, 9, -2, -3, -4, -6, -6, -4, -1, -5, -6, 6, -1, 2, 4, -1, -1, -1, 1, 2, -1, 3, -1, -1, -1, -2, -2, 3, -1, -2, 1, 1, -1, 0, 1, 1, 0, 0, 0, -1, -1, 0]
private def tSignedRow32 : Array ℤ := #[-11, -5, -7, 4, 3, 3, -4, -5, -6, 1, 0, 0, 0, 4, 5, 3, -4, 0, 1, 0, 2, -1, 5, 1, -3, -4, 1, -3, 3, -1, -1, -2, 0, -1, -1, 0, -1, -1, -1, -2, 1, 1, -2, 0, 0, 1, 1, 0]
private def tSignedRow33 : Array ℤ := #[-1, -3, -5, 2, 5, -3, 2, -5, 0, 3, -4, -2, 2, 2, 3, 1, -2, 2, 1, 0, 4, -1, -1, -3, -1, -2, -1, 1, 1, -1, -1, -2, 0, 1, -3, 0, 1, -1, -1, 0, 1, 1, -2, 0, 0, 1, -1, -2]
private def tSignedRow34 : Array ℤ := #[3, 9, 1, 6, -1, -9, 2, 7, 4, -5, 6, 2, 4, -4, -9, -1, 8, -6, -3, -4, -8, 1, -3, 3, 5, 6, -1, -1, -1, 5, 1, 2, 0, -1, 3, 2, 1, 1, -1, -2, -3, -1, 2, 2, 0, -1, 1, 0]
private def tSignedRow35 : Array ℤ := #[1, -5, 7, 2, -1, -5, 2, 3, 0, 1, 0, 2, -2, 0, -3, 1, 4, -2, -1, 0, -2, 1, 1, 3, 1, 2, 1, 1, 1, -1, -1, 0, 0, -1, 1, 2, 1, 1, -1, 0, 1, -1, 0, 2, 0, 1, -1, 0]
private def tSignedRow36 : Array ℤ := #[-5, 3, -3, 0, 3, 3, 0, 7, 0, -5, 2, -4, -4, 0, -1, -1, -4, 2, -3, 0, 2, -3, 1, -1, -1, 0, -1, 1, -1, -1, 3, 0, 0, 1, -1, -2, -1, 1, 1, -2, -1, 1, 0, 0, -2, -1, -1, 0]
private def tSignedRow37 : Array ℤ := #[1, 1, -9, 4, 3, -1, -2, -3, 0, -3, 0, -2, 6, 2, 1, 3, 2, -2, -1, 0, -4, -1, -1, 1, 1, 2, -1, -1, 1, 1, 3, 2, 2, -1, 1, 2, 1, -1, -1, 0, -1, -1, 0, 2, 0, -1, 1, 2]
private def tSignedRow38 : Array ℤ := #[-9, 7, 1, 8, 1, -1, 0, 11, -2, -9, 4, 0, -4, -4, -9, -5, 2, -2, -5, -2, -4, -1, -1, 3, 5, 6, -3, 1, -3, 3, 1, 2, -2, 1, 1, 2, -1, 3, 1, -2, -1, -1, 2, 0, -2, -1, 1, 0]
private def tSignedRow39 : Array ℤ := #[3, -7, -3, -4, 5, -1, 2, -7, 2, 7, -6, -4, 2, 2, 5, 3, -4, 4, 3, 2, 6, 1, 1, -5, -3, -6, 1, 1, 3, -3, -1, -4, 0, 1, -3, -2, 1, -3, -1, 0, 1, 1, -4, -2, 0, 1, -1, -2]
private def tSignedRow40 : Array ℤ := #[7, -1, 11, -2, -5, -1, -2, 3, 0, 3, 4, 2, -4, -4, -3, -1, 2, -2, -1, 2, -4, 3, 1, 3, 3, 2, 1, -1, -1, -1, -1, 0, 0, 1, 3, 0, 1, -1, 1, 0, 1, -1, 2, 0, 0, -1, 1, 2]
private def tSignedRow41 : Array ℤ := #[-7, -1, -5, 10, 13, -7, 6, 5, 0, -5, -2, -6, 4, -2, -5, -3, 0, 0, -3, -2, -2, -1, -5, 1, 7, 6, -3, 3, -1, 3, 1, -2, -2, 3, -1, 0, 3, -1, -1, -2, -1, -1, 2, 0, -2, -3, 3, 0]
private def tSignedRow42 : Array ℤ := #[7, 7, -5, 0, -1, -3, 0, -3, 4, -1, 2, 0, 6, -2, -1, 1, 4, -2, 1, -4, -4, 1, -1, -1, 1, -2, 1, -1, 1, 3, 3, 2, 2, -1, 1, 0, 1, -1, -1, 0, -1, -3, 2, 0, 0, -1, 1, 0]
private def tSignedRow43 : Array ℤ := #[5, -7, 7, -6, -3, 7, 2, -3, -2, 1, -4, 0, 0, -2, 1, 1, 0, 4, 5, 4, 2, 1, -1, -1, -1, 0, 1, -1, -1, -1, -1, 0, -2, 1, 1, 0, 1, -1, 1, 2, 1, 1, 0, 0, 0, 1, -1, 0]
private def tSignedRow44 : Array ℤ := #[-5, -5, -1, 2, 5, -1, 4, -1, -2, 1, -4, 0, -4, 0, 1, -1, -4, 4, 1, 0, 6, -1, 1, -3, -3, -2, -1, 3, 1, -3, -1, -2, -2, 1, -3, -2, 1, 1, 1, 0, 1, 1, -2, 0, 0, 1, -1, -2]
private def tSignedRow45 : Array ℤ := #[5, -3, 3, -2, 1, -1, 2, -5, 0, 5, -4, 2, 0, 2, 3, -1, 0, 2, 3, 2, 4, -1, -3, -1, -1, 0, -1, 1, -1, -1, -3, 0, -2, -1, -1, 0, -1, -1, -1, 2, 1, 1, -2, 0, 2, 1, -1, -2]
private def tSignedRow46 : Array ℤ := #[-5, -3, -7, -2, -1, 5, -2, -7, -2, 1, -4, 0, 2, 6, 7, 3, -2, 2, 3, -2, 4, -1, 3, -3, -7, -6, 1, -1, 3, -1, -1, 0, 2, -3, -1, 0, -3, 1, -1, 0, 1, -1, -2, 0, 2, 3, -1, 0]
private def tSignedRow47 : Array ℤ := #[-1, 3, -1, 4, -3, -1, -2, -1, -2, -1, 4, 4, 0, -2, -1, -1, 2, -2, 1, -2, -2, 1, 1, 1, 1, 0, 1, -3, -1, 1, -1, 2, 0, -1, 1, 0, -1, 1, 1, 0, 1, -1, 0, 0, 0, 1, 1, 0]

private def tSignedRowsData : Array (Array ℤ) := #[
  tSignedRow0, tSignedRow1, tSignedRow2, tSignedRow3,
  tSignedRow4, tSignedRow5, tSignedRow6, tSignedRow7,
  tSignedRow8, tSignedRow9, tSignedRow10, tSignedRow11,
  tSignedRow12, tSignedRow13, tSignedRow14, tSignedRow15,
  tSignedRow16, tSignedRow17, tSignedRow18, tSignedRow19,
  tSignedRow20, tSignedRow21, tSignedRow22, tSignedRow23,
  tSignedRow24, tSignedRow25, tSignedRow26, tSignedRow27,
  tSignedRow28, tSignedRow29, tSignedRow30, tSignedRow31,
  tSignedRow32, tSignedRow33, tSignedRow34, tSignedRow35,
  tSignedRow36, tSignedRow37, tSignedRow38, tSignedRow39,
  tSignedRow40, tSignedRow41, tSignedRow42, tSignedRow43,
  tSignedRow44, tSignedRow45, tSignedRow46, tSignedRow47
]

private def tSignedRows : CatalogueMatrix :=
  fun i j => (tSignedRowsData.getD i.val #[]).getD j.val 0

private theorem tSignedRows_eq : signedRows tIndex tSign = tSignedRows := by
  have h (i : Fin 48) : List.ofFn (signedRows tIndex tSign i) =
      List.ofFn (tSignedRows i) := by
    fin_cases i <;> decide +kernel
  exact Matrix.ext (fun i j => congrFun (List.ofFn_injective (h i)) j)

private def uSignedRow0 : Array ℤ := #[1, -5, 7, 2, -1, -5, 2, 3, 0, 1, 0, 2, -2, 0, -3, 1, 4, -2, -1, 0, -2, 1, 1, 3, 1, 2, 1, 1, 1, -1, -1, 0, 0, -1, 1, 2, 1, 1, -1, 0, 1, -1, 0, 2, 0, 1, -1, 0]
private def uSignedRow1 : Array ℤ := #[1, -1, -3, 0, -1, 3, -2, -7, -2, 3, -4, 0, 0, 0, 1, -1, 0, 2, 1, 2, 2, 1, -1, -3, 1, 0, -3, 1, -1, -1, -1, 0, -2, 1, -1, 2, 1, 1, 1, 2, 3, 1, -2, -2, 0, 1, -1, 0]
private def uSignedRow2 : Array ℤ := #[9, 5, 13, -6, -7, -1, -2, 7, 4, 3, 6, 2, -8, -4, -3, -5, 0, -2, -1, 2, -2, 1, -1, 3, 3, 0, 1, 1, -1, -1, -1, 0, 0, 1, 3, 0, -1, 1, 1, 0, 1, -1, 0, 0, 0, -1, -1, 0]
private def uSignedRow3 : Array ℤ := #[9, -1, 1, -6, -3, 3, -2, -9, 0, 5, -4, 2, 2, 2, 5, 3, 0, 2, 3, 2, 2, 1, 1, -3, -3, -2, 1, -1, -1, -1, -1, 0, 0, -1, -1, 0, 1, -1, 1, 2, 1, 1, -2, 0, 2, 1, -1, 0]
private def uSignedRow4 : Array ℤ := #[11, 3, 11, -2, -3, -7, 0, 5, 4, 5, 6, 2, -4, -6, -3, -3, 2, -4, -1, 2, -2, 3, -1, 3, 5, 2, 1, 1, -1, -1, -1, 0, 0, 3, 1, 0, 1, -1, 1, 0, 1, -1, 2, 0, 0, -1, 1, 0]
private def uSignedRow5 : Array ℤ := #[3, -7, -3, -8, 9, 3, 4, -5, 2, 3, -10, -8, 0, 4, 9, 1, -8, 8, 3, 2, 10, -3, -1, -7, -5, -6, -1, 3, 1, -3, -1, -4, 0, 1, -3, -4, -1, -1, -1, 0, 1, 1, -4, -2, 2, 1, -3, -2]
private def uSignedRow6 : Array ℤ := #[5, 5, 1, -2, -5, 1, -4, 1, 2, -1, 4, 0, 4, 0, -1, 1, 4, -4, -1, 0, -6, 1, -1, 3, 3, 2, 1, -3, -1, 3, 1, 2, 2, -1, 3, 2, -1, -1, -1, 0, -1, -1, 2, 0, 0, -1, 1, 2]
private def uSignedRow7 : Array ℤ := #[3, 9, -9, 2, 5, -3, 4, 3, 4, -9, 0, -4, 8, 0, -3, 1, 4, 0, -3, -6, -4, -3, -3, -3, -1, 0, -1, 1, 1, 5, 5, 2, 2, -3, 1, 0, 1, 1, -1, -2, -3, -3, 2, 0, 0, -1, -1, 0]
private def uSignedRow8 : Array ℤ := #[17, 7, -1, -4, -9, -5, -2, -11, 6, 9, 2, 4, 6, -2, 1, 3, 6, -2, 5, 0, -2, 3, -3, -3, 1, -2, -1, -1, 1, 1, -1, 2, 0, 1, 1, 2, 1, -1, 1, 2, 1, 1, -2, 0, 2, 1, -1, -2]
private def uSignedRow9 : Array ℤ := #[-11, -7, -3, 4, 3, 3, -2, -3, -6, 1, -2, 0, -2, 4, 3, 1, -4, 0, -1, 2, 2, -1, 3, 1, -1, 0, -1, -1, 1, -1, -1, -2, -2, -1, -1, 0, -1, -1, -1, 0, 1, 1, -2, 0, 0, -1, 1, 0]
private def uSignedRow10 : Array ℤ := #[7, 5, -5, -4, -1, 1, -4, -5, 2, 3, 0, 0, 0, 2, 5, 1, 0, 0, 1, -2, 2, -1, 1, -3, -3, -6, 1, 1, 1, -1, 1, 0, 2, -1, -1, 0, -1, 1, 1, 0, 1, -1, -2, 0, 2, 3, -1, 0]
private def uSignedRow11 : Array ℤ := #[-1, 3, -13, 6, 11, -5, 4, -1, 0, -7, -2, -6, 8, 2, 1, 3, 0, 2, -1, -4, 0, -5, -3, -3, -1, 0, -3, 1, 1, 3, 3, 2, 2, -3, -1, 0, 1, -1, -3, -2, -1, -1, 0, 2, 0, -1, -1, 0]
private def uSignedRow12 : Array ℤ := #[-5, -5, 3, -10, 1, 13, 0, 3, -2, -1, -6, -4, -6, 4, 7, -1, -8, 6, 3, 4, 8, -3, 1, -1, -5, -2, 1, 1, -3, -3, -1, 0, -2, 1, -1, -2, -3, 1, 1, 0, -1, 1, -2, 0, 0, 1, -1, 0]
private def uSignedRow13 : Array ℤ := #[3, -7, -3, -4, 5, -1, 2, -7, 2, 7, -6, -4, 2, 2, 5, 3, -4, 4, 3, 2, 6, 1, 1, -5, -3, -6, 1, 1, 3, -3, -1, -4, 0, 1, -3, -2, 1, -3, -1, 0, 1, 1, -4, -2, 0, 1, -1, -2]
private def uSignedRow14 : Array ℤ := #[11, 5, 7, -4, -3, -3, 4, 5, 6, -1, 0, 0, 0, -4, -5, -3, 4, 0, -1, 0, -2, 1, -5, -1, 3, 4, -1, 3, -3, 1, 1, 2, 0, 1, 1, 0, 1, 1, 1, 2, -1, -1, 2, 0, 0, -1, -1, 0]
private def uSignedRow15 : Array ℤ := #[3, -1, 1, -2, 5, -1, 4, 3, 2, -3, -2, -6, 4, 0, -1, 1, 0, 2, -1, 0, -2, -1, -3, -1, 1, 2, -1, 1, -1, 1, 1, -2, 0, 1, 1, 0, 1, -1, -1, -2, -1, -1, 2, 0, 0, -1, -1, 2]
private def uSignedRow16 : Array ℤ := #[1, -3, 1, -4, 3, 1, 2, 1, 2, 1, -4, -4, 0, 2, 1, 1, -2, 2, -1, 2, 2, -1, -1, -1, -1, 0, -1, 3, 1, -1, 1, -2, 0, 1, -1, 0, 1, -1, -1, 0, -1, 1, 0, 0, 0, -1, -1, 0]
private def uSignedRow17 : Array ℤ := #[-5, -3, -7, -2, -1, 5, -2, -7, -2, 1, -4, 0, 2, 6, 7, 3, -2, 2, 3, -2, 4, -1, 3, -3, -7, -6, 1, -1, 3, -1, -1, 0, 2, -3, -1, 0, -3, 1, -1, 0, 1, -1, -2, 0, 2, 3, -1, 0]
private def uSignedRow18 : Array ℤ := #[1, 1, 3, -2, -1, 1, 0, 1, 2, 3, 0, 0, -4, 2, 1, -1, -2, 2, -1, 0, 2, -1, 1, -1, -1, -2, 1, 1, 1, -1, -1, -2, -2, 1, -1, 0, 1, 1, 1, 0, 1, -1, -2, 0, 0, 1, -1, 0]
private def uSignedRow19 : Array ℤ := #[-9, -9, -9, -6, 9, 13, 2, -7, -6, -1, -12, -8, -2, 4, 9, 1, -12, 12, 3, 2, 14, -5, 1, -9, -9, -6, -3, 3, 1, -3, 1, -4, -2, 1, -5, -4, -1, -1, 1, 0, 1, 3, -4, -4, 0, 1, -3, -2]
private def uSignedRow20 : Array ℤ := #[5, -7, 7, -6, -3, 7, 2, -3, -2, 1, -4, 0, 0, -2, 1, 1, 0, 4, 5, 4, 2, 1, -1, -1, -1, 0, 1, -1, -1, -1, -1, 0, -2, 1, 1, 0, 1, -1, 1, 2, 1, 1, 0, 0, 0, 1, -1, 0]
private def uSignedRow21 : Array ℤ := #[1, 1, -9, 4, 3, -1, -2, -3, 0, -3, 0, -2, 6, 2, 1, 3, 2, -2, -1, 0, -4, -1, -1, 1, 1, 2, -1, -1, 1, 1, 3, 2, 2, -1, 1, 2, 1, -1, -1, 0, -1, -1, 0, 2, 0, -1, 1, 2]
private def uSignedRow22 : Array ℤ := #[1, 1, -1, 0, 3, -1, 0, 5, 0, -5, 2, -4, 2, 0, 1, 1, 0, -2, -1, 0, -2, -1, -1, 3, 1, 2, 1, -1, -1, 1, 1, 2, 2, -1, 1, 0, -1, -1, -1, -2, -1, -1, 2, 2, 0, -1, 1, 2]
private def uSignedRow23 : Array ℤ := #[3, -1, -1, -2, 3, -3, 2, -3, 2, 3, -4, -2, 2, 2, 1, 1, 0, 2, 1, 0, 2, -1, -1, -3, -1, 0, -1, 1, 1, 1, -1, -2, -2, 1, -1, 0, 1, -1, -1, 0, -1, 1, -2, 0, 2, -1, -1, -2]
private def uSignedRow24 : Array ℤ := #[5, 5, -3, 0, -9, 1, -4, -3, 2, -1, 6, 4, 6, 2, 1, 5, 6, -4, 3, -2, -6, 1, 1, 3, -1, -2, 3, -5, 1, 1, 1, 4, 4, -3, 3, 2, -1, 1, -1, 0, -1, -3, 2, 2, 0, 1, 1, 2]
private def uSignedRow25 : Array ℤ := #[-3, 7, -5, 8, 5, -7, 2, 7, 2, -5, 4, -2, 2, -4, -5, -3, 2, -2, -1, -4, -2, -1, -3, 1, 5, 2, -1, 1, -1, 3, 1, 2, 0, 1, 1, 0, 1, 1, -1, -2, -1, -1, 2, 0, -2, -1, 1, 0]
private def uSignedRow26 : Array ℤ := #[-5, -3, -3, 2, 5, -1, 2, 1, -2, -1, -2, -2, 0, 2, 1, 1, -2, 0, -1, 0, 2, -1, 1, 1, -1, 0, -1, 1, 1, -1, 1, 0, 0, -1, -1, 0, 1, -1, -1, 0, -1, 1, 0, 0, 0, -1, -1, 0]
private def uSignedRow27 : Array ℤ := #[-7, -1, -5, 10, 13, -7, 6, 5, 0, -5, -2, -6, 4, -2, -5, -3, 0, 0, -3, -2, -2, -1, -5, 1, 7, 6, -3, 3, -1, 3, 1, -2, -2, 3, -1, 0, 3, -1, -1, -2, -1, -1, 2, 0, -2, -3, 3, 0]
private def uSignedRow28 : Array ℤ := #[7, -3, 3, -4, -5, 5, 0, -3, -2, -1, 0, 0, 4, -2, 1, 3, 2, 0, 3, 4, -2, 1, -1, 3, 1, 2, -1, -3, -1, 1, 1, 2, 0, 1, 3, 2, 1, -1, 1, 2, 1, 1, 2, 2, 0, -1, 1, 2]
private def uSignedRow29 : Array ℤ := #[5, 1, 13, -8, -7, 3, -2, 5, 2, 5, 4, 2, -10, -2, -1, -3, -4, 0, -1, 2, 2, 1, 3, 1, -1, -4, 3, 1, 1, -3, -1, -2, 0, 1, 1, -2, -1, 1, 1, 0, 1, -1, 0, -2, 0, 1, -1, 0]
private def uSignedRow30 : Array ℤ := #[-7, -7, 5, 0, 1, 3, 0, 3, -4, 1, -2, 0, -6, 2, 1, -1, -4, 2, -1, 4, 4, -1, 1, 1, -1, 2, -1, 1, -1, -3, -3, -2, -2, 1, -1, 0, -1, 1, 1, 0, 1, 3, -2, 0, 0, 1, -1, 0]
private def uSignedRow31 : Array ℤ := #[-5, 1, 1, 2, -3, -1, -4, 1, 0, 1, 4, 4, -4, 2, 1, -1, 0, -4, -1, -2, -2, 1, 3, 3, -1, -2, 3, -1, 1, -1, -1, 0, 2, -1, 1, 0, -1, 1, -1, 0, 1, -1, 0, 0, 0, 1, 1, 0]
private def uSignedRow32 : Array ℤ := #[5, 3, 5, -6, -3, 1, -8, -1, 0, 7, 2, 2, -8, 0, 3, -3, -4, -2, -3, 2, 2, 1, 3, -1, -1, -4, 1, 1, 1, -3, -1, -2, 0, 1, -1, 0, -1, 1, 1, 0, 3, 1, -2, -2, 2, 1, -1, 0]
private def uSignedRow33 : Array ℤ := #[5, -3, 7, 0, -1, -5, 4, -1, 2, 3, -2, 2, 2, -4, -5, -1, 4, 0, 3, 2, -2, 3, -3, 1, 3, 4, -1, 1, -1, 1, -3, 0, -2, 1, 1, 0, 1, -1, -1, 2, -1, 1, 0, 0, 2, -1, -1, -2]
private def uSignedRow34 : Array ℤ := #[5, 7, 1, -4, -7, 1, -6, -3, 2, 7, 4, 4, -4, 0, 1, -1, 0, -2, 1, 0, 0, 1, 1, -1, -1, -4, 1, -1, 1, -1, -1, 0, 0, 1, 1, 0, -1, 1, 1, 0, 1, 1, -2, -2, 2, 1, -1, 0]
private def uSignedRow35 : Array ℤ := #[5, -3, 3, -2, 1, -1, 2, -5, 0, 5, -4, 2, 0, 2, 3, -1, 0, 2, 3, 2, 4, -1, -3, -1, -1, 0, -1, 1, -1, -1, -3, 0, -2, -1, -1, 0, -1, -1, -1, 2, 1, 1, -2, 0, 2, 1, -1, -2]
private def uSignedRow36 : Array ℤ := #[-5, -3, -7, 2, 5, 3, 4, -5, -2, -3, -8, -2, 4, 0, -1, -1, 0, 6, 1, -2, 4, -1, -3, -7, -1, 0, -3, 3, -1, 1, 1, -2, -2, 1, -3, 0, 1, 1, 1, 0, 1, 1, 0, -2, 0, 1, -1, -2]
private def uSignedRow37 : Array ℤ := #[5, 9, -3, 2, -3, -5, 0, 3, 6, -3, 4, 0, 6, 0, -7, 1, 8, -4, -3, -4, -8, 1, -3, 1, 3, 2, -1, 1, 1, 3, 3, 2, 2, -1, 3, 2, 1, 1, -1, -2, -3, -3, 2, 0, 0, -1, -1, 2]
private def uSignedRow38 : Array ℤ := #[1, 5, 7, -6, -7, 7, 0, 9, 2, -3, 2, 0, -6, -4, -5, -3, 0, 2, 1, 2, 0, 1, -1, 1, 1, 2, -1, 1, -3, 1, 1, 2, -2, 3, 1, 0, -1, 3, 3, 0, -1, 1, 0, 0, -2, 1, -1, 0]
private def uSignedRow39 : Array ℤ := #[5, -3, 3, 0, -3, -3, 0, -7, 0, 5, -2, 4, 4, 0, 1, 1, 4, -2, 3, 0, -2, 3, -1, 1, 1, 0, 1, -1, 1, 1, -3, 0, 0, -1, 1, 2, 1, -1, -1, 2, 1, -1, 0, 0, 2, 1, 1, 0]
private def uSignedRow40 : Array ℤ := #[19, -1, 17, -10, -15, 1, -4, -5, 2, 11, 2, 8, -4, -6, -3, -1, 6, -2, 3, 6, -4, 7, -1, 1, 3, 2, 1, -1, -1, -3, -3, 0, -2, 3, 3, 2, 1, -1, 3, 4, 3, 1, 0, 0, 2, 1, -1, 0]
private def uSignedRow41 : Array ℤ := #[7, -1, 11, -2, -5, -1, -2, 3, 0, 3, 4, 2, -4, -4, -3, -1, 2, -2, -1, 2, -4, 3, 1, 3, 3, 2, 1, -1, -1, -1, -1, 0, 0, 1, 3, 0, 1, -1, 1, 0, 1, -1, 2, 0, 0, -1, 1, 2]
private def uSignedRow42 : Array ℤ := #[3, 9, 1, 6, -1, -9, 2, 7, 4, -5, 6, 2, 4, -4, -9, -1, 8, -6, -3, -4, -8, 1, -3, 3, 5, 6, -1, -1, -1, 5, 1, 2, 0, -1, 3, 2, 1, 1, -1, -2, -3, -1, 2, 2, 0, -1, 1, 0]
private def uSignedRow43 : Array ℤ := #[-5, 3, -1, 4, 5, -3, 2, 9, 0, -7, 2, -4, 0, -4, -5, -3, 0, 0, -3, -2, -2, -1, -1, 1, 3, 2, -1, 1, 1, 3, 3, 0, 0, 1, 1, 0, 1, 1, -1, -2, -1, -1, 2, 0, -2, -1, 1, 0]
private def uSignedRow44 : Array ℤ := #[9, -7, -1, -8, -1, 1, 0, -11, 2, 9, -4, 0, 4, 4, 9, 5, -2, 2, 5, 2, 4, 1, 1, -3, -5, -6, 3, -1, 3, -3, -1, -2, 2, -1, -1, -2, 1, -3, -1, 2, 1, 1, -2, 0, 2, 1, -1, 0]
private def uSignedRow45 : Array ℤ := #[-3, -5, 7, -2, 7, 1, 4, 9, -2, -3, -4, -6, -6, -4, -1, -5, -6, 6, -1, 2, 4, -1, -1, -1, 1, 2, -1, 3, -1, -1, -1, -2, -2, 3, -1, -2, 1, 1, -1, 0, 1, 1, 0, 0, 0, -1, -1, 0]
private def uSignedRow46 : Array ℤ := #[-1, 9, -7, 6, 1, -3, -2, 5, 2, -5, 6, 0, 0, 0, -3, -1, 2, -4, -5, -4, -4, -3, 1, 1, 1, 0, -1, 1, 1, 1, 5, 2, 2, -1, 1, 0, 1, 1, 1, -2, -1, -3, 2, 0, -2, -1, 1, 2]
private def uSignedRow47 : Array ℤ := #[1, 3, 5, -2, -5, 3, -2, 5, 0, -3, 4, 2, -2, -2, -3, -1, 2, -2, -1, 0, -4, 1, 1, 3, 1, 2, 1, -1, -1, 1, 1, 2, 0, -1, 3, 0, -1, 1, 1, 0, -1, -1, 2, 0, 0, -1, 1, 2]

private def uSignedRowsData : Array (Array ℤ) := #[
  uSignedRow0, uSignedRow1, uSignedRow2, uSignedRow3,
  uSignedRow4, uSignedRow5, uSignedRow6, uSignedRow7,
  uSignedRow8, uSignedRow9, uSignedRow10, uSignedRow11,
  uSignedRow12, uSignedRow13, uSignedRow14, uSignedRow15,
  uSignedRow16, uSignedRow17, uSignedRow18, uSignedRow19,
  uSignedRow20, uSignedRow21, uSignedRow22, uSignedRow23,
  uSignedRow24, uSignedRow25, uSignedRow26, uSignedRow27,
  uSignedRow28, uSignedRow29, uSignedRow30, uSignedRow31,
  uSignedRow32, uSignedRow33, uSignedRow34, uSignedRow35,
  uSignedRow36, uSignedRow37, uSignedRow38, uSignedRow39,
  uSignedRow40, uSignedRow41, uSignedRow42, uSignedRow43,
  uSignedRow44, uSignedRow45, uSignedRow46, uSignedRow47
]

private def uSignedRows : CatalogueMatrix :=
  fun i j => (uSignedRowsData.getD i.val #[]).getD j.val 0

private theorem uSignedRows_eq : signedRows uIndex uSign = uSignedRows := by
  have h (i : Fin 48) : List.ofFn (signedRows uIndex uSign i) =
      List.ofFn (uSignedRows i) := by
    fin_cases i <;> decide +kernel
  exact Matrix.ext (fun i j => congrFun (List.ofFn_injective (h i)) j)

set_option maxHeartbeats 12000000 in
-- Check 48 rows of integer dot products by kernel reduction.
private theorem tRemainders (i : Fin 48) :
    reconstructionRemainders (signedRows tIndex tSign) i = List.ofFn (fun _ : Fin 48 => (0 : ℤ)) := by
  rw [tSignedRows_eq]
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 12000000 in
-- Check 48 rows of integer dot products by kernel reduction.
private theorem uRemainders (i : Fin 48) :
    reconstructionRemainders (signedRows uIndex uSign) i = List.ofFn (fun _ : Fin 48 => (0 : ℤ)) := by
  rw [uSignedRows_eq]
  fin_cases i <;> decide +kernel

theorem t_reconstruction_dvd (i j : Fin 48) : (12 : ℤ) ∣ (P * tFrameMatrix * F) i j := by
  rw [Matrix.mul_assoc, tFrameMatrix, signed_mul_frame]
  exact reconstruction_dvd tRemainders i j

theorem u_reconstruction_dvd (i j : Fin 48) : (12 : ℤ) ∣ (P * uFrameMatrix * F) i j := by
  rw [Matrix.mul_assoc, uFrameMatrix, signed_mul_frame]
  exact reconstruction_dvd uRemainders i j

private theorem tIndex_injective : Function.Injective tIndex := by
  intro i
  change ∀ j : Fin 48, tIndex i = tIndex j → i = j
  fin_cases i <;> decide +kernel

private theorem uIndex_injective : Function.Injective uIndex := by
  intro i
  change ∀ j : Fin 48, uIndex i = uIndex j → i = j
  fin_cases i <;> decide +kernel

private theorem tSign_sq (i : Fin 48) : tSign i * tSign i = 1 := by
  fin_cases i <;> decide +kernel

private theorem uSign_sq (i : Fin 48) : uSign i * uSign i = 1 := by
  fin_cases i <;> decide +kernel

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameLatticeAction
