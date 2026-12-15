/- GID: D5/S1/Recurrence/DingDualIndicator/MahlerOrder
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/MahlerOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The modulus-two dual indicator series has least homogeneous 2-Mahler order five. -/

import D5.S1.Recurrence.DingDualIndicator.KernelRank
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Expand

/-!
The modulus-two digit transitions give a seven-coordinate series system. Two polynomial
identities reduce it to five coordinates, whose independence is tested by Cartier descent.
-/

open scoped BigOperators Matrix DirectSum

namespace D5.S1.Recurrence.DingDualIndicator

open Matrix

open private liftedState_of_contains Block.leftMap Block.rightMap Block.leftLinear
  powResidue rationalState rationalPair from D5.S1.Recurrence.DingDualIndicator.ResidueModel

private def evenDigit : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1,0,0,0,0,0,0; 1,1,0,0,0,0,0; 0,0,1,0,0,0,0; 0,0,1,1,0,0,0;
     0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,1,0,1]

private def oddDigit : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0,0,0,0,2,0,0; 0,0,0,0,0,1,0; 0,0,1,1,0,0,2; 0,0,0,1,0,0,2;
     1,1,0,0,0,0,0; 0,1,0,0,0,0,0; 0,0,0,0,0,0,0]

private def initial : Fin 7 → ℤ := ![0,1,0,0,0,0,0]

private def keep : Fin 5 → Fin 7 := ![0,1,3,5,6]

/-- The seven coordinates of the frozen residue blocks, in order C0, C1, A, B. -/
private def place (k : Block 1) : (ℚ × ℚ) →ₗ[ℚ] (Fin 7 → ℚ) :=
  let f := LinearMap.fst ℚ ℚ ℚ
  let g := LinearMap.snd ℚ ℚ ℚ
  LinearMap.pi <| match k with
  | .C j => if j = 0 then ![f,g,0,0,0,0,0] else ![0,0,f,g,0,0,0]
  | .A .. => ![0,0,0,0,f,g,0]
  | .B _ => ![0,0,0,0,0,0,f]

private noncomputable def coordinates : StateSpace 1 →ₗ[ℚ] (Fin 7 → ℚ) :=
  DirectSum.toModule ℚ _ _ fun k => (place k).comp k.space.subtype

@[simp] private theorem coordinates_inject (k : Block 1) (v : k.space) :
    coordinates (injectBlock k v) = place k v.val := by
  simp [coordinates, injectBlock]

private def readCoordinates : (Fin 7 → ℚ) →ₗ[ℚ] ℚ :=
  ∑ i : Fin 7, ![1,0,1,0,1,0,1] i • LinearMap.proj i

private theorem coordinates_read (v : StateSpace 1) :
    readCoordinates (coordinates v) = readState 1 v := by
  change (readCoordinates.comp coordinates) v = readState 1 v
  congr 1
  apply DirectSum.linearMap_ext
  intro k
  ext w : 1
  change readCoordinates (coordinates (injectBlock k w)) = readState 1 (injectBlock k w)
  rw [coordinates_inject, readState_injectBlock]
  cases k with
  | C j => fin_cases j <;>
      simp [readCoordinates, place, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  | A i j h => simp [readCoordinates, place, Fin.sum_univ_succ]
  | B i => simp [readCoordinates, place, Fin.sum_univ_succ]

private def rationalDigit (D : Matrix (Fin 7) (Fin 7) ℤ) :
    Matrix (Fin 7) (Fin 7) ℚ := D.map (Int.castRingHom ℚ)

private theorem coordinates_even (v : StateSpace 1) :
    coordinates (stepLeft 1 v) = rationalDigit evenDigit *ᵥ coordinates v := by
  change (coordinates.comp (stepLeft 1)) v =
    (((rationalDigit evenDigit).mulVecLin).comp coordinates) v
  congr 1
  apply DirectSum.linearMap_ext
  intro k
  ext w : 1
  change coordinates (stepLeft 1 (injectBlock k w)) =
    rationalDigit evenDigit *ᵥ coordinates (injectBlock k w)
  rw [stepLeft_injectBlock, coordinates_inject, coordinates_inject]
  cases k with
  | C j =>
    fin_cases j <;> ext i <;> fin_cases i <;>
      simp [rationalDigit, evenDigit, mulVec, dotProduct, Fin.sum_univ_succ, place,
        Block.nextLeft, Block.leftMap, Block.leftLinear, Block.oddLinear] <;> rfl
  | A i j h =>
    ext k
    fin_cases k <;>
      simp [rationalDigit, evenDigit, mulVec, dotProduct, Fin.sum_univ_succ, place,
        Block.nextLeft, Block.leftMap, Block.leftLinear, Block.oddLinear] <;> rfl
  | B i =>
    ext k
    fin_cases k <;>
      simp [rationalDigit, evenDigit, mulVec, dotProduct, Fin.sum_univ_succ, place,
        Block.nextLeft, Block.leftMap, Block.leftLinear, Block.oddLinear] <;> rfl

private theorem coordinates_odd (v : StateSpace 1) :
    coordinates (stepRight 1 v) = rationalDigit oddDigit *ᵥ coordinates v := by
  change (coordinates.comp (stepRight 1)) v =
    (((rationalDigit oddDigit).mulVecLin).comp coordinates) v
  congr 1
  apply DirectSum.linearMap_ext
  intro k
  ext w : 1
  change coordinates (stepRight 1 (injectBlock k w)) =
    rationalDigit oddDigit *ᵥ coordinates (injectBlock k w)
  rw [stepRight_injectBlock, coordinates_inject, coordinates_inject]
  cases k with
  | C j =>
    fin_cases j <;> ext i <;> fin_cases i <;>
      simp [rationalDigit, oddDigit, mulVec, dotProduct, Fin.sum_univ_succ, place,
        Block.nextRight, Block.rightMap, Block.rightLinear, Block.oddLinear] <;> rfl
  | A i j h =>
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    ext k
    fin_cases k <;>
      simp [rationalDigit, oddDigit, mulVec, dotProduct, Fin.sum_univ_succ, place,
        Block.nextRight, Block.rightMap, Block.rightLinear, Block.oddLinear] <;> rfl
  | B i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hw := (mem_slopeTwo w.val).mp w.property
    ext k
    fin_cases k <;>
      simp [rationalDigit, oddDigit, mulVec, dotProduct, Fin.sum_univ_succ, place,
        Block.nextRight, Block.rightMap, Block.rightLinear, Block.oddLinear] <;> first | rfl | exact hw

private noncomputable def digitVector (n : ℕ) : Fin 7 → ℚ :=
  coordinates (liftedState (r := 1) (by decide) n)

private theorem digitVector_zero : digitVector 0 = fun i => (initial i : ℚ) := by
  have h : (Block.C (0 : Fin 2)).contains (state 1 0) := by
    simp [Block.contains, Block.residue, powResidue, state, modulus]
  rw [digitVector, liftedState_of_contains (by decide) h, coordinates_inject]
  ext i
  fin_cases i <;> simp [place, initial, rationalState, rationalPair, state]

private theorem digitVector_even (n : ℕ) :
    digitVector (2*n) = rationalDigit evenDigit *ᵥ digitVector n := by
  rw [digitVector, ← stepLeft_liftedState (by decide), coordinates_even]
  rfl

private theorem digitVector_odd (n : ℕ) :
    digitVector (2*n+1) = rationalDigit oddDigit *ᵥ digitVector n := by
  rw [digitVector, ← stepRight_liftedState (by decide), coordinates_odd]
  rfl

end D5.S1.Recurrence.DingDualIndicator
