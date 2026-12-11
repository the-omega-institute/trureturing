/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/GateCoordinates
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bilateral quaternion gates in the existing normalized operator basis. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Notation

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates

open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh
open scoped Quaternion

abbrev Axis := Fin 4
abbrev Label := Fin 8

def axis : Axis → ℍ[ℚ] :=
  ![⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩]

def coord (x : ℍ[ℚ]) : Axis → ℚ := ![x.re,x.imI,x.imJ,x.imK]

def unit (s : Label) : ℍ[ℚ] :=
  ⟨1/2, (walsh 1 s : ℚ)/2, (walsh 2 s : ℚ)/2, (walsh 4 s : ℚ)/2⟩

def bilat (l r : ℍ[ℚ]) (io : Axis × Axis) : ℚ :=
  coord (l * axis io.2 * star r) io.1

abbrev basis := D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates.basis
abbrev inner := D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates.inner

/-- The same normalized bilateral basis used for the one-call Choi matrix. -/
theorem basis_orthonormal (a b : Axis × Axis) :
    inner (basis a) (basis b) = if a = b then 1 else 0 :=
  (D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates.choi_entry (fun _ _ => 0) a b).1

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionRotation

open Matrix

private def trigramSign (j : Fin 8) (place : ℕ) : ℚ :=
  if j.val / place % 2 = 0 then -1 else 1

def rotation (j : Fin 8) : Matrix (Fin 3) (Fin 3) ℚ :=
  let x := trigramSign j 4
  let y := trigramSign j 2
  let z := trigramSign j 1
  !![0, (x*y-z)/2, (x*z+y)/2;
     (y*x+z)/2, 0, (y*z-x)/2;
     (z*x-y)/2, (z*y+x)/2, 0]

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionRotation

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralGate

open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionRotation Matrix
open scoped Quaternion

abbrev Dir := Fin 3

def gate (s t : Label) : Matrix Axis Axis ℚ :=
  fun a b => bilat (unit s) (unit t) (a,b)

/-- Coordinate check for the physical pure-quaternion rotation of one clock. -/
theorem rotation_eq_quaternion (s : Label) (a b : Dir) :
    rotation s a b = coord (unit s * axis b.succ * star (unit s)) a.succ := by
  have checked : ∀ p : Label × Dir × Dir,
      rotation p.1 p.2.1 p.2.2 = coord (unit p.1 * axis p.2.2.succ * star (unit p.1)) p.2.1.succ := by
    decide +kernel
  exact checked (s,a,b)

theorem unit_rev (s : Label) : unit s.rev = star (unit s) := by
  ext <;> fin_cases s <;> decide +kernel

private theorem bilat_transpose (l r : ℍ[ℚ]) (a b : Axis) :
    bilat (star l) (star r) (a,b) = bilat l r (b,a) := by
  obtain ⟨la,lb,lc,ld⟩ := l
  obtain ⟨ra,rb,rc,rd⟩ := r
  fin_cases a <;> fin_cases b <;>
    simp [bilat, coord, axis] <;> ring

/-- Reversing both clock labels gives the transpose of their bilateral action. -/
theorem gate_reflection (s t : Label) : gate s.rev t.rev = (gate s t)ᵀ := by
  ext a b
  change bilat (unit s.rev) (unit t.rev) (a,b) = bilat (unit s) (unit t) (b,a)
  rw [unit_rev, unit_rev, bilat_transpose]

private theorem normSq_unit (s : Label) : Quaternion.normSq (unit s) = 1 := by
  revert s
  decide +kernel

private theorem bilat_orthogonality (l r : ℍ[ℚ]) (a b : Axis) :
    (∑ i, bilat l r (i,a) * bilat l r (i,b)) =
      if a = b then Quaternion.normSq l * Quaternion.normSq r else 0 := by
  obtain ⟨la,lb,lc,ld⟩ := l
  obtain ⟨ra,rb,rc,rd⟩ := r
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_succ, bilat, coord, axis, Quaternion.normSq_def'] <;> ring

/-- An individual gate is orthogonal on the four quaternion coordinates. -/
theorem gate_orthogonal (s t : Label) : (gate s t)ᵀ * gate s t = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gate, Matrix.one_apply]
  rw [bilat_orthogonality, normSq_unit, normSq_unit, one_mul]

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralGate

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralChannel

open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralGate Matrix
open scoped Quaternion

/-- Matrix of the action x ↦ l x r*. -/
def bilateralMatrix (l r : ℍ[ℚ]) : Matrix Axis Axis ℚ :=
  fun a b => bilat l r (a,b)

theorem bilateralMatrix_mul (l r a b : ℍ[ℚ]) :
    bilateralMatrix l r * bilateralMatrix a b = bilateralMatrix (l*a) (r*b) := by
  obtain ⟨l₀,l₁,l₂,l₃⟩ := l
  obtain ⟨r₀,r₁,r₂,r₃⟩ := r
  obtain ⟨a₀,a₁,a₂,a₃⟩ := a
  obtain ⟨b₀,b₁,b₂,b₃⟩ := b
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, bilateralMatrix, bilat, coord, axis, Fin.sum_univ_succ] <;> ring

/-- The paired sample conjugates the two basis quaternions independently. -/
theorem conjugate_bilateralMatrix (s t : Label) (a b : ℍ[ℚ]) :
    gate s t * bilateralMatrix a b * (gate s t)ᵀ =
      bilateralMatrix (unit s * a * star (unit s)) (unit t * b * star (unit t)) := by
  rw [← gate_reflection s t]
  change bilateralMatrix (unit s) (unit t) * bilateralMatrix a b *
    bilateralMatrix (unit s.rev) (unit t.rev) = _
  rw [bilateralMatrix_mul, bilateralMatrix_mul]
  rw [unit_rev, unit_rev]

/-- The sixteen coordinate actions before Hilbert–Schmidt normalization. -/
def actionBasis (a b : Axis) : Matrix Axis Axis ℚ :=
  bilateralMatrix (axis a) (axis b)

theorem expand_bilateralMatrix (l r : ℍ[ℚ]) :
    bilateralMatrix l r =
      ∑ i, ∑ j, (coord l i * coord r j) • actionBasis i j := by
  obtain ⟨l₀,l₁,l₂,l₃⟩ := l
  obtain ⟨r₀,r₁,r₂,r₃⟩ := r
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.sum_apply, Matrix.smul_apply, actionBasis, bilateralMatrix, bilat,
      coord, axis, Fin.sum_univ_succ] <;> ring

def rotorEntry (s : Label) (a b : Axis) : ℚ :=
  coord (unit s * axis b * star (unit s)) a

/-- Conjugation preserves the scalar quaternion and acts by its rotation on the pure block. -/
theorem rotor_block (s : Label) (i j : Axis) :
    rotorEntry s i j =
      if h : i = 0 then if j = 0 then 1 else 0
      else if h' : j = 0 then 0
      else D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionRotation.rotation s (i.pred h) (j.pred h') := by
  have checked : ∀ p : Label × Axis × Axis,
    rotorEntry p.1 p.2.1 p.2.2 =
      if h : p.2.1 = 0 then if p.2.2 = 0 then 1 else 0
      else if h' : p.2.2 = 0 then 0
      else D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionRotation.rotation p.1 (p.2.1.pred h) (p.2.2.pred h') := by
    decide +kernel
  exact checked (s,i,j)

/-- In the bilateral basis each gate conjugates by the product of its two
entry matrices. This exhibits the scalar, two marginal and joint blocks. -/
theorem conjugation_expansion (s t : Label) (a b : Axis) :
    gate s t * actionBasis a b * (gate s t)ᵀ =
      ∑ i, ∑ j, (rotorEntry s i a * rotorEntry t j b) • actionBasis i j := by
  unfold actionBasis at ⊢
  rw [conjugate_bilateralMatrix]
  apply expand_bilateralMatrix

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralChannel
