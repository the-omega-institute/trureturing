/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias/OneCallCoordinates
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Walsh coordinates of the normalized one-call Choi matrix. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Fourier
import Mathlib.Algebra.Quaternion

/-! Walsh coordinates of the normalized one-call Choi matrix. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates

open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh
open scoped Quaternion

abbrev Axis := Fin 4
abbrev Label := Fin 8

private def axis : Axis → ℍ[ℚ] :=
  ![⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩]

private def coord (x : ℍ[ℚ]) : Axis → ℚ := ![x.re,x.imI,x.imJ,x.imK]

private def mask : Axis → Label := ![0,1,2,4]

private def unit (s : Label) : ℍ[ℚ] :=
  ⟨1/2, (walsh 1 s : ℚ)/2, (walsh 2 s : ℚ)/2, (walsh 4 s : ℚ)/2⟩

private def bilat (l r : ℍ[ℚ]) (io : Axis × Axis) : ℚ :=
  coord (l * axis io.2 * star r) io.1

def basis (u : Axis × Axis) : Axis × Axis → ℚ :=
  fun io => bilat (axis u.1) (axis u.2) io / 2

private def gateVector (s t : Label) : Axis × Axis → ℚ :=
  fun io => bilat (unit s) (unit t) io / 2

def inner (f g : Axis × Axis → ℚ) : ℚ := ∑ io, f io * g io

private def dotQuaternion (l r : ℍ[ℚ]) : ℚ :=
  l.re*r.re + l.imI*r.imI + l.imJ*r.imJ + l.imK*r.imK

/-- The Hilbert–Schmidt product of two bilateral maps factors into the
Euclidean products of their arbitrary left and right quaternion factors. -/
theorem bilateral_hilbert_product (l r a b : ℍ[ℚ]) :
    inner (fun io => bilat l r io / 2) (fun io => bilat a b io / 2) =
      dotQuaternion l a * dotQuaternion r b := by
  obtain ⟨l₀,l₁,l₂,l₃⟩ := l
  obtain ⟨r₀,r₁,r₂,r₃⟩ := r
  obtain ⟨a₀,a₁,a₂,a₃⟩ := a
  obtain ⟨b₀,b₁,b₂,b₃⟩ := b
  simp [inner, dotQuaternion, bilat, axis, coord, Fintype.sum_prod_type, Fin.sum_univ_four]
  ring

private theorem dot_axis (i : Axis) (q : ℍ[ℚ]) : dotQuaternion (axis i) q = coord q i := by
  fin_cases i <;> simp [dotQuaternion, axis, coord]

private theorem axis_coordinate (i j : Axis) : coord (axis j) i = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The arbitrary quaternion Hilbert product shows the vectorized axes are
orthonormal. The coefficient formulas therefore give normalized coordinates. -/
private theorem basis_orthonormal (a b : Axis × Axis) :
    inner (basis a) (basis b) = if a = b then 1 else 0 := by
  unfold basis
  rw [bilateral_hilbert_product, dot_axis, dot_axis, axis_coordinate, axis_coordinate]
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  by_cases h : i = k <;> by_cases h' : j = l <;> simp [h,h', Prod.mk.injEq]

private theorem unit_coordinate (s : Label) (i : Axis) :
    coord (unit s) i = (walsh (mask i) s : ℚ) / 2 := by
  fin_cases i <;> simp [mask, unit, coord, walsh, Fin.prod_univ_three]

/-- The normalized vectorized gate coordinate is the product of its two
quaternion signs, divided by four. -/
private theorem gate_coordinate (s t : Label) (a : Axis × Axis) :
    inner (basis a) (gateVector s t) =
      (walsh (mask a.1) s : ℚ) * (walsh (mask a.2) t : ℚ) / 4 := by
  unfold basis gateVector
  rw [bilateral_hilbert_product,dot_axis,dot_axis,unit_coordinate,unit_coordinate]
  ring

private def xor (a b : Label) : Label := ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩

private theorem character_mul (a b s : Label) :
    walsh (xor a b) s = walsh a s * walsh b s := by
  revert a b s
  decide +kernel

/-- The entry of the normalized one-call Choi matrix in the bilateral quaternion basis. -/
noncomputable def choiMatrixEntry (weight : Label → Label → ℝ) (a b : Axis × Axis) : ℝ :=
  ∑ s, ∑ t, weight s t * (inner (basis a) (gateVector s t) : ℝ) *
    (inner (basis b) (gateVector s t) : ℝ)

/-- The Walsh moment of a real signed gate weight. -/
noncomputable def walshMoment (weight : Label → Label → ℝ) (first second : Label) : ℝ :=
  ∑ s, ∑ t, weight s t * (walsh first s : ℝ) * (walsh second t : ℝ)

/-- One-use normalized Choi entries are exactly visible Walsh moments divided
by sixteen, for arbitrary real signed gate weights. -/
theorem choi_entry (weight : Label → Label → ℝ) (a b : Axis × Axis) :
    inner (basis a) (basis b) = (if a = b then 1 else 0) ∧
    choiMatrixEntry weight a b =
      walshMoment weight (xor (mask a.1) (mask b.1)) (xor (mask a.2) (mask b.2)) / 16 := by
  refine ⟨basis_orthonormal a b, ?_⟩
  simp only [choiMatrixEntry, walshMoment, gate_coordinate, character_mul, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast,
    Rat.cast_ofNat, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- A Walsh pair is visible when a fixed ordinary one-call Choi entry gives
its Walsh moment divided by sixteen for every real signed gate weight. -/
def oneQueryVisible (first second : Label) : Prop :=
  ∃ a b : Axis × Axis, ∀ weight,
    choiMatrixEntry weight a b = walshMoment weight first second / 16

private theorem visible_of_axes (first second : Label) (a b : Axis × Axis)
    (left : xor (mask a.1) (mask b.1) = first)
    (right : xor (mask a.2) (mask b.2) = second) : oneQueryVisible first second :=
  ⟨a,b,fun weight => by simpa only [left,right] using (choi_entry weight a b).2⟩

/-- Each surviving marginal has a fixed detecting Choi entry. Its pure axes
carry the two Walsh bits and the other side uses the scalar coordinate. -/
theorem marginal_choi_coordinates (m : Label) (h : m = 3 ∨ m = 5 ∨ m = 6) :
    oneQueryVisible m 0 ∧ oneQueryVisible 0 m := by
  rcases h with rfl | rfl | rfl
  · exact ⟨visible_of_axes 3 0 (1,0) (2,0) (by decide) (by decide),
      visible_of_axes 0 3 (0,1) (0,2) (by decide) (by decide)⟩
  · exact ⟨visible_of_axes 5 0 (1,0) (3,0) (by decide) (by decide),
      visible_of_axes 0 5 (0,1) (0,3) (by decide) (by decide)⟩
  · exact ⟨visible_of_axes 6 0 (2,0) (3,0) (by decide) (by decide),
      visible_of_axes 0 6 (0,2) (0,3) (by decide) (by decide)⟩

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates
