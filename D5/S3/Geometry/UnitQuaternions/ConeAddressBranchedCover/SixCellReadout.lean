/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=none
   digest: The six address masses are normalized squared matrix entries and invariant under tetrahedral transport. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner transport)
open Matrix
open scoped BigOperators

abbrev Slot := Fin 6
abbrev Cell := Address × Address

/-- The classes are positive-positive, negative-negative and opposite-side,
each split into equal and unequal corner labels. -/
def slot (p : Cell) : Slot :=
  if p.1.1 = p.2.1 then
    if p.1.1 = 0 then (if p.1.2 = p.2.2 then 0 else 1)
    else if p.1.2 = p.2.2 then 2 else 3
  else if p.1.2 = p.2.2 then 4 else 5

private def bothPorts (p : Equiv.Perm Corner) : Equiv.Perm Cell :=
  (transport p).prodCongr (transport p)

theorem slot_swap (cell : Cell) : slot cell.swap = slot cell := by
  rcases cell with ⟨⟨i,x⟩,⟨j,y⟩⟩
  by_cases h : i=j
  · subst j
    simp [slot, eq_comm (a := x) (b := y)]
  · simp [slot,h,Ne.symm h,eq_comm (a := x) (b := y)]

theorem slot_transport (p : Equiv.Perm Corner) (c : Cell) : slot (bothPorts p c) = slot c := by
  rcases c with ⟨⟨i,x⟩,⟨j,y⟩⟩
  simp [slot,bothPorts,transport,p.injective.eq_iff]

def combine (w : Cell → ℝ) (k : Slot) : ℝ :=
  ∑ c, if slot c = k then w c else 0

theorem combine_total (w : Cell → ℝ) : (∑ k, combine w k) = ∑ c, w c := by
  unfold combine
  rw [Finset.sum_comm]
  simp

theorem combine_transport (w : Cell → ℝ) (p : Equiv.Perm Corner) (k : Slot) :
    combine (w ∘ bothPorts p) k = combine w k := by
  unfold combine
  simpa [Function.comp_def, slot_transport] using
    Equiv.sum_comp (bothPorts p) (fun c => if slot c = k then w c else 0)

abbrev StateMatrix := Matrix Address Address ℂ

def rawWeight (ρ : StateMatrix) (c : Cell) : ℝ := Complex.normSq (ρ c.1 c.2)

def denominator (ρ : StateMatrix) : ℝ := ∑ c : Cell, rawWeight ρ c

/-- The address reading uses squared matrix entries and includes both
orientations of a cross-side cell. -/
noncomputable def addressMass (ρ : StateMatrix) (k : Slot) : ℝ :=
  combine (rawWeight ρ) k / denominator ρ

theorem address_masses_normalize (ρ : StateMatrix) (nonzero : denominator ρ ≠ 0) :
    (∑ k, addressMass ρ k) = 1 := by
  unfold addressMass
  rw [← Finset.sum_div, combine_total]
  exact div_self nonzero

theorem address_masses_frame_invariant (ρ : StateMatrix) (p : Equiv.Perm Corner) (k : Slot) :
    addressMass (ρ.submatrix (transport p) (transport p)) k = addressMass ρ k := by
  have weights : rawWeight (ρ.submatrix (transport p) (transport p)) =
      rawWeight ρ ∘ bothPorts p := rfl
  unfold addressMass denominator
  rw [weights, combine_transport]
  simp only [Function.comp_def, Equiv.sum_comp]


theorem denominator_is_trace (ρ : StateMatrix) :
    denominator ρ = ((ρᴴ * ρ).trace).re := by
  unfold denominator rawWeight Matrix.trace
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ j : Address, ∑ i : Address, Complex.normSq (ρ i j)) =
    Complex.reAddGroupHom (∑ j : Address, (ρᴴ * ρ) j j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  change Complex.normSq (ρ i j) = (star (ρ i j) * ρ i j).re
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem denominator_positive (ρ : StateMatrix) (nonzero : ρ ≠ 0) :
    0 < denominator ρ := by
  have someEntry : ∃ a b, ρ a b ≠ 0 := by
    by_contra absent
    apply nonzero
    apply Matrix.ext
    intro a b
    by_contra differs
    exact absent ⟨a,b,differs⟩
  obtain ⟨a,b,hn⟩ := someEntry
  have positive := Complex.normSq_pos.mpr hn
  exact positive.trans_le (Finset.single_le_sum (fun c _ => Complex.normSq_nonneg (ρ c.1 c.2))
    (Finset.mem_univ (a,b)))

theorem address_masses_nonnegative (ρ : StateMatrix) (k : Slot) : 0 ≤ addressMass ρ k := by
  unfold addressMass combine denominator rawWeight
  apply div_nonneg
  · exact Finset.sum_nonneg fun c _ => ite_nonneg (Complex.normSq_nonneg _) le_rfl
  · exact Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _

theorem hermitian_masses_purity_denominator (ρ : StateMatrix) (hρ : ρ.IsHermitian) :
    denominator ρ = ((ρ * ρ).trace).re := by
  rw [denominator_is_trace, hρ.eq]

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
