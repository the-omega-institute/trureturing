/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixCellReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The six address masses are normalized squared matrix entries and invariant under tetrahedral transport. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Tactic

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

open scoped ComplexOrder

private def offAddress : Slot → Address × Address :=
  ![((0,(0,0)),(0,(0,1))),
    ((0,(0,0)),(0,(0,1))),
    ((0,(0,0)),(0,(0,1))),
    ((1,(0,0)),(1,(0,1))),
    ((0,(0,0)),(1,(0,0))),
    ((0,(0,0)),(1,(0,1)))]

private def diagFactor (swap : Bool) (a : Address) : ℚ :=
  if (a.1 = 0) = (swap = false) then 3/10 else 4/10

private def factor (k : Slot) : Matrix Address Address ℚ :=
  if k=0 then diagonal (diagFactor false)
  else if k=2 then diagonal (diagFactor true)
  else (1/3:ℚ) • (1 + Matrix.single (offAddress k).1 (offAddress k).2 1)

private def density (k : Slot) : Matrix Address Address ℚ := (factor k)ᵀ * factor k

private def ratWeight (Y : Matrix Address Address ℚ) (c : Cell) := (Y c.1 c.2)^2

private def ratMass (Y : Matrix Address Address ℚ) (k : Slot) : ℚ :=
  (∑ c : Cell, if slot c=k then ratWeight Y c else 0) / (∑ c : Cell, ratWeight Y c)

private def expected : Slot → Slot → ℚ :=
  ![![81/337,0,256/337,0,0,0],
    ![7/13,2/13,4/13,0,0,0],
    ![256/337,0,81/337,0,0,0],
    ![4/13,0,7/13,2/13,0,0],
    ![4/13,0,7/13,0,2/13,0],
    ![4/13,0,7/13,0,0,2/13]]

private noncomputable def complexMap : Matrix Address Address ℚ →+* Matrix Address Address ℂ :=
  (Rat.castHom ℂ).mapMatrix

private theorem rational_mass_cast (Y : Matrix Address Address ℚ) (k : Slot) :
    addressMass (complexMap Y) k = (ratMass Y k : ℝ) := by
  unfold addressMass combine denominator ratMass ratWeight
  have f (c : Cell) : rawWeight (complexMap Y) c = (Y c.1 c.2 : ℝ)^2 := by
    change Complex.normSq (Y c.1 c.2 : ℂ) = (Y c.1 c.2 : ℝ)^2
    simp [Complex.normSq_apply,pow_two]
  simp_rw [f]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  split <;> simp

private theorem factor_is_unit (k : Slot) : IsUnit (factor k) := by
  unfold factor
  split
  · rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_diagonal]
    apply isUnit_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    unfold diagFactor
    split <;> norm_num
  · split
    · rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_diagonal]
      apply isUnit_iff_ne_zero.mpr
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      unfold diagFactor
      split <;> norm_num
    · let L := Matrix.single (offAddress k).1 (offAddress k).2 (1:ℚ)
      have offDiagonal : (offAddress k).1 ≠ (offAddress k).2 := by
        fin_cases k <;> decide
      have sq : L*L = 0 := by
        unfold L
        exact Matrix.single_mul_single_of_ne (1 : ℚ) (i := _) (j := _) (k := _) (l := _) offDiagonal.symm 1
      have inv : (1+L)*(1-L) = 1 := by
        simp only [mul_sub,add_mul,mul_one,one_mul,sq,add_zero]
        abel
      have unitL := IsUnit.of_mul_eq_one _ inv
      have unitS : IsUnit ((1/3:ℚ) • (1 : Matrix Address Address ℚ)) := by
        rw [← Algebra.algebraMap_eq_smul_one]
        exact (isUnit_iff_ne_zero.mpr (by norm_num : (1/3:ℚ) ≠ 0)).map _
      change IsUnit ((1/3:ℚ) • ((1:Matrix Address Address ℚ)+L))
      simpa only [Matrix.smul_mul,one_mul] using unitS.mul unitL

private theorem density_positive (k : Slot) : (complexMap (density k)).PosDef := by
  have ct : complexMap ((factor k)ᵀ) = (complexMap (factor k))ᴴ := by
    ext a b
    change ((factor k b a : ℚ) : ℂ) = star ((factor k b a : ℚ) : ℂ)
    simp
  rw [density,map_mul,ct]
  apply Matrix.PosDef.conjTranspose_mul_self
  rw [Matrix.mulVec_injective_iff_isUnit]
  exact (factor_is_unit k).map complexMap


set_option maxHeartbeats 2000000 in
/-- Six prescribed rational positive definite trace-one readouts give unique
affine coordinates for the normalization hyperplane, which is also the affine
span of all rational positive definite trace-one readouts. -/
theorem six_masses_affine_span :
    let sample : Slot → Slot → ℝ := fun i k => expected i k
    let readings : Set (Slot → ℝ) := {m | ∃ Y : Matrix Address Address ℚ,
      (complexMap Y).PosDef ∧ Y.trace = 1 ∧ addressMass (complexMap Y) = m}
    let normalized : Set (Slot → ℝ) := {m | ∑ k, m k = 1}
    Set.range sample ⊆ readings ∧
      (affineSpan ℝ (Set.range sample) : Set (Slot → ℝ)) = normalized ∧
      (affineSpan ℝ readings : Set (Slot → ℝ)) = normalized ∧
      ∀ t ∈ normalized, ∃! w : Slot → ℝ, (∑ i, w i) = 1 ∧ (∑ i, w i • sample i) = t := by
  let sample (i : Slot) (k : Slot) : ℝ := expected i k
  let readings : Set (Slot → ℝ) := {m | ∃ Y : Matrix Address Address ℚ,
    (complexMap Y).PosDef ∧ Y.trace = 1 ∧ addressMass (complexMap Y) = m}
  let normalized : Set (Slot → ℝ) := {m | ∑ k, m k = 1}
  have members : Set.range sample ⊆ readings := by
    have sampleTrace (k : Slot) : trace (density k) = 1 := by
      fin_cases k <;> decide +kernel
    have sampleValues (k t : Slot) : ratMass (density k) t = expected k t := by
      fin_cases k <;> fin_cases t <;> decide +kernel
    rintro x ⟨i,rfl⟩
    refine ⟨density i,density_positive i,sampleTrace i,funext fun k => ?_⟩
    rw [rational_mass_cast, sampleValues]
  have hullNormalized : (affineSpan ℝ readings : Set (Slot → ℝ)) ⊆ normalized := by
    intro t ht
    change ∑ k, t k = 1
    refine affineSpan_induction (p := fun u => ∑ k, u k = 1) ht ?_ ?_
    · rintro x ⟨Y, _, traceOne, rfl⟩
      have hY : complexMap Y ≠ 0 := by
        intro h
        have zero : Y = 0 := by
          ext i j
          have entry : ((Y i j : ℚ) : ℂ) = 0 := congrFun₂ h i j
          exact_mod_cast entry
        simp [zero] at traceOne
      exact address_masses_normalize _ (denominator_positive _ hY).ne'
    · intro c u v w hu hv hw
      simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hu, hv, hw]
      ring
  have coordinates : ∀ t ∈ normalized,
      ∃! w : Slot → ℝ, (∑ i, w i) = 1 ∧ (∑ i, w i • sample i) = t := by
    intro t ht
    change ∑ k, t k = 1 at ht
    let totalDiag := 1 - (13/2) * (t 1 + t 3 + t 4 + t 5)
    let firstDiag := (337 * (t 0 - 7/2 * t 1 - 2 * (t 3 + t 4 + t 5)) -
      256 * totalDiag) / (81-256)
    let w : Slot → ℝ :=
      ![firstDiag, 13/2*t 1, totalDiag-firstDiag, 13/2*t 3, 13/2*t 4, 13/2*t 5]
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · simp only [Fin.sum_univ_six]
      norm_num [w,totalDiag]
      ring
    · ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six] at *
      fin_cases k <;> norm_num [w, sample, expected, firstDiag, totalDiag] <;> linarith
    · rintro v ⟨vTotal,vReads⟩
      have atSlot (k : Slot) : (∑ i, v i * sample i k) = t k := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun vReads k
      have row0 := atSlot 0
      have row1 := atSlot 1
      have row3 := atSlot 3
      have row4 := atSlot 4
      have row5 := atSlot 5
      simp only [Fin.sum_univ_six] at vTotal row0 row1 row3 row4 row5
      norm_num [sample, expected] at row0 row1 row3 row4 row5
      funext k
      fin_cases k <;> norm_num [w,firstDiag,totalDiag] <;> linarith
  have sampleSubset : normalized ⊆ (affineSpan ℝ (Set.range sample) : Set (Slot → ℝ)) := by
    intro t ht
    obtain ⟨w, ⟨sumWeights, combine⟩, _⟩ := coordinates t ht
    have hcomb := affineCombination_mem_affineSpan sumWeights sample
    rw [Finset.affineCombination_eq_linear_combination _ _ _ sumWeights, combine] at hcomb
    exact hcomb
  have subsetHull : (affineSpan ℝ (Set.range sample) : Set (Slot → ℝ)) ⊆ affineSpan ℝ readings :=
    affineSpan_mono ℝ members
  exact ⟨members, Set.Subset.antisymm (subsetHull.trans hullNormalized) sampleSubset,
    Set.Subset.antisymm hullNormalized (sampleSubset.trans subsetHull), coordinates⟩

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
