/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native Hurwitz addresses induce the co-moving transition weights on the three vertex frames. -/

import D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
import D5.S3.Quantum.AURICOmega.LabelledQubit.RowLaw
import Batteries.Tactic.OpenPrivate

/-! # Native vertex-frame law

The row indices in Appendix J.5 are the axis, even half-integer, and odd
half-integer frames, in that order. Each frame is represented by both unit
vectors on each of its four lines. The co-moving row is the preimage of the
axis row under the forward product of the labelled beats.
-/

open scoped Quaternion Matrix

namespace D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw

open HurwitzGateRelation (Gate action rotor)
open Klein64TwoSheetPurity (Axis gateMatrix)
open NativeCyclicSpinObstruction (axisI twoSided)
open private basis coord throat from D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity

local instance : DecidableEq ℍ[ℚ] := fun p q =>
  decidable_of_iff (p.re = q.re ∧ p.imI = q.imI ∧ p.imJ = q.imJ ∧ p.imK = q.imK)
    ⟨fun ⟨hr, hi, hj, hk⟩ => Quaternion.ext p q hr hi hj hk,
      fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Choose the scalar-positive representative of each half-integer line.
The first two imaginary signs come from the line index and the last makes
the total parity even (row 1) or odd (row 2). -/
private def vertex (r : Row) (j : Axis) : ℍ[ℚ] :=
  if r = 0 then basis j
  else rotor (Fin.ofNat 8 (2 * j.val + (j.val / 2 + j.val % 2 + (r.val - 1)) % 2))

/-- The eight signed unit representatives of the four lines of a vertex frame. -/
def vertexFrame (r : Row) : Finset ℍ[ℚ] :=
  (Finset.univ.image (vertex r)) ∪ (Finset.univ.image fun j => -vertex r j)

private def readRow (q : ℍ[ℚ]) : Row :=
  if q.re * q.re = 1 / 4 then
    if 0 < q.re * q.imI * q.imJ * q.imK then 1 else 2
  else 0

private def imageRow (g : Gate) (r : Row) : Row :=
  readRow (action g (vertex r 0))

private theorem imageRow_bijective (g : Gate) : Function.Bijective (imageRow g) := by
  have h : ∀ g : Gate,
      (∀ r s : Row, imageRow g r = imageRow g s → r = s) ∧
        ∀ s : Row, ∃ r : Row, imageRow g r = s := by decide +kernel
  exact h g

noncomputable section

/-- The permutation of the three physical rows induced by the signed bilateral gate. -/
def gatePerm (g : Gate) : Equiv.Perm Row :=
  Equiv.ofBijective (imageRow g) (imageRow_bijective g)

end

private def readLine (r : Row) (q : ℍ[ℚ]) : Axis :=
  if r = 0 then
    if q.re ≠ 0 then 0 else if q.imI ≠ 0 then 1 else if q.imJ ≠ 0 then 2 else 3
  else
    Fin.ofNat 4 ((if q.re * q.imI < 0 then 2 else 0) +
      (if q.re * q.imJ < 0 then 1 else 0))

private theorem frame_card (r : Row) : (vertexFrame r).card = 8 := by
  revert r
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem gate_vertex (g : Gate) (r : Row) (j : Axis) :
    let q := action g (vertex r j)
    let s := imageRow g r
    let v := vertex s (readLine s q)
    q = v ∨ q = -v := by
  revert g r j
  decide +kernel

/-- The actual native gate maps each full frame onto its assigned frame. -/
theorem gate_frame_image (g : Gate) (r : Row) :
    (vertexFrame r).image (action g) = vertexFrame (gatePerm g r) := by
  have hnorm : ∀ u : HurwitzGateRelation.Spin, Quaternion.normSq (rotor u) = 1 := by
    decide +kernel
  have hn (u : HurwitzGateRelation.Spin) : rotor u ≠ 0 := by
    intro h
    have he := hnorm u
    rw [h, map_zero] at he
    exact zero_ne_one he
  have hinj : Function.Injective (action g) := by
    intro p q h
    unfold action twoSided at h
    exact mul_left_cancel₀ (hn _) (mul_right_cancel₀ (star_ne_zero.mpr (hn _)) h)
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    simp only [vertexFrame, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := hv
    · rcases gate_vertex g r j with h | h
      · exact Or.inl ⟨_, h.symm⟩
      · exact Or.inr ⟨_, h.symm⟩
    · have hneg : action g (-vertex r j) = -action g (vertex r j) := by
        simp [action, twoSided]
      rw [hneg]
      rcases gate_vertex g r j with h | h
      · exact Or.inr ⟨_, (congrArg Neg.neg h).symm⟩
      · change action g (vertex r j) = _ at h
        rw [h, neg_neg]
        exact Or.inl ⟨_, rfl⟩
  · rw [Finset.card_image_of_injective _ hinj, frame_card, frame_card]

/-- The quaternion throat in the labelled beat of Appendix J.5. -/
def throatAction (q : ℍ[ℚ]) : ℍ[ℚ] := star q * axisI

/-- The throat fixes the axis frame and exchanges the half-integer frames. -/
def throatPerm : Equiv.Perm Row := Equiv.swap 1 2

private theorem throat_frame_image (r : Row) :
    (vertexFrame r).image throatAction = vertexFrame (throatPerm r) := by
  revert r
  decide +kernel

/-- The forward frame permutation for a full labelled beat. -/
noncomputable def beatPerm (g : Gate) : Equiv.Perm Row := (gatePerm g).trans throatPerm

/-- The full physical beat applies the bilateral gate followed by the throat. -/
theorem beat_frame_image (g : Gate) (r : Row) :
    (vertexFrame r).image (throatAction ∘ action g) = vertexFrame (beatPerm g r) := by
  rw [← Finset.image_image, gate_frame_image, throat_frame_image]
  rfl

/-- Apply a list of labelled beats in chronological order. -/
def productAction : List Gate → ℍ[ℚ] → ℍ[ℚ]
  | [] => id
  | g :: gs => productAction gs ∘ (throatAction ∘ action g)

/-- The induced forward product on the three rows. -/
noncomputable def productPerm : List Gate → Equiv.Perm Row
  | [] => Equiv.refl Row
  | g :: gs => (beatPerm g).trans (productPerm gs)

/-- Every prior product transports the three physical frames by its row bijection. -/
theorem product_frame_image (gs : List Gate) (r : Row) :
    (vertexFrame r).image (productAction gs) = vertexFrame (productPerm gs r) := by
  induction gs generalizing r with
  | nil => simp [productAction, productPerm]
  | cons g gs ih =>
    rw [productAction, ← Finset.image_image, beat_frame_image, ih]
    rfl

/-- Appending a fresh address applies its inverse before the prior inverse. -/
theorem productPerm_append_symm (gs : List Gate) (g : Gate) :
    (productPerm (gs ++ [g])).symm = (beatPerm g).symm.trans (productPerm gs).symm := by
  induction gs with
  | nil => rfl
  | cons h gs ih =>
    change (productPerm (gs ++ [g])).symm.trans (beatPerm h).symm = _
    rw [ih]
    rfl

/-- The frozen bilateral matrix implements the quaternion action in the ordered
coordinates of the axis frame. -/
theorem gateMatrix_mulVec_coord (g : Gate) (q : ℍ[ℚ]) :
    gateMatrix g *ᵥ coord q = coord (action g q) := by
  funext i
  fin_cases i <;>
    simp [gateMatrix, coord, basis, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      action, twoSided, NativeCyclicSpinObstruction.axisI, NativeCyclicSpinObstruction.axisJ,
      NativeCyclicSpinObstruction.axisK] <;> ring

/-- The frozen throat matrix is the second factor in the full labelled action. -/
theorem beatMatrix_mulVec_coord (g : Gate) (q : ℍ[ℚ]) :
    (throat * gateMatrix g) *ᵥ coord q = coord (throatAction (action g q)) := by
  rw [← Matrix.mulVec_mulVec, gateMatrix_mulVec_coord]
  generalize action g q = p
  funext i
  fin_cases i <;>
    simp [throat, throatAction, coord, basis, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      NativeCyclicSpinObstruction.axisI, NativeCyclicSpinObstruction.axisJ,
      NativeCyclicSpinObstruction.axisK]

private def axisFibre (r : Row) : Finset Gate :=
  Finset.univ.filter fun g => imageRow g r = 0

set_option maxRecDepth 4096 in
private theorem axisFibre_card (r : Row) : (axisFibre r).card = if r = 0 then 32 else 16 := by
  revert r
  decide +kernel

/-- Count the native addresses whose forward frame permutation sends a given
row to the axis row. This is the fibre of the inverse gate at the axis row. -/
theorem gate_axis_preimage_count (r : Row) :
    (Finset.univ.filter fun g : Gate => (gatePerm g).symm 0 = r).card =
      if r = 0 then 32 else 16 := by
  classical
  have h : (Finset.univ.filter fun g : Gate => (gatePerm g).symm 0 = r) = axisFibre r := by
    ext g
    simp only [axisFibre, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (gatePerm g).symm_apply_eq.trans eq_comm
  rw [h, axisFibre_card]

/-- Fix any prior inverse frame transport. Its bijection carries the axis
fibre to the previous row and the two half-frame fibres to the other rows. -/
theorem conditional_row_count (prior : Equiv.Perm Row) (target : Row) :
    (Finset.univ.filter fun g : Gate => prior ((beatPerm g).symm 0) = target).card =
      if prior 0 = target then 32 else 16 := by
  classical
  have hthroat : throatPerm.symm 0 = 0 := by decide +kernel
  have hf : ∀ g : Gate, (beatPerm g).symm 0 = (gatePerm g).symm 0 := by
    intro g
    change (gatePerm g).symm (throatPerm.symm 0) = _
    rw [hthroat]
  have he : (Finset.univ.filter fun g : Gate => prior ((beatPerm g).symm 0) = target) =
      Finset.univ.filter fun g : Gate => (gatePerm g).symm 0 = prior.symm target := by
    ext g
    simp [hf, Equiv.eq_symm_apply]
  rw [he, gate_axis_preimage_count]
  have hzero : prior.symm target = 0 ↔ prior 0 = target := prior.symm_apply_eq.trans eq_comm
  simp only [hzero]

/-- A fresh uniform native address has exactly the conditional weight in the
abstract row law, for every fixed prior product. -/
theorem conditional_rowWeight (prior : Equiv.Perm Row) (target : Row) :
    ((Finset.univ.filter fun g : Gate => prior ((beatPerm g).symm 0) = target).card : ℝ) /
      64 = rowWeight (prior 0) target := by
  rw [conditional_row_count]
  by_cases h : prior 0 = target <;> norm_num [rowWeight, h]

/-- The finite cylinder probability under independent uniform native addresses.
The forward product appends the fresh gate on the left, so the inverse product
applies the fresh inverse first and then the prior inverse. -/
noncomputable def prefixMass (prior : Equiv.Perm Row) (word : ℕ → Row) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      (∑ g ∈ Finset.univ.filter (fun g : Gate => prior ((beatPerm g).symm 0) = word 0),
        prefixMass ((beatPerm g).symm.trans prior) (fun k => word (k + 1)) n) / 64

private theorem prefixMass_eq_product (prior : Equiv.Perm Row) (word : ℕ → Row) (n : ℕ) :
    prefixMass prior word n =
      ∏ k ∈ Finset.range n, rowWeight (rowBefore (prior 0) word k) (word k) := by
  induction n generalizing prior word with
  | zero => simp [prefixMass]
  | succ n ih =>
    rw [prefixMass, Finset.prod_range_succ']
    have shift (k : ℕ) : rowBefore (word 0) (fun j => word (j + 1)) k =
        rowBefore (prior 0) word (k + 1) := by cases k <;> rfl
    let tail := ∏ k ∈ Finset.range n, rowWeight (rowBefore (prior 0) word (k + 1)) (word (k + 1))
    calc
      _ = (∑ _g ∈ Finset.univ.filter
          (fun g : Gate => prior ((beatPerm g).symm 0) = word 0), tail) / 64 := by
        congr 1
        apply Finset.sum_congr rfl
        intro g hg
        have h : ((beatPerm g).symm.trans prior) 0 = word 0 := (Finset.mem_filter.mp hg).2
        rw [ih, h]
        simp_rw [shift, tail]
      _ = tail * rowWeight (prior 0) (word 0) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm _ tail, mul_div_assoc, conditional_rowWeight]
      _ = _ := by simp [tail, rowBefore]

/-- Every finite cylinder of the native co-moving process has the probability
assigned by the existing acting-row path law. -/
theorem prefixMass_eq_rowLaw (prior : Equiv.Perm Row) (word : ℕ → Row) (n : ℕ) :
    prefixMass prior word n =
      (rowLaw (prior 0)).real {rows | ∀ k : Fin n, rows k = word k} := by
  rw [rowLaw_prefix, prefixMass_eq_product]

end D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
