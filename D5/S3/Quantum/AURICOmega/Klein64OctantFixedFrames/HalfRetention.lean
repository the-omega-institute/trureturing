/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/HalfRetention
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/HalfRetention
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exactly twelve labeled real invariant Klein64 density matrices are fixed at half retention, and all are rational. -/

import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Spectrum

/-!
# Twelve rational fixed densities for half retention
-/

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.HalfRetention

open Matrix Invariant Spectrum

private def sectorEntries (u : Sector) : ℝ × ℝ × ℝ :=
  (u 0 0,u 1 1,u 0 1)

private theorem symmetricMatrix_sectorEntries {u : Sector} (hu : u.IsHermitian) :
    symmetricMatrix (sectorEntries u)=u := by
  have swap : u 0 1=u 1 0 := by
    simpa using congr_fun (congr_fun hu.eq 1) 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmetricMatrix,sectorEntries,swap]

private theorem symmetricMatrix_entries (e : ℝ × ℝ × ℝ) :
    sectorEntries (symmetricMatrix e)=e := by
  simp [symmetricMatrix, sectorEntries]

private theorem symmetricMatrix_positive (e : ℝ × ℝ × ℝ)
    (positive₀ : 0≤e.1) (positive₁ : 0≤e.2.1) (determinant : 0≤e.1*e.2.1-e.2.2^2) :
    (symmetricMatrix e).PosSemidef := by
  obtain ⟨a,b,x⟩ := e
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [symmetricMatrix]
  · intro u
    change 0 ≤ star u ⬝ᵥ (symmetricMatrix (a, b, x) *ᵥ u)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial]
    simp [symmetricMatrix]
    change 0≤u 0*(a*u 0+x*u 1)+u 1*(x*u 0+b*u 1)
    by_cases zero : a=0
    · have zeroCross : x=0 := by
        simp [zero] at determinant
        nlinarith [sq_nonneg x]
      simpa [zero,zeroCross,pow_two,mul_left_comm,mul_comm,mul_assoc] using
        mul_nonneg positive₁ (sq_nonneg (u 1))
    · have positive : 0<a := lt_of_le_of_ne positive₀ (Ne.symm zero)
      have remainder : 0 ≤ b-x^2/a := by
        apply sub_nonneg.mpr
        apply (div_le_iff₀ positive).2
        linarith only [determinant, show a*b=b*a from mul_comm a b]
      have expr : u 0*(a*u 0+x*u 1)+u 1*(x*u 0+b*u 1) =
          a*(u 0+(x/a)*u 1)^2+(b-x^2/a)*(u 1)^2 := by
        field_simp
        ring
      rw [expr]
      exact add_nonneg (mul_nonneg positive.le (sq_nonneg _)) (mul_nonneg remainder (sq_nonneg _))

private theorem trace_of_symmetricMatrix (e : ℝ × ℝ × ℝ) :
    (symmetricMatrix e).trace=e.1+e.2.1 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, symmetricMatrix]

private theorem scale_symmetricMatrix (z : ℝ) (e : ℝ × ℝ × ℝ) :
    z • symmetricMatrix e = symmetricMatrix (z*e.1,z*e.2.1,z*e.2.2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmetricMatrix]

private theorem retained_square (d₀ d₁ : ℝ) (e : ℝ × ℝ × ℝ) :
    let r := retainSector (1/2) ![d₀,d₁] (symmetricMatrix e)
    r*r=symmetricMatrix (halfAndSquare d₀ d₁ e) := by
  dsimp only
  have entries (i j : Fin 2) :
      retainSector (1/2) ![d₀,d₁] (symmetricMatrix e) i j =
        (1/2)*symmetricMatrix e i j+(1/2)*diagonal ![d₀,d₁] i j := by
    norm_num [retainSector,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two,entries]
  fin_cases i <;> fin_cases j <;> norm_num [halfAndSquare,symmetricMatrix,Matrix.diagonal] <;> ring

private noncomputable def fromPair (q : Entries ℝ) : Frame :=
  combineSectors (symmetricMatrix q.1) (symmetricMatrix q.2)

private theorem entries_recover_frame {frame : Frame} (h : PermutationInvariant frame)
    (p : frame.PosSemidef) :
    fromPair (sectorEntries (constantSector frame),sectorEntries (orthogonalSector frame))=frame := by
  have pair : (constantSector frame).PosSemidef ∧ (orthogonalSector frame).PosSemidef :=
    (combined_posSemidef _ _).1 (by simpa only [sectors_recover frame h] using p)
  rw [fromPair, symmetricMatrix_sectorEntries pair.1.isHermitian,
    symmetricMatrix_sectorEntries pair.2.isHermitian, sectors_recover frame h]

private theorem fromPair_injective : Function.Injective fromPair := by
  intro q q' h
  have u := congrArg (sectorEntries ∘ constantSector) h
  have v := congrArg (sectorEntries ∘ orthogonalSector) h
  have getU (q : Entries ℝ) : (sectorEntries ∘ constantSector) (fromPair q)=q.1 := by
    simp [fromPair,(combined_sector_identifiers _ _).1,symmetricMatrix_entries]
  have getV (q : Entries ℝ) : (sectorEntries ∘ orthogonalSector) (fromPair q)=q.2 := by
    simp [fromPair,(combined_sector_identifiers _ _).2,symmetricMatrix_entries]
  exact Prod.ext (by simpa only [getU] using u) (by simpa only [getV] using v)

private theorem fromPair_trace (q : Entries ℝ) : (fromPair q).trace=weight q := by
  rw [fromPair,combine_trace,trace_of_symmetricMatrix,trace_of_symmetricMatrix]
  rfl

private theorem fromPair_occupation (q : Entries ℝ) :
    occupation (symmetricMatrix q.1) (symmetricMatrix q.2)=![diagonal0 q,diagonal1 q] := by
  funext i
  fin_cases i <;> simp [occupation,symmetricMatrix,diagonal0,diagonal1]

private theorem next_fromPair (q : Entries ℝ) :
    normalization (1/2) (fromPair q)=weight (squareBeat q) ∧
      nextFrame (1/2) (fromPair q)=
        fromPair (multiply (weight (squareBeat q))⁻¹ (squareBeat q)) := by
  have result := normalized_sector_recurrence (1/2) (symmetricMatrix q.1) (symmetricMatrix q.2)
  dsimp only at result
  rw [fromPair_occupation, retained_square, retained_square,
    trace_of_symmetricMatrix,trace_of_symmetricMatrix] at result
  simpa only [fromPair, weight, squareBeat, multiply, scale_symmetricMatrix] using result

private theorem multiply_assoc (a b : ℝ) (q : Entries ℝ) :
    multiply a (multiply b q)=multiply (a*b) q := by
  obtain ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩ := q
  simp [multiply,mul_assoc]

private theorem multiply_one (q : Entries ℝ) : multiply 1 q=q := by
  obtain ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩ := q
  simp [multiply]

private theorem nextPair_iff (q : Entries ℝ) (positive : 0<weight (squareBeat q)) :
    nextFrame (1/2) (fromPair q)=fromPair q ↔
      squareBeat q=multiply (weight (squareBeat q)) q := by
  let z := weight (squareBeat q)
  rw [(next_fromPair q).2, fromPair_injective.eq_iff]
  constructor
  · intro law
    have h := congrArg (multiply z) law
    change multiply z (multiply z⁻¹ (squareBeat q))=multiply z q at h
    rwa [multiply_assoc, mul_inv_cancel₀ positive.ne', multiply_one] at h
  · intro law
    change multiply z⁻¹ (squareBeat q)=q
    have h := congrArg (multiply z⁻¹) law
    change multiply z⁻¹ (squareBeat q)=multiply z⁻¹ (multiply z q) at h
    rwa [multiply_assoc, inv_mul_cancel₀ positive.ne', multiply_one] at h

/-- Every physical half-retention fixed density equals one of the twelve rational frames. -/
private theorem physical_fixed_in_table (frame : Frame) (h : PermutationInvariant frame)
    (positive : frame.PosSemidef) (trace : frame.trace=1)
    (fixed : nextFrame (1/2) frame=frame) :
    ∃ i, frame=fromPair (realFrames i) := by
  let q := (sectorEntries (constantSector frame),sectorEntries (orthogonalSector frame))
  have reconstruct : fromPair q=frame := entries_recover_frame h positive
  have nonzero : retain (1/2) frame ≠ 0 := by
    intro zero
    have kept := (retain_trace (1/2) frame).trans trace
    rw [zero, Matrix.trace_zero] at kept
    norm_num at kept
  have z := (normalization_positive (1/2) positive.isHermitian).2 nonzero
  rw [← reconstruct, (next_fromPair q).1] at z
  rw [← reconstruct, fromPair_trace] at trace
  rw [← reconstruct] at fixed ⊢
  obtain ⟨i,hi,_⟩ := (fixed_pair_in_table q).1 ⟨trace, _, (nextPair_iff q z).1 fixed⟩
  exact ⟨i,congrArg fromPair hi⟩


/-- A fixed density invariant under simultaneous permutation of both orbits. -/
def FixedAtHalf (frame : Frame) : Prop :=
  PermutationInvariant frame ∧ frame.PosSemidef ∧ frame.trace=1 ∧ nextFrame (1/2) frame=frame

/-- The twelve fixed frames, indexed by the exact rational sector table. -/
noncomputable def fixedFrame (i : Fin 12) : Frame := fromPair (realFrames i)

private theorem fixedFrame_valid (i : Fin 12) : FixedAtHalf (fixedFrame i) := by
  obtain ⟨⟨u0,u1,uDet⟩,⟨v0,v1,vDet⟩,trace,positive,equation⟩ := realFrames_valid i
  refine ⟨combined_invariant _ _, (combined_posSemidef _ _).2 ⟨?_,?_⟩,?_,?_⟩
  · exact symmetricMatrix_positive _ u0 u1 uDet
  · exact symmetricMatrix_positive _ v0 v1 vDet
  · exact (fromPair_trace _).trans trace
  · exact (nextPair_iff _ positive).2 equation

private theorem fixedFrame_injective : Function.Injective fixedFrame :=
  fromPair_injective.comp realFrames_injective

/-- The displayed table reconstructs all fixed densities, with a unique
index for each labeled density. -/
theorem twelve_fixed_frames (frame : Frame) : FixedAtHalf frame ↔ ∃! i, frame=fixedFrame i := by
  constructor
  · intro h
    obtain ⟨i,representation⟩ := physical_fixed_in_table frame h.1 h.2.1 h.2.2.1 h.2.2.2
    refine ⟨i,representation,?_⟩
    intro j other
    exact fixedFrame_injective (other.symm.trans representation)
  · rintro ⟨i,rfl,_⟩
    exact fixedFrame_valid i

/-- The physical matrix reconstructed from the rational sector table. -/
def rationalFrame (i : Fin 12) : Matrix Slot Slot ℚ :=
  let u := symmetricMatrix (rationalFrames i).1
  let v := symmetricMatrix (rationalFrames i).2
  fun x y => (u x.1 y.1-v x.1 y.1)/4 + if x.2=y.2 then v x.1 y.1 else 0

theorem fixedFrame_rational (i : Fin 12) (x y : Slot) :
    fixedFrame i x y = (rationalFrame i x y : ℝ) := by
  rcases x with ⟨a,r⟩
  rcases y with ⟨b,s⟩
  fin_cases a <;> fin_cases b <;> by_cases h : r=s <;>
    norm_num [fixedFrame,fromPair,realFrames,castSector,rationalFrame,
      symmetricMatrix,symmetricMatrix,combineSectors,h]

/-- The unique rational table reconstruction characterizes physical fixed densities. -/
theorem all_fixed_frames_rational (frame : Frame) :
    FixedAtHalf frame ↔ ∃! i, ∀ x y, frame x y = (rationalFrame i x y : ℝ) := by
  rw [twelve_fixed_frames]
  refine existsUnique_congr fun i => ?_
  constructor
  · rintro rfl
    exact fixedFrame_rational i
  · intro entries
    ext x y
    exact (entries x y).trans (fixedFrame_rational i x y).symm

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.HalfRetention
