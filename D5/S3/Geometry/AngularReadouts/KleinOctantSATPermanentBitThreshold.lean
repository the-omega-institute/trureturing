/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPermanentBitThreshold
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPermanentBitThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Determine the least total rational entry precision at which two permanents can differ. A nonzero permutation term costs one extra numerator bit per column. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalBoardClearing

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPermanentBitThreshold
open Finset
open KleinOctantSATRationalBoardClearing (entryBits inputBits)
set_option autoImplicit false
variable {k : ℕ}

private theorem entry_min (q : ℚ) : 1≤entryBits q := by
  have := Nat.size_pos.mpr q.den_pos
  unfold entryBits
  omega

theorem nonzero_cost (A : Matrix (Fin k) (Fin k) ℚ) (ha : A.permanent≠0) :
    k*k+k ≤ inputBits A := by
  have witness : ∃ σ : Equiv.Perm (Fin k), ∀ j, A (σ j) j≠0 := by
    by_contra! h
    apply ha
    apply sum_eq_zero
    intro σ _
    obtain ⟨j,hj⟩ := h σ
    exact prod_eq_zero (mem_univ j) hj
  obtain ⟨σ,hs⟩ := witness
  have col (j : Fin k) : k+1≤∑ i, entryBits (A i j) := by
    have extra := Nat.size_pos.mpr (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (hs j)))
    have mul : ∀ i : Fin k, 1+(if i=σ j then 1 else 0)≤entryBits (A i j) := by
      intro i
      by_cases hi : i=σ j
      · subst i
        have := Nat.size_pos.mpr (A (σ j) j).den_pos
        simp only [ite_true,entryBits]; omega
      · simpa [hi] using entry_min (A i j)
    simpa [sum_add_distrib] using sum_le_sum (s:=univ) (fun i _ => mul i)
  simpa [inputBits,Nat.mul_add] using sum_le_sum (s:=univ) (fun j _ => col j)

theorem zero_bits (k : ℕ) : inputBits (0 : Matrix (Fin k) (Fin k) ℚ)=k*k := by
  simp [inputBits,entryBits,Nat.size_one,Nat.size_zero]

theorem identity_bits (k : ℕ) : inputBits (1 : Matrix (Fin k) (Fin k) ℚ)=k*k+k := by
  have e (i j : Fin k) : entryBits ((1 : Matrix (Fin k) (Fin k) ℚ) i j)=1+(if i=j then 1 else 0) := by
    by_cases h : i=j <;> simp [Matrix.one_apply,h,entryBits,Nat.size_one,Nat.size_zero]
  simp [inputBits,e,sum_add_distrib,Nat.mul_add]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPermanentBitThreshold
