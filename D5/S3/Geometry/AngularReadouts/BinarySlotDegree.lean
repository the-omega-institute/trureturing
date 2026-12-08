/- GID: D5/S3/Geometry/AngularReadouts/BinarySlotDegree
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BinarySlotDegree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit native unary ray of coordinate length m+5 gives a rational single-slot weight of degree two to the m despite an m-step squaring program. -/
import D5.S3.Geometry.AngularReadouts.PackedSlotQueries
import Mathlib.Analysis.SpecificLimits.Normed

namespace D5.S3.Geometry.AngularReadouts.BinarySlotDegree
open BlueprintRayAddress CanonicalRayTerminal QuotientRayWalk IntervalBlueprintSlots IntervalSlotReader
open PackedRayFrames Polynomial Filter
set_option autoImplicit false

def ray (m : ℕ) : Ray := (6*2^m+1,1,1)
def bits (p : Ray) := p.1.size+p.2.1.size+p.2.2.size

theorem input_bits (m : ℕ) : bits (ray m)=m+5 := by
  have pos : 0<2^m := pow_pos (by decide) _
  have hi : (6*2^m+1).size ≤ m+3 := by
    apply Nat.size_le.mpr
    rw [pow_add]; norm_num; omega
  have lo : m+2 < (6*2^m+1).size := by
    apply Nat.lt_size.mpr
    rw [pow_add]; norm_num; omega
  simp only [bits,ray,Nat.size_one]
  omega

def frames (m : ℕ) : List Block := List.replicate (2^m) (1,1,1)

theorem native (m : ℕ) :
    walk (3*2^m) (ray m)=some (word (frames m),(1,1,1)) := by
  have pos : positive (ray m) := by simp [positive,ray]
  have h := ones_walk _ pos
  have n : ones (ray m)=3*2^m := by simp [ones,ray]; omega
  have r : remainder (ray m)=(1,1,1) := by simp [remainder,ray]; omega
  have ds (k : ℕ) : word (List.replicate k (1,1,1))=List.replicate (3*k) 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      change 1::1::1::word (List.replicate k (1,1,1))=_
      rw [ih,show 3*(k+1)=3*k+3 by omega]
      simp [List.replicate_succ]
  simpa only [n,r,frames,ds] using h

private noncomputable def row (s : Slot) : ℚ[X] := if s=(2,5) then X else 1

noncomputable def weight (m : ℕ) : ℚ[X] :=
  SlotWeightFilter.term (List.replicate (2^m) row) ((gates 1 (frames m)).map slot)

theorem monomial (m : ℕ) : weight m=X^(2^m) := by
  have g := compressed_exact 1 [.uniform 1 (2^m)]
  have gateId : (frameRead 1 (1,1,1)).1=21 := by decide
  have gs : List.replicate (2^m) 21=gates 1 (frames m) := by
    simpa [PackedRayFrames.expand,compressedGates,Piece.blocks,frames,gateId] using g
  have poly := PackedSlotQueries.weight_exact (R := ℚ[X]) [(row,21,2^m)]
  rw [weight,← gs]
  simpa [PackedSlotQueries.runProduct,PackedRayFrames.expand,row,show slot 21=(2,5) by decide] using poly.symm

theorem degree (m : ℕ) : (weight m).natDegree=2^m := by rw [monomial,natDegree_X_pow]

theorem squaring (m : ℕ) : weight 0=X ∧ weight (m+1)=weight m*weight m := by
  simp only [monomial,pow_zero,pow_one,pow_succ _ m,mul_two,pow_add,and_self]

private theorem beyond (a d : ℕ) : ∃ m : ℕ, 5≤m ∧ a*m^d<2^m := by
  have small := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (by norm_num : (1:ℝ)<2)).def
    (show 0 < 1/((a:ℝ)+1) by positivity)
  obtain ⟨m,le,hm⟩ := ((eventually_ge_atTop (5:ℕ)).and small).exists
  refine ⟨m,le,?_⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (show (0:ℝ)≤m by positivity) d),
    abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) m)] at hm
  have rhs : ((m:ℝ)^d)*((a:ℝ)+1) ≤ (2:ℝ)^m := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<a+1)).mp
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using hm
  have pos : 0<(m:ℝ)^d := pow_pos (by exact_mod_cast (by omega : 0<m)) _
  exact_mod_cast (by nlinarith : (a:ℝ)*(m:ℝ)^d<(2:ℝ)^m)

/-- No fixed monomial envelope in the total number of coordinate bits. -/
theorem exceeds_polynomial (C d : ℕ) : ∃ m, C*(bits (ray m))^d < (weight m).natDegree := by
  obtain ⟨m,le,large⟩ := beyond (C*2^d) d
  refine ⟨m,?_⟩
  rw [input_bits,degree]
  have base : m+5 ≤ 2*m := by omega
  have bound := Nat.mul_le_mul_left C (Nat.pow_le_pow_left base d)
  rw [mul_pow,← mul_assoc] at bound
  exact bound.trans_lt large

end D5.S3.Geometry.AngularReadouts.BinarySlotDegree
