/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPhysicalCube
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPhysicalCube
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A padded clause word with specified free digits is exactly a set of independent binary pins on its numerator. A bounded comparison at a power of two tests one additional bit. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantClauseBits

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPhysicalCube
set_option autoImplicit false

open KleinOctantClauseBits TernarySupportTransfer
variable {n : ℕ}

private theorem word_digit (x : Bits n) (i : Fin n) :
    (readWord x).testBit i.val = decide ((x i).val = 1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((x 0).val + 2*readWord (fun j => x j.succ)).testBit 0 = _
      rw [Nat.testBit_zero]
      have := (x 0).isLt
      change decide (((x 0).val+2*readWord (fun j => x j.succ))%2=1) = decide ((x 0).val=1)
      rw [show ((x 0).val+2*readWord (fun j => x j.succ))%2=(x 0).val by omega]
    · change ((x 0).val + 2*readWord (fun j => x j.succ)).testBit (j.val+1) = _
      rw [Nat.testBit_add_one]
      have := (x 0).isLt
      rw [show ((x 0).val + 2*readWord (fun j => x j.succ))/2=readWord (fun j => x j.succ) by omega]
      exact ih (fun j => x j.succ) j

/-- The fixed suffix has k zeros. The n middle bits have the allowed positions s.
All higher bits equal a fixed prefix. -/
def pins (k top : ℕ) (s : KleinOctantClauseBits.Mask n) (v : ℕ) : Prop :=
  (∀ j, j<k → v.testBit j=false) ∧
  (∀ j : Fin n, s j=false → v.testBit (k+j.val)=false) ∧
  ∀ j, v.testBit (k+n+j)=top.testBit j

def padded (k top : ℕ) (x : Bits n) := 2^k*(2^n*top+readWord x)

private theorem below (k top : ℕ) (x : Bits n) {j : ℕ} (h : j<k) :
    (padded k top x).testBit j=false := by
  simp [padded,Nat.testBit_two_pow_mul,Nat.not_le_of_lt h]

private theorem middle (k top : ℕ) (x : Bits n) (i : Fin n) :
    (padded k top x).testBit (k+i.val)=decide ((x i).val=1) := by
  simp only [padded,Nat.testBit_two_pow_mul,Nat.le_add_right,decide_true,Bool.true_and,Nat.add_sub_cancel_left]
  rw [Nat.testBit_two_pow_mul_add top (bound x)]
  simp [i.isLt,word_digit]

private theorem above (k top : ℕ) (x : Bits n) (j : ℕ) :
    (padded k top x).testBit (k+n+j)=top.testBit j := by
  rw [Nat.add_assoc]
  simp only [padded,Nat.testBit_two_pow_mul,Nat.le_add_right,decide_true,Bool.true_and,Nat.add_sub_cancel_left]
  rw [Nat.testBit_two_pow_mul_add top (bound x)]
  simp

theorem pins_iff (k top : ℕ) (s : KleinOctantClauseBits.Mask n) (v : ℕ) :
    pins k top s v ↔ ∃ x : Bits n, allows s x ∧ v=padded k top x := by
  constructor
  · rintro ⟨lo,mid,hi⟩
    let x (i : Fin n) : Digit := if v.testBit (k+i.val) then 1 else 0
    refine ⟨x,fun i e => ?_,Nat.eq_of_testBit_eq fun j => ?_⟩
    · simp [x,mid i e]
    · by_cases l : j<k
      · rw [lo j l,below k top x l]
      by_cases h : j-k<n
      · let i : Fin n := ⟨j-k,h⟩
        have idx : j=k+i.val := by dsimp [i]; omega
        rw [idx,middle]
        cases e : v.testBit (k+i.val) <;> simp [x,e]
      · have idx : j=k+n+(j-(k+n)) := by omega
        rw [idx,above,hi]
  · rintro ⟨x,h,rfl⟩
    refine ⟨fun _ => below k top x,fun i e => ?_,above k top x⟩
    rw [middle,h i e]; decide

/-- On the interval used for the red numerator, its threshold test is one bit. -/
theorem threshold_bit (h v : ℕ) (bound : v<2^(h+1)) :
    v.testBit h=decide (2^h≤v) := by
  by_cases e : 2^h≤v
  · simpa [e] using Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt e bound
  · simpa [e] using Nat.testBit_lt_two_pow (Nat.lt_of_not_ge e)


end D5.S3.Geometry.AngularReadouts.KleinOctantPhysicalCube
