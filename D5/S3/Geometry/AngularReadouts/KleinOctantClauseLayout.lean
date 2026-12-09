/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantClauseLayout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantClauseLayout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The masks for the root, the green coordinate, and edge 34 fit the common fixed-width numerator layout. Their fixed prefixes implement the clause arithmetic by powers of two. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantBinaryTests
import D5.S3.Geometry.AngularReadouts.KleinOctantClauseReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantClauseLayout
set_option autoImplicit false

open KleinOctantClauseBits KleinOctantPhysicalCube KleinOctantBinaryTests KleinOctantClauseReduction
open KleinOctantClauseFiber TernarySupportTransfer
variable {m n : ℕ}

def height (m n : ℕ) := n+2*m+5
def width (m n : ℕ) := n+(2*m+7)
def shift (i : Fin (m+1)) := 2*i.val
def greenTop (i : Fin (m+1)) := 32*4^(m-i.val)
def rootTop (m : ℕ) := 32*4^m+1

theorem power : 2^height m n=scale m n := by
  simp [height,scale,pow_add,pow_mul]; ring

theorem capacity : 3*scale m n<2^width m n := by
  rw [show width m n=height m n+2 by dsimp [width,height]; omega,pow_add,power]
  have h : 0<scale m n := by unfold scale; positivity
  omega

theorem shift_eq (i : Fin (m+1)) : 2^shift i=4^i.val := by simp [shift,pow_mul]
theorem base (i : Fin (m+1)) : 2^shift i*(2^n*greenTop i)=scale m n := by
  rw [shift_eq]; unfold scale greenTop
  have ei : i.val+(m-i.val)=m := by omega
  have e : 4^i.val*4^(m-i.val)=4^m := by rw [←pow_add,ei]
  linear_combination 32*2^n*e

theorem blue_lt (i : Fin (m+1)) (s : KleinOctantClauseBits.Mask n) (pos : Bool) :
    threshold (4^i.val) s pos<scale m n := by
  have a : 4^i.val≤4^m := pow_le_pow_right₀ (by decide) (by omega)
  have p := bound (ones s)
  have z : 0<4^m*2^n := by positivity
  have small := Nat.mul_le_mul a p.le
  change 4^i.val*full s≤4^m*2^n at small
  cases pos <;> simp only [threshold,Bool.false_eq_true,ite_false,ite_true,scale,Nat.mul_assoc] <;> omega

theorem root_range {v : ℕ} (hv : v<2^width m n) :
    (∀ h : Fin (width m n), atBit 0 (rootTop m) (fun _ : Fin n => true) h.val (v.testBit h.val)) ↔
    ∃ x : Bits n, v=scale m n+2^n+readWord x := by
  have pref : 2^0*(2^n*rootTop m)=scale m n+2^n := by simp [rootTop,scale]; ring
  have fit : 2^n≤scale m n := by unfold scale; exact Nat.le_mul_of_pos_left _ (by positivity)
  rw [masked _ hv (pref ▸ (show scale m n+2^n<2^width m n by have := @capacity m n; omega))]
  simp [padded,rootTop,scale,allows,Nat.mul_add,Nat.mul_comm]

theorem green_range (i : Fin (m+1)) (s : KleinOctantClauseBits.Mask n) {v : ℕ} (hv : v<2^width m n) :
    (∀ h : Fin (width m n), atBit (shift i) (greenTop i) s h.val (v.testBit h.val)) ↔
    ∃ x : Bits n, allows s x ∧ v=scale m n+4^i.val*readWord x := by
  have fit : scale m n<2^width m n := by have := @capacity m n; omega
  rw [masked _ hv (by rw [base]; exact fit)]
  simp only [padded,Nat.mul_add]; rw [base,shift_eq]

theorem slack_range (i : Fin (m+1)) (s : KleinOctantClauseBits.Mask n) {v : ℕ} (hv : v<2^width m n) :
    (∀ h : Fin (width m n), atBit (shift i) 1 s h.val (v.testBit h.val)) ↔
    ∃ x : Bits n, allows s x ∧ v=4^i.val*(2^n+readWord x) := by
  have fit : 2^shift i*(2^n*1)<2^width m n := by
    have pos : 1≤greenTop i := by change 0<32*4^(m-i.val); positivity
    have h := Nat.mul_le_mul_left (2^shift i) (Nat.mul_le_mul_left (2^n) pos)
    rw [base] at h
    have := @capacity m n; omega
  rw [masked _ hv fit]; simp only [padded,shift_eq,mul_one]


end D5.S3.Geometry.AngularReadouts.KleinOctantClauseLayout
