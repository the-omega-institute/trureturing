/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantBinaryTests
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantBinaryTests
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite bit tests for an exact numerator or a masked padded word are equivalent to the numeric restrictions on the whole word, including all unused high bits. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPhysicalCube

namespace D5.S3.Geometry.AngularReadouts.KleinOctantBinaryTests
set_option autoImplicit false

open KleinOctantClauseBits KleinOctantPhysicalCube TernarySupportTransfer
variable {b n : ℕ}
def atBit (k top : ℕ) (s : KleinOctantClauseBits.Mask n) (h : ℕ) (v : Bool) : Prop :=
  (h<k → v=false) ∧ (∀ i : Fin n, h=k+i.val → s i=false → v=false) ∧
    ∀ j, h=k+n+j → v=top.testBit j

theorem numeric (k top : ℕ) (s : KleinOctantClauseBits.Mask n) (v : ℕ) :
    (∀ h, atBit k top s h (v.testBit h)) ↔ ∃ x : Bits n, allows s x ∧ v=padded k top x := by
  rw [←pins_iff]
  constructor
  · intro ok
    exact ⟨fun j => (ok j).1,fun i => (ok _).2.1 i rfl,fun j => (ok _).2.2 j rfl⟩
  · rintro ⟨lo,mid,hi⟩ h
    exact ⟨lo h,fun i e => e ▸ mid i,fun j e => e ▸ hi j⟩

private theorem extend_bits (rule : ℕ → Bool → Prop) {v seed : ℕ} (hv : v<2^b) (hs : seed<2^b)
    (ok : ∀ h, rule h (seed.testBit h)) : (∀ h : Fin b, rule h.val (v.testBit h.val)) ↔ ∀ h, rule h (v.testBit h) := by
  refine ⟨fun bits h => ?_,fun all h => all h.val⟩
  by_cases small : h<b
  · exact bits ⟨h,small⟩
  · have cap := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt small)
    simpa only [Nat.testBit_lt_two_pow (hv.trans_le cap),Nat.testBit_lt_two_pow (hs.trans_le cap)] using ok h

theorem exact_word {v t : ℕ} (hv : v<2^b) (ht : t<2^b) :
    (∀ h : Fin b, v.testBit h.val=t.testBit h.val) ↔ v=t := by
  rw [extend_bits (fun h d => d=t.testBit h) hv ht (fun _ => rfl)]
  exact ⟨Nat.eq_of_testBit_eq,fun eq _ => eq ▸ rfl⟩

private theorem zero_read (n : ℕ) : readWord (fun _ : Fin n => 0)=0 := by
  induction n <;> simp_all [readWord]

theorem masked {v k top : ℕ} (s : KleinOctantClauseBits.Mask n) (hv : v<2^b)
    (hs : 2^k*(2^n*top)<2^b) :
    (∀ h : Fin b, atBit k top s h.val (v.testBit h.val)) ↔
      ∃ x : Bits n, allows s x ∧ v=padded k top x := by
  apply Iff.trans _ (numeric ..)
  apply extend_bits _ hv hs
  apply (numeric ..).2
  exact ⟨fun _ => 0,fun _ _ => rfl,by simp [padded,zero_read]⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantBinaryTests
