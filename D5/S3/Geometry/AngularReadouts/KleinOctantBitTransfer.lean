/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantBitTransfer
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantBitTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A deterministic transfer over ternary column carries computes the independent bit weights of all grid assignments, grouped by their exact zero coordinates. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSupportPeriod
import D5.S3.Geometry.AngularReadouts.TernarySupportTransfer

namespace D5.S3.Geometry.AngularReadouts.KleinOctantBitTransfer
set_option autoImplicit false

open KleinOctantThirdsLink
abbrev Digit := TernarySupportTransfer.Digit
abbrev Column := TernarySupportTransfer.Column (Fin 107)
abbrev Carry := TernarySupportTransfer.Carry (Fin 83)
abbrev Mask := KleinOctantSupportPeriod.Mask
abbrev State := Carry × Mask

abbrev total := TernarySupportTransfer.total rows
abbrev next := TernarySupportTransfer.next rows
abbrev parity := TernarySupportTransfer.parity rows
abbrev readWord {b : ℕ} := @TernarySupportTransfer.readWord b
theorem unique_word (b k : ℕ) (hk : k<2^b) : ∃! s : Fin b → Digit, readWord s=k :=
  TernarySupportTransfer.unique_word b k hk
abbrev rowsMatch {b : ℕ} := @TernarySupportTransfer.rowsMatch _ _ rows b
abbrev remaining {b : ℕ} := @TernarySupportTransfer.remaining (Fin 107) b
variable {R : Type*} [CommSemiring R]
abbrev wires {b : ℕ} := @TernarySupportTransfer.wires _ _ _ _ _ rows R _ b

open scoped Classical in
theorem expansion {b : ℕ} (d : Fin b → Digit) (W : Fin b → Column → R)
    (endWeight : Mask → R) (u : State) :
    wires d W endWeight u = ∑ s : Fin b → Column, if rowsMatch d s u.1 then
      (∏ i, W i (s i))*endWeight (remaining u.2 s) else 0 :=
  TernarySupportTransfer.expansion rows d W endWeight u

abbrev bitWeight {b : ℕ} := @TernarySupportTransfer.bitWeight (Fin 107) _ R _ b

end D5.S3.Geometry.AngularReadouts.KleinOctantBitTransfer
