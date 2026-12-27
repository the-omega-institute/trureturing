import D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords

/-! The step `w ↦ w + S w` on words of length one, shared by the registrations that use such words
as a concrete instance. -/

set_option autoImplicit false

namespace Reg.Support.GaloisSubspaces.WordsOfLengthOne

open _root_.D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords (shift)

/-- On words of length one the step is the identity. -/
theorem step_one {R : Type*} [CommRing R] (w : Fin 1 → R) : w + shift R 1 w = w := by
  funext i
  change w i + (if h : (i : ℕ) + 1 < 1 then w ⟨i + 1, h⟩ else 0) = w i
  rw [dite_eq_right (by omega), add_zero]

end Reg.Support.GaloisSubspaces.WordsOfLengthOne
