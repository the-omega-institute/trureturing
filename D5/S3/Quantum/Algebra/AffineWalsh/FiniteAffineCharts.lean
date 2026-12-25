/- GID: D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffineCharts
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/FiniteAffineCharts
   mirror-E: none(waiver:exact-finite-affine-action)
   anchors: []
   utility: none
   digest: Six-bit XOR focus charts are actual translations of the encoded affine monoid. -/

import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
import Init.Data.BitVec.Lemmas

namespace D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineCharts

open FiniteAffine

def cellWord : Cell ≃ BitVec 6 :=
  cellCode.trans
    { toFun := BitVec.ofFin (w := 6)
      invFun := BitVec.toFin
      left_inv := BitVec.toFin_ofFin (w := 6)
      right_inv := BitVec.ofFin_toFin (w := 6) }

private theorem wordCode_append (a b c : Fin 4) :
    cellWord (a, b, c) =
      ((BitVec.ofFin (w := 2) c ++ BitVec.ofFin (w := 2) b) ++ BitVec.ofFin (w := 2) a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.toNat_ofFin]
  change a.val + 4 * (b.val + 4 * c.val) = ((c.val <<< 2) ||| b.val) <<< 2 ||| a.val
  rw [← Nat.shiftLeft_add_eq_or_of_lt a.isLt, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt]
  simp [Nat.shiftLeft_eq]
  omega

private theorem digit_translation : ∀ x z : Fin 4,
    BitVec.ofFin (w := 2) (fieldAdd (fieldMul 1 x) z) = BitVec.ofFin x ^^^ BitVec.ofFin z := by
  decide +kernel

private theorem translation_word (x z : Cell) :
    cellWord (eval ⟨(1, 1, 1), z⟩ x) = cellWord x ^^^ cellWord z := by
  rcases x with ⟨a, b, c⟩
  rcases z with ⟨i, j, k⟩
  change cellWord (fieldAdd (fieldMul 1 a) i, fieldAdd (fieldMul 1 b) j,
    fieldAdd (fieldMul 1 c) k) = _
  simp only [wordCode_append, digit_translation]
  rw [BitVec.xor_append, BitVec.xor_append]

/-- The focus-centering six-bit chart is the specified member of the affine monoid. -/
theorem xor_chart_as_affine (s w : BitVec 6) :
    let code : Fin 4096 := ⟨1344 + (s ^^^ 42).toNat, by
      have h := (s ^^^ 42).isLt
      omega⟩
    cellWord (eval (affineCode.symm code) (cellWord.symm w)) = w ^^^ (s ^^^ 42) := by
  intro code
  let z := cellWord.symm (s ^^^ 42)
  have hc : affineCode ⟨(1, 1, 1), z⟩ = code := by
    apply Fin.ext
    change (cellCode z).val + 64 * (cellCode (1, 1, 1)).val = _
    have hz : (cellCode z).val = (s ^^^ 42).toNat := by
      change (cellCode (cellCode.symm (s ^^^ 42).toFin)).val = _
      rw [cellCode.apply_symm_apply]
      rfl
    rw [hz]
    change (s ^^^ 42).toNat + 64 * 21 = 1344 + (s ^^^ 42).toNat
    omega
  rw [← hc, affineCode.symm_apply_apply, translation_word, cellWord.apply_symm_apply,
    show cellWord z = (s ^^^ 42) from cellWord.apply_symm_apply _]

end D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineCharts
