/- GID: D5/S3/Quantum/Algebra/AffineWalsh/PackedWordXor
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/PackedWordXor
   mirror-E: none(waiver:packed-affine-xor)
   anchors: []
   utility: none
   digest: Coordinate addition coincides with XOR on the packed twelve-bit affine code. -/

import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineCharts

namespace D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor

open FiniteAffine FiniteAffineCharts

/-- Add the two coordinate triples separately. This is XOR on the packed code. -/
def wordXor (f g : Affine) : Affine := ⟨addCell f.scale g.scale, addCell f.shift g.shift⟩

private def pack (n high low : Nat) : Nat := low + 2 ^ n * high

private theorem pack_testBit {n low : Nat} (high : Nat) (h : low < 2 ^ n) (i : Nat) :
    (pack n high low).testBit i = if i < n then low.testBit i else high.testBit (i - n) := by
  simpa only [pack, Nat.add_comm low (2 ^ n * high)] using
    Nat.testBit_two_pow_mul_add high h i

private theorem pack_xor {n low low' : Nat} (high high' : Nat)
    (h : low < 2 ^ n) (h' : low' < 2 ^ n) :
    pack n high low ^^^ pack n high' low' = pack n (high ^^^ high') (low ^^^ low') := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, pack_testBit high h, pack_testBit high' h',
    pack_testBit _ (Nat.xor_lt_two_pow h h')]
  by_cases hi : i < n <;> simp [hi]

private theorem unit_digit (a : Fin 4) : fieldMul 1 a = a := by
  revert a
  decide +kernel

private theorem cellCode_add (x y : Cell) : (cellCode (addCell x y)).val =
    (cellCode x).val ^^^ (cellCode y).val := by
  have translateCode : affineCode (⟨(1, 1, 1), y⟩ : Affine) =
      ⟨1344 + (cellWord y).toNat, by have := (cellWord y).isLt; omega⟩ := by
    apply Fin.ext
    change (cellCode y).val + 64 * 21 = 1344 + (cellCode y).val
    omega
  have h := xor_chart_as_affine (cellWord y ^^^ 42) (cellWord x)
  simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, ← translateCode,
    affineCode.symm_apply_apply, cellWord.symm_apply_apply] at h
  have eq := congrArg BitVec.toNat h
  rw [BitVec.toNat_xor] at eq
  change (cellCode (eval (⟨(1, 1, 1), y⟩ : Affine) x)).val =
    (cellCode x).val ^^^ (cellCode y).val at eq
  rcases x with ⟨a, b, c⟩
  simpa only [eval, mulCell, unit_digit] using eq

theorem affineCode_wordXor (f g : Affine) :
    (affineCode (wordXor f g)).val = (affineCode f).val ^^^ (affineCode g).val := by
  change pack 6 (cellCode (addCell f.scale g.scale)).val
      (cellCode (addCell f.shift g.shift)).val =
    pack 6 (cellCode f.scale).val (cellCode f.shift).val ^^^
      pack 6 (cellCode g.scale).val (cellCode g.shift).val
  rw [pack_xor (n := 6) _ _ (cellCode f.shift).isLt (cellCode g.shift).isLt]
  simp only [cellCode_add]

end D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor
