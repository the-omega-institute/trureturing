/- GID: D5/S3/Quantum/Algebra/AffineWalsh/HalfwordControl
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/HalfwordControl
   mirror-E: none(waiver:finite-affine-control)
   anchors: []
   utility: none
   digest: Halfword exchange produces controls for whole-word selection and closed NAND. -/

import D5.S3.Quantum.Algebra.AffineWalsh.PackedWordXor

namespace D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl

open FiniteAffine PackedWordXor

/-- Swap the two six-bit halves, without permuting the three axes. -/
def swap (f : Affine) : Affine := ⟨f.shift, f.scale⟩

/-- Boolean codes are the ordinary words with lower half zero or 21. -/
def logicWord (b : Bool) : Affine :=
  if b then constant (1, 1, 1) else constant (0, 0, 0)

def select (c a b : Affine) : Affine := wordXor a (comp (swap c) (wordXor a b))

def nand (x y : Affine) : Affine := wordXor (logicWord true) (comp (swap x) y)

private theorem xor_zero (a : Affine) : wordXor a (logicWord false) = a := by
  apply affineCode.injective
  apply Fin.ext
  rw [affineCode_wordXor]
  change (affineCode a).val ^^^ 0 = (affineCode a).val
  exact Nat.xor_zero _

private theorem xor_cancel (a b : Affine) : wordXor a (wordXor a b) = b := by
  apply affineCode.injective
  apply Fin.ext
  rw [affineCode_wordXor, affineCode_wordXor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem zero_comp (a : Affine) : comp (logicWord false) a = logicWord false :=
  (left_zero_iff (logicWord false)).mpr ⟨(0, 0, 0), rfl⟩ a

/-- The same expression chooses either entire branch word and can immediately be evaluated. -/
theorem select_logicWord (c : Bool) (a b : Affine) :
    let branch := if c then b else a
    select (logicWord c) a b = branch ∧
      ∀ x, eval (select (logicWord c) a b) x = eval branch x := by
  have selected : select (logicWord c) a b = if c then b else a := by
    cases c
    · change wordXor a (comp (logicWord false) (wordXor a b)) = a
      rw [zero_comp, xor_zero]
    · change wordXor a (1 * wordXor a b) = b
      rw [one_mul, xor_cancel]
  exact ⟨selected, fun x => congrArg (fun f => eval f x) selected⟩

/-- NAND returns an ordinary word in the same two-code domain. -/
theorem nand_logicWord (x y : Bool) :
    nand (logicWord x) (logicWord y) = logicWord (!(x && y)) := by
  cases x
  · change wordXor (logicWord true) (comp (logicWord false) (logicWord y)) = logicWord true
    rw [zero_comp, xor_zero]
  · change wordXor (logicWord true) (1 * logicWord y) = logicWord (!y)
    rw [one_mul]
    cases y
    · exact xor_zero _
    · apply affineCode.injective
      apply Fin.ext
      rw [affineCode_wordXor, Nat.xor_self]
      rfl

example (f : Affine) : swap (swap f) = f := by cases f; rfl

example : (affineCode (swap (logicWord false))).val = 0 ∧
    (affineCode (swap (logicWord true))).val = 1344 := by
  decide +kernel

example :
    let a := affineCode.symm 42
    let b := affineCode.symm 2730
    let x := cellCode.symm 42
    cellCode (eval (select (logicWord false) a b) x) = 42 ∧
      cellCode (eval (select (logicWord true) a b) x) = 21 := by
  decide +kernel

example : (affineCode (select (affineCode.symm 1) (logicWord false) (logicWord true))).val = 1 := by
  decide +kernel

example :
    let a := affineCode.symm 42
    let b := affineCode.symm 2730
    affineCode (wordXor a (comp (logicWord true) (wordXor a b))) = 63 ∧
      affineCode (wordXor (logicWord false)
        (comp (wordXor (logicWord false) (logicWord true)) (swap (logicWord false)))) = 21 := by
  decide +kernel

end D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl
