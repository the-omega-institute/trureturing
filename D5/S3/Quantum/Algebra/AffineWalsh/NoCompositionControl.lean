/- GID: D5/S3/Quantum/Algebra/AffineWalsh/NoCompositionControl
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/NoCompositionControl
   mirror-E: none(waiver:fixed-affine-boolean-terms)
   anchors: []
   utility: none
   digest: XOR and halfword exchange preserve the four-corner sum and cannot realize NAND or selection. -/

import D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality

namespace D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl

open FiniteAffine PackedWordXor HalfwordControl AxisTermLocality

universe u
variable {Var : Type u}

/-- Terms built only from variables, fixed word constants, XOR and halfword exchange. -/
inductive Term (Var : Type u) where
  | «variable» (name : Var)
  | constant (word : Affine)
  | xor (left right : Term Var)
  | swap (body : Term Var)

def Term.word : Term Var → WordTerm Var
  | .variable name => .variable name
  | .constant value => .constant value
  | .xor left right => .xor left.word right.word
  | .swap body => .swap body.word

private theorem xor_exchange (a b c d : Affine) :
    wordXor (wordXor a b) (wordXor c d) = wordXor (wordXor a c) (wordXor b d) := by
  apply affineCode.injective
  apply Fin.ext
  simp only [affineCode_wordXor]
  ac_rfl

private theorem swap_xor (a b : Affine) : swap (wordXor a b) = wordXor (swap a) (swap b) := rfl

/-- Every term preserves an XOR parallelogram between four input assignments. -/
theorem Term.eval_rectangle (t : Term Var) (a b c d : Var → Affine)
    (corner : ∀ i, wordXor (a i) (d i) = wordXor (b i) (c i)) :
    wordXor (t.word.eval a) (t.word.eval d) = wordXor (t.word.eval b) (t.word.eval c) := by
  induction t with
  | «variable» i => exact corner i
  | constant _ => rfl
  | xor left right hl hr =>
      simp only [Term.word, WordTerm.eval]
      rw [xor_exchange (left.word.eval a) (right.word.eval a)
        (left.word.eval d) (right.word.eval d)]
      rw [xor_exchange (left.word.eval b) (right.word.eval b)
        (left.word.eval c) (right.word.eval c), hl, hr]
  | swap _ ih =>
      simp only [Term.word, WordTerm.eval, ← swap_xor, ih]

private abbrev input (x y i : Bool) : Affine := logicWord (if i then y else x)

/-- NAND is excluded even when every fixed affine word is an available literal. -/
theorem nand_unrepresentable (t : Term Bool) :
    ¬ ∀ x y : Bool, t.word.eval (input x y) = logicWord (!(x && y)) := by
  intro h
  have corner (i : Bool) :
      wordXor (input false false i) (input true true i) =
        wordXor (input false true i) (input true false i) := by
    cases i <;> decide +kernel
  have conflict := t.eval_rectangle (input false false) (input false true)
    (input true false) (input true true) corner
  rw [h false false, h true true, h false true, h true false] at conflict
  exact (by decide +kernel :
    wordXor (logicWord true) (logicWord false) ≠ wordXor (logicWord true) (logicWord true))
    conflict

/-- Full word selection would also compute NAND by substituting three fixed subterms. -/
theorem select_unrepresentable (t : Term (Fin 3)) :
    ¬ ∀ (c : Bool) (a b : Affine),
      t.word.eval (fun i => ![logicWord c, a, b] i) = if c then b else a := by
  intro h
  let branch (x y : Bool) : Fin 3 → Affine :=
    fun i => ![logicWord x, logicWord true, wordXor (logicWord true) (logicWord y)] i
  have corner (i : Fin 3) :
      wordXor (branch false false i) (branch true true i) =
        wordXor (branch false true i) (branch true false i) := by
    fin_cases i <;> decide +kernel
  have conflict := t.eval_rectangle (branch false false) (branch false true)
    (branch true false) (branch true true) corner
  have h00 : t.word.eval (branch false false) = logicWord true := h _ _ _
  have h01 : t.word.eval (branch false true) = logicWord true := h _ _ _
  have h10 : t.word.eval (branch true false) = logicWord true :=
    (h _ _ _).trans (by decide +kernel)
  have h11 : t.word.eval (branch true true) = logicWord false :=
    (h _ _ _).trans (by decide +kernel)
  rw [h00, h01, h10, h11] at conflict
  exact (by decide +kernel :
    wordXor (logicWord true) (logicWord false) ≠ wordXor (logicWord true) (logicWord true))
    conflict

end D5.S3.Quantum.Algebra.AffineWalsh.NoCompositionControl
