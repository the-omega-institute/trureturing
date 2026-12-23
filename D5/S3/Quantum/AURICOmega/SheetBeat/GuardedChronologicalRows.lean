/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/GuardedChronologicalRows
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/GuardedChronologicalRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identity cuts give row concatenation and the exact guard trace. -/

import D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryTransport

/-! Chronological row concatenation at an identity frame and the explicit guard history. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows

open Klein64NineMatrixSquare (gateProduct)
open LabelledQubit.NativeFrameLaw (beatPerm productPerm)
open RationalLabTransfer (Mat chronologicalProduct
  chronologicalRows chronologicalRows_append)

private theorem product_append (p s : List (Fin 64)) :
    chronologicalProduct (p ++ s) = chronologicalProduct s * chronologicalProduct p := by
  simp [chronologicalProduct, gateProduct, List.prod_append]

private theorem perm_append (p s : List (Fin 64)) :
    productPerm (p ++ s) = (productPerm p).trans (productPerm s) := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    change (beatPerm g).trans (productPerm (p ++ s)) =
      ((beatPerm g).trans (productPerm p)).trans (productPerm s)
    rw [ih]
    rfl

/-- An identity frame at a chronological cut makes all following pulled-back rows
agree with the same native suffix started at identity. -/
theorem chronologicalRows_append_of_identity (p s : List (Fin 64))
    (hp : productPerm p = Equiv.refl (Fin 3)) :
    chronologicalRows (p ++ s) = chronologicalRows p ++ chronologicalRows s := by
  induction s using List.reverseRecOn with
  | nil => simp [chronologicalRows]
  | append_singleton s g ih =>
    rw [← List.append_assoc, chronologicalRows_append, chronologicalRows_append, ih,
      perm_append, hp]
    simp [List.append_assoc]

private abbrev A : List (Fin 64) := [0, 10]
private abbrev F : List (Fin 64) := [1, 26]
private def repeatWord {α : Type} (w : List α) (n : ℕ) : List α :=
  (List.replicate n w).flatten

private theorem repeatWord_succ {α : Type} (w : List α) (n : ℕ) :
    repeatWord w (n + 1) = w ++ repeatWord w n := by
  simp [repeatWord, List.replicate_succ]

private def Closed (w : List (Fin 64)) : Prop :=
  chronologicalProduct w = (1 : Mat) ∧ productPerm w = Equiv.refl (Fin 3)

private theorem closed_append {p s : List (Fin 64)} (hp : Closed p) (hs : Closed s) :
    Closed (p ++ s) := by
  exact ⟨by rw [product_append, hp.1, hs.1, mul_one],
    by rw [perm_append, hp.2, hs.2]; rfl⟩

private theorem closed_repeat {w : List (Fin 64)} (hw : Closed w) (n : ℕ) :
    Closed (repeatWord w n) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => rw [repeatWord_succ]; exact closed_append hw ih

private theorem perm_zero : beatPerm 0 = Equiv.swap (1 : Fin 3) 2 := by
  ext r
  fin_cases r <;> decide +kernel

private theorem perm_ten : beatPerm 10 = Equiv.swap (1 : Fin 3) 2 := by
  ext r
  fin_cases r <;> decide +kernel

private theorem perm_one : beatPerm 1 = Equiv.swap (0 : Fin 3) 1 := by
  ext r
  fin_cases r <;> decide +kernel

private theorem perm_twenty_six : beatPerm 26 = Equiv.swap (0 : Fin 3) 1 := by
  ext r
  fin_cases r <;> decide +kernel

private theorem closed_A : Closed A := by
  refine ⟨by decide +kernel, ?_⟩
  change (beatPerm 0).trans ((beatPerm 10).trans (Equiv.refl _)) = _
  rw [perm_zero, perm_ten]
  ext r
  fin_cases r <;> decide +kernel

private theorem closed_F : Closed F := by
  refine ⟨by decide +kernel, ?_⟩
  change (beatPerm 1).trans ((beatPerm 26).trans (Equiv.refl _)) = _
  rw [perm_one, perm_twenty_six]
  ext r
  fin_cases r <;> decide +kernel

private theorem rows_A : chronologicalRows A = [0, 0] := by
  change chronologicalRows ([0] ++ [10]) = _
  rw [chronologicalRows_append]
  change [(beatPerm 0).symm 0] ++ [(beatPerm 0).symm ((beatPerm 10).symm 0)] = _
  rw [perm_zero, perm_ten]
  decide +kernel

private theorem rows_F : chronologicalRows F = [1, 0] := by
  change chronologicalRows ([1] ++ [26]) = _
  rw [chronologicalRows_append]
  change [(beatPerm 1).symm 0] ++ [(beatPerm 1).symm ((beatPerm 26).symm 0)] = _
  rw [perm_one, perm_twenty_six]
  decide +kernel

private theorem rows_repeat (w : List (Fin 64)) (hw : Closed w) (n : ℕ) :
    chronologicalRows (repeatWord w n) = repeatWord (chronologicalRows w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatWord_succ, chronologicalRows_append_of_identity _ _ hw.2, ih, repeatWord_succ]

private def W : List (Fin 64) :=
  repeatWord A 33 ++ (repeatWord F 32 ++ repeatWord A 3)

private theorem closed_W : Closed W :=
  closed_append (closed_repeat closed_A 33)
    (closed_append (closed_repeat closed_F 32) (closed_repeat closed_A 3))

private theorem rows_W :
    chronologicalRows W = repeatWord ([0, 0] : List (Fin 3)) 33 ++
      (repeatWord [1, 0] 32 ++ repeatWord [0, 0] 3) := by
  unfold W
  rw [chronologicalRows_append_of_identity _ _ (closed_repeat closed_A 33).2,
    chronologicalRows_append_of_identity _ _ (closed_repeat closed_F 32).2,
    rows_repeat _ closed_A, rows_repeat _ closed_F, rows_repeat _ closed_A, rows_A, rows_F]

/-- Chronological address history used by each guarded comparison cut. -/
def guardWord (g : ℕ) : List (Fin 64) :=
  repeatWord W g ++ repeatWord A 3

/-- Pulled-back row history supplied by the guard word. -/
def guardRows (g : ℕ) : List (Fin 3) :=
  repeatWord (repeatWord [0, 0] 33 ++ (repeatWord [1, 0] 32 ++ repeatWord [0, 0] 3)) g ++
    repeatWord [0, 0] 3

/-- The actual guard history has identity products at both ends and contributes the
specified row trace after any identity prefix. -/
theorem guard_history (p : List (Fin 64)) (g : ℕ)
    (hMatrix : chronologicalProduct p = (1 : Mat))
    (hFrame : productPerm p = Equiv.refl (Fin 3)) :
    chronologicalProduct (p ++ guardWord g) = (1 : Mat) ∧
      productPerm (p ++ guardWord g) = Equiv.refl (Fin 3) ∧
      (guardWord g).length = 136 * g + 6 ∧
      chronologicalRows (p ++ guardWord g) = chronologicalRows p ++ guardRows g := by
  unfold guardWord guardRows
  have hGuard := closed_append (closed_repeat closed_W g) (closed_repeat closed_A 3)
  have hEnd := closed_append ⟨hMatrix, hFrame⟩ hGuard
  refine ⟨hEnd.1, hEnd.2, ?_, ?_⟩
  · simp [repeatWord, W, List.length_flatten, List.sum_replicate, Nat.mul_comm]
  · rw [chronologicalRows_append_of_identity _ _ hFrame,
      chronologicalRows_append_of_identity _ _ (closed_repeat closed_W g).2,
      rows_repeat _ closed_W, rows_repeat _ closed_A, rows_W, rows_A]

end D5.S3.Quantum.AURICOmega.SheetBeat.GuardedChronologicalRows
