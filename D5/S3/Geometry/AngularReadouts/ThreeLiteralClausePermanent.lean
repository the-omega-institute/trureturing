/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralClausePermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralClausePermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The seven-node Ben-Dor–Halevi clause has permanent signature twelve exactly at equal nonempty port masks. -/
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.Perm.Fin

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralClausePermanent
open Finset Equiv
set_option autoImplicit false

/-- Adjacency matrix in Appendix A of Ben-Dor and Halevi (ISTCS 1993).
Rows are sources; columns are destinations. -/
def matrix : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1,0,0,0,2,0,0; 0,1,0,3,0,0,0; 0,0,0,-1,-1,1,1;
     0,0,-1,2,-1,1,1; 0,0,-1,-1,1,1,1; 0,0,1,1,1,2,-1; 0,0,1,1,1,0,1]

abbrev Mask := Fin 8

/-- Ports 1,2,3 enter columns 1,2,3 and depart from rows 5,4,3
in the paper's one-based numbering. -/
def inputCol : Fin 3 → Fin 7 := ![0,1,2]
def outputRow : Fin 3 → Fin 7 := ![4,3,2]

def remaining (port : Fin 3 → Fin 7) (m : Mask) : List (Fin 7) :=
  (List.finRange 7).filter fun i => !(List.finRange 3).any
    (fun b => m.val.testBit b.val && decide (port b = i))

def minor {r c : List (Fin 7)} (h : r.length = c.length) : Matrix (Fin r.length) (Fin r.length) ℤ :=
  matrix.submatrix r.get (fun i => c.get (i.cast h))

/-- External inputs occupy columns, and external outputs occupy rows. Unequal
numbers of remaining rows and columns allow no internal perfect matching. -/
def signature (ins outs : Mask) : ℤ :=
  let r := remaining outputRow outs
  let c := remaining inputCol ins
  if h : r.length = c.length then (minor h).permanent else 0

private def expand : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | 1, A => A 0 0
  | n+2, A => ∑ i : Fin (n+2), if A i 0 = 0 then 0 else
      A i 0 * expand (n+1) (A.submatrix i.succAbove Fin.succ)

private theorem permanent_expand (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    A.permanent = expand n A := by
  match n with
  | 0 => exact Matrix.permanent_isEmpty
  | 1 => exact Matrix.permanent_unique _
  | n+2 =>
    rw [Matrix.permanent,← Equiv.sum_comp Perm.decomposeFin'.symm,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.prod_univ_succ,Perm.decomposeFin'_symm,Perm.decomposeFin'Symm_zero,
      Perm.decomposeFin'Symm_succ,← Finset.mul_sum]
    by_cases h : A i 0 = 0
    · simp [h]
    · rw [ite_eq_right h]
      apply congrArg (A i 0 * ·)
      simpa only [Matrix.permanent,Matrix.submatrix_apply,Fin.prod_univ_succ] using
        permanent_expand (n+1) (A.submatrix i.succAbove Fin.succ)

private def evaluate (ins outs : Mask) := let r := remaining outputRow outs
  let c := remaining inputCol ins
  if h : r.length = c.length then expand r.length (minor h) else 0

private theorem evaluate_correct (ins outs : Mask) : signature ins outs = evaluate ins outs := by
  simp only [signature,evaluate]
  split <;> first | apply permanent_expand | rfl

private theorem table : ∀ ins outs : Mask, evaluate ins outs = if ins = outs ∧ ins ≠ 0 then 12 else 0 := by
  decide +kernel

theorem clause_signature (ins outs : Mask) :
    signature ins outs = if ins = outs ∧ ins ≠ 0 then 12 else 0 :=
  (evaluate_correct ins outs).trans (table ins outs)

end D5.S3.Geometry.AngularReadouts.ThreeLiteralClausePermanent
