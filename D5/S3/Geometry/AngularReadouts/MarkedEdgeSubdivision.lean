/- GID: D5/S3/Geometry/AngularReadouts/MarkedEdgeSubdivision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/MarkedEdgeSubdivision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Subdividing each weighted marked edge into a private vertex preserves the permanent of the original matrix with all marked contributions added. -/
import D5.S3.Geometry.AngularReadouts.BinaryMatchingExtension
import D5.S3.Geometry.AngularReadouts.MatchingBlockComposition

namespace D5.S3.Geometry.AngularReadouts.MarkedEdgeSubdivision
open BinaryMatchingExtension
set_option autoImplicit false
variable {α E R : Type*} [DecidableEq α] {k : ℕ}

/-- The old rows and columns are on the right. Each left vertex has a unit loop
    and subdivides the specified marked edge, including a marked self-loop. -/
def table (z u : E) (B : Matrix α α E) (r c : Fin k → α) (w : Fin k → E) :
    Matrix (Fin k ⊕ α) (Fin k ⊕ α) E
  | .inl a,.inl b => if a = b then u else z
  | .inl a,.inr j => if j = c a then u else z
  | .inr i,.inl b => if i = r b then w b else z
  | .inr i,.inr j => B i j

private def expose (k : ℕ) (α : Type*) : Option (Fin k ⊕ α) ≃ (Fin (k+1) ⊕ α) where
  toFun
    | none => .inl 0
    | some (.inl a) => .inl a.succ
    | some (.inr i) => .inr i
  invFun
    | .inl a => Fin.cases none (fun i => some (.inl i)) a
    | .inr i => some (.inr i)
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by
    rintro (a | i)
    · induction a using Fin.cases <;> rfl
    · rfl

variable [CommSemiring R]

private theorem peel (B : Matrix α α R) (r c : Fin (k+1) → α) (w : Fin (k+1) → R) :
    ((table 0 1 B r c w).submatrix (expose k α) (expose k α)) =
    extend (table 0 1 B (r ∘ Fin.succ) (c ∘ Fin.succ) (w ∘ Fin.succ)) (.inr (r 0)) (w 0)
      (fun j => if j = .inr (c 0) then 1 else 0) := by
  ext i j
  rcases i with _ | (i | i) <;> rcases j with _ | (j | j) <;>
    simp [expose,Matrix.submatrix,extend,table,Ne.symm (Fin.succ_ne_zero _)]

theorem permanent_table [Fintype α] (B : Matrix α α R) (r c : Fin k → α) (w : Fin k → R) :
    (table 0 1 B r c w).permanent =
      (Matrix.of fun i j => B i j + ∑ a, if i = r a ∧ j = c a then w a else 0).permanent := by
  induction k generalizing B with
  | zero =>
    let e : α ≃ Fin 0 ⊕ α := (Equiv.emptySum (Fin 0) α).symm
    have eq := MatchingBlockComposition.relabel e (table 0 1 B r c w)
    simpa [e,Equiv.emptySum,Matrix.submatrix,table] using eq.symm
  | succ k ih =>
    let rt := r ∘ Fin.succ
    let ct := c ∘ Fin.succ
    let wt := w ∘ Fin.succ
    let A := Matrix.of fun i j => B i j + if i = r 0 ∧ j = c 0 then w 0 else 0
    rw [← MatchingBlockComposition.relabel (expose k α) (table 0 1 B r c w),peel,permanent_extend]
    have eq : (Matrix.of fun i j => table 0 1 B rt ct wt i j +
        if i = .inr (r 0) then w 0 * (if j = .inr (c 0) then 1 else 0) else 0) =
        table 0 1 A rt ct wt := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [table,A]
      split_ifs <;> simp_all
    rw [eq,ih A rt ct wt]
    congr 1
    ext i j
    simp [Fin.sum_univ_succ,A,rt,ct,wt,add_assoc]

end D5.S3.Geometry.AngularReadouts.MarkedEdgeSubdivision
