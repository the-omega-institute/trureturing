/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseDiagonalModels
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseDiagonalModels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Encode the active models of a diagonal marked board by three independent choices per row. Every other model selects an off-diagonal square. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseRookCurve

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseDiagonalModels
open ThreeLiteralRookClauses
open KleinOctantSATTwoClauseRookCurve (BoardModel)
set_option autoImplicit false
variable {k : ℕ}

/-- Row states 0, 1 and 2 mean empty, marked and occupied on the diagonal. -/
def bits (s : Fin k → Fin 3) (x : Fin (Area k+k)) : Bool :=
  Sum.elim (fun c => let (i,j) := finProdFinEquiv.symm c
    decide (i=j ∧ s i=2)) (fun i => decide (s i=1)) (finSumFinEquiv.symm x)

@[simp] theorem grid (s : Fin k → Fin 3) (i j : Fin k) :
    bits s (old (cell i j))=decide (i=j ∧ s i=2) := by
  simp only [bits,old,cell,Equiv.symm_apply_apply,Sum.elim_inl]

@[simp] theorem mark (s : Fin k → Fin 3) (i : Fin k) : bits s (marker i)=decide (s i=1) := by
  simp only [bits,marker,Equiv.symm_apply_apply,Sum.elim_inr]

def model (s : Fin k → Fin 3) : BoardModel k := ⟨bits s,by
  rw [DiagonalSlotRooks.board_ok,marked_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j l
    simp only [Function.comp_apply,grid,decide_eq_true_eq]
    rintro ⟨rfl,_⟩ ⟨rfl,_⟩; rfl
  · intro j i l
    simp only [Function.comp_apply,grid,decide_eq_true_eq]
    rintro ⟨rfl,_⟩ ⟨rfl,_⟩; rfl
  · intro i j
    simp only [grid,decide_eq_true_eq,mark,decide_eq_false_iff_not]
    rintro ⟨_,h⟩
    rw [h]; decide⟩

def readRow (a : BoardModel k) (i : Fin k) : Fin 3 :=
  if a.val (old (cell i i)) then 2 else if a.val (marker i) then 1 else 0

theorem read_model (s : Fin k → Fin 3) : readRow (model s)=s := by
  funext i
  simp only [readRow,model,grid,mark,true_and,decide_eq_true_eq]
  generalize s i=v
  fin_cases v <;> decide

theorem recover (a : BoardModel k) (h : ∀ i j, i≠j → a.val (old (cell i j))=false) : model (readRow a)=a := by
  apply Subtype.ext
  funext x
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective x
  cases u with
  | inl u =>
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective u
    change bits (readRow a) (old (cell i j))=a.val (old (cell i j))
    rw [grid]
    by_cases eq : i=j
    · subst j; cases hd : a.val (old (cell i i)) <;> cases hm : a.val (marker i) <;> simp [readRow,hd,hm]
    · simp [eq,h i j eq]
  | inr i =>
    change bits (readRow a) (marker i)=a.val (marker i)
    rw [mark]
    have ok := ((marked_iff _).mp ((DiagonalSlotRooks.board_ok k a.val).mp a.property)).2 i i
    cases hd : a.val (old (cell i i)) <;> cases hm : a.val (marker i) <;> simp_all [readRow]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseDiagonalModels
