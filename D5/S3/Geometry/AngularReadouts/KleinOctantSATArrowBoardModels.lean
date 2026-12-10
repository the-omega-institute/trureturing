/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATArrowBoardModels
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATArrowBoardModels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Encode precisely the marked-board models supported on the first row and diagonal. After fixing the first rook column, validity of the remaining three row states is independent across rows. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseDiagonalModels

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBoardModels
open ThreeLiteralRookClauses
open KleinOctantSATTwoClauseRookCurve (BoardModel)
set_option autoImplicit false
variable {d : ℕ}
abbrev I (d : ℕ) := Fin (d+1)
abbrev Config (d : ℕ) := Option (I d) × (I d → Fin 3)

def allow (p : Option (I d)) (i : I d) (z : Fin 3) : Prop :=
  if i=0 then if p.isSome then z=0 else z≠2 else p=some i → z≠2
abbrev Good (x : Config d) := ∀ i, allow x.1 i (x.2 i)
abbrev Code (d : ℕ) := {x : Config d // Good x}

def occupied (x : Config d) (i j : I d) : Prop :=
  if i=0 then x.1=some j else i=j ∧ x.2 i=2
instance (x : Config d) (i j : I d) : Decidable (occupied x i j) := by unfold occupied; infer_instance

def bits (x : Config d) (a : Fin (Area (d+1)+(d+1))) : Bool :=
  Sum.elim (fun c => let (i,j) := finProdFinEquiv.symm c; decide (occupied x i j))
    (fun i => decide (x.2 i=1)) (finSumFinEquiv.symm a)

@[simp] theorem grid (x : Config d) (i j : I d) : bits x (old (cell i j))=decide (occupied x i j) := by
  simp only [bits,old,cell,Equiv.symm_apply_apply,Sum.elim_inl]
@[simp] theorem mark (x : Config d) (i : I d) : bits x (marker i)=decide (x.2 i=1) := by
  simp [bits,marker]

def model (u : Code d) : BoardModel (d+1) := ⟨bits u.val,by
  have h := u.property
  rw [DiagonalSlotRooks.board_ok,marked_iff]
  simp only [Rooks,Function.comp_apply,grid,mark,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · constructor
    · intro i j k
      by_cases e : i=0 <;> simp [occupied,e] <;> grind
    · intro j i k
      have a := h i; have b := h k
      simp only [allow] at a b
      by_cases e : i=0 <;> by_cases ek : k=0 <;> simp only [occupied,e,ek,ite_true,ite_false] at * <;> grind
  · intro i j
    have a := h i
    by_cases e : i=0
    · simp only [occupied,e,ite_true] at *
      intro hp
      simp [allow,hp] at a
      grind
    · simp [occupied,e]; grind⟩

abbrev Supported (a : BoardModel (d+1)) := ∀ i j : I d, i≠0 → i≠j → a.val (old (cell i j))=false

private noncomputable def root (a : BoardModel (d+1)) : Option (I d) :=
  if h : ∃ j, a.val (old (cell 0 j))=true then some h.choose else none

private theorem root_iff (a : BoardModel (d+1)) (j : I d) : root a=some j ↔ a.val (old (cell 0 j))=true := by
  classical
  have ok := (marked_iff a.val).mp ((DiagonalSlotRooks.board_ok _ _).mp a.property)
  unfold root
  split
  · rename_i h
    simp only [Option.some.injEq]
    exact ⟨fun eq => eq ▸ h.choose_spec,fun yes => ok.1.1 0 _ _ h.choose_spec yes⟩
  · rename_i h
    simp [show a.val (old (cell 0 j))=false by cases e : a.val (old (cell 0 j)) <;> grind]

def state (a : BoardModel (d+1)) (i : I d) : Fin 3 :=
  if i≠0 ∧ a.val (old (cell i i)) then 2 else if a.val (marker i) then 1 else 0

noncomputable def read (a : BoardModel (d+1)) : Code d :=
  ⟨(root a,state a),by
    have ok := (marked_iff a.val).mp ((DiagonalSlotRooks.board_ok _ _).mp a.property)
    intro i
    by_cases e : i=0
    · subst i
      cases hp : root a with
      | none => simp [allow,state]; split <;> decide
      | some j => simp [allow,state,ok.2 0 j ((root_iff a j).mp hp)]
    · simp [allow,e]
      intro hp
      have first := (root_iff a i).mp hp
      have no : a.val (old (cell i i))=false := by
        cases en : a.val (old (cell i i)) with
        | false => rfl
        | true => exact False.elim (e (ok.1.2 i _ _ en first))
      simp [state,no]; split <;> decide⟩

theorem read_model (u : Code d) : read (model u)=u := by
  apply Subtype.ext
  apply Prod.ext
  · change root (model u)=u.val.1
    cases hp : u.val.1 with
    | none =>
      cases h : root (model u) with
      | none => rfl
      | some j =>
        have z := (root_iff _ j).mp h
        simp [model,occupied,hp] at z
    | some j => apply (root_iff _ j).mpr; simp [model,occupied,hp]
  · funext i
    change state (model u) i=u.val.2 i
    have good := u.property i
    by_cases e : i=0
    · subst i
      have ne : u.val.2 0≠2 := by
        cases hp : u.val.1 <;> simp [allow,hp] at good <;> grind
      simp [state,model]
      generalize hz : u.val.2 0=z at *
      fin_cases z <;> simp_all
    · simp [state,model,occupied,e]
      generalize u.val.2 i=z
      fin_cases z <;> decide

theorem recover (a : BoardModel (d+1)) (ha : Supported a) : model (read a)=a := by
  apply Subtype.ext
  funext s
  have ok := (marked_iff a.val).mp ((DiagonalSlotRooks.board_ok _ _).mp a.property)
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective s
  cases u with
  | inl c =>
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective c
    change bits _ (old (cell i j))=a.val (old (cell i j))
    by_cases e : i=0
    · subst i; simp [read,occupied,root_iff]
    · by_cases eq : i=j
      · subst j
        simp [read,occupied,e,state]
        cases a.val (old (cell i i)) <;> cases a.val (marker i) <;> decide
      · simp [read,occupied,e,eq,ha i j e eq]
  | inr i =>
    change bits _ (marker i)=a.val (marker i)
    simp only [mark,read,state]
    split
    · rename_i h; simp [ok.2 i i h.2]
    · cases a.val (marker i) <;> decide

end D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBoardModels
