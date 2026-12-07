/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralRookAssignments
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralRookAssignments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Satisfying assignments of the two explicit rook formulas correspond to partial injections with Boolean choices precisely on the unoccupied rows. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralRookClauses
import D5.S3.Geometry.AngularReadouts.RookCancellation

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralRookAssignments
open ThreeLiteralWireContraction ThreeLiteralRookClauses RookCancellation
set_option autoImplicit false
variable {n : ℕ}

def gridBits (f : Partial n) (x : Fin (Area n)) : Bool :=
  let (i,j) := finProdFinEquiv.symm x
  decide (f.val i = some j)

@[simp] theorem grid_cell (f : Partial n) (i j : Fin n) :
    gridBits f (cell i j) = decide (f.val i = some j) := by simp [gridBits,cell]

private theorem legal (f : Partial n) : Rooks (gridBits f) := by
  constructor
  · simp only [grid_cell,decide_eq_true_eq]
    intro i j k hj hk
    exact Option.some.inj (hj.symm.trans hk)
  · simpa only [grid_cell,decide_eq_true_eq] using
      (fun (j i k : Fin n) => f.property i k j)

private noncomputable def chooseCol (a : Assignment (Area n)) (i : Fin n) : Option (Fin n) :=
  if h : ∃ j, a (cell i j) = true then some h.choose else none

private theorem choose_iff {a : Assignment (Area n)} (h : Rooks a) (i j : Fin n) :
    chooseCol a i = some j ↔ a (cell i j) = true := by
  unfold chooseCol
  split <;> rename_i he
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact he.choose_spec
    · exact h.1 i _ j he.choose_spec
  · simpa using (fun hj => he ⟨j,hj⟩ : a (cell i j) ≠ true)

private noncomputable def decode (a : Assignment (Area n)) (h : Rooks a) : Partial n :=
  ⟨chooseCol a,fun i k j hi hk => h.2 j i k ((choose_iff h i j).mp hi) ((choose_iff h k j).mp hk)⟩

private theorem decode_bits (a : Assignment (Area n)) (h : Rooks a) : gridBits (decode a h) = a := by
  funext x
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective x
  change gridBits (decode a h) (cell i j) = _
  rw [grid_cell]
  change decide (chooseCol a i = some j) = _
  simp [(choose_iff h i j),cell]

private theorem grid_injective : Function.Injective (gridBits (n := n)) := by
  intro f g e
  apply Subtype.ext
  funext i
  have eq (j : Fin n) : f.val i = some j ↔ g.val i = some j := by
    have h := congrFun e (cell i j)
    simpa using h
  cases hf : f.val i with
  | none =>
    cases hg : g.val i with
    | none => rfl
    | some j => simp [hf] at eq; exact False.elim (eq j hg)
  | some j => exact ((eq j).mp hf).symm

noncomputable def boardEquiv : Partial n ≃ {a : Assignment (Area n) // (toCNF (board n)).eval a = true} where
  toFun f := ⟨gridBits f,(board_iff _).mpr (legal f)⟩
  invFun a := decode a.val ((board_iff _).mp a.property)
  left_inv _ :=  grid_injective (decode_bits _ _)
  right_inv _ := Subtype.ext (decode_bits _ _)

def freeBits (f : Partial n) (b : Missing f → Bool) (i : Fin n) : Bool :=
  if h : f.val i = none then b ⟨i,h⟩ else false

def extended (f : Partial n) (b : Missing f → Bool) (x : Fin (Area n+n)) :=
  Sum.elim (gridBits f) (freeBits f b) (finSumFinEquiv.symm x)

@[simp] theorem ext_old (f : Partial n) (b : Missing f → Bool) (x : Fin (Area n)) :
    extended f b (old x) = gridBits f x := by simp only [extended,old,Equiv.symm_apply_apply,Sum.elim_inl]
@[simp] theorem ext_marker (f : Partial n) (b : Missing f → Bool) (i : Fin n) :
    extended f b (marker i) = freeBits f b i := by simp only [extended,marker,Equiv.symm_apply_apply,Sum.elim_inr]

private theorem marked_ok (f : Partial n) (b : Missing f → Bool) :
    (toCNF (markedBoard n)).eval (extended f b) = true := by
  rw [marked_iff]
  constructor
  · simpa [Function.comp_def] using legal f
  · intro i j
    simp only [ext_old,grid_cell,decide_eq_true_eq,ext_marker]
    intro eq
    simp [freeBits,eq]

private theorem recover {a : Assignment (Area n+n)} (h : (toCNF (markedBoard n)).eval a = true) :
    ∃ (f : Partial n) (b : Missing f → Bool), extended f b = a := by
  obtain ⟨hr,hc⟩ := (marked_iff a).mp h
  let f := decode (a ∘ old) hr
  have hg : gridBits f = a ∘ old := decode_bits _ _
  refine ⟨f,fun i => a (marker i.val),?_⟩
  funext x
  obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective x
  cases v with
  | inl v => exact (ext_old ..).trans (congrFun hg v)
  | inr i =>
    rw [show finSumFinEquiv (.inr i) = marker i from rfl,ext_marker]
    unfold freeBits
    split
    · rfl
    · rename_i hn
      obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp hn
      exact (hc i j ((choose_iff hr i j).mp hj)).symm

noncomputable def markedEquiv : ((f : Partial n) × (Missing f → Bool)) ≃
    {a : Assignment (Area n+n) // (toCNF (markedBoard n)).eval a = true} :=
  Equiv.ofBijective (fun p => ⟨extended p.1 p.2,marked_ok _ _⟩) (by
    constructor
    · rintro ⟨f,b⟩ ⟨g,c⟩ h
      have he : extended f b = extended g c := congrArg Subtype.val h
      have eq : f = g := grid_injective (by funext x; simpa using congrFun he (old x))
      subst g
      have eb : b = c := by
        funext i
        simpa [freeBits,i.property] using congrFun he (marker i.val)
      cases eb
      rfl
    · intro a
      obtain ⟨f,b,e⟩ := recover a.property
      exact ⟨⟨f,b⟩,Subtype.ext e⟩)

end D5.S3.Geometry.AngularReadouts.ThreeLiteralRookAssignments
