/- GID: D5/S3/Geometry/AngularReadouts/FreeSlotPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FreeSlotPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A cubic unrestricted family with independent visible-slot variables has the generic rational permanent as an ordinary projection. -/
import D5.S3.Geometry.AngularReadouts.FreeSlotPolynomial

namespace D5.S3.Geometry.AngularReadouts.FreeSlotPermanent
open IntervalSlotReader SlotWeightFilter SlotRegisterWeights FreeSlotPolynomial IntervalDifferenceCompiler
open IntervalLiteralProjection IntervalTerminalWeight IntervalRecordCount IntervalTape MvPolynomial
set_option autoImplicit false

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}

private noncomputable def frameRows (es : List (Ban n)) (v : Option (Fin n) → R) := rows (List.ofFn (frameAt es v))

omit [Algebra ℚ R] in
private theorem size (es : List (Ban n)) (v : Option (Fin n) → R) :
    (frameRows es v).length=3*(length es+1) := by simp [frameRows,rows_length]

noncomputable def assignment (es : List (Ban n)) (v : Option (Fin n) → R)
    (c : Fin (3*(length es+1)) × Name) : R :=
  substitute (frameRows es v) (c.1.cast (size es v).symm,c.2)

private theorem evaluate_cast {m : ℕ} (fs : List (Slot → R)) (ws : List Window) (h : fs.length=m) :
    aeval (fun c : Fin m × Name => substitute fs (c.1.cast h.symm,c.2)) (unrestricted m ws) =
      ∑ ss ∈ UnrestrictedSlotWindows.histories m ws, term fs ss := by
  subst m
  exact evaluate _ _

theorem specialize (es : List (Ban n)) (v : Option (Fin n) → R) :
    aeval (assignment es v) (unrestricted (3*(length es+1))
      (SlotVisibleFrame.compile (length es+1) (compile es))) =
      padded es (fun i => v (some i)) (v none) := by
  unfold assignment
  rw [evaluate_cast (frameRows es v) _ (size es v)]
  have filter := filter_sum (List.ofFn (frameAt es v)) (compile es)
  simp only [List.length_ofFn] at filter
  rw [frameRows,filter]
  exact Finset.sum_congr rfl fun bs hb => read_weights _ _ _ ((mem_records _ _ _).mp hb).1

omit [Algebra ℚ R] in
theorem assignment_cases (es : List (Ban n)) (v : Option (Fin n) → R) (c) :
    assignment es v c=0 ∨ assignment es v c=1 ∨ ∃ i, assignment es v c=v i := by
  have row (w : List R) (f) (hf : f ∈ rows w) (s : Slot) :
      f s=0 ∨ f s=1 ∨ ∃ x ∈ w, f s=x := by
    induction w with
    | nil => simp [rows] at hf
    | cons x w ih =>
      simp only [rows,List.mem_cons] at hf
      rcases hf with rfl|rfl|rfl|hf
      · unfold first; split_ifs <;> simp
      · unfold companion; split_ifs <;> simp
      · unfold companion; split_ifs <;> simp
      · rcases ih hf with h|h|⟨y,hy,eq⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨y,List.mem_cons_of_mem _ hy,eq⟩)
  let fs := frameRows es v
  let j := c.1.cast (size es v).symm
  change fs.get j (readName c.2)=0 ∨ fs.get j (readName c.2)=1 ∨ ∃ i, fs.get j (readName c.2)=v i
  rcases row _ (fs.get j) (List.get_mem ..) (readName c.2) with h|h|⟨x,hx,eq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hx
    unfold frameAt at eq
    split at eq
    · exact Or.inr (Or.inr ⟨_,eq⟩)
    · exact Or.inr (Or.inl eq)

omit [Algebra ℚ R] in
theorem assignment_off (es : List (Ban n)) (v : Option (Fin n) → R) (c : Fin (3*(length es+1)) × Name)
    (hz : readName c.2≠(0,0)) (ht : readName c.2≠(2,5)) : assignment es v c=0 := by
  have row (ws : List R) (f) (hf : f ∈ rows ws) : f (readName c.2)=0 := by
    induction ws with
    | nil => simp [rows] at hf
    | cons w ws ih =>
      simp only [rows,List.mem_cons] at hf
      rcases hf with rfl|rfl|rfl|hf
      · simp [first,hz,ht]
      · simp [companion,ht]
      · simp [companion,ht]
      · exact ih hf
  apply row (List.ofFn (frameAt es v))
  exact List.get_mem ..

open ThreeLiteralRookClauses ThreeLiteralReverseProjection

def boardBans (k : ℕ) := bans (markedBoard k)
def frames (k : ℕ) := 3*(length (boardBans k)+1)
noncomputable def family (k : ℕ) : MvPolynomial (Fin (frames k) × Name) ℚ :=
  unrestricted (frames k) (SlotVisibleFrame.compile (length (boardBans k)+1) (compile (boardBans k)))

theorem permanent {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    aeval (assignment (boardBans k) (IntervalRookPermanent.projectVariable A)) (family k)=A.permanent :=
  (specialize _ _).trans (IntervalRookPermanent.projection A)

/-- Every source variable is sent to a rational constant or a single matrix entry. -/
theorem ordinary {k : ℕ} (A : Matrix (Fin k) (Fin k) R) (c) :
    (∃ q : ℚ, assignment (boardBans k) (IntervalRookPermanent.projectVariable A) c=algebraMap ℚ R q) ∨
    ∃ i j, assignment (boardBans k) (IntervalRookPermanent.projectVariable A) c=A i j := by
  rcases assignment_cases (boardBans k) (IntervalRookPermanent.projectVariable A) c with h|h|⟨i,h⟩
  · exact Or.inl ⟨0,by simpa using h⟩
  · exact Or.inl ⟨1,by simpa using h⟩
  rw [h]
  cases i with
  | none => exact Or.inl ⟨_,rfl⟩
  | some i =>
    simp only [IntervalRookPermanent.projectVariable,weights]
    cases finSumFinEquiv.symm i with
    | inr _ => exact Or.inl ⟨1,by simp⟩
    | inl x =>
      simp only [Sum.elim_inl,substitution]
      cases finSumFinEquiv.symm x with
      | inr _ => exact Or.inl ⟨-1,by simp⟩
      | inl e => exact Or.inr ⟨_,_,rfl⟩

theorem variable_count (k : ℕ) : Fintype.card (Fin (frames k) × Name)=36*frames k := by
  simp only [Fintype.card_prod,Fintype.card_fin,names,Nat.mul_comm]

end D5.S3.Geometry.AngularReadouts.FreeSlotPermanent
