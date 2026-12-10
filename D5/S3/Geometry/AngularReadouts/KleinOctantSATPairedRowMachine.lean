/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPairedRowMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPairedRowMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read the three fields of each face on two cursors, preserve both endpoint targets and report one Boolean per row, including repeated endpoints or corners. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedFieldMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedRowMachine
open Complexity StackProgram KleinOctantSATSharedAxisFaces
open KleinOctantSATPairedFieldMachine (field field_run)
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (Registers)
set_option autoImplicit false

private def Labels : ℕ → Type
  | 0 => Unit
  | n+1 => _root_.Sum (Fin 7 ⊕ (Bool × (Fin 4 ⊕ Unit))) (Bool × Labels n)

private def readFields : (n : ℕ) → Bool → Program 2 (Labels n)
  | 0, seen => stop 2 seen
  | n+1,seen => StackControl.choose field (readFields n true) (readFields n seen)

private def fieldsEncoding : (n : ℕ) → Encoding (Labels n)
  | 0 => Encoding.unit
  | n+1 => StackControl.chooseEncoding KleinOctantSATPairedFieldMachine.encoding (fieldsEncoding n)

private def cost (x q : ℕ) := x+4*min x q+6

private theorem reads (xs : List ℕ) (q : ℕ) (tail : Word) (seen : Bool) :
    let p := readFields xs.length seen
    Exec p p.start (KleinOctantSATPairedFieldMachine.state (SAT.writeValues SAT.writeNat xs++tail) q 0)
      ((xs.map (fun x => cost x q)).sum+1)
      (seen || xs.contains q,KleinOctantSATPairedFieldMachine.state tail q 0) := by
  dsimp only
  induction xs generalizing seen with
  | nil => cases seen <;> exact exec_stop 2 _ _
  | cons x xs ih =>
    have one := field_run x q (SAT.writeValues SAT.writeNat xs++tail)
    cases h : decide (x=q) <;> rw [h] at one
    · have run := StackControl.exec_choose field (readFields xs.length true) (readFields xs.length seen) one (ih seen)
      have ne : x≠q := of_decide_eq_false h
      have diff : (q==x)=false := beq_eq_false_iff_ne.mpr ne.symm
      simp only [SAT.writeValues,List.append_assoc,List.map_cons,List.sum_cons,List.contains_cons,diff,Bool.false_or,Nat.add_assoc]
      exact run
    · have eq := of_decide_eq_true h
      have run := StackControl.exec_choose field (readFields xs.length true) (readFields xs.length seen) one (ih true)
      subst x
      simp only [SAT.writeValues,List.append_assoc,List.length_cons,List.map_cons,List.sum_cons,List.contains_cons,
        beq_self_eq_true,Bool.true_or,Bool.or_true,Nat.add_assoc]
      rw [Bool.true_or] at run
      exact run

def values (r : Face ℕ) := [r 0,r 1,r 2]
def bits (r : Face ℕ) := SAT.writeValues SAT.writeNat (values r)
private def rowCost (r : Face ℕ) (q : ℕ) := ((values r).map (fun x => cost x q)).sum+1

private theorem lookup (r : Face ℕ) (q : ℕ) (tail : Word) :
    Exec (readFields 3 false) (readFields 3 false).start (KleinOctantSATPairedFieldMachine.state (bits r++tail) q 0)
      (rowCost r q) (KleinOctantSATPairedRowCheck.hit r q,KleinOctantSATPairedFieldMachine.state tail q 0) := by
  have run := reads (values r) q tail false
  have agree : ((values r).contains q)=KleinOctantSATPairedRowCheck.hit r q := by
    apply Bool.eq_iff_iff.mpr
    simp only [values,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,KleinOctantSATPairedRowCheck.hit,Bool.or_eq_true,decide_eq_true_eq]
    grind
  rw [Bool.false_or,agree] at run
  exact run

private def leftSlot (i : Fin 3) : Fin 8 := ⟨i.val,by omega⟩
private def rightSlot (i : Fin 3) : Fin 8 := ⟨3+i.val,by omega⟩
def state (a b : Word) (x y n z : ℕ) : Registers 7 :=
  ![a,unary x,[],b,unary y,[],unary n,unary z]

private def left := StackFrame.lift leftSlot (readFields 3 false)
private def right := StackFrame.lift rightSlot (readFields 3 false)
private def after (yes : Bool) := StackControl.choose right (stop 7 yes) (stop 7 false)
def row := StackControl.choose left (after true) (after false)
def encoding := StackControl.chooseEncoding (fieldsEncoding 3) (StackControl.chooseEncoding (fieldsEncoding 3) Encoding.unit)

private theorem left_run (r : Face ℕ) (a b : Word) (x y n z : ℕ) :
    Exec left left.start (state (bits r++a) b x y n z) (rowCost r x)
      (KleinOctantSATPairedRowCheck.hit r x,state a b x y n z) := by
  have h := lookup r x a
  obtain ⟨out,run,pull,keep⟩ := StackFrame.exec_lift leftSlot (by decide +revert) _ h (state (bits r++a) b x y n z)
    (by funext i; fin_cases i <;> rfl)
  have eq : out=state a b x y n z := by
    funext i; fin_cases i
    · exact congrFun pull 0
    · exact congrFun pull 1
    · exact congrFun pull 2
    all_goals exact keep _ (by decide +revert)
  rwa [eq] at run

private theorem right_run (r : Face ℕ) (a b : Word) (x y n z : ℕ) :
    Exec right right.start (state a (bits r++b) x y n z) (rowCost r y)
      (KleinOctantSATPairedRowCheck.hit r y,state a b x y n z) := by
  have h := lookup r y b
  obtain ⟨out,run,pull,keep⟩ := StackFrame.exec_lift rightSlot (by decide +revert) _ h (state a (bits r++b) x y n z)
    (by funext i; fin_cases i <;> rfl)
  have eq : out=state a b x y n z := by
    funext i; fin_cases i
    · exact keep _ (by decide +revert)
    · exact keep _ (by decide +revert)
    · exact keep _ (by decide +revert)
    · exact congrFun pull 0
    · exact congrFun pull 1
    · exact congrFun pull 2
    all_goals exact keep _ (by decide +revert)
  rwa [eq] at run

theorem row_run (r : Face ℕ) (a b : Word) (x y n z : ℕ) :
    ∃ t≤12*(bits r).length+3, Exec row row.start (state (bits r++a) (bits r++b) x y n z) t
      (KleinOctantSATPairedRowCheck.both r x y,state a b x y n z) := by
  have hl := left_run r a (bits r++b) x y n z
  have hr := right_run r a b x y n z
  have second (flag : Bool) : Exec (after flag) (after flag).start (state a (bits r++b) x y n z) (rowCost r y+1)
      (flag && KleinOctantSATPairedRowCheck.hit r y,state a b x y n z) := by
    cases hy : KleinOctantSATPairedRowCheck.hit r y <;> rw [hy] at hr
    · rw [Bool.and_false]
      exact StackControl.exec_choose right (stop 7 flag) (stop 7 false) hr (exec_stop 7 false _)
    · rw [Bool.and_true]
      exact StackControl.exec_choose right (stop 7 flag) (stop 7 false) hr (exec_stop 7 flag _)
  have bound (q : ℕ) : rowCost r q≤6*(bits r).length+1 := by
    simp [rowCost,bits,values,cost,SAT.writeValues]; omega
  refine ⟨rowCost r x+(rowCost r y+1),by have := bound x; have := bound y; omega,?_⟩
  cases hx : KleinOctantSATPairedRowCheck.hit r x <;> rw [hx] at hl
  · have h := StackControl.exec_choose left (after true) (after false) hl (second false)
    simp only [KleinOctantSATPairedRowCheck.both,hx,Bool.false_and]
    rw [Bool.false_and] at h
    exact h
  · have h := StackControl.exec_choose left (after true) (after false) hl (second true)
    simp only [KleinOctantSATPairedRowCheck.both,hx,Bool.true_and]
    rw [Bool.true_and] at h
    exact h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedRowMachine
