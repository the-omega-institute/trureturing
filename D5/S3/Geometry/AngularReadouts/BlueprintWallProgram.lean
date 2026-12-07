/- GID: D5/S3/Geometry/AngularReadouts/BlueprintWallProgram
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BlueprintWallProgram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed-length word over the original four blueprint letters translates all three offset readers by six exactly when four shared bits are true. -/
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.BlueprintWallProgram
set_option autoImplicit false

abbrev State := Fin 9 × Fin 3
abbrev Word := List (Fin 4)

/-- A corner changes the offset before emitting its digit. The centre emits three. -/
def step (s : State) (k : Fin 4) : State :=
  if k = 0 then (4*s.1+3, s.2)
  else
    let c : Fin 3 := s.2 + ⟨(k.val-1)%3, Nat.mod_lt _ (by decide)⟩
    (4*s.1 + ⟨c.val, by omega⟩, c)

def run (w : Word) (s : State) : State := w.foldl step s

structure Shift where
  digit : Fin 3 → Fin 9
  offset : Fin 3

def applyShift (a : Shift) (s : State) : State := (s.1 + a.digit s.2, s.2 + a.offset)

def chain (a b : Shift) : Shift :=
  ⟨fun c => a.digit c + b.digit (c+a.offset), a.offset+b.offset⟩

def Represents (w : Word) (a : Shift) : Prop := ∀ s, run w s = applyShift a s

theorem append_shifts {w v : Word} {a b : Shift}
    (hw : Represents w a) (hv : Represents v b) : Represents (w++v) (chain a b) := by
  intro s
  change (w++v).foldl step s = _
  rw [List.foldl_append]
  change run v (run w s) = _
  rw [hw,hv]
  simp [applyShift, chain, add_assoc]

/-- Each pair carries words for the forward and reverse action. -/
def comm {α : Type} (mul : α → α → α) (a b : α × α) : α × α :=
  (mul (mul (mul a.1 b.1) a.2) b.2, mul (mul (mul b.1 a.1) b.2) a.2)

def words (rot active : Bool) : Word × Word :=
  if !active then ([0,0,0,0,0,0], [0,0,0,0,0,0])
  else if rot then ([0,0,0,0,0,2], [0,1,3,1,2,3])
  else ([0,0,0,0,0,1], [0,0,0,1,0,1])

def shifts (rot active : Bool) : Shift × Shift :=
  if !active then (⟨fun _ => 0,0⟩,⟨fun _ => 0,0⟩)
  else if rot then (⟨![7,8,6],1⟩,⟨![3,2,1],2⟩)
  else (⟨![6,7,8],0⟩,⟨![3,2,1],0⟩)

def Paired (w : Word × Word) (a : Shift × Shift) : Prop :=
  Represents w.1 a.1 ∧ Represents w.2 a.2

private theorem base_ok : ∀ r x, Paired (words r x) (shifts r x) := by
  unfold Paired Represents
  decide

private theorem comm_ok {u v : Word × Word} {a b : Shift × Shift}
    (hu : Paired u a) (hv : Paired v b) :
    Paired (comm (·++·) u v) (comm chain a b) :=
  ⟨append_shifts (append_shifts (append_shifts hu.1 hv.1) hu.2) hv.2,
   append_shifts (append_shifts (append_shifts hv.1 hu.1) hv.2) hu.2⟩

def four {α : Type} (mul : α → α → α) (base : Bool → Bool → α × α)
    (x y z w : Bool) : α :=
  (comm mul (comm mul (comm mul (base true x) (base false y))
     (base true z)) (base true w)).1

/-- At each address the 132-letter program selects a literal blueprint digit from
    one Boolean input. Repetition of that input uses the same Boolean value. -/
def tape := four (α := Word) (·++·) words

private theorem four_table : ∀ x y z w (c : Fin 3),
    (four chain shifts x y z w).digit c = (if x && y && z && w then 6 else 0) ∧
    (four chain shifts x y z w).offset = 0 := by decide

theorem tape_correct (x y z w : Bool) (s : State) :
    run (tape x y z w) s = (s.1 + (if x && y && z && w then 6 else 0), s.2) := by
  have h := (comm_ok (comm_ok (comm_ok (base_ok true x) (base_ok false y))
    (base_ok true z)) (base_ok true w)).1 s
  change run (tape x y z w) s = applyShift (four chain shifts x y z w) s at h
  rw [h]
  simp [applyShift, (four_table x y z w s.2).1, (four_table x y z w s.2).2]

theorem tape_length : ∀ x y z w, (tape x y z w).length = 132 := by
  intro x y z w
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

end D5.S3.Geometry.AngularReadouts.BlueprintWallProgram
