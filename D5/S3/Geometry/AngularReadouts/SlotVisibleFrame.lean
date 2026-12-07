/- GID: D5/S3/Geometry/AngularReadouts/SlotVisibleFrame
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotVisibleFrame
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three raw gates with two adjacent residue tests make the first visible slot a Boolean payload and force a unique ordered completion. -/
import D5.S3.Geometry.AngularReadouts.SlotCompletion

namespace D5.S3.Geometry.AngularReadouts.SlotVisibleFrame
open SlotCompletion IntervalSlotReader IntervalTape IntervalRayColoring RetainedRayFrames
set_option autoImplicit false

def triple (b : Bool) : List Gate := if b then [21,21,42] else [0,42,21]
def wire (bs : List Bool) := bs.flatMap triple
def profile (bs : List Bool) := (wire bs).map slot

def move (k : ℕ) (w : Window) : Window := ⟨k+w.first,k+w.last,w.color⟩
def guards : ℕ → List Window
  | 0 => []
  | n+1 => ⟨0,2,2⟩ :: ⟨1,3,0⟩ :: (guards n).map (move 3)

def stretch (w : Window) : Window := ⟨3*w.first,3*w.last,w.color⟩
def compile (n : ℕ) (ws : List Window) := guards n ++ ws.map stretch

private theorem three : ∀ b, (triple b).length=3 := by decide

private theorem local_iff : ∀ b (x y z : Gate),
    slot x = slot (code b) → slot y=(2,5) → slot z=(2,5) →
    (([x,y].foldl accumulate 1=7 ∧ [y,z].foldl accumulate 1=1) ↔ [x,y,z]=triple b) := by
  intro b x y z hx hy hz
  have zeroSlot : ∀ x : Gate, slot x=(0,0) ↔ x=0 := by decide
  have twoSlot : ∀ x : Gate, slot x=(2,5) ↔ x=21 ∨ x=42 := by decide
  rcases (twoSlot y).mp hy with rfl|rfl <;> rcases (twoSlot z).mp hz with rfl|rfl
  all_goals cases b
  all_goals first
    | obtain rfl := (zeroSlot _).mp hx; decide
    | rcases (twoSlot _).mp hx with rfl|rfl <;> decide

private theorem shift_slice {α : Type*} (xs ys : List α) (w : Window) :
    slice (xs++ys) (move xs.length w) = slice ys w := by
  simp [slice,move,List.drop_append,List.drop_of_length_le (Nat.le_add_right xs.length w.first),
    show xs.length+w.last-(xs.length+w.first)=w.last-w.first by omega]

private theorem local_steps (x y z : Gate) (tail : List Gate) (n : ℕ) :
    tests (x::y::z::tail) (guards (n+1)) ↔
      ([x,y].foldl accumulate 1=7 ∧ [y,z].foldl accumulate 1=1) ∧ tests tail (guards n) := by
  have shifted (w : Window) : slice (x::y::z::tail) (move 3 w)=slice tail w :=
    shift_slice [x,y,z] tail w
  simp only [tests,guards,List.forall_mem_cons,List.forall_mem_map,shifted]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
  tauto

theorem unique_completion (bs : List Bool) (gs : List Gate) (view : gs.map slot=profile bs) :
    tests gs (guards bs.length) ↔ gs=wire bs := by
  induction bs generalizing gs with
  | nil =>
    have eq : gs=[] := List.map_eq_nil_iff.mp view
    subst gs
    simp [tests,guards,wire]
  | cons b bs ih =>
    have lead : (triple b).map slot=[slot (code b),(2,5),(2,5)] := by cases b <;> decide
    change gs.map slot=(triple b ++ wire bs).map slot at view
    rw [List.map_append,lead] at view
    cases gs with
    | nil => simp at view
    | cons x gs =>
      cases gs with
      | nil => simp at view
      | cons y gs =>
        cases gs with
        | nil => simp at view
        | cons z gs =>
          obtain ⟨hx,hy,hz,ht⟩ := (show slot x=slot (code b) ∧ slot y=(2,5) ∧ slot z=(2,5) ∧ gs.map slot=profile bs by
            simpa only [List.map_cons,List.cons_append,List.nil_append,List.cons.injEq,profile] using view)
          rw [List.length_cons,local_steps,local_iff _ _ _ _ hx hy hz,ih _ ht]
          change ([x,y,z]=triple b ∧ gs=wire bs) ↔ [x,y,z]++gs=triple b++wire bs
          exact ⟨fun ⟨a,b⟩ => a ▸ b ▸ rfl,fun eq => List.append_inj eq (three b).symm⟩

private theorem take_wire (bs : List Bool) (i : ℕ) : (wire bs).take (3*i) = wire (bs.take i) := by
  induction i generalizing bs with
  | zero => simp [wire]
  | succ i ih =>
    cases bs with
    | nil => simp [wire]
    | cons b bs =>
      change (triple b++wire bs).take (3*(i+1)) = triple b++wire (bs.take i)
      rw [List.take_append,three,Nat.mul_succ]
      simp [List.take_of_length_le (l:=triple b) (by rw [three]; omega : (triple b).length≤3*i+3),ih]

private theorem drop_wire (bs : List Bool) (i : ℕ) : (wire bs).drop (3*i) = wire (bs.drop i) := by
  induction i generalizing bs with
  | zero => simp
  | succ i ih =>
    cases bs with
    | nil => simp [wire]
    | cons b bs =>
      change (triple b++wire bs).drop (3*(i+1)) = wire (bs.drop i)
      rw [List.drop_append,three,Nat.mul_succ]
      simp [List.drop_of_length_le (l:=triple b) (by rw [three]; omega : (triple b).length≤3*i+3),ih]

private theorem fold_wire (bs : List Bool) (q : Fin 9) :
    (wire bs).foldl accumulate q=bs.foldl (fun r b => 64*r+if b then 21 else 0) q := by
  have one : ∀ b (q : Fin 9), (triple b).foldl accumulate q=64*q+if b then 21 else 0 := by decide
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih => exact (List.foldl_append (l:=triple b) (l':=wire bs)).trans (by rw [one,ih]; rfl)

theorem full_tests (bs : List Bool) (ws : List Window) (gs : List Gate) (view : gs.map slot=profile bs) :
    tests gs (compile bs.length ws) ↔ gs=wire bs ∧ passes ws bs := by
  change (∀ w ∈ guards bs.length ++ ws.map stretch, _) ↔ _
  rw [List.forall_mem_append,show (∀ w ∈ guards bs.length, (slice gs w).foldl accumulate 1=obs w.color) ↔
    gs=wire bs from unique_completion _ _ view]
  apply and_congr_right
  rintro rfl
  simp only [List.forall_mem_map,slice,stretch,← Nat.mul_sub,drop_wire,take_wire,fold_wire,passes,Pass,residue]

theorem window_count (n : ℕ) (ws : List Window) : (compile n ws).length=2*n+ws.length := by
  have h (k : ℕ) : (guards k).length=2*k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [guards,ih,Nat.mul_succ]
  simp [compile,h]

end D5.S3.Geometry.AngularReadouts.SlotVisibleFrame
