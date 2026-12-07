/- GID: D5/S3/Geometry/AngularReadouts/IntervalSlotReader
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalSlotReader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The second unordered-slot reader certifies the entire binary alphabet with one flag; the first supplies the bits, and prefix residues answer all interval tests. -/
import D5.S3.Geometry.AngularReadouts.IntervalTape

namespace D5.S3.Geometry.AngularReadouts.IntervalSlotReader
open IntervalTape IntervalRayColoring RetainedRayFrames
set_option autoImplicit false

abbrev Gate := Fin 64
abbrev Slot := ℕ × ℕ

def slot (g : Gate) : Slot :=
  let a := g.val/8
  let b := g.val%8
  (min a b,max a b)

def rotateDigit (i : ℕ) := if i=3 then 3 else (i+1)%3

def rotate (g : Gate) : Gate :=
  let d := g.val
  ⟨(16*rotateDigit (d/16)+4*rotateDigit (d/4%4)+rotateDigit (d%4))%64, Nat.mod_lt _ (by decide)⟩

def signal (s : Slot) : Bool := decide (s=(2,5))
def code (b : Bool) : Gate := if b then 21 else 0

theorem guard_table : ∀ g : Gate, signal (slot (rotate g))=true ↔ g=0 ∨ g=21 := by decide

theorem decode_gate : ∀ g : Gate, signal (slot (rotate g))=true ↔ code (signal (slot g))=g := by decide

theorem payload_code : ∀ b, signal (slot (code b))=b := by decide

def payload (gs : List Gate) := gs.map (fun g => signal (slot g))
def guard (gs : List Gate) := gs.all (fun g => signal (slot (rotate g)))

theorem guard_iff (gs : List Gate) : guard gs=true ↔ (payload gs).map code=gs := by
  induction gs with
  | nil => simp [guard,payload]
  | cons g gs ih =>
    change (signal (slot (rotate g)) && guard gs)=true ↔
      code (signal (slot g)) :: (payload gs).map code = g::gs
    rw [Bool.and_eq_true,decode_gate,ih,List.cons.injEq]

theorem payload_map (bs : List Bool) : payload (bs.map code)=bs := by simp [payload,List.map_map,Function.comp_def,payload_code]

theorem guard_map (bs : List Bool) : guard (bs.map code)=true := (guard_iff _).mpr (by rw [payload_map])

/-- All prefixes start their arithmetic address at sentinel one. -/
def modNine (g : Gate) : Fin 9 := ⟨g.val%9, Nat.mod_lt _ (by decide)⟩
def accumulate (q : Fin 9) (g : Gate) : Fin 9 := 64*q+modNine g
def prefixValue (gs : List Gate) (k : ℕ) := (gs.take k).foldl accumulate 1

private theorem fold_add (q : Fin 9) (gs : List Gate) :
    gs.foldl accumulate q = q + (gs.map modNine).sum := by
  induction gs generalizing q with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons,ih]
    simp only [accumulate,List.map_cons,List.sum_cons,add_assoc]
    rw [show (64:Fin 9)=1 by decide,one_mul]

/-- Works for all 64 ordered gates, including two equal endpoints. -/
theorem endpoint_difference (gs : List Gate) (i j : ℕ) (h : i≤j) :
    ((gs.drop i).take (j-i)).foldl accumulate 1 = 1+prefixValue gs j-prefixValue gs i := by
  have split : gs.take i ++ (gs.drop i).take (j-i) = gs.take j := by
    simpa [List.take_take,Nat.min_eq_left h,Nat.min_eq_right h,List.drop_take] using
      List.take_append_drop i (gs.take j)
  simp only [prefixValue,← split,fold_add,List.map_append,List.sum_append]
  abel

private theorem fold_code (bs : List Bool) (q : Fin 9) :
    (bs.map code).foldl accumulate q = bs.foldl (fun r b => 64*r+(if b then 21 else 0)) q := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [code,accumulate,ih,modNine]

def endpointPass (gs : List Gate) (w : Window) :=
  1+prefixValue gs w.last-prefixValue gs w.first = obs w.color

theorem pass_code (bs : List Bool) (w : Window) (h : w.first≤w.last) :
    endpointPass (bs.map code) w ↔ Pass bs w := by
  unfold endpointPass Pass residue
  rw [← endpoint_difference _ _ _ h,← List.map_drop,← List.map_take,fold_code]

/-- Test the decoded Boolean frames after the second reader certifies the alphabet. -/
def Accept (gs : List Gate) (ws : List Window) := guard gs=true ∧ passes ws (payload gs)

theorem accepted_iff (gs : List Gate) (ws : List Window) :
    Accept gs ws ↔ ∃ bs, bs.map code=gs ∧ passes ws bs := by
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨_,(guard_iff _).mp h,hp⟩
  · rintro ⟨bs,rfl,h⟩
    exact ⟨guard_map _,by simpa [payload_map]⟩

theorem accepted_endpoints (gs : List Gate) (ws : List Window) (hw : ∀ w ∈ ws, w.first≤w.last) :
    Accept gs ws ↔ guard gs=true ∧ ∀ w ∈ ws, endpointPass gs w := by
  by_cases hg : guard gs=true
  · have eq := (guard_iff _).mp hg
    unfold Accept passes
    apply and_congr_right
    intro _
    exact forall_congr' fun w => forall_congr' fun hm => by
      simpa only [eq] using (pass_code (payload gs) w (hw w hm)).symm
  · simp [Accept,hg]

theorem single_slot_collision :
    slot 21=slot 42 ∧ guard [21]=true ∧ guard [42]=false ∧
    slot (rotate 0)=slot (rotate 21) ∧ payload [0]≠payload [21] := by decide

/-- Even combining the first slot history with a final residue loses the
    first single-frame residue on unrestricted words. -/
theorem terminal_collision :
    [slot 21,slot 42]=[slot 42,slot 21] ∧
    prefixValue [21,42] 2 = prefixValue [42,21] 2 ∧
    prefixValue [21,42] 1 ≠ prefixValue [42,21] 1 := by decide

end D5.S3.Geometry.AngularReadouts.IntervalSlotReader
