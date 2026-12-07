/- GID: D5/S3/Geometry/AngularReadouts/IntervalBlueprintSlots
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalBlueprintSlots
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two unordered readers on the same sequence of midpoint subdivision cells recognize exactly the canonical binary words, each with a short positive rational direction. -/
import D5.S3.Geometry.AngularReadouts.IntervalSlotReader

namespace D5.S3.Geometry.AngularReadouts.IntervalBlueprintSlots
open BlueprintWallProgram RetainedRayFrames IntervalSlotReader IntervalTape
set_option autoImplicit false

abbrev Block := Fin 4 × Fin 4 × Fin 4
def digits (k : Block) : Word := [k.1,k.2.1,k.2.2]
def word (ks : List Block) : Word := ks.flatMap digits

def frameRead (c : Fin 3) (k : Block) : Gate × Fin 3 :=
  let s : State := (0,c)
  let v := step s k.1
  let w := step v k.2.1
  let z := 16*digit s k.1 + 4*digit v k.2.1 + digit w k.2.2
  (⟨z%64,Nat.mod_lt _ (by decide)⟩,(step w k.2.2).2)

theorem raw_range : ∀ (c : Fin 3) (k : Block),
    let s : State := (0,c)
    let v := step s k.1
    let w := step v k.2.1
    16*digit s k.1 + 4*digit v k.2.1 + digit w k.2.2 < 64 := by decide

private theorem cyclic : ∀ (c : Fin 3) (k : Block),
    frameRead (c+1) k = (rotate (frameRead c k).1,(frameRead c k).2+1) := by decide

def gates : Fin 3 → List Block → List Gate
  | _, [] => []
  | c, k::ks => (frameRead c k).1 :: gates (frameRead c k).2 ks

theorem gates_length (ks : List Block) (c : Fin 3) : (gates c ks).length=ks.length := by
  induction ks generalizing c with
  | nil => rfl
  | cons k ks ih => simp [gates,ih]

private theorem frame_address : ∀ (q : Fin 9) (c : Fin 3) (k : Block),
    run (digits k) (q,c) = (accumulate q (frameRead c k).1,(frameRead c k).2) := by decide

theorem run_address (ks : List Block) (q : Fin 9) (c : Fin 3) :
    (run (word ks) (q,c)).1 = (gates c ks).foldl accumulate q := by
  induction ks generalizing q c with
  | nil => rfl
  | cons k ks ih =>
    change (List.foldl step (q,c) (digits k ++ word ks)).1 = _
    rw [List.foldl_append]
    change (run (word ks) (run (digits k) (q,c))).1 = _
    rw [frame_address,ih]
    rfl

private theorem take_gates (ks : List Block) (c : Fin 3) (i : ℕ) :
    gates c (ks.take i) = (gates c ks).take i := by
  induction i generalizing c ks with
  | zero => rfl
  | succ i ih => cases ks <;> simp [gates,ih]

theorem physical_prefix (ks : List Block) (i : ℕ) (c : Fin 3) :
    (run (word (ks.take i)) (1,c)).1 = prefixValue (gates c ks) i := by
  rw [run_address,take_gates]; rfl

theorem second_label (ks : List Block) (c : Fin 3) :
    gates (c+1) ks = (gates c ks).map rotate := by
  induction ks generalizing c with
  | nil => rfl
  | cons k ks ih => simp [gates,cyclic,ih]

private def letter (c : Fin 3) (d : ℕ) : Fin 4 :=
  if d=3 then 0 else ⟨((d+3-c.val)%3)+1,by omega⟩

/-- Invert the three arithmetic digits at their successive cyclic offsets. -/
def fromGate (c : Fin 3) (g : Gate) : Block :=
  let a := letter c (g.val/16)
  let v := step (0,c) a
  let b := letter v.2 (g.val/4%4)
  (a,b,letter (step v b).2 (g.val%4))

private theorem fromGate_ok : ∀ c g, (frameRead c (fromGate c g)).1=g := by decide

theorem all_gate_records (gs : List Gate) (c : Fin 3) :
    ∃ ks, gates c ks=gs ∧
      BlueprintRayAddress.read (3*gs.length) (BlueprintRayAddress.encode (word ks))=some (word ks) := by
  have build (ts : List Gate) (d : Fin 3) : ∃ ks, gates d ks=ts := by
    induction ts generalizing d with
    | nil => exact ⟨[],rfl⟩
    | cons g ts ih =>
      let k := fromGate d g
      obtain ⟨ks,eq⟩ := ih (frameRead d k).2
      exact ⟨k::ks,by simp [gates,k,fromGate_ok,eq]⟩
  obtain ⟨ks,hk⟩ := build gs c
  have len (us : List Block) : (word us).length=3*us.length := by
    induction us with
    | nil => rfl
    | cons u us ih =>
      change (digits u ++ word us).length=3*(us.length+1)
      simp only [List.length_append,ih]
      change 3+3*us.length=3*(us.length+1)
      omega
  have size := (gates_length ks c).symm.trans (congrArg List.length hk)
  rw [← size,← len]
  exact ⟨ks,hk,by simpa [BlueprintRayAddress.scale] using BlueprintRayAddress.read_scaled (word ks) 1 (by decide)⟩

def binaryBlock (p b : Bool) : Block := (if p==b then 1 else if b then 2 else 3,1,1)

private theorem frame_code : ∀ p b, frameRead (offset p) (binaryBlock p b) = (code b,offset b) := by decide

private theorem frame_unique : ∀ p b k, (frameRead (offset p) k).1=code b → k=binaryBlock p b := by decide

def blocks : Bool → List Bool → List Block
  | _, [] => []
  | p, b::bs => binaryBlock p b :: blocks b bs

theorem blocks_word (bs : List Bool) (p : Bool) : word (blocks p bs) = stream p bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    change digits (binaryBlock p b) ++ word (blocks b bs) = frame p b ++ stream b bs
    rw [ih b]
    rfl

theorem read_blocks (bs : List Bool) (p : Bool) : gates (offset p) (blocks p bs) = bs.map code := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp [gates,blocks,frame_code,ih]

theorem exact_blocks (ks : List Block) (bs : List Bool) (p : Bool) :
    gates (offset p) ks=bs.map code ↔ ks=blocks p bs := by
  constructor
  · induction ks generalizing p bs with
    | nil => cases bs <;> simp [gates,blocks]
    | cons k ks ih =>
      cases bs with
      | nil => simp [gates]
      | cons b bs =>
        intro h
        obtain ⟨hk,ht⟩ := List.cons.inj h
        have eq := frame_unique p b k hk
        subst k
        rw [frame_code] at ht
        exact congrArg (binaryBlock p b :: ·) (ih bs b ht)
  · rintro rfl
    exact read_blocks _ _

/-- Each reader computes solely from its own unordered slots. -/
def firstMessage (ks : List Block) := (gates 0 ks).map (fun g => signal (slot g))
def secondMessage (ks : List Block) := (gates 1 ks).all (fun g => signal (slot g))
def Observed (ws : List Window) (ks : List Block) := secondMessage ks=true ∧ passes ws (firstMessage ks)

private theorem second_guard (ks : List Block) : secondMessage ks=IntervalSlotReader.guard (gates 0 ks) := by
  unfold secondMessage IntervalSlotReader.guard
  rw [show (1:Fin 3)=0+1 by decide,second_label]
  simp [Function.comp_def]

theorem observed_iff (ws : List Window) (ks : List Block) :
    Observed ws ks ↔ ∃ bs, ks=blocks false bs ∧ passes ws bs := by
  unfold Observed
  rw [second_guard]
  change Accept (gates (offset false) ks) ws ↔ _
  rw [accepted_iff]
  exact exists_congr fun bs => and_congr_left fun _ => eq_comm.trans (exact_blocks ks bs false)

theorem first_blocks (bs : List Bool) : firstMessage (blocks false bs)=bs := by
  change payload (gates (offset false) (blocks false bs))=bs
  rw [read_blocks,payload_map]

theorem observed_ray (ws : List Window) (ks : List Block) (h : Observed ws ks) :
    let v := BlueprintRayAddress.encode (word ks)
    BlueprintRayAddress.positive v ∧
    BlueprintRayAddress.read (3*ks.length) v = some (word ks) ∧
    BlueprintRayAddress.mass v ≤ 3*2^(3*ks.length) := by
  obtain ⟨bs,rfl,_⟩ := (observed_iff _ _).mp h
  have len : (blocks false bs).length=bs.length := by
    rw [← gates_length _ (offset false),read_blocks,List.length_map]
  rw [blocks_word,len]
  exact ⟨BlueprintRayAddress.encode_positive _,ray_witness bs⟩

end D5.S3.Geometry.AngularReadouts.IntervalBlueprintSlots
