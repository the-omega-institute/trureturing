/- GID: D5/S3/Geometry/AngularReadouts/RectangularQueryFile
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RectangularQueryFile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A self-delimiting binary file for sparse rectangular queries round-trips all input fields, including the two unbounded window endpoints. -/
import D5.S3.Geometry.AngularReadouts.PackedQueryResources

namespace D5.S3.Geometry.AngularReadouts.RectangularQueryFile
open BlueprintRayAddress SparseSlotOrientations IntervalTape FreeSlotPolynomial
set_option autoImplicit false

structure Query where
  frames : ℕ
  box : Ray
  offset : Fin 3
  windows : List Window
  pins : Pins frames

private abbrev Pin (n : ℕ) := Sigma (fun _ : Fin n => Name)

/-- Zero or more pairs (false, low-to-high digit), followed by true. -/
def field (v : ℕ) := v.bits.flatMap (fun b => [false,b]) ++ [true]

private def readFields : List Bool → Option (List ℕ)
  | [] => some []
  | true::xs => (readFields xs).map (0::·)
  | false::b::xs => do
    let v::vs ← readFields xs | none
    if b=false ∧ v=0 then none else some (Nat.bit b v::vs)
  | [false] => none

private theorem read_field (v : ℕ) (xs : List Bool) :
    readFields (field v ++ xs)=(readFields xs).map (v::·) := by
  induction v using Nat.binaryRec' with
  | zero => simp [field,readFields]
  | bit b v h ih =>
    rw [show field (Nat.bit b v)=[false,b]++field v by simp [field,Nat.bits_append_bit _ _ h]]
    simp only [List.cons_append,List.nil_append,readFields,ih]
    have good : ¬(b=false ∧ v=0) := fun ⟨hb,hv⟩ => by simp [hb] at h; exact h hv
    cases readFields xs <;> simp [good]

private theorem read_fields (ns : List ℕ) : readFields (ns.flatMap field)=some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [read_field,ih]

def windowFields (w : Window) := [w.first,w.last,w.color.val]
def pinFields {n : ℕ} (x : Pin n) :=
  [x.1.val,x.2.val.1.val,x.2.val.2.val]

def fields (q : Query) := [q.frames,q.box.1,q.box.2.1,q.box.2.2,q.offset.val,q.windows.length] ++
  q.windows.flatMap windowFields ++ q.pins.entries.flatMap pinFields

def file (q : Query) := (fields q).flatMap field

private def readWindows : ℕ → List ℕ → Option (List Window × List ℕ)
  | 0,xs => some ([],xs)
  | k+1,x::y::c::xs => do
    if h : c<3 then
      let (ws,rest) ← readWindows k xs
      return (⟨x,y,⟨c,h⟩⟩::ws,rest)
    none
  | _+1,_ => none

private theorem read_windows (ws : List Window) (xs : List ℕ) :
    readWindows ws.length (ws.flatMap windowFields++xs)=some (ws,xs) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => cases w; simp [readWindows,windowFields,ih]

private def readPins (n : ℕ) : List ℕ → Option (List (Pin n))
  | [] => some []
  | i::a::b::xs => do
    if h : i<n ∧ a<8 ∧ b<8 ∧ a≤b then
      let tail ← readPins n xs
      return ⟨⟨i,h.1⟩,⟨(⟨a,h.2.1⟩,⟨b,h.2.2.1⟩),h.2.2.2⟩⟩::tail
    none
  | _ => none

private theorem read_pins {n : ℕ} (xs : List (Pin n)) :
    readPins n (xs.flatMap pinFields)=some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,⟨⟨a,b⟩,h⟩⟩ := x
    simp [readPins,pinFields,h,ih]

def parse (data : List Bool) : Option Query := do
  let n::x::y::z::c::w::tail ← readFields data | none
  if hc : c<3 then
    let (ws,rest) ← readWindows w tail
    let ps ← readPins n rest
    if hp : ps.keys.Nodup then return ⟨n,(x,y,z),⟨c,hc⟩,ws,⟨ps,hp⟩⟩
  none

theorem roundtrip (q : Query) : parse (file q)=some q := by
  obtain ⟨n,⟨x,y,z⟩,c,ws,ps⟩ := q
  unfold parse file
  rw [read_fields]
  have distinct : ps.entries.keys.Nodup := ps.nodupKeys
  simp [fields,read_windows,read_pins,distinct]

theorem field_length (v : ℕ) : (field v).length=2*v.size+1 := by
  simp [field,List.length_flatMap,Nat.size_eq_bits_len,Nat.mul_comm]

theorem length (q : Query) : (file q).length=((fields q).map fun v => 2*v.size+1).sum := by
  simp [file,List.length_flatMap,field_length]

def ticket (p : Ray) := [p.1,p.2.1,p.2.2].flatMap field

def verifyFile (data proof : List Bool) : Bool :=
  match parse data,readFields proof with
  | some q,some [x,y,z] => decide ((x,y,z)≤q.box) && ProjectiveBoxWitness.check q.pins q.windows q.offset (x,y,z)
  | _,_ => false

theorem ticket_length (p : Ray) : (ticket p).length=2*(p.1.size+p.2.1.size+p.2.2.size)+3 := by
  simp [ticket,field_length]; omega

private theorem file_sound (q : Query) (proof : List Bool) (h : verifyFile (file q) proof=true) :
    ∃ x : Fin (q.box.1+1), ∃ y : Fin (q.box.2.1+1), ∃ z : Fin (q.box.2.2+1),
      ProjectiveBoxWitness.check q.pins q.windows q.offset (x.val,y.val,z.val)=true := by
  simp only [verifyFile,roundtrip] at h
  split at h
  · rename_i u x y z hp eq
    cases hp
    obtain ⟨inside,ok⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hx,hy,hz⟩ := of_decide_eq_true inside
    exact ⟨⟨x,Nat.lt_succ_of_le hx⟩,⟨y,Nat.lt_succ_of_le hy⟩,⟨z,Nat.lt_succ_of_le hz⟩,ok⟩
  · contradiction

theorem accepts (q : Query) : BoxWitnessSearch.rectangular q.pins q.windows q.offset q.box=true ↔
    ∃ proof : List Bool, proof.length≤2*(q.box.1.size+q.box.2.1.size+q.box.2.2.size)+3 ∧
      verifyFile (file q) proof=true := by
  rw [ProjectiveBoxWitness.decision]
  constructor
  · rintro ⟨x,y,z,ok⟩
    have bx := Nat.le_of_lt_succ x.isLt
    have by' := Nat.le_of_lt_succ y.isLt
    have bz := Nat.le_of_lt_succ z.isLt
    refine ⟨ticket (x.val,y.val,z.val),?_,?_⟩
    · rw [ticket_length]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add
        (Nat.add_le_add (Nat.size_le_size bx) (Nat.size_le_size by')) (Nat.size_le_size bz))) 3
    · simp only [verifyFile,roundtrip,ticket,read_fields,ok,Bool.and_true,decide_eq_true_eq]
      exact ⟨bx,by',bz⟩
  · rintro ⟨proof,_,h⟩
    exact file_sound q proof h

def fieldCost (ns : List ℕ) := (ns.map fun v => 2*v.size+1).sum

theorem append_cost (a b : List ℕ) : fieldCost (a++b)=fieldCost a+fieldCost b := by simp [fieldCost]

theorem file_bound (q : Query) :
    q.frames.size + (q.box.1.size+q.box.2.1.size+q.box.2.2.size) + PackedQueryResources.endpointBits q.windows +
      q.windows.length+q.pins.entries.length≤(file q).length := by
  have wc (ws : List Window) : PackedQueryResources.endpointBits ws+ws.length≤fieldCost (ws.flatMap windowFields) := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.flatMap_cons,append_cost]
      simp only [PackedQueryResources.endpointBits,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      simp only [windowFields,fieldCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at *
      omega
  have pc {n : ℕ} (ps : List (Pin n)) : ps.length≤fieldCost (ps.flatMap pinFields) := by
    induction ps with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,append_cost]
      simp only [pinFields,fieldCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons] at *
      omega
  rw [length]
  change _≤fieldCost (fields q)
  rw [fields,append_cost,append_cost]
  have a := wc q.windows
  have b := pc q.pins.entries
  simp only [fieldCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at *
  omega

theorem short_certificate (q : Query) : BoxWitnessSearch.rectangular q.pins q.windows q.offset q.box=true ↔
    ∃ proof : List Bool, proof.length≤(file q).length ∧ verifyFile (file q) proof=true := by
  constructor
  · intro ok
    obtain ⟨proof,size,yes⟩ := (accepts q).mp ok
    refine ⟨proof,size.trans ?_,yes⟩
    rw [length]
    change _≤fieldCost (fields q)
    rw [fields,append_cost,append_cost]
    simp only [fieldCost,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons]
    omega
  · rintro ⟨proof,_,ok⟩
    exact (ProjectiveBoxWitness.decision ..).mpr (file_sound q proof ok)

theorem file_resources (q : Query) (p : Ray) (inside : p≤q.box) (o : BinaryDepthReader.Observation)
    (rs : List PackedRayFrames.GateRun) (hr : ProjectiveBoxWitness.readProjective (3*q.frames) p=some o)
    (hg : BinaryDepthWindows.gateRuns q.offset o=some rs) :
    let L := (file q).length
    (PackedQueryResources.schedule q.pins q.windows rs).length≤2*L*(4*((2*(L+2)+1)*(L+3))+2) ∧
      ∀ v∈PackedQueryResources.schedule q.pins q.windows rs, v.1.size≤L ∧ v.2.2.size≤L ∧
        ((min v.1 v.2.2)*(IntervalSlotReader.modNine v.2.1).val).size≤L+3 := by
  dsimp only
  have lengthBound := file_bound q
  have axis : PackedRayBitBounds.axisBits q.box≤(file q).length := by
    unfold PackedRayBitBounds.axisBits
    omega
  have visits := PackedQueryResources.budget q.pins q.windows q.offset _ _ inside _ _ hr hg
  refine ⟨visits.1.trans (Nat.mul_le_mul (by omega) ?_),?_⟩
  · unfold PackedRayBitBounds.runLimit; gcongr
  · intro v hv; have := visits.2 v hv; omega

end D5.S3.Geometry.AngularReadouts.RectangularQueryFile
