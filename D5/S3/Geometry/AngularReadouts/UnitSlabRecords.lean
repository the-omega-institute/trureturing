/- GID: D5/S3/Geometry/AngularReadouts/UnitSlabRecords
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitSlabRecords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With one coordinate equal to one, the two orientations of slot (2,5) give distinct primitive addresses for every Boolean record. -/
import D5.S3.Geometry.AngularReadouts.RectangularRayQueries
import D5.S3.Geometry.AngularReadouts.SlotCompletionProjection

namespace D5.S3.Geometry.AngularReadouts.UnitSlabRecords
open BlueprintRayAddress ProjectiveRayTerminal IntervalBlueprintSlots SortedRayRecords
open PrimitiveGateReduction IntervalTape IntervalSlotReader SlotCompletion
open SparsePinnedRay SparseSlotGraphReduction FreeSlotPolynomial IntervalRecordCount
set_option autoImplicit false

/-- Prepending a bit is a shear of the two shifted coordinates (x+1,y+1). -/
def pair : List Bool → ℕ × ℕ
  | [] => (1,1)
  | b::bs =>
    let (x,y) := pair bs
    if b then (x,y+3*(x+1)) else (x+3*(y+1),y)

def point (bs : List Bool) : Ray := ((pair bs).1,(pair bs).2,1)

private theorem encoded (bs : List Bool) (p : Bool) :
    encode (word (blocks p bs)) =
      (if p then GateOffsetRotation.cycle (point bs) else point bs) := by
  induction bs generalizing p with
  | nil => cases p <;> rfl
  | cons b bs ih =>
    change lift (binaryBlock p b).1 (lift 1 (lift 1 (encode (word (blocks b bs)))))=_
    rw [ih b]
    cases b <;> cases p <;>
      simp [binaryBlock,point,pair,GateOffsetRotation.cycle,lift,mass] <;> omega

theorem native_gates (bs : List Bool) : gates 1 (blocks false bs)=bs.map SlotCompletion.hidden := by
  rw [show (1 : Fin 3)=0+1 by decide,second_label]
  change (gates (RetainedRayFrames.offset false) (blocks false bs)).map rotate=_
  rw [read_blocks,List.map_map]
  exact List.map_congr_left fun b _ => by cases b <;> decide

def decode (n : ℕ) (p : Ray) : Option (List Bool) :=
  ((primitiveRead (3*n) p).bind (unpack 1)).map (List.map orientation)

theorem read_point (bs : List Bool) : decode bs.length (point bs)=some bs := by
  let ks := blocks false bs
  have raw : primitive (encode (word ks))=point bs := by
    rw [show encode (word ks)=point bs from encoded bs false]
    simp [point,primitive,content]
  have len : ks.length=bs.length := by
    rw [← gates_length ks 1,native_gates,List.length_map]
  have read := (primitive_iff (3*bs.length) (point bs) (word ks)).mpr
    ⟨by rw [word_size,len],raw.symm⟩
  simp [decode,read,unpack,parse_word,ks,native_gates,List.map_map,Function.comp_def,read_hidden]

theorem fits (bs : List Bool) :
    point bs ≤ ((2*4^bs.length-1,2*4^bs.length-1,1) : Ray) := by
  have bound : (pair bs).1+1≤2*4^bs.length ∧ (pair bs).2+1≤2*4^bs.length := by
    induction bs with
    | nil => decide
    | cons b bs ih =>
      cases b <;> simp only [pair,List.length_cons,pow_succ,Bool.false_eq_true,ite_false,ite_true] <;> omega
  exact ⟨by dsimp [point]; omega,by dsimp [point]; omega,le_rfl⟩

def pin : Name := ⟨(2,5),by decide⟩
def box (n : ℕ) : Ray := (2*4^n-1,2*4^n-1,1)

theorem coordinate_bits (n : ℕ) : (box n).1.size≤2*n+1 := by
  apply Nat.size_le.mpr
  change 2*4^n-1<2^(2*n+1)
  rw [pow_succ,pow_mul]
  change 2*4^n-1<4^n*2
  have pos : 0<4^n := by positivity
  omega

private theorem pins_iff (gs : List Gate) (n : ℕ) (len : gs.length=n) :
    (∀ x ∈ (full n pin).entries, (gs[x.1.val]?).map slot=some (readName x.2)) ↔
      gs.map slot=List.replicate n (2,5) := by
  subst n
  simp only [full,List.forall_mem_map,List.mem_finRange,forall_const]
  constructor
  · intro h
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have eq := h ⟨i,by simpa using hi⟩
      simpa [pin,readName,List.getElem?_eq_getElem (by simpa using hi : i<gs.length)] using eq
  · intro h i
    have eq := congrArg (fun l : List Slot => l[i.val]?) h
    simpa [pin,readName,List.getElem?_eq_getElem i.isLt] using eq

theorem verify_point (n : ℕ) (ws : List Window) (fit : ∀ w ∈ ws, Fits n w) (p : Ray) :
    verify (full n pin) (ws.map shift) 1 p=true ↔
      ∃ bs ∈ records n ws, p=point bs := by
  rw [RectangularRayQueries.gate_witness]
  have addr (bs : List Bool) : address 1 (bs.map SlotCompletion.hidden)=point bs := by
    let ks := blocks false bs
    have undo : blocksFor 1 (bs.map SlotCompletion.hidden)=ks := by
      rw [← native_gates]
      exact RectangularRayQueries.inverse ks 1
    rw [address,undo,show encode (word ks)=point bs from encoded bs false]
    simp [point,primitive,content]
  constructor
  · rintro ⟨gs,len,rfl,pass,pins⟩
    have mem := (mem_completions _ _ _).mpr ⟨(pins_iff gs n len).mp pins,pass⟩
    rw [completions_image n ws fit] at mem
    obtain ⟨bs,h,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨bs,h,addr bs⟩
  · rintro ⟨bs,h,rfl⟩
    have mem := Finset.mem_image_of_mem (List.map SlotCompletion.hidden) h
    rw [← completions_image n ws fit] at mem
    obtain ⟨view,pass⟩ := (mem_completions _ _ _).mp mem
    have len : (bs.map SlotCompletion.hidden).length=n := by simpa using ((mem_records ..).mp h).1
    exact ⟨_,len,(addr _).symm,pass,(pins_iff _ _ len).mpr view⟩

theorem graph {v : ℕ} (es : List (IntervalGraphCompiler.Edge v)) :
    let n := IntervalGraphCompiler.length es
    BoxWitnessSearch.rectangular (full n pin) ((IntervalGraphCompiler.compile es).map shift) 1 (box n)=true ↔
      ∃ c : IntervalGraphCompiler.Coloring v, IntervalGraphCompiler.Proper c es := by
  obtain ⟨f⟩ := IntervalGraphCompiler.compiled_fiber (fun _ => 0) es
  dsimp only
  rw [BoxWitnessSearch.accepts,← IntervalGraphCompiler.feasible_iff]
  constructor
  · rintro ⟨p,_,ok⟩
    obtain ⟨bs,mem,_⟩ := (verify_point _ _ f.windows_fit _).mp ok
    exact ⟨bs,(mem_records ..).mp mem⟩
  · rintro ⟨bs,len,pass⟩
    exact ⟨point bs,len ▸ fits bs,(verify_point _ _ f.windows_fit _).mpr
      ⟨bs,(mem_records ..).mpr ⟨len,pass⟩,rfl⟩⟩

end D5.S3.Geometry.AngularReadouts.UnitSlabRecords
