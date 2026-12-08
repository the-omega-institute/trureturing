/- GID: D5/S3/Geometry/AngularReadouts/PinnedFreeSuffix
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PinnedFreeSuffix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A free suffix after an interior pin can only enlarge the accepted ray set, and each bounded ray stabilizes when the retained prefix reaches its potential. -/
import D5.S3.Geometry.AngularReadouts.SingleTerminalSlot

namespace D5.S3.Geometry.AngularReadouts.PinnedFreeSuffix
open BlueprintRayAddress CanonicalRayTerminal ProjectiveRayTerminal IntervalBlueprintSlots
open FreeSlotPolynomial IntervalSlotReader SparseSlotOrientations SparsePinnedRay SingleTerminalSlot
set_option autoImplicit false

def pin (k m : ℕ) (s : Name) : Pins (k+1+m) := AList.singleton ⟨k,by omega⟩ s

private theorem spec (k m : ℕ) (s : Name) (c : Fin 3) (p : Ray) :
    verify (pin k m s) [] c p=true ↔ ∃ ks, ks.length=k+1+m ∧
      p=primitive (encode (word ks)) ∧ ((gates c ks)[k]?).map slot=some (readName s) := by
  rw [verify_iff]
  constructor
  · rintro ⟨ks,read,_,h⟩
    obtain ⟨len,eq⟩ := (primitive_iff ..).mp read
    rw [SortedRayRecords.word_size] at len
    exact ⟨ks,by omega,eq,h ⟨⟨k,by omega⟩,s⟩ (by simp [pin])⟩
  · rintro ⟨ks,len,eq,slotEq⟩
    refine ⟨ks,(primitive_iff ..).mpr ⟨by rw [SortedRayRecords.word_size,len],eq⟩,by simp [SlotCompletion.tests],?_⟩
    intro x hx
    obtain rfl : x=⟨⟨k,by omega⟩,s⟩ := by simpa [pin] using hx
    exact slotEq

private theorem prefix_slot (xs ys : List Block) (i : ℕ) (h : i<xs.length) (c : Fin 3) :
    (gates c (xs++ys))[i]?=(gates c xs)[i]? := by
  induction xs generalizing c i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h) (frameRead c a).2

private theorem keep_word (w rest : Word) (p r : Ray)
    (h : walk (w.length+rest.length) p=some (w++rest,r)) :
    ∃ q, walk w.length p=some (w,q) := by
  induction w generalizing p with
  | nil => exact ⟨p,rfl⟩
  | cons a w ih =>
    rw [List.length_cons,Nat.succ_add,walk] at h
    cases e : peel p with
    | none => simp [e] at h
    | some v =>
      obtain ⟨b,q⟩ := v
      cases next : walk (w.length+rest.length) q with
      | none => simp [e,next] at h
      | some v =>
        obtain ⟨ds,r'⟩ := v
        simp [e,next] at h
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
        obtain ⟨z,hz⟩ := ih q next
        exact ⟨z,by simp [walk,e,hz]⟩

private theorem digit_bound (w tail : Word) (d : Fin 4) (p : Ray) (nz : d≠0)
    (eq : p=primitive (encode (w++d::tail))) : w.length+1≤potential p := by
  have read := (primitive_iff (w++d::tail).length p _).mpr ⟨rfl,eq⟩
  obtain ⟨r,walked⟩ := walk_of_read _ _ _ read
  have h : walk ((w++[d]).length+tail.length) p=some ((w++[d])++tail,r) := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using walked
  obtain ⟨q,seen⟩ := keep_word (w++[d]) tail p r h
  exact last_nonzero w d p q nz (by simpa using seen)

private theorem pad (w : Word) : primitive (encode (w++[0,0,0]))=primitive (encode w) := by
  have eq (ds : Word) : encode (ds++[0,0,0])=scale 8 (encode ds) := by
    induction ds with
    | nil => rfl
    | cons d ds ih => change lift d (encode (ds++[0,0,0]))=_; rw [ih,lift_scale]; rfl
  rw [eq,primitive_scale _ (by decide)]

theorem extend (k m : ℕ) (s : Name) (c : Fin 3) (p : Ray)
    (h : verify (pin k m s) [] c p=true) : verify (pin k (m+1) s) [] c p=true := by
  obtain ⟨ks,len,eq,slotEq⟩ := (spec ..).mp h
  apply (spec ..).mpr
  refine ⟨ks++[(0,0,0)],by simp [len,Nat.add_assoc],?_,?_⟩
  · simpa only [word,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,digits,pad] using eq
  · rwa [prefix_slot _ _ _ (by omega)]

private theorem block_zero (ks tail : List Block) (b : Block) (p : Ray)
    (big : potential p≤3*ks.length)
    (eq : p=primitive (encode (word (ks++b::tail)))) : b=(0,0,0) := by
  obtain ⟨a,b,c⟩ := b
  have form : p=primitive (encode (word ks ++ a::b::c::word tail)) := by
    simpa [word,digits] using eq
  have length := SortedRayRecords.word_size ks
  have x : a=0 := by
    by_contra ne
    have := digit_bound (word ks) _ a p ne form
    omega
  have y : b=0 := by
    by_contra ne
    have h := digit_bound (word ks++[a]) (c::word tail) b p ne (by simpa using form)
    simp only [List.length_append,List.length_singleton] at h
    omega
  have z : c=0 := by
    by_contra ne
    have h := digit_bound (word ks++[a,b]) (word tail) c p ne (by simpa using form)
    simp only [List.length_append,List.length_cons,List.length_nil] at h
    omega
  simp [x,y,z]

/-- Once the retained depth reaches the ray's potential, deleting one free
    final frame preserves acceptance in both directions. -/
theorem stable_step (k m : ℕ) (s : Name) (c : Fin 3) (p : Ray) (deep : potential p≤3*(k+1+m)) :
    verify (pin k (m+1) s) [] c p=true ↔ verify (pin k m s) [] c p=true := by
  refine ⟨?_,extend k m s c p⟩
  intro h
  obtain ⟨ks,len,eq,slotEq⟩ := (spec ..).mp h
  induction ks using List.reverseRecOn with
  | nil => simp at len
  | append_singleton ks b _ =>
    have count : ks.length=k+1+m := by simp at len; omega
    obtain rfl := block_zero ks [] b p (by simpa [count] using deep) eq
    apply (spec ..).mpr
    refine ⟨ks,count,?_,?_⟩
    · simpa only [word,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,digits,pad] using eq
    · rwa [← prefix_slot ks [(0,0,0)] k (by omega)]

theorem stable (k m extra : ℕ) (s : Name) (c : Fin 3) (p : Ray) (deep : potential p≤3*(k+1+m)) :
    verify (pin k (m+extra) s) [] c p=true ↔ verify (pin k m s) [] c p=true := by
  induction extra with
  | zero => rfl
  | succ extra ih => exact (stable_step k (m+extra) s c p (by omega)).trans ih

private theorem locate (k m : ℕ) (s : Name) (c : Fin 3) (p : Ray)
    (accepted : verify (pin k m s) [] c p=true) :
    ∃ pre b tail offset, pre.length=k ∧ p=primitive (encode (word (pre++b::tail))) ∧
      slot (frameRead offset b).1=readName s := by
  obtain ⟨ks,len,eq,slotEq⟩ := (spec ..).mp accepted
  have lt : k<ks.length := by omega
  let pre := ks.take k
  let b := ks[k]
  let tail := ks.drop (k+1)
  have split : (pre++[b])++tail=ks := by
    rw [show pre++[b]=ks.take (k+1) from (List.take_succ_eq_append_getElem lt).symm,List.take_append_drop]
  have size : pre.length=k := by simp [pre,Nat.min_eq_left lt.le]
  rw [← split,prefix_slot _ _ _ (by simp [size])] at slotEq
  obtain ⟨offset,g⟩ := last_block pre b c
  rw [size] at g
  rw [g] at slotEq
  exact ⟨pre,b,tail,offset,size,by simpa [← split,List.append_assoc] using eq,Option.some.inj slotEq⟩

theorem corner_lower (k m B : ℕ) (c : Fin 3) (p : Ray) (box : p≤(B,B,B))
    (accepted : verify (pin k m corner) [] c p=true) : 3*(k+1)≤6*B := by
  obtain ⟨pre,b,tail,offset,size,eq,slotEq⟩ := locate _ _ _ _ _ accepted
  have table : ∀ c b, slot (frameRead c b).1=(0,0) → b.2.2≠0 := by decide
  have nz := table offset b slotEq
  have used := digit_bound (word pre++[b.1,b.2.1]) (word tail) b.2.2 p nz (by
    simpa [word,digits,List.append_assoc] using eq)
  simp only [List.length_append,List.length_cons,List.length_nil,SortedRayRecords.word_size,size] at used
  change p.1≤B ∧ p.2.1≤B ∧ p.2.2≤B at box
  unfold potential mass at used
  omega

def center : Name := ⟨(7,7),by decide⟩

/-- A noncentral slot after k free frames requires a linear numeric cap,
    even if an arbitrarily long free suffix and all offsets are available. -/
theorem noncentral_lower (k m B : ℕ) (s : Name) (c : Fin 3) (p : Ray)
    (other : s≠center) (box : p≤(B,B,B)) (ok : verify (pin k m s) [] c p=true) :
    3*k+1≤6*B := by
  obtain ⟨pre,b,tail,offset,size,eq,label⟩ := locate _ _ _ _ _ ok
  by_contra small
  have deep : potential p≤3*pre.length := by
    change p.1≤B ∧ p.2.1≤B ∧ p.2.2≤B at box
    unfold potential mass
    omega
  obtain rfl := block_zero pre tail b p deep eq
  have table : ∀ (c : Fin 3) (s : Name), slot (frameRead c (0,0,0)).1=readName s → s=center := by decide
  exact other (table offset s label)

/-- Once 2B frames are past, every successful read in the coordinate box
    returns the central slot, regardless of other constraints. -/
theorem center_after {n B : ℕ} (ks : List Block) (p : Ray) (c : Fin 3) (i : Fin n)
    (read : primitiveRead (3*n) p=some (word ks)) (box : p≤(B,B,B)) (late : 2 * B ≤ i.val) :
    ((gates c ks)[i.val]?).map slot=some (readName center) := by
  obtain ⟨length,eq⟩ := (primitive_iff ..).mp read
  rw [SortedRayRecords.word_size] at length
  have lt : i.val<(gates c ks).length := by rw [gates_length]; omega
  let g := (gates c ks)[i.val]
  have atGate : (gates c ks)[i.val]?=some g := List.getElem?_eq_getElem lt
  have atSlot : ((gates c ks)[i.val]?).map slot=some (readName (name (slot g))) := by rw [atGate,native]; rfl
  have pinned := (spec i.val (n-(i.val+1)) (name (slot g)) c p).mpr ⟨ks,by omega,eq,atSlot⟩
  have only : name (slot g)=center := by
    by_contra other
    have bound := noncentral_lower _ _ B _ c p other box pinned
    omega
  rw [← only]
  exact atSlot

def earlyPins {n : ℕ} (B : ℕ) (ps : Pins n) : Pins n where
  entries := ps.entries.filter (fun x => x.1.val<2*B)
  nodupKeys := List.NodupKeys.sublist (List.filter_sublist ..) ps.nodupKeys

/-- At fixed coordinates all late pins reduce to checking their labels.
    Arbitrary windows and any earlier prescribed slots may occur together. -/
theorem reduce_pins {n B : ℕ} (ps : Pins n) (ws : List IntervalTape.Window) (c : Fin 3) (p : Ray)
    (box : p≤(B,B,B)) :
    verify ps ws c p=true ↔ verify (earlyPins B ps) ws c p=true ∧
      ∀ x ∈ ps.entries, 2*B≤x.1.val → x.2=center := by
  simp only [verify_iff,Reads]
  constructor
  · rintro ⟨ks,read,windows,pins⟩
    refine ⟨⟨ks,read,windows,fun x hx => pins x (List.mem_filter.mp hx).1⟩,?_⟩
    intro x hx late
    have same := (pins x hx).symm.trans (center_after ks p c x.1 read box late)
    have inj : Function.Injective readName := by
      intro a b eq
      exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq)))
    exact inj (Option.some.inj same)
  · rintro ⟨⟨ks,read,windows,pins⟩,lateLabels⟩
    refine ⟨ks,read,windows,?_⟩
    intro x hx
    by_cases early : x.1.val<2*B
    · exact pins x (List.mem_filter.mpr ⟨hx,by simpa using early⟩)
    · rw [lateLabels x hx (by omega)]
      exact center_after ks p c x.1 read box (by omega)

theorem center_ray (k m : ℕ) (c : Fin 3) : verify (pin k m center) [] c (1,1,1)=true := by
  let zeroBlock : Block := (0,0,0)
  have point (n : ℕ) : primitive (encode (word (List.replicate n zeroBlock)))=(1,1,1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [List.replicate_succ']
      simpa only [word,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        zeroBlock,digits,pad] using ih
  have read (n : ℕ) (d : Fin 3) : gates d (List.replicate n zeroBlock)=List.replicate n 63 := by
    induction n generalizing d with
    | zero => rfl
    | succ n ih =>
      have head : ∀ x : Fin 3, (frameRead x zeroBlock).1=63 := by decide
      simp [List.replicate_succ,gates,head,ih]
  apply (spec ..).mpr
  exact ⟨_,List.length_replicate, (point (k+1+m)).symm,by simp [read,show k<k+1+m by omega]; rfl⟩

/-- Even allowing each witness its own offset and suffix, the centre is the
    only slot that can occur arbitrarily late in one fixed coordinate box. -/
theorem bounded_iff_center (s : Name) :
    (∃ B : ℕ, ∀ K : ℕ, ∃ k m c p, K≤k ∧ p≤((B,B,B) : Ray) ∧ verify (pin k m s) [] c p=true) ↔
      s=center := by
  constructor
  · rintro ⟨B,late⟩
    by_contra other
    obtain ⟨k,m,c,p,depth,box,ok⟩ := late (2*B)
    have bound := noncentral_lower k m B s c p other box ok
    omega
  · rintro rfl
    exact ⟨1,fun K => ⟨K,0,0,(1,1,1),le_rfl,le_rfl,center_ray K 0 0⟩⟩

/-- A single ray with O(log(k+2)) coordinate bits realizes the given slot
    for all free suffix lengths. -/
theorem linear_witness (k : ℕ) (s : Name) (c : Fin 3) :
    ∃ p : Ray, p≤(72*(k+1),72*(k+1),72*(k+1)) ∧ ∀ m, verify (pin k m s) [] c p=true := by
  have hits : ∀ (d : Fin 3) (s : Name), ∃ b : Block, slot (frameRead d b).1=readName s := by decide
  obtain ⟨b,hb⟩ := hits c s
  let gaps : List SparseEndpointRay.Gap := [⟨k,b⟩]
  let ks := SparseEndpointRay.blocks gaps
  let x := SparseEndpointRay.coords gaps
  have limit := SparseEndpointRay.mass_bound gaps k (by simp [gaps])
  change mass x≤_ at limit
  change mass x≤3*(24*(k+1))^1 at limit
  rw [pow_one] at limit
  have atPin (i : ℕ) : (gates c (List.replicate i ((1,1,1) : Block)++[b]))[i]?=some (frameRead c b).1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have reset : ∀ d : Fin 3, (frameRead d (1,1,1)).2=d := by decide
      simpa only [List.replicate_succ,List.cons_append,gates,List.getElem?_cons_succ,reset] using ih
  refine ⟨primitive x,?_,?_⟩
  · unfold mass at limit
    change _≤72*(k+1) ∧ _≤72*(k+1) ∧ _≤72*(k+1)
    exact ⟨(Nat.div_le_self ..).trans (by omega),(Nat.div_le_self ..).trans (by omega),
      (Nat.div_le_self ..).trans (by omega)⟩
  intro m
  induction m with
  | zero =>
    apply (spec ..).mpr
    refine ⟨ks,by simp [ks,gaps,SparseEndpointRay.blocks],congrArg primitive (SparseEndpointRay.coords_exact gaps),?_⟩
    change ((gates c (List.replicate k ((1,1,1) : Block)++[b]))[k]?).map slot=_
    rw [atPin]; exact congrArg some hb
  | succ m ih => exact extend _ _ _ _ _ ih

theorem corner_upper (k m : ℕ) : verify (pin k m corner) [] 0 (ray k)=true := by
  induction m with
  | zero => exact sufficient k
  | succ m ih => exact extend _ _ _ _ _ ih

/-- All candidates in a coordinate box reach stabilization by 2B retained frames. -/
theorem box_stable (k m extra B : ℕ) (s : Name) (c : Fin 3) (cut : 2*B≤k+1+m) :
    (∃ p : Ray, p≤(B,B,B) ∧ verify (pin k (m+extra) s) [] c p=true) ↔
    (∃ p : Ray, p≤(B,B,B) ∧ verify (pin k m s) [] c p=true) := by
  apply exists_congr
  intro p
  apply and_congr_right
  intro box
  apply stable
  change p.1≤B ∧ p.2.1≤B ∧ p.2.2≤B at box
  unfold potential mass
  omega

/-- At the second frame, one free final frame lowers the exact cap from five
    to four. All further free suffixes have the same minimum. -/
theorem strict_gain (B m : ℕ) :
    ((∃ p : Ray, p≤(B,B,B) ∧ verify (pin 1 0 corner) [] 0 p=true) ↔ 5≤B) ∧
    ((∃ p : Ray, p≤(B,B,B) ∧ verify (pin 1 (m+1) corner) [] 0 p=true) ↔ 4≤B) := by
  refine ⟨(small_caps B).2,?_⟩
  constructor
  · rintro ⟨p,box,ok⟩
    by_contra bad
    have le : B≤3 := by omega
    have small : p≤((3,3,3) : Ray) := box.trans ⟨le,le,le⟩
    have later : ∀ j, verify (pin 1 ((m+1)+j) corner) [] 0 p=true := by
      intro j
      induction j with
      | zero => exact ok
      | succ j ih => exact extend _ _ _ _ _ ih
    have h := later 4
    rw [Nat.add_comm (m+1) 4] at h
    have deep : potential p≤3*(1+1+4) := by
      change p.1≤3 ∧ p.2.1≤3 ∧ p.2.2≤3 at small
      unfold potential mass; omega
    have atFour := (stable 1 4 (m+1) corner 0 p deep).mp h
    have reject : ∀ a b c : Fin 4, verify (pin 1 4 corner) [] 0 (a.val,b.val,c.val)=false := by decide
    have off := reject ⟨p.1,Nat.lt_succ_of_le small.1⟩ ⟨p.2.1,Nat.lt_succ_of_le small.2.1⟩
      ⟨p.2.2,Nat.lt_succ_of_le small.2.2⟩
    rw [off] at atFour
    contradiction
  · intro le
    refine ⟨(3,4,4),⟨by dsimp; omega,le,le⟩,?_⟩
    induction m with
    | zero => decide
    | succ m ih => exact extend _ _ _ _ _ ih

end D5.S3.Geometry.AngularReadouts.PinnedFreeSuffix
