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

private theorem last_zero (ks : List Block) (b : Block) (p : Ray) (big : potential p≤3*ks.length)
    (eq : p=primitive (encode (word (ks++[b])))) : b=(0,0,0) := by
  obtain ⟨a,b,c⟩ := b
  have form : p=primitive (encode (word ks ++ [a,b,c])) := by simpa [word,digits] using eq
  have length := SortedRayRecords.word_size ks
  have x : a=0 := by
    by_contra ne; have := digit_bound (word ks) [b,c] a p ne form; omega
  have y : b=0 := by
    by_contra ne
    have h := digit_bound (word ks++[a]) [c] b p ne (by simpa using form)
    simp only [List.length_append,List.length_singleton] at h
    omega
  have z : c=0 := by
    by_contra ne
    have h := digit_bound (word ks++[a,b]) [] c p ne (by simpa using form)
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
    obtain rfl := last_zero ks b p (by simpa [count] using deep) eq
    apply (spec ..).mpr
    refine ⟨ks,count,?_,?_⟩
    · simpa only [word,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,digits,pad] using eq
    · rwa [← prefix_slot ks [(0,0,0)] k (by omega)]

theorem stable (k m extra : ℕ) (s : Name) (c : Fin 3) (p : Ray) (deep : potential p≤3*(k+1+m)) :
    verify (pin k (m+extra) s) [] c p=true ↔ verify (pin k m s) [] c p=true := by
  induction extra with
  | zero => rfl
  | succ extra ih => exact (stable_step k (m+extra) s c p (by omega)).trans ih

theorem corner_lower (k m B : ℕ) (c : Fin 3) (p : Ray) (box : p≤(B,B,B))
    (accepted : verify (pin k m corner) [] c p=true) : 3*(k+1)≤6*B := by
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
  have table : ∀ c b, slot (frameRead c b).1=(0,0) → b.2.2≠0 := by decide
  have nz := table offset b (Option.some.inj slotEq)
  have used := digit_bound (word pre++[b.1,b.2.1]) (word tail) b.2.2 p nz (by
    rw [← split] at eq
    simpa [word,digits,List.append_assoc] using eq)
  simp only [List.length_append,List.length_cons,List.length_nil,SortedRayRecords.word_size,size] at used
  change p.1≤B ∧ p.2.1≤B ∧ p.2.2≤B at box
  unfold potential mass at used
  omega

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
