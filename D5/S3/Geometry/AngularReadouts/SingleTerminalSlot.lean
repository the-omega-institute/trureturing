/- GID: D5/S3/Geometry/AngularReadouts/SingleTerminalSlot
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SingleTerminalSlot
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single last-frame corner constraint after arbitrarily many free frames already forces a coordinate cap linear in frame depth, and an explicit primitive ray attains a matching linear upper bound. -/
import D5.S3.Geometry.AngularReadouts.SparsePinnedRay

namespace D5.S3.Geometry.AngularReadouts.SingleTerminalSlot
open BlueprintRayAddress CanonicalRayTerminal ProjectiveRayTerminal QuotientRayWalk
open IntervalSlotReader IntervalBlueprintSlots SparseSlotOrientations SparsePinnedRay FreeSlotPolynomial
set_option autoImplicit false

/-- A centre doubles spread until absorption; at a corner mass drops enough to
    compensate for any loss of spread. -/
def potential (p : Ray) := 2*mass p-spread p

private theorem decreases (p q : Ray) (d : Fin 4) (h : peel p=some (d,q)) (active : ¬balanced p) :
    potential q < potential p := by
  have hp : positive p := by
    by_contra bad
    obtain ⟨x,y,z⟩ := p
    change ¬(0<x ∧ 0<y ∧ 0<z) at bad
    simp [peel,show x=0 ∨ y=0 ∨ z=0 by omega] at h
  by_cases center : d=0
  · subst d
    obtain ⟨hm,hs⟩ := central_change p q h
    have pos := (zero_spread p hp).not.mpr active
    have le := spread_le q
    simp only [potential,hm,hs] at le ⊢
    omega
  · obtain ⟨x,y,z⟩ := p
    simp only [peel] at h
    split_ifs at h
    all_goals cases h
    all_goals first | contradiction | (simp [potential,mass,spread]; omega)

private theorem active_word (n : ℕ) (p r : Ray) (ds : Word) (walked : walk n p=some (ds,r))
    (h : balanced p) : ds=List.replicate n 0 := by
  induction n generalizing ds with
  | zero => cases walked; rfl
  | succ n ih =>
    simp only [walk,BinaryRayTrace.diagonal p h] at walked
    cases e : walk n p with
    | none => simp [e] at walked
    | some v =>
      obtain ⟨w,q⟩ := v
      simp [e] at walked
      obtain ⟨rfl,rfl⟩ := walked
      rw [List.replicate_succ,ih w e]

/-- If the last digit is noncentral then every preceding step spends at least
    one unit of the initial potential. -/
theorem last_nonzero (ds : Word) (d : Fin 4) (p r : Ray) (nonzero : d≠0)
    (ok : walk (ds.length+1) p=some (ds++[d],r)) : ds.length+1≤potential p := by
  have active : ¬balanced p := by
    intro b
    have eq := active_word _ _ _ _ ok b
    have mem : d ∈ List.replicate (ds.length+1) (0 : Fin 4) := eq ▸ (by simp)
    simp [List.mem_replicate,nonzero] at mem
  induction ds generalizing p with
  | nil =>
    cases e : peel p with
    | none => simp [walk,e] at ok
    | some v => have h := decreases p v.2 v.1 (by simpa using e) active; simp; omega
  | cons a ds ih =>
    rw [walk] at ok
    cases e : peel p with
    | none => simp [e] at ok
    | some v =>
      obtain ⟨b,q⟩ := v
      cases h : walk (ds.length+1) q with
      | none => simp [e,h] at ok
      | some v =>
        obtain ⟨w,s⟩ := v
        simp [e,h] at ok
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok
        have nextActive : ¬balanced q := by
          intro bal
          have eq := active_word _ _ _ _ h bal
          have mem : d ∈ List.replicate (ds.length+1) (0 : Fin 4) := eq ▸ (by simp)
          simp [List.mem_replicate,nonzero] at mem
        have tail := ih q h nextActive
        have step := decreases p q b e active
        simp only [List.length_cons]
        omega

def corner : Name := ⟨(0,0),by decide⟩
def terminal (n : ℕ) : Pins (n+1) := AList.singleton (Fin.last n) corner

private theorem walk_of_read (n : ℕ) (p : Ray) (ds : Word) (h : primitiveRead n p=some ds) :
    ∃ r, walk n p=some (ds,r) := by
  unfold primitiveRead observe at h
  split at h
  · cases e : walk n p with
    | none => simp [e] at h
    | some v =>
      obtain ⟨w,r⟩ := v
      by_cases bal : balanced r <;> simp [e,bal] at h
      exact ⟨r,by rw [h]⟩
  · contradiction

private theorem last_block (ks : List Block) (b : Block) (c : Fin 3) :
    ∃ offset, (gates c (ks++[b]))[ks.length]?=some (frameRead offset b).1 := by
  induction ks generalizing c with
  | nil => exact ⟨c,rfl⟩
  | cons a ks ih => exact ih (frameRead c a).2

/-- n preceding frames are free. A bounded native ray satisfying the last pin
    at any initial offset forces 3(n+1) ≤ 6B. -/
theorem necessary (n B : ℕ) (c : Fin 3) (p : Ray) (box : p≤(B,B,B))
    (ok : verify (terminal n) [] c p=true) : 3*(n+1)≤6*B := by
  obtain ⟨ks,read,_,pins⟩ := (verify_iff ..).mp ok
  have len := ((primitive_iff ..).mp read).1
  rw [SortedRayRecords.word_size] at len
  induction ks using List.reverseRecOn with
  | nil => simp at len
  | append_singleton ks b _ =>
    have count : ks.length=n := by simp at len; omega
    have pin := pins ⟨Fin.last n,corner⟩ (by simp [terminal])
    change ((gates c (ks++[b]))[n]?).map slot=some (0,0) at pin
    obtain ⟨offset,eq⟩ := last_block ks b c
    rw [count] at eq
    rw [eq] at pin
    have table : ∀ c b, slot (frameRead c b).1=(0,0) → b.2.2≠0 := by decide
    have nz := table offset b (Option.some.inj pin)
    let preDigits := word ks ++ [b.1,b.2.1]
    have ds : word (ks++[b])=preDigits++[b.2.2] := by simp [preDigits,word,digits,List.flatMap_append]
    have L : preDigits.length+1=3*(n+1) := by simp [preDigits,SortedRayRecords.word_size,count]; omega
    obtain ⟨r,walked⟩ := walk_of_read _ _ _ read
    rw [ds,← L] at walked
    have bound := last_nonzero preDigits b.2.2 p r nz walked
    rw [L] at bound
    change p.1≤B ∧ p.2.1≤B ∧ p.2.2≤B at box
    obtain ⟨bx,by',bz⟩ := box
    unfold potential mass at bound
    omega

def ray (n : ℕ) : Ray := (6*(n+1)+1,1,1)

private theorem raw (k : ℕ) :
    encode (word (List.replicate k ((1,1,1) : Block)))=(6*k+1,1,1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change lift 1 (lift 1 (lift 1 (encode (word _))))=_
    rw [ih]
    simp [lift,mass]; omega

theorem sufficient (n : ℕ) : verify (terminal n) [] 0 (ray n)=true := by
  let ks := List.replicate (n+1) ((1,1,1) : Block)
  apply (verify_iff ..).mpr
  refine ⟨ks,(primitive_iff ..).mpr ⟨by simp [ks,SortedRayRecords.word_size],?_⟩,
    by simp [SlotCompletion.tests],?_⟩
  · simp [ks,raw,ray,primitive,content]
  · intro x hx
    obtain rfl : x=⟨Fin.last n,corner⟩ := by simpa [terminal] using hx
    have gs (k : ℕ) : gates 0 (List.replicate k ((1,1,1) : Block))=List.replicate k 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ]; exact congrArg (0::·) ih
    simp [ks,gs,corner,readName,slot]

/-- Exact small caps. One additional free frame can reduce the minimum. -/
theorem small_caps (B : ℕ) :
    ((∃ p : Ray, p≤(B,B,B) ∧ verify (terminal 0) [] 0 p=true) ↔ 7≤B) ∧
    ((∃ p : Ray, p≤(B,B,B) ∧ verify (terminal 1) [] 0 p=true) ↔ 5≤B) := by
  have small (n bound : ℕ)
      (reject : ∀ x y z : Fin (bound+1), verify (terminal n) [] 0 (x.val,y.val,z.val)=false)
      (p : Ray) (box : p≤(bound,bound,bound)) : verify (terminal n) [] 0 p=false :=
    reject ⟨p.1,Nat.lt_succ_of_le box.1⟩ ⟨p.2.1,Nat.lt_succ_of_le box.2.1⟩
      ⟨p.2.2,Nat.lt_succ_of_le box.2.2⟩
  constructor
  · constructor
    · rintro ⟨p,box,ok⟩
      by_contra h
      have le : B≤6 := by omega
      rw [small 0 6 (by decide) p (le_trans box ⟨le,le,le⟩)] at ok
      contradiction
    · intro le
      exact ⟨(7,1,1),⟨le,by dsimp; omega,by dsimp; omega⟩,sufficient 0⟩
  · constructor
    · rintro ⟨p,box,ok⟩
      by_contra h
      have le : B≤4 := by omega
      rw [small 1 4 (by decide) p (le_trans box ⟨le,le,le⟩)] at ok
      contradiction
    · intro le
      exact ⟨(3,5,3),⟨by dsimp; omega,le,by dsimp; omega⟩,by decide⟩

end D5.S3.Geometry.AngularReadouts.SingleTerminalSlot
