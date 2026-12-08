/- GID: D5/S3/Geometry/AngularReadouts/BookGraphColumns
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BookGraphColumns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pairing the two physical blocks for each leaf preserves native book-graph feasibility with a guessed seam residue and a fixed relative origin. -/
import D5.S3.Geometry.AngularReadouts.EdgeBlockPaths
import D5.S3.Geometry.AngularReadouts.BookGraphOrders

namespace D5.S3.Geometry.AngularReadouts.BookGraphColumns
open EdgeBlockPaths BookGraphOrders PartialSlotFeasibility FixedSlotColoring
set_option autoImplicit false

/-- The two frame offsets always refer to the original star-first input. At the end the
left endpoint must meet the guessed starting point of the right star. -/
def columns (m : Mask) (a b h : Fin 9) : ℕ → ℕ → ℕ → Fin 9 → Fin 9 → Prop
  | 0, _, _, x, _ => x=h
  | k+1, l, r, x, y => ∃ z, block m l x a z ∧ block m r y b z ∧
      columns m a b h k (l+3) (r+3) z z

private def row (m : Mask) (a : Fin 9) : List (Fin 9) → ℕ → Fin 9 → Fin 9 → Prop
  | [], _, x, y => x=y
  | z::zs, t, x, y => block m t x a z ∧ row m a zs (t+3) z y

private theorem rows (m : Mask) (a b h : Fin 9) (k l r : ℕ) (x y : Fin 9) :
    columns m a b h k l r x y ↔ ∃ zs : List (Fin 9), zs.length=k ∧
      row m a zs l x h ∧ ∃ f, row m b zs r y f := by
  induction k generalizing l r x y with
  | zero => simp [columns,row]
  | succ k ih =>
    constructor
    · rintro ⟨z,left,right,next⟩
      obtain ⟨zs,len,h₁,f,h₂⟩ := (ih ..).mp next
      exact ⟨z::zs,by simp [len],⟨left,h₁⟩,f,right,h₂⟩
    · rintro ⟨zs,len,left,f,right⟩
      cases zs with
      | nil => simp at len
      | cons z zs =>
        exact ⟨z,left.1,right.1,(ih ..).mpr ⟨zs,by simpa using len,left.2,f,right.2⟩⟩

private theorem spokes {k : ℕ} (m : Mask) (c : Fin (k+2) → Fin 9) (a : Fin (k+2))
    (xs : List (Fin k)) (t : ℕ) (x y : Fin 9) :
    walk m c (fan a xs) t x y ↔ row m (c a) (xs.map fun i => c (leaf i)) t x y := by
  induction xs generalizing t x with
  | nil => rfl
  | cons i xs ih => exact and_congr_right' (ih ..)

private theorem stages (m : Mask) (k : ℕ) (c : Fin (k+2) → Fin 9) (y : Fin 9) :
    walk m c (grouped k) 0 1 y ↔ block m 0 1 (c 0) (c (b k)) ∧
      ∃ h, row m (c 0) ((List.finRange k).map fun i => c (leaf i)) 3 (c (b k)) h ∧
        row m (c (b k)) ((List.finRange k).map fun i => c (leaf i)) (3+3*k) h y := by
  change (_ ∧ walk m c (fan 0 (List.finRange k) ++ fan (b k) (List.finRange k)) 3 _ _) ↔ _
  have len : (fan 0 (List.finRange k)).length=k := by simp [fan]
  simp only [EdgeBlockPaths.append,spokes,len]

private theorem absolute (m : Mask) (k : ℕ) :
    feasible (n:=3*(grouped k).length) (fun i => m i.val) (compile threeSlot (grouped k)) ↔
      ∃ a b h : Fin 9, block m 0 1 a b ∧ columns m a b h k 3 (3+3*k) b h := by
  rw [EdgeBlockPaths.native]
  constructor
  · rintro ⟨c,y,hw⟩
    obtain ⟨first,h,left,right⟩ := (stages ..).mp hw
    exact ⟨_,_,h,first,(rows ..).mpr ⟨_,by simp,left,y,right⟩⟩
  · rintro ⟨a,b',h,first,cols⟩
    obtain ⟨zs,len,left,y,right⟩ := (rows ..).mp cols
    let c : Fin (k+2) → Fin 9 := Fin.cases a (Fin.cases b' (fun i => zs[i.val]'(by rw [len]; exact i.isLt)))
    have eq : (List.finRange k).map (fun i => c (leaf i))=zs := by
      apply List.ext_getElem
      · simp [len]
      · intro j hj hz; simp [c,leaf,List.getElem_finRange]
    refine ⟨c,y,(stages ..).mpr ⟨first,h,?_,?_⟩⟩ <;> rwa [eq]

private theorem translate (m : Mask) (a b h q : Fin 9) (k l r : ℕ) (x y : Fin 9) :
    columns m (a+q) (b+q) (h+q) k l r (x+q) (y+q) ↔ columns m a b h k l r x y := by
  induction k generalizing l r x y with
  | zero => simp [columns]
  | succ k ih =>
    constructor
    · rintro ⟨z,u,v,w⟩
      let z' := z-q
      have eq : z'+q=z := sub_add_cancel ..
      rw [←eq] at u v w
      exact ⟨z',(slide ..).mp u,(slide ..).mp v,(ih ..).mp w⟩
    · rintro ⟨z,u,v,w⟩
      exact ⟨z+q,(slide ..).mpr u,(slide ..).mpr v,(ih ..).mpr w⟩

private theorem init (m : Mask) (d : Fin 9) :
    (∃ a : Fin 9, block m 0 1 a (d+a)) ↔ step (m 2) d := by
  constructor
  · rintro ⟨a,_,endStep⟩
    simpa using endStep
  · intro ok
    have choice (i : ℕ) : ∃ z : Fin 9, step (m i) z := by
      cases eq : m i with
      | none => exact ⟨0,trivial⟩
      | some s => exact ⟨delta s,Or.inl rfl⟩
    obtain ⟨u,hu⟩ := choice 0
    obtain ⟨v,hv⟩ := choice 1
    exact ⟨v+(u+1),⟨u+1,by simpa using hu,by simpa using hv⟩,by simpa using ok⟩

/-- Exact column test, also for free slots and for the empty leaf list. -/
theorem native (m : Mask) (k : ℕ) :
    feasible (n:=3*(grouped k).length) (fun i => m i.val) (compile threeSlot (grouped k)) ↔
      ∃ d h : Fin 9, step (m 2) d ∧ columns m 0 d h k 3 (3+3*k) d h := by
  rw [absolute]
  constructor
  · rintro ⟨a,b,h,first,col⟩
    refine ⟨b-a,h-a,(init m _).mp ⟨a,by simpa using first⟩,?_⟩
    apply (translate m 0 (b-a) (h-a) a ..).mp
    simpa using col
  · rintro ⟨d,h,ok,col⟩
    obtain ⟨a,ha⟩ := (init m d).mpr ok
    exact ⟨a,d+a,h+a,ha,by simpa using (translate m 0 d h a ..).mpr col⟩

end D5.S3.Geometry.AngularReadouts.BookGraphColumns
