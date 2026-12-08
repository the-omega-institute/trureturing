/- GID: D5/S3/Geometry/AngularReadouts/MixedStarGaps
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/MixedStarGaps
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mixed directions on a single star give translation-invariant unary and binary difference tests on its leaf residues. -/
import D5.S3.Geometry.AngularReadouts.EdgeBlockPaths

namespace D5.S3.Geometry.AngularReadouts.MixedStarGaps
open EdgeBlockPaths PartialSlotFeasibility FreeSlotPolynomial FixedSlotColoring
set_option autoImplicit false
variable {V : Type}
abbrev Spoke (V : Type) := Bool × V
def ends : Spoke V → Option V × Option V
  | (false,v) => (none,some v)
  | (true,v) => (some v,none)

inductive Gap where
  | one (s : Option Name)
  | two (s t : Option Name)
deriving DecidableEq

def allows : Gap → Fin 9 → Prop
  | .one s, z => step s z
  | .two s t, z => ∃ u : Fin 9, step s u ∧ step t (z-u)

private instance (s : Option Name) (z : Fin 9) : Decidable (step s z) := by
  cases s <;> unfold step <;> infer_instance
instance (g : Gap) (z : Fin 9) : Decidable (allows g z) := by
  cases g <;> simp only [allows] <;> infer_instance

theorem sign (g : Gap) (z : Fin 9) : allows g (-z) ↔ allows g z := by
  have neg (s : Option Name) (x : Fin 9) : step s (-x) ↔ step s x := by
    cases s with
    | none => rfl
    | some s => simp [step,neg_eq_iff_eq_neg,or_comm]
  cases g with
  | one s => exact neg s z
  | two s t =>
    constructor
    · rintro ⟨u,hu,hv⟩
      exact ⟨-u,(neg ..).mpr hu,(neg ..).mp (by rwa [show -(z- -u)= -z-u by abel])⟩
    · rintro ⟨u,hu,hv⟩
      exact ⟨-u,(neg ..).mpr hu,by rwa [show -z- -u= -(z-u) by abel,neg]⟩

structure Check (V : Type) where
  src : Option V
  dst : Option V
  gap : Gap

def value (c : V → Fin 9) : Option V → Fin 9 := fun o => o.elim 0 c
def passes (c : V → Fin 9) (q : Check V) := allows q.gap (value c q.dst-value c q.src)

def checks (m : Mask) : List (Spoke V) → ℕ → Option (Option V) → List (Check V)
  | [], _, _ => []
  | e::es, t, prev =>
    let tail := (⟨none,some e.2,.one (m (t+2))⟩ : Check V)::checks m es (t+3) (some (ends e).2)
    match prev with
    | none => tail
    | some v => ⟨v,(ends e).1,.two (m t) (m (t+1))⟩::tail

private theorem single (m : Mask) (t : ℕ) (c : V → Fin 9) (e : Spoke V) :
    step (m (t+2)) (value c (ends e).2-value c (ends e).1) ↔
      passes c ⟨none,some e.2,.one (m (t+2))⟩ := by
  obtain ⟨side,v⟩ := e
  cases side with
  | false => rfl
  | true => simpa [ends,value,passes,allows] using sign (.one (m (t+2))) (c v)

private theorem gapBlock (m : Mask) (t : ℕ) (x a z : Fin 9) :
    block m t x a z ↔ allows (.two (m t) (m (t+1))) (a-x) ∧ step (m (t+2)) (z-a) := by
  apply and_congr_left'
  constructor
  · rintro ⟨u,l,r⟩
    exact ⟨u-x,l,by rwa [show a-x-(u-x)=a-u by abel]⟩
  · rintro ⟨u,l,r⟩
    exact ⟨u+x,by simpa using l,by rwa [show a-(u+x)=a-x-u by abel]⟩

private theorem rest (m : Mask) (c : V → Fin 9) (h : Fin 9) (es : List (Spoke V)) (t : ℕ) (prev : Option V) :
    (∃ y, walk m (fun o => value c o+h) (es.map ends) t (value c prev+h) y) ↔
    ∀ q ∈ checks m es t (some prev), passes c q := by
  induction es generalizing t prev with
  | nil => simp [walk,checks]
  | cons e es ih =>
    simp only [List.map_cons,walk,exists_and_left,gapBlock,add_sub_add_right_eq_sub,single,ih,checks,List.forall_mem_cons]
    exact and_assoc

/-- The absolute starting residue affects only the first two steps, which can be absorbed
by translating every vertex by a common offset. -/
theorem native [DecidableEq V] (m : Mask) (ss : List (Spoke V)) :
    feasible (n:=3*(ss.map ends).length) (fun j => m j.val) (compile threeSlot (ss.map ends)) ↔
    ∃ c : V → Fin 9, ∀ q ∈ checks m ss 0 none, passes c q := by
  rw [EdgeBlockPaths.native]
  cases ss with
  | nil => simp [walk,checks]
  | cons e es =>
    constructor
    · rintro ⟨p,y,first,tail⟩
      let c v := p (some v)-p none
      have eq (o : Option V) : p o=value c o+p none := by cases o <;> simp [value,c]
      have ps : p=fun o => value c o+p none := funext eq
      have dt := first.2
      change step (m 2) (p (ends e).2-p (ends e).1) at dt
      rw [eq (ends e).2,eq (ends e).1,add_sub_add_right_eq_sub] at dt
      refine ⟨c,?_⟩
      simp only [checks,List.forall_mem_cons]
      exact ⟨(single m 0 c e).mp dt,(rest m c (p none) es 3 (ends e).2).mp ⟨y,by rw [←ps,←eq (ends e).2]; exact tail⟩⟩
    · rintro ⟨c,valid⟩
      obtain ⟨one,more⟩ := List.forall_mem_cons.mp valid
      let a := value c (ends e).1
      let z := value c (ends e).2
      have stepOk := (single m 0 c e).mpr one
      obtain ⟨base,head⟩ := (EdgeBlockPaths.initial m (z-a)).mpr stepOk
      let h := base-a
      have src : a+h=base := by dsimp [h]; abel
      have dst : z+h=z-a+base := by dsimp [h]; abel
      obtain ⟨y,tail⟩ := (rest m c h es 3 (ends e).2).mpr more
      exact ⟨fun o => value c o+h,y,by change block m 0 1 (a+h) (z+h); rwa [src,dst],tail⟩

end D5.S3.Geometry.AngularReadouts.MixedStarGaps
