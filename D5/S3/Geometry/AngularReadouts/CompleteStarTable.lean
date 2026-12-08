/- GID: D5/S3/Geometry/AngularReadouts/CompleteStarTable
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CompleteStarTable
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The binary sign constraints of a complete mixed-star word have fixed endpoints and read at most four named frames each. -/
import D5.S3.Geometry.AngularReadouts.MixedStarParity
import D5.S3.Geometry.AngularReadouts.BinaryTableElimination

namespace D5.S3.Geometry.AngularReadouts.CompleteStarTable
open FreeSlotPolynomial PartialSlotFeasibility FixedSlotColoring MixedStarGaps MixedStarParity
set_option autoImplicit false
variable {V : Type} [DecidableEq V]

/-- On a complete word, the first spoke naming each radius depends only on the geometry. -/
private def first : List (Spoke V) → ℕ → V → Option ℕ
  | [],_,_ => none
  | e::es,t,v => if e.2=v then some (t+2) else first es (t+3) v

private theorem pin_first (w : ℕ → Name) (ss : List (Spoke V)) (t : ℕ) (v : V) :
    pin (fun i => some (w i)) ss t v = (first ss t v).map w := by
  induction ss generalizing t with
  | nil => rfl
  | cons e es ih => by_cases eq : e.2=v <;> simp [pin,first,eq,ih]

structure Row (V : Type) where
  src : Option V
  dst : Option V
  start : ℕ
  single : Bool

def rows : List (Spoke V) → ℕ → Option (Option V) → List (Row V)
  | [],_,_ => []
  | e::es,t,prev =>
    let rest := ⟨none,some e.2,t+2,true⟩ :: rows es (t+3) (some (ends e).2)
    match prev with
    | none => rest
    | some v => ⟨v,(ends e).1,t,false⟩ :: rest

def gap (single : Bool) (s t : Name) : Gap :=
  if single then .one (some s) else .two (some s) (some t)

private def readRow (w : ℕ → Name) (r : Row V) : Check V :=
  ⟨r.src,r.dst,gap r.single (w r.start) (w (r.start+1))⟩

omit [DecidableEq V] in
private theorem read_all (w : ℕ → Name) (ss : List (Spoke V)) (t : ℕ) (prev : Option (Option V)) :
    (rows ss t prev).map (readRow w) = checks (fun i => some (w i)) ss t prev := by
  induction ss generalizing t prev with
  | nil => rfl
  | cons e es ih => cases prev <;> simp [rows,checks,readRow,gap,ih]

omit [DecidableEq V] in
theorem row_count (ss : List (Spoke V)) (t : ℕ) (prev : Option (Option V)) :
    (rows ss t prev).length ≤ 2*ss.length := by
  induction ss generalizing t prev with
  | nil => simp [rows]
  | cons e es ih =>
    have := ih (t+3) (some (ends e).2)
    cases prev <;> simp only [rows,List.length_cons] <;> omega

private def location (ss : List (Spoke V)) (o : Option V) := o.bind (first ss 0)
private def radial (pos : Option ℕ) (s : Name) : Fin 9 := if pos.isSome then delta s else 0

private theorem value_at (ss : List (Spoke V)) (w : ℕ → Name) (o : Option V) :
    value (radius (fun i => some (w i)) ss) o =
      radial (location ss o) (w ((location ss o).getD 0)) := by
  cases o with
  | none => rfl
  | some v =>
    simp only [location,Option.bind_some,value,Option.elim_some,radius,pin_first]
    cases first ss 0 v <;> rfl

def positions (ss : List (Spoke V)) (r : Row V) : Fin 4 → ℕ :=
  ![(location ss r.src).getD 0,(location ss r.dst).getD 0,r.start,r.start+1]

def localTest (ss : List (Spoke V)) (r : Row V) (a b : Bool) (w : Fin 4 → Name) : Bool :=
  let u := radial (location ss r.src) (w 0)
  let v := radial (location ss r.dst) (w 1)
  let g := gap r.single (w 2) (w 3)
  if (r.src.isSome && a) = (r.dst.isSome && b) then decide (allows g (v-u))
    else decide (allows g (-v-u))

private theorem agrees (ss : List (Spoke V)) (w : ℕ → Name) (r : Row V) (f : Option V → Bool) :
    localTest ss r (f r.src) (f r.dst) (w ∘ positions ss r) = true ↔
      holds (fun v => f (some v)) (reduce (radius (fun i => some (w i)) ss) (readRow w r)) := by
  have atEnd (o : Option V) : bit (fun v => f (some v)) o = (o.isSome && f o) := by cases o <;> rfl
  simp only [localTest,holds,readRow,reduce,atEnd,value_at,Function.comp_apply]
  rfl

def entry (ss : List (Spoke V)) (w : ℕ → Name) (u v : Option V) (a b : Bool) :=
  (rows ss 0 none).all fun r =>
    if r.src=u ∧ r.dst=v then localTest ss r a b (w ∘ positions ss r) else true

theorem feasible_iff (ss : List (Spoke V)) (w : ℕ → Name) :
    feasible (n:=3*(ss.map ends).length) (fun i => some (w i.val)) (compile threeSlot (ss.map ends)) ↔
      ∃ f : Option V → Bool, ∀ u v, entry ss w u v (f u) (f v) = true := by
  rw [reduction (fun i => some (w i)) ss (complete_covered _ _ 0 (fun _ => rfl)),← read_all w ss 0 none]
  simp only [List.forall_mem_map]
  constructor
  · rintro ⟨f,h⟩
    let z := bit f
    have back (v : V) : z (some v) = f v := rfl
    refine ⟨z,fun u v => List.all_eq_true.mpr (fun r hr => ?_)⟩
    by_cases e : r.src=u ∧ r.dst=v
    · obtain ⟨rfl,rfl⟩ := e
      simpa only [and_self,ite_true] using
        (agrees ss w r z).mpr (by simpa only [back] using h r hr)
    · simp [e]
  · rintro ⟨f,h⟩
    refine ⟨fun v => f (some v),fun r hr => (agrees ss w r f).mp ?_⟩
    simpa using (List.all_eq_true.mp (h r.src r.dst) r hr)

end D5.S3.Geometry.AngularReadouts.CompleteStarTable
