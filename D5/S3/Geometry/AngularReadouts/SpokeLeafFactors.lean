/- GID: D5/S3/Geometry/AngularReadouts/SpokeLeafFactors
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SpokeLeafFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: In any directed spoke order after the shared edge, native feasibility separates over leaves. A named third frame fixes one anchor difference up to a simultaneous sign change. -/
import D5.S3.Geometry.AngularReadouts.BookGraphColumns

namespace D5.S3.Geometry.AngularReadouts.SpokeLeafFactors
open EdgeBlockPaths BookGraphOrders PartialSlotFeasibility FreeSlotPolynomial FixedSlotColoring
set_option autoImplicit false
variable {k : ℕ}
abbrev Spoke (k : ℕ) := Bool × Fin k

private def hub (d : Fin 9) (right : Bool) : Fin 9 := if right then d else 0
private def vertex (right : Bool) : Fin (k+2) := if right then b k else 0
def edges (ss : List (Spoke k)) : List (Fin (k+2) × Fin (k+2)) :=
  (0,b k)::ss.map fun s => (vertex s.1,leaf s.2)

inductive Test where
  | incoming (frame : ℕ) (right : Bool)
  | outgoing (frame : ℕ) (right : Bool)
deriving DecidableEq

/-- The first connector follows b. Later connectors follow the preceding spoke's leaf. -/
def tests : List (Spoke k) → ℕ → Option (Fin k) → List (Option (Fin k) × Test)
  | [], _, _ => []
  | (side,i)::ss,t,prev => (prev,.incoming t side)::(some i,.outgoing (t+2) side)::tests ss (t+3) (some i)

def allows (m : Mask) (d z : Fin 9) : Test → Prop
  | .incoming t side => ∃ u : Fin 9, step (m t) (u-z) ∧ step (m (t+1)) (hub d side-u)
  | .outgoing t side => step (m t) (z-hub d side)

private def value (d : Fin 9) (f : Fin k → Fin 9) : Option (Fin k) → Fin 9
  | none => d
  | some i => f i

private theorem readSpokes (m : Mask) (ss : List (Spoke k)) (c : Fin (k+2) → Fin 9)
    (a d : Fin 9) (f : Fin k → Fin 9) (atHub : ∀ r, c (vertex r)=hub d r+a)
    (atLeaf : ∀ i, c (leaf i)=f i+a) (t : ℕ) (prev : Option (Fin k)) :
    (∃ y, walk m c (ss.map fun s => (vertex s.1,leaf s.2)) t (value d f prev+a) y) ↔
    ∀ p ∈ tests ss t prev, allows m d (value d f p.1) p.2 := by
  induction ss generalizing t prev with
  | nil => simp [walk,tests]
  | cons s ss ih =>
    obtain ⟨side,i⟩ := s
    simp only [List.map_cons,walk,exists_and_left,atHub,atLeaf,slide,tests,List.forall_mem_cons]
    change (_ ∧ ∃ y, walk m c _ (t+3) (value d f (some i)+a) y) ↔ _
    rw [ih]
    exact and_assoc

private theorem relative (m : Mask) (ss : List (Spoke k)) :
    feasible (n:=3*(edges ss).length) (fun i => m i.val) (compile threeSlot (edges ss)) ↔
    ∃ d : Fin 9, step (m 2) d ∧ ∃ f : Fin k → Fin 9,
      ∀ p ∈ tests ss 3 none, allows m d (value d f p.1) p.2 := by
  rw [EdgeBlockPaths.native]
  constructor
  · rintro ⟨c,y,head,tail⟩
    let a := c 0
    let d := c (b k)-a
    let f := fun i => c (leaf i)-a
    have atHub (r : Bool) : c (vertex r)=hub d r+a := by cases r <;> simp [vertex,hub,d,a]
    have atLeaf (i) : c (leaf i)=f i+a := by simp [f]
    refine ⟨d,(initial m _).mp ⟨a,by simpa [a,d] using head⟩,f,?_⟩
    exact (readSpokes m ss c a d f atHub atLeaf 3 none).mp ⟨y,by simpa [value,d] using tail⟩
  · rintro ⟨d,ok,f,pass⟩
    obtain ⟨a,head⟩ := (initial m d).mpr ok
    let c : Fin (k+2) → Fin 9 := Fin.cases a (Fin.cases (d+a) (fun i => f i+a))
    have atHub (r : Bool) : c (vertex r)=hub d r+a := by cases r with
      | false => exact (zero_add a).symm
      | true => rfl
    obtain ⟨y,tail⟩ := (readSpokes m ss c a d f atHub (fun _ => rfl) 3 none).mpr pass
    exact ⟨c,y,head,tail⟩

/-- All the tests with a specified owner, evaluated at one common residue. -/
def fits (ts : List (Option (Fin k) × Test)) (m : Mask) (d : Fin 9) (owner : Option (Fin k)) (z : Fin 9) :=
  ∀ q, (owner,q) ∈ ts → allows m d z q

def independent (ss : List (Spoke k)) (m : Mask) (d : Fin 9) :=
  let ts := tests ss 3 none
  fits ts m d none d ∧ ∀ i, ∃ z, fits ts m d (some i) z

theorem feasible_iff (ss : List (Spoke k)) (m : Mask) :
    feasible (n:=3*(edges ss).length) (fun i => m i.val) (compile threeSlot (edges ss)) ↔
    ∃ d, step (m 2) d ∧ independent ss m d := by
  rw [relative]
  apply exists_congr
  intro d
  apply and_congr_right'
  constructor
  · rintro ⟨f,ok⟩
    exact ⟨fun q h => ok (none,q) h,fun i => ⟨f i,fun q h => ok (some i,q) h⟩⟩
  · rintro ⟨base,leaves⟩
    choose f good using leaves
    refine ⟨f,?_⟩
    rintro ⟨_|i,q⟩ h
    · exact base _ h
    · exact good i _ h

private theorem symmetric (s : Option Name) (x : Fin 9) : step s (-x) ↔ step s x := by
  cases s with
  | none => rfl
  | some s => simp [step,neg_eq_iff_eq_neg,or_comm]

theorem reflect (m : Mask) (d z : Fin 9) (q : Test) : allows m (-d) (-z) q ↔ allows m d z q := by
  have hubNeg (r) : hub (-d) r= -hub d r := by cases r <;> simp [hub]
  cases q with
  | outgoing t r =>
    simp only [allows,hubNeg,show -z- -hub d r= -(z-hub d r) by abel,symmetric]
  | incoming t r =>
    simp only [allows,hubNeg]
    constructor
    · rintro ⟨u,h,g⟩
      refine ⟨-u,(symmetric ..).mp ?_,(symmetric ..).mp ?_⟩
      · rwa [show -(-u-z)=u- -z by abel]
      · rwa [show -(hub d r- -u)= -hub d r-u by abel]
    · rintro ⟨u,h,g⟩
      refine ⟨-u,?_,?_⟩
      · rwa [show -u- -z= -(u-z) by abel,symmetric]
      · rwa [show -hub d r- -u= -(hub d r-u) by abel,symmetric]

private theorem reverseSign (ss : List (Spoke k)) (m : Mask) (d : Fin 9) :
    independent ss m (-d) → independent ss m d := by
  rintro ⟨base,leaves⟩
  refine ⟨fun q h => (reflect m d d q).mp (base q h),?_⟩
  intro i
  obtain ⟨z,hz⟩ := leaves i
  exact ⟨-z,fun q h => (reflect m d (-z) q).mp (by simpa using hz q h)⟩

/-- One visible name fixes the sign convention even if every other slot is free. -/
theorem pinned (ss : List (Spoke k)) (m : Mask) (s : Name) (atHead : m 2=some s) :
    feasible (n:=3*(edges ss).length) (fun i => m i.val) (compile threeSlot (edges ss)) ↔
    independent ss m (delta s) := by
  rw [feasible_iff,atHead]
  constructor
  · rintro ⟨d,hd,ok⟩
    rcases hd with rfl|rfl
    · exact ok
    · exact reverseSign ss m _ ok
  · exact fun h => ⟨delta s,Or.inl rfl,h⟩

end D5.S3.Geometry.AngularReadouts.SpokeLeafFactors
