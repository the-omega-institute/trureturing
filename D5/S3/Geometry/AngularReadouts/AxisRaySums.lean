/- GID: D5/S3/Geometry/AngularReadouts/AxisRaySums
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AxisRaySums
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cycling a rectangle and its offset preserves the entire ordered tape of every accepted primitive direction. A shared-table sum can always put the largest coordinate first. -/
import D5.S3.Geometry.AngularReadouts.SectionRayPolynomial

namespace D5.S3.Geometry.AngularReadouts.AxisRaySums
open BlueprintRayAddress ProjectiveRayTerminal SortedRayRecords IntervalBlueprintSlots IntervalSlotReader
open SparseSlotOrientations SparsePinnedRay IntervalTape PrimitiveGateReduction RectangularRayQueries GateOffsetRotation
open SectionRayBoxSum
set_option autoImplicit false
variable {n : ℕ}

private theorem cycle_inj : Function.Injective cycle := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ eq
  simpa [cycle,and_comm,and_left_comm,and_assoc] using eq

theorem verify_cycle (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray) :
    verify ps ws (c+1) (cycle p)=verify ps ws c p := by
  apply Bool.eq_iff_iff.mpr
  simp only [gate_witness,address_succ,cycle_inj.eq_iff]

/-- A score can read each ordered frame separately. Failed native queries give zero. -/
def score {R : Type*} [Zero R] (f : List Gate → R) (ps : Pins n) (ws : List Window) (c : Fin 3)
    (p : Ray) : R :=
  if verify ps ws c p then
    ((primitiveRead (3*n) p).bind fun ds => (parse ds).map fun bs => f (gates c bs)).getD 0 else 0

theorem score_address {R : Type*} [Zero R] (f : List Gate → R) (ps : Pins n) (ws : List Window)
    (c : Fin 3) (gs : List Gate) (len : gs.length=n) (yes : verify ps ws c (address c gs)=true) :
    score f ps ws c (address c gs)=f gs := by
  have read := (primitive_iff (3*n) (address c gs) (word (blocksFor c gs))).mpr ⟨by rw [size,len],rfl⟩
  simp [score,yes,read,parse_word,gates_blocksFor]

theorem score_cycle {R : Type*} [Zero R] (f : List Gate → R) (ps : Pins n) (ws : List Window)
    (c : Fin 3) (p : Ray) : score f ps ws (c+1) (cycle p)=score f ps ws c p := by
  have same := verify_cycle ps ws c p
  by_cases yes : verify ps ws c p=true
  · obtain ⟨gs,len,eq,_,_⟩ := (gate_witness ..).mp yes
    rw [eq,←address_succ] at same ⊢
    rw [eq] at yes
    rw [score_address _ _ _ _ _ len (same.trans yes),score_address _ _ _ _ _ len yes]
  · simp [score,same,yes]

variable {R : Type*} [CommSemiring R]

theorem box_cycle {A : Type*} [AddCommMonoid A] (f : List Gate → A) (ps : Pins n) (ws : List Window)
    (c : Fin 3) (b : Ray) :
    ∑ p ∈ Finset.Iic b, score f ps ws c p =
      ∑ p ∈ Finset.Iic (cycle b), score f ps ws (c+1) p := by
  apply Finset.sum_bij (fun p _ => cycle p)
  · intro p hp
    obtain ⟨x,y,z⟩ := Finset.mem_Iic.mp hp
    exact Finset.mem_Iic.mpr ⟨y,z,x⟩
  · exact fun _ _ _ _ eq => cycle_inj eq
  · rintro ⟨x,y,z⟩ hp
    obtain ⟨hx,hy,hz⟩ := Finset.mem_Iic.mp hp
    exact ⟨(z,x,y),Finset.mem_Iic.mpr ⟨hz,hx,hy⟩,rfl⟩
  · exact fun p _ => (score_cycle f ps ws c p).symm

/-- Move the largest upper bound into the counted coordinate. Ties prefer x, then y. -/
def orient (c : Fin 3) (b : Ray) : Fin 3 × Ray :=
  if b.2.1≤b.1 ∧ b.2.2≤b.1 then (c,b)
  else if b.2.2≤b.2.1 then (c+1,cycle b) else (c+1+1,cycle (cycle b))

theorem largest (c : Fin 3) (b : Ray) :
    let q := (orient c b).2
    q.2.1≤q.1 ∧ q.2.2≤q.1 := by
  obtain ⟨x,y,z⟩ := b
  simp only [orient,cycle]
  split_ifs <;> dsimp only <;> omega

theorem sum_orient {A : Type*} [AddCommMonoid A] (f : List Gate → A) (ps : Pins n)
    (ws : List Window) (c : Fin 3) (b : Ray) :
    ∑ p ∈ Finset.Iic b, score f ps ws c p =
      ∑ p ∈ Finset.Iic (orient c b).2, score f ps ws (orient c b).1 p := by
  unfold orient
  split
  · rfl
  · split
    · exact box_cycle ..
    · exact (box_cycle f ps ws c b).trans (box_cycle ..)

def weighted (row : Slot → R) (ps : Pins n) (ws : List Window) (c : Fin 3) (b : Ray) :=
  let (offset,q) := orient c b
  compute row ps ws offset q.1 q.2.1 q.2.2

theorem exact_weight (row : Slot → R) (ps : Pins n) (ws : List Window) (c : Fin 3) (b : Ray) :
    weighted row ps ws c b=∑ p ∈ Finset.Iic b, native row ps ws c p := by
  change compute row ps ws (orient c b).1 _ _ _=_
  rw [exact_box]
  exact (sum_orient (fun gs => SlotWeightFilter.term (List.replicate n row) (gs.map slot)) ps ws c b).symm

theorem count (ps : Pins n) (ws : List Window) (c : Fin 3) (b : Ray) :
    weighted (fun _ => (1:ℕ)) ps ws c b=(SectionRayPolynomial.witnesses ps ws c b.1 b.2.1 b.2.2).card := by
  rw [exact_weight,←exact_box]
  exact SectionRayPolynomial.unit_count ℕ ps ws c _ _ _

theorem decision (ps : Pins n) (ws : List Window) (c : Fin 3) (b : Ray) :
    decide (0<weighted (fun _ => (1:ℕ)) ps ws c b)=BoxWitnessSearch.rectangular ps ws c b := by
  apply Bool.eq_iff_iff.mpr
  rw [count,decide_eq_true_eq,Finset.card_pos,BoxWitnessSearch.accepts]
  simp [SectionRayPolynomial.witnesses,Finset.Nonempty]

end D5.S3.Geometry.AngularReadouts.AxisRaySums
