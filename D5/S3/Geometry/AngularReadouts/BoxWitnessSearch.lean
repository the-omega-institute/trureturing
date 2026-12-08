/- GID: D5/S3/Geometry/AngularReadouts/BoxWitnessSearch
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BoxWitnessSearch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three coordinate searches with a rectangular feasibility oracle recover the lexicographically least primitive witness in a feasible cube. -/
import D5.S3.Geometry.AngularReadouts.BinaryBoxMinimum

namespace D5.S3.Geometry.AngularReadouts.BoxWitnessSearch
open BlueprintRayAddress SparseSlotOrientations IntervalTape SparsePinnedRay BinaryBoxMinimum
set_option autoImplicit false
variable {n : ℕ}

/-- Each of the three fields is an inclusive upper bound on its coordinate. -/
def rectangular (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) : Bool :=
  decide (∃ r ∈ Finset.Iic box, verify ps ws c r=true)

theorem accepts (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) :
    rectangular ps ws c box=true ↔ ∃ r≤box, verify ps ws c r=true := by
  simp [rectangular]

private theorem monotone (ps : Pins n) (ws : List Window) (c : Fin 3) {p q : Ray} (le : p≤q)
    (yes : rectangular ps ws c p=true) : rectangular ps ws c q=true := by
  obtain ⟨r,box,ok⟩ := (accepts ..).mp yes
  exact (accepts ..).mpr ⟨r,box.trans le,ok⟩

/-- Keep the rectangular queries in issue order, including axes already fixed. -/
def axis (ask : Ray → Bool) (box : ℕ → Ray) (w : ℕ) : ℕ × List Ray :=
  let out := bisect (fun i => ask (box i)) w 0
  (out.1,out.2.map box)

private theorem first_true (ask : Ray → Bool) (box : ℕ → Ray) (B : ℕ)
    (yes : ask (box B)=true) (up : ∀ i j, i≤j → ask (box i)=true → ask (box j)=true) :
    let out := axis ask box B.size
    ask (box out.1)=true ∧ (∀ i, ask (box i)=true → out.1 ≤ i) ∧
      out.2.length=B.size ∧ ∀ r∈out.2, ∃ i, i.size≤B.size ∧ r=box i := by
  have existsYes : ∃ i, ask (box i)=true := ⟨B,yes⟩
  let v := Nat.find existsYes
  have hv : ask (box v)=true := Nat.find_spec existsYes
  have least (j : ℕ) (h : ask (box j)=true) : v≤j := Nat.find_min' existsYes h
  have fit := (least B yes).trans_lt (Nat.lt_size_self B)
  obtain ⟨found,count,range⟩ := recover (fun i => ask (box i)) v B.size 0 (Nat.zero_le _)
    (by simpa using fit) (fun j _ _ => ⟨least j,fun le => up v j le hv⟩)
  dsimp only [axis]
  rw [found,List.length_map,count]
  refine ⟨hv,least,rfl,?_⟩
  intro r hr
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hr
  exact ⟨i,Nat.size_le.mpr (by simpa using (range i mem).2),rfl⟩

def search (ask : Ray → Bool) (B : ℕ) : Ray × List Ray :=
  let x := axis ask (fun i => (i,B,B)) B.size
  let y := axis ask (fun j => (x.1,j,B)) B.size
  let z := axis ask (fun k => (x.1,y.1,k)) B.size
  ((x.1,y.1,z.1),x.2++y.2++z.2)

def lexLeast (p r : Ray) : Prop :=
  p.1≤r.1 ∧ (p.1=r.1 → p.2.1≤r.2.1) ∧ (p.1=r.1 → p.2.1=r.2.1 → p.2.2≤r.2.2)

/-- Given a feasible cap, return an accepted triple and exactly three
    binary searches. Every field of every oracle query fits in B.size bits. -/
theorem witness (ps : Pins n) (ws : List Window) (c : Fin 3) (B : ℕ)
    (yes : BoundedSlotDepth.feasible B ps ws c=true) :
    let out := search (rectangular ps ws c) B
    out.1≤((B,B,B) : Ray) ∧ verify ps ws c out.1=true ∧
      (∀ r≤((B,B,B) : Ray), verify ps ws c r=true → lexLeast out.1 r) ∧
      out.2.length=3*B.size ∧ ∀ r∈out.2, r.1.size≤B.size ∧ r.2.1.size≤B.size ∧ r.2.2.size≤B.size := by
  let ask := rectangular ps ws c
  have initial : ask (B,B,B)=true := (accepts ..).mpr ((BoundedSlotDepth.feasible_iff ..).mp yes)
  let x := axis ask (fun i => (i,B,B)) B.size
  let y := axis ask (fun j => (x.1,j,B)) B.size
  let z := axis ask (fun k => (x.1,y.1,k)) B.size
  obtain ⟨hx,mx,nx,qx⟩ := first_true ask (fun i => (i,B,B)) B initial
    (fun _ _ le => monotone ps ws c ⟨le,le_rfl,le_rfl⟩)
  obtain ⟨hy,my,ny,qy⟩ := first_true ask (fun j => (x.1,j,B)) B hx
    (fun _ _ le => monotone ps ws c ⟨le_rfl,le,le_rfl⟩)
  obtain ⟨hz,mz,nz,qz⟩ := first_true ask (fun k => (x.1,y.1,k)) B hy
    (fun _ _ le => monotone ps ws c ⟨le_rfl,le_rfl,le⟩)
  have xb : x.1≤B := mx B initial
  have yb : y.1≤B := my B hx
  have zb : z.1≤B := mz B hy
  have best (r : Ray) (bound : r≤((B,B,B) : Ray)) (ok : verify ps ws c r=true) :
      lexLeast (x.1,y.1,z.1) r := by
    refine ⟨mx r.1 ((accepts ..).mpr ⟨r,⟨le_rfl,bound.2⟩,ok⟩),?_,?_⟩
    · intro ex
      exact my r.2.1 ((accepts ..).mpr ⟨r,⟨ex.ge,le_rfl,bound.2.2⟩,ok⟩)
    · intro ex ey
      exact mz r.2.2 ((accepts ..).mpr ⟨r,⟨ex.ge,ey.ge,le_rfl⟩,ok⟩)
  obtain ⟨r,bound,ok⟩ := (accepts ..).mp hz
  have close := best r (bound.trans ⟨xb,yb,zb⟩) ok
  have ex : x.1=r.1 := close.1.antisymm bound.1
  have ey : y.1=r.2.1 := (close.2.1 ex).antisymm bound.2.1
  have ez : z.1=r.2.2 := (close.2.2 ex ey).antisymm bound.2.2
  have same : (x.1,y.1,z.1)=r := by rw [ex,ey,ez]
  change _ ∧ verify ps ws c (x.1,y.1,z.1)=true ∧ _ ∧ (x.2++y.2++z.2).length=_ ∧ _
  refine ⟨⟨xb,yb,zb⟩,same ▸ ok,best,?_,?_⟩
  · change x.2.length=B.size at nx
    change y.2.length=B.size at ny
    change z.2.length=B.size at nz
    simp only [List.length_append,nx,ny,nz]; omega
  · intro q hq
    change q∈x.2++y.2++z.2 at hq
    rcases List.mem_append.mp hq with hxy|h
    · rcases List.mem_append.mp hxy with h|h
      · obtain ⟨i,hi,rfl⟩ := qx q h
        exact ⟨hi,le_rfl,le_rfl⟩
      · obtain ⟨i,hi,rfl⟩ := qy q h
        exact ⟨Nat.size_le_size xb,hi,le_rfl⟩
    · obtain ⟨i,hi,rfl⟩ := qz q h
      exact ⟨Nat.size_le_size xb,Nat.size_le_size yb,hi⟩

/-- The triple found at the computed optimum attains that cap, and no
    accepted triple anywhere has a smaller maximum coordinate. -/
theorem optimum_witness (ps : Pins n) (ws : List Window) (c : Fin 3) (B : ℕ)
    (value : (solve ps ws c).1=some B) :
    let r := (search (rectangular ps ws c) B).1
    verify ps ws c r=true ∧ max r.1 (max r.2.1 r.2.2)=B ∧
      ∀ s : Ray, verify ps ws c s=true → B≤max s.1 (max s.2.1 s.2.2) := by
  obtain ⟨_,mins,_⟩ := exact_minimum ps ws c
  obtain ⟨yes,least⟩ := mins B value
  obtain ⟨box,ok,_⟩ := witness ps ws c B yes
  have lower (s : Ray) (accept : verify ps ws c s=true) : B≤max s.1 (max s.2.1 s.2.2) :=
    least _ ((BoundedSlotDepth.feasible_iff ..).mpr
      ⟨s,⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
        (le_max_right ..).trans (le_max_right ..)⟩,accept⟩)
  exact ⟨ok,(max_le box.1 (max_le box.2.1 box.2.2)).antisymm (lower _ ok),lower⟩

end D5.S3.Geometry.AngularReadouts.BoxWitnessSearch
