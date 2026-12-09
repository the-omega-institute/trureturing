/- GID: D5/S3/Geometry/AngularReadouts/ColorFullEdgeWire
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ColorFullEdgeWire
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every saturated color automatically permits all three colors on that pair. Two oriented copies realize an arbitrary selected conflict on graph edges that carry all three colors, with a unique extension. -/
import D5.S3.Geometry.AngularReadouts.ColorSameLayerExpansion

namespace D5.S3.Geometry.AngularReadouts.ColorFullEdgeWire
set_option autoImplicit false

open ColorSameLayerWire ColorSameLayerExpansion
def fullEdge (p q : Row) := ∀ k, good (1-p k-q k)

theorem full_of_tight {p q : Row} (hp : simplex p) (hq : simplex q) (i : C) (hit : p i+q i=1) :
    fullEdge p q := by
  have sp : p 0+p 1+p 2=1 := by simpa [Fin.sum_univ_three] using hp.2
  have sq : q 0+q 1+q 2=1 := by simpa [Fin.sum_univ_three] using hq.2
  intro k
  have same (i : C) (eq : p i+q i=1) : good (1-p i-q i) := by
    rw [show 1-p i-q i=0 by linear_combination -eq]; simp [good]
  have other (i j k : C) (eq : p i+q i=1) (s : p i+p j+p k=1) (t : q i+q j+q k=1) :
      good (1-p j-q j) := by
    rw [show 1-p j-q j=p k+q k by linear_combination eq-s-t]
    exact good_add (hp.1 k) (hq.1 k)
  fin_cases i <;> fin_cases k
  · exact same 0 hit
  · exact other 0 1 2 hit sp sq
  · exact other 0 2 1 hit (by linear_combination sp) (by linear_combination sq)
  · exact other 1 0 2 hit (by linear_combination sp) (by linear_combination sq)
  · exact same 1 hit
  · exact other 1 2 0 hit (by linear_combination sp) (by linear_combination sq)
  · exact other 2 0 1 hit (by linear_combination sp) (by linear_combination sq)
  · exact other 2 1 0 hit (by linear_combination sp) (by linear_combination sq)
  · exact same 2 hit

def fullWire (σ : Equiv.Perm C) (p : Row) (g : Bool → Row) :=
  wire σ (p (σ 0)) g ∧ fullEdge p (g false) ∧ fullEdge (g false) (g true)

theorem wire_iff (σ : Equiv.Perm C) {p : Row} (h : simplex p) (g : Bool → Row) :
    fullWire σ p g ↔ wire σ (p (σ 0)) g := by
  refine ⟨And.left,fun w => ⟨w,full_of_tight h (w.1 _) _ w.2.1,
    full_of_tight (w.1 _) (w.1 _) _ w.2.2.1⟩⟩

-- In physical order σ 0, σ 1, σ 2 the two exposed rows are
-- (1-x,0,x) and (0,1-y,y). Their third color tests the source edge.
def leftColors (σ : Equiv.Perm C) := (Equiv.swap 1 2).trans σ
def rightColors (σ : Equiv.Perm C) := ((Equiv.swap 0 1).trans (Equiv.swap 0 2)).trans σ

private theorem left_input (σ : Equiv.Perm C) : leftColors σ 0=σ 0 := by simp [leftColors,Equiv.swap_apply_def]
private theorem right_input (σ : Equiv.Perm C) : rightColors σ 0=σ 1 := by simp [rightColors,Equiv.swap_apply_def]

def localSystem (σ : Equiv.Perm C) (mark : Bool) (p q : Row) (g : Bool → Bool → Row) :=
  fullWire (leftColors σ) p (g false) ∧ fullWire (rightColors σ) q (g true) ∧
  fullEdge (g false false) (g true false) ∧
  (mark=true → g false false (σ 2)+g true false (σ 2)=1)

def liftRows (σ : Equiv.Perm C) (p q : Row) (b : Bool) : Bool → Row :=
  if b then fill (rightColors σ) (q (σ 1)) else fill (leftColors σ) (p (σ 0))

private theorem middle (σ : Equiv.Perm C) {x y : A} (hx : good x) (hy : good y) (mark : Bool) :
    let l := fill (leftColors σ) x false
    let r := fill (rightColors σ) y false
    fullEdge l r ∧ (mark=true → l (σ 2)+r (σ 2)=1) ↔ edge mark x y := by
  dsimp only
  have atColor (i : C) : 1-fill (leftColors σ) x false (σ i)-fill (rightColors σ) y false (σ i)=
      (![x,y,1-x-y] : C → A) i := by
    fin_cases i <;> simp [fill,leftColors,rightColors,Equiv.swap_apply_def]
  have target : fill (leftColors σ) x false (σ 2)+fill (rightColors σ) y false (σ 2)=x+y := by
    simp [fill,leftColors,rightColors]
  rw [target]
  have all : fullEdge (fill (leftColors σ) x false) (fill (rightColors σ) y false) ↔ good (1-x-y) := by
    constructor
    · intro h; have hh := h (σ 2); rw [atColor] at hh; exact hh
    · intro h k
      obtain ⟨i,rfl⟩ := σ.surjective k
      rw [atColor]; fin_cases i <;> first | exact hx | exact hy | exact h
  rw [all]
  cases mark
  · simp [edge]
  · simp only [edge,ite_true,forall_const]
    exact ⟨And.right,fun eq => ⟨by rw [show 1-x-y=0 by linear_combination -eq]; simp [good],eq⟩⟩

theorem exact {p q : Row} (hp : simplex p) (hq : simplex q) (σ : Equiv.Perm C) (mark : Bool)
    (g : Bool → Bool → Row) : localSystem σ mark p q g ↔
    edge mark (p (σ 0)) (q (σ 1)) ∧ g=liftRows σ p q := by
  let x := p (σ 0)
  let y := q (σ 1)
  have bridge := middle σ (hp.1 (σ 0)) (hq.1 (σ 1)) mark
  constructor
  · rintro ⟨l,r,both,hit⟩
    have leq := unique l.1
    have req := unique r.1
    rw [left_input] at leq
    rw [right_input] at req
    refine ⟨bridge.mp (by simpa only [←leq,←req] using And.intro both hit),?_⟩
    funext b; cases b
    · exact leq
    · exact req
  · rintro ⟨ok,rfl⟩
    have h := bridge.mpr ok
    refine ⟨(wire_iff _ hp _).mpr ?_,(wire_iff _ hq _).mpr ?_,h.1,h.2⟩
    · rw [left_input]; exact fill_wire _ (hp.1 _) (complement_good hp _)
    · rw [right_input]; exact fill_wire _ (hq.1 _) (complement_good hq _)


end D5.S3.Geometry.AngularReadouts.ColorFullEdgeWire
