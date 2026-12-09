/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantThirdsLink
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantThirdsLink
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A twelve-vertex graph has two permitted three-colorings once two colors on one additional edge are forbidden. Two designated color indicators copy one bit with a unique Boolean extension. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantOccurrenceCopy

namespace D5.S3.Geometry.AngularReadouts.KleinOctantThirdsLink
open KleinOctantOccurrenceCopy ExactOneRookBlocks
set_option autoImplicit false
abbrev Vertex := Fin 12
abbrev Color := Fin 3
abbrev Edge := Fin 71
def forbid : Edge → Vertex × Vertex × Color :=
  ![(1,2,0),(1,2,1),(1,2,2),(1,5,0),(1,5,1),
    (1,5,2),(1,7,0),(1,7,1),(1,7,2),(1,11,0),
    (1,11,1),(1,11,2),(0,2,0),(0,2,1),(0,2,2),
    (0,5,0),(0,5,1),(0,5,2),(0,6,0),(0,6,1),
    (0,6,2),(0,11,0),(0,11,1),(0,11,2),(2,9,0),
    (2,9,1),(2,9,2),(2,10,0),(2,10,1),(2,10,2),
    (3,4,0),(3,4,1),(3,4,2),(3,5,0),(3,5,1),
    (3,5,2),(3,7,0),(3,7,1),(3,7,2),(3,10,0),
    (3,10,1),(3,10,2),(4,6,0),(4,6,1),(4,6,2),
    (4,9,0),(4,9,1),(4,9,2),(4,11,0),(4,11,1),
    (4,11,2),(5,9,0),(5,9,1),(5,9,2),(6,8,0),
    (6,8,1),(6,8,2),(7,8,0),(7,8,1),(7,8,2),
    (8,9,0),(8,9,1),(8,9,2),(8,10,0),(8,10,1),
    (8,10,2),(10,11,0),(10,11,1),(10,11,2),(1,6,0),
    (1,6,1)]
def coord (v : Vertex) (i : Color) : Fin 107 := finSumFinEquiv (.inl (finProdFinEquiv (v,i)) : Fin 36 ⊕ Fin 71)
def slack (e : Edge) : Fin 107 := finSumFinEquiv (.inr e : Fin 36 ⊕ Fin 71)
def vertexRow (v : Vertex) : Fin 83 := finSumFinEquiv (.inl v : Vertex ⊕ Edge)
def edgeRow (e : Edge) : Fin 83 := finSumFinEquiv (.inr e : Vertex ⊕ Edge)
def rows : Formula 107 83 := fun c => Sum.elim coord (fun e =>
  ![coord (forbid e).1 (forbid e).2.2,coord (forbid e).2.1 (forbid e).2.2,slack e])
  (finSumFinEquiv.symm c)

def pack {A : Type*} (f : Vertex → Color → A) (s : Edge → A) (x : Fin 107) :=
  Sum.elim (fun i => Function.uncurry f (finProdFinEquiv.symm i)) s (finSumFinEquiv.symm x)
@[simp] theorem read_coord {A : Type*} (f : Vertex → Color → A) (s v i) : pack f s (coord v i)=f v i := by
  simp [pack,coord]
@[simp] theorem read_slack {A : Type*} (f : Vertex → Color → A) (s e) : pack f s (slack e)=s e := by
  simp [pack,slack]

private def coloring (b : Bool) : Vertex → Color := if b then ![0,2,1,2,0,1,2,0,1,2,0,1] else ![1,2,0,2,1,0,2,1,0,2,1,0]
def bits (b : Bool) := pack (fun v i => decide (coloring b v=i)) (fun e =>
  decide (coloring b (forbid e).1≠(forbid e).2.2 ∧ coloring b (forbid e).2.1≠(forbid e).2.2))

private theorem chosen (g : Fin 3 → Bool) (ok : ∃! t, g t=true) : ∀ t, g t=decide (hit g=t) := by
  revert ok; revert g; unfold ExistsUnique; decide +kernel
private theorem allowed (a b s : Bool) (ok : ∃! t, (![a,b,s] : Fin 3 → Bool) t=true) :
    ¬(a=true ∧ b=true) ∧ s=decide (a=false ∧ b=false) := by
  revert ok; revert a b s; unfold ExistsUnique; decide +kernel

private def checkColors (p : Color → Bool) := p 0 && p 1 && p 2
private theorem checked {p : Color → Bool} (h : checkColors p=true) (i : Color) : p i=true := by
  revert h i p; decide +kernel
private def allow (p : Prop) [Decidable p] (b : Bool) := if p then b else true
private theorem permitted {p : Prop} [Decidable p] {b : Bool} (h : allow p b=true) (hp : p) : b=true := by
  simpa [allow,hp] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem exact (z : Fin 107 → Bool) : Satisfies rows z ↔ z=bits (z 0) := by
  constructor
  · intro h
    let color (v : Vertex) := hit (fun i => z (coord v i))
    have vertex (v i) : z (coord v i)=decide (color v=i) := chosen _ (by simpa [rows,vertexRow] using h (vertexRow v)) i
    have edge (e : Edge) := allowed (z (coord (forbid e).1 (forbid e).2.2))
      (z (coord (forbid e).2.1 (forbid e).2.2)) (z (slack e)) (by
        have he := h (edgeRow e)
        change ∃! t, (fun s => z (rows (edgeRow e) s)) t=true at he
        rw [show (fun t => z (rows (edgeRow e) t))=
          ![z (coord (forbid e).1 (forbid e).2.2),z (coord (forbid e).2.1 (forbid e).2.2),z (slack e)] by
          funext t; fin_cases t <;> simp [rows,edgeRow]] at he
        exact he)
    have classify (f : Vertex → Color) (ok : ∀ e, ¬(f (forbid e).1=(forbid e).2.2 ∧
        f (forbid e).2.1=(forbid e).2.2)) : f=coloring (decide (f 0=0)) := by
      have diff : ∀ a b : Color, ¬(a=0 ∧ b=0) → ¬(a=1 ∧ b=1) → ¬(a=2 ∧ b=2) → a≠b := by decide +kernel
      have h0 : (checkColors fun x0 =>
        checkColors fun x1 =>
        checkColors fun x2 => allow (x0≠x2 ∧ x1≠x2) <|
        checkColors fun x3 =>
        checkColors fun x4 => allow (x3≠x4) <|
        checkColors fun x5 => allow (x0≠x5 ∧ x1≠x5 ∧ x3≠x5) <|
        checkColors fun x6 => allow (x0≠x6 ∧ ¬(x1=0 ∧ x6=0) ∧ ¬(x1=1 ∧ x6=1) ∧ x4≠x6) <|
        checkColors fun x7 => allow (x1≠x7 ∧ x3≠x7) <|
        checkColors fun x8 => allow (x6≠x8 ∧ x7≠x8) <|
        checkColors fun x9 => allow (x2≠x9 ∧ x4≠x9 ∧ x5≠x9 ∧ x8≠x9) <|
        checkColors fun x10 => allow (x2≠x10 ∧ x3≠x10 ∧ x8≠x10) <|
        checkColors fun x11 => allow (x0≠x11 ∧ x1≠x11 ∧ x4≠x11 ∧ x10≠x11) <| decide (∀ i : Vertex, ![x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] i=coloring (decide (x0=0)) i))=true := by decide +kernel
      have h1 := checked h0 (f 0)
      have h2 := checked h1 (f 1)
      have h3 := checked h2 (f 2)
      have h4 := permitted h3 ⟨diff _ _ (ok 12) (ok 13) (ok 14),diff _ _ (ok 0) (ok 1) (ok 2)⟩
      have h5 := checked h4 (f 3)
      have h6 := checked h5 (f 4)
      have h7 := permitted h6 (diff _ _ (ok 30) (ok 31) (ok 32))
      have h8 := checked h7 (f 5)
      have h9 := permitted h8 ⟨diff _ _ (ok 15) (ok 16) (ok 17),diff _ _ (ok 3) (ok 4) (ok 5),diff _ _ (ok 33) (ok 34) (ok 35)⟩
      have h10 := checked h9 (f 6)
      have h11 := permitted h10 ⟨diff _ _ (ok 18) (ok 19) (ok 20),ok 69,ok 70,diff _ _ (ok 42) (ok 43) (ok 44)⟩
      have h12 := checked h11 (f 7)
      have h13 := permitted h12 ⟨diff _ _ (ok 6) (ok 7) (ok 8),diff _ _ (ok 36) (ok 37) (ok 38)⟩
      have h14 := checked h13 (f 8)
      have h15 := permitted h14 ⟨diff _ _ (ok 54) (ok 55) (ok 56),diff _ _ (ok 57) (ok 58) (ok 59)⟩
      have h16 := checked h15 (f 9)
      have h17 := permitted h16 ⟨diff _ _ (ok 24) (ok 25) (ok 26),diff _ _ (ok 45) (ok 46) (ok 47),diff _ _ (ok 51) (ok 52) (ok 53),diff _ _ (ok 60) (ok 61) (ok 62)⟩
      have h18 := checked h17 (f 10)
      have h19 := permitted h18 ⟨diff _ _ (ok 27) (ok 28) (ok 29),diff _ _ (ok 39) (ok 40) (ok 41),diff _ _ (ok 63) (ok 64) (ok 65)⟩
      have h20 := checked h19 (f 11)
      have h21 := permitted h20 ⟨diff _ _ (ok 21) (ok 22) (ok 23),diff _ _ (ok 9) (ok 10) (ok 11),diff _ _ (ok 48) (ok 49) (ok 50),diff _ _ (ok 66) (ok 67) (ok 68)⟩
      have eq := funext (of_decide_eq_true h21)
      rw [←eq]
      funext v
      fin_cases v <;> rfl
    have hc := classify color (fun e => by simpa only [vertex,decide_eq_true_eq] using (edge e).1)
    have root : z 0=decide (color 0=0) := vertex 0 0
    rw [←root] at hc
    funext x
    obtain ⟨i|e,rfl⟩ := (@finSumFinEquiv 36 71).surjective x
    · obtain ⟨⟨v,j⟩,rfl⟩ := (@finProdFinEquiv 12 3).surjective i
      exact (vertex v j).trans (by rw [hc]; simp [bits,pack])
    · change z (slack e)=bits (z 0) (slack e)
      simpa only [bits,read_slack,vertex,decide_eq_false_iff_not,hc] using (edge e).2
  · intro eq
    rw [eq]
    have good : ∀ b, Satisfies rows (bits b) := by unfold Satisfies ExistsUnique; decide +kernel
    exact good _

def copier : Link 106 83 := ⟨rows,21,bits,by decide +kernel,exact⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantThirdsLink
