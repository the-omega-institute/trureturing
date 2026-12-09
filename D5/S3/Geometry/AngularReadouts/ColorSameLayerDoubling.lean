/- GID: D5/S3/Geometry/AngularReadouts/ColorSameLayerDoubling
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ColorSameLayerDoubling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The same-color expansion of the doubling family has least grid denominator exactly 2^(m+1)+1. It uses 5m+11 vertices and 6m+13 physical edges and still works with all three colors forbidden on each edge. -/
import D5.S3.Geometry.AngularReadouts.ColorFullEdgeWire
import D5.S3.Geometry.AngularReadouts.ColorZeroSlackDoubling

namespace D5.S3.Geometry.AngularReadouts.ColorSameLayerDoubling
set_option autoImplicit false

open ColorSameLayerWire ColorSameLayerExpansion
open ColorZeroSlackDoubling (Vertex paired onGrid bound least_grid)
abbrev Step (m : ℕ) := Fin m ⊕ Bool
abbrev Cross (m : ℕ) := Step m × Bool
def parent {m : ℕ} : Step m → Vertex m := Sum.elim (fun i => .inl i.castSucc) (fun _ => .inl (Fin.last m))
def child {m : ℕ} : Step m → Vertex m := Sum.elim (fun i => .inl i.succ) Sum.inr
def colors : Bool → Equiv.Perm C
  | false => (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  | true => Equiv.swap 0 2

def ports (m : ℕ) : Ports (Vertex m) (Cross m) :=
  ⟨fun e => parent e.1,fun e => child e.1,fun e => colors e.2,fun _ => true⟩
def lastEdge {m : ℕ} (f : Vertex m → Row) := good (1-f (.inr false) 2-f (.inr true) 2)
def system (m D : ℕ) := expanded (ports m) lastEdge (grid D)
private def coord {m : ℕ} (a : ColorZeroSlackDoubling.Values m ℚ) (z : ColorZeroSlackDoubling.Values m ℤ)
    (v : Vertex m) (k : C) : A := (a v k,z v k)

private theorem simplex_iff {r : Row} : simplex r ↔
    (∀ k, good (r k)) ∧ (r 0).1+(r 1).1+(r 2).1=1 ∧ (r 0).2+(r 1).2+(r 2).2=1 := by
  simp only [simplex,Fin.sum_univ_three]
  rw [Prod.ext_iff]
  rfl

private theorem controls {m : ℕ} (f : Vertex m → Row) :
    (∀ e, edge ((ports m).saturated e) (f ((ports m).left e) ((ports m).colors e 0))
      (f ((ports m).right e) ((ports m).colors e 1))) ↔
    ∀ s : Step m, f (parent s) 2+f (child s) 0=1 ∧ f (parent s) 2+f (child s) 1=1 := by
  have c0 : colors false 0=2 ∧ colors false 1=0 := by decide
  have c1 : colors true 0=2 ∧ colors true 1=1 := by decide
  constructor
  · intro h s
    exact ⟨by simpa [ports,edge,c0] using h (s,false),by simpa [ports,edge,c1] using h (s,true)⟩
  · rintro h ⟨s,b⟩
    cases b
    · simpa [ports,edge,c0] using (h s).1
    · simpa [ports,edge,c1] using (h s).2

private theorem project {m D : ℕ} (f : Vertex m → Row) :
    old (ports m) lastEdge (grid D) f ↔
      paired (fun v k => (f v k).1) (fun v k => (f v k).2) ∧ onGrid D (fun v k => (f v k).1) := by
  constructor
  · rintro ⟨base,simps,den,edges⟩
    have atStep := (controls f).mp edges
    have rt (s : Step m) := And.intro (congrArg Prod.fst (atStep s).1) (congrArg Prod.fst (atStep s).2)
    have it (s : Step m) := And.intro (congrArg Prod.snd (atStep s).1) (congrArg Prod.snd (atStep s).2)
    exact ⟨⟨⟨fun v => (simplex_iff.mp (simps v)).2.1,fun i => rt (.inl i),fun b => rt (.inr b)⟩,
      ⟨fun v => (simplex_iff.mp (simps v)).2.2,fun i => it (.inl i),fun b => it (.inr b)⟩,
      fun v k => (simps v).1 k,base⟩,den⟩
  · rintro ⟨⟨ar,zr,positive,base⟩,den⟩
    refine ⟨base,fun v => simplex_iff.mpr ⟨positive v,ar.1 v,zr.1 v⟩,den,(controls f).mpr ?_⟩
    rintro (i|b)
    · exact ⟨Prod.ext (ar.2.1 i).1 (zr.2.1 i).1,Prod.ext (ar.2.1 i).2 (zr.2.1 i).2⟩
    · exact ⟨Prod.ext (ar.2.2 b).1 (zr.2.2 b).1,Prod.ext (ar.2.2 b).2 (zr.2.2 b).2⟩

theorem feasible (m D : ℕ) : (∃ f, system m D f) ↔
    ∃ a z, paired (m:=m) a z ∧ onGrid D a := by
  let e := bijection (ports m) lastEdge (grid D) (by exact ⟨0,by simp⟩) (grid_comp D)
  constructor
  · rintro ⟨f,h⟩
    let t := e ⟨f,h⟩
    exact ⟨_,_,(project t.val).mp t.property⟩
  · rintro ⟨a,z,h,g⟩
    let t := e.symm ⟨coord a z,(project (coord a z)).mpr ⟨h,g⟩⟩
    exact ⟨_,t.property⟩

theorem least (m : ℕ) : (∃ f, system m (bound m) f) ∧
    ∀ D, 0<D → (∃ f, system m D f) → bound m≤D :=
  ⟨(feasible _ _).mpr (least_grid m).1,fun D pos h => (least_grid m).2 D pos ((feasible _ _).mp h)⟩

theorem size (m : ℕ) : Fintype.card (New (Vertex m) (Cross m))=5*m+11 ∧
    4*Fintype.card (Cross m)+1=8*m+17 := by
  simp [New,Vertex,Cross,Step]; omega


-- Every physical edge now forbids all three matching color pairs.
def fullSystem (m D : ℕ) (f : New (Vertex m) (Cross m) → Row) := system m D f ∧
  ColorFullEdgeWire.fullEdge (f (.inl (.inr false))) (f (.inl (.inr true))) ∧
  ∀ e : Cross m,
    ColorFullEdgeWire.fullEdge (f (.inl (parent e.1))) (f (.inr (e,false))) ∧
    ColorFullEdgeWire.fullEdge (f (.inr (e,false))) (f (.inr (e,true))) ∧
    ColorFullEdgeWire.fullEdge (f (.inr (e,false))) (f (.inl (child e.1)))

theorem complete_edges (m D : ℕ) (f : New (Vertex m) (Cross m) → Row) : fullSystem m D f ↔ system m D f := by
  refine ⟨And.left,fun ok => ⟨ok,?_,?_⟩⟩
  · let e := bijection (ports m) lastEdge (grid D) (by exact ⟨0,by simp⟩) (grid_comp D)
    let t := e ⟨f,ok⟩
    let p := t.val (Sum.inr false)
    let q := t.val (Sum.inr true)
    let v := t.val (Sum.inl (Fin.last m))
    have l : v 2+p 0=1 ∧ v 2+p 1=1 := (controls t.val).mp t.property.2.2.2 (.inr false)
    have r : v 2+q 0=1 ∧ v 2+q 1=1 := (controls t.val).mp t.property.2.2.2 (.inr true)
    have sum : p 0+p 1+p 2=1 := by simpa [p,Fin.sum_univ_three] using (t.property.2.1 (.inr false)).2
    have zero : 1-p 0-q 0=p 2 := by linear_combination -sum+l.2-r.1
    have one : 1-p 1-q 1=p 2 := by linear_combination -sum+l.1-r.2
    change ∀ k, good (1-p k-q k)
    intro k; fin_cases k
    · change good (1-p 0-q 0); rw [zero]; exact (t.property.2.1 _).1 _
    · change good (1-p 1-q 1); rw [one]; exact (t.property.2.1 _).1 _
    · exact t.property.1
  · intro e
    have w := (ok.2.2.2 e).1
    have h := (ok.2.2.2 e).2
    exact ⟨ColorFullEdgeWire.full_of_tight (ok.2.1 _) (w.1 _) _ w.2.1,
      ColorFullEdgeWire.full_of_tight (w.1 _) (w.1 _) _ w.2.2.1,
      ColorFullEdgeWire.full_of_tight (w.1 _) (ok.2.1 _) _ h⟩

theorem full_least (m : ℕ) : (∃ f, fullSystem m (bound m) f) ∧
    ∀ D, 0<D → (∃ f, fullSystem m D f) → bound m≤D := by
  simpa only [complete_edges] using least m

theorem graph_size (m : ℕ) : 3*Fintype.card (Cross m)+1=6*m+13 := by
  simp [Cross,Step]; omega


end D5.S3.Geometry.AngularReadouts.ColorSameLayerDoubling
