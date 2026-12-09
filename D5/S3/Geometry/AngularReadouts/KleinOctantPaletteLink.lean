/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPaletteLink
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPaletteLink
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four vertices choose one of three colors. Only the last pair may repeat color two. The two Boolean colorings copy one bit uniquely, including all seventeen slack entries. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantOccurrenceCopy

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPaletteLink
open KleinOctantOccurrenceCopy ExactOneRookBlocks
set_option autoImplicit false
abbrev Vertex := Fin 4
abbrev Color := Fin 3
abbrev Edge := Fin 17
def forbid : Edge → Vertex × Vertex × Color :=
  ![(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,2,2),(0,3,0),(0,3,1),(0,3,2),
    (1,2,0),(1,2,1),(1,2,2),(1,3,0),(1,3,1),(1,3,2),(2,3,0),(2,3,1)]
def coord (v : Vertex) (i : Color) : Fin 29 := finSumFinEquiv (.inl (finProdFinEquiv (v,i)) : Fin 12 ⊕ Fin 17)
def slack (e : Edge) : Fin 29 := finSumFinEquiv (.inr e : Fin 12 ⊕ Fin 17)
def vertexRow (v : Vertex) : Fin 21 := finSumFinEquiv (.inl v : Vertex ⊕ Edge)
def edgeRow (e : Edge) : Fin 21 := finSumFinEquiv (.inr e : Vertex ⊕ Edge)
def rows : Formula 29 21 := fun c => Sum.elim coord (fun e =>
  ![coord (forbid e).1 (forbid e).2.2,coord (forbid e).2.1 (forbid e).2.2,slack e])
  (finSumFinEquiv.symm c)

def pack {A : Type*} (f : Vertex → Color → A) (s : Edge → A) (x : Fin 29) :=
  Sum.elim (fun i => Function.uncurry f (finProdFinEquiv.symm i)) s (finSumFinEquiv.symm x)
@[simp] theorem read_coord {A : Type*} (f : Vertex → Color → A) (s v i) : pack f s (coord v i)=f v i := by
  simp [pack,coord]
@[simp] theorem read_slack {A : Type*} (f : Vertex → Color → A) (s e) : pack f s (slack e)=s e := by
  simp [pack,slack]

private def coloring (b : Bool) : Vertex → Color := if b then ![0,1,2,2] else ![1,0,2,2]
def bits (b : Bool) := pack (fun v i => decide (coloring b v=i)) (fun e =>
  decide (coloring b (forbid e).1≠(forbid e).2.2 ∧ coloring b (forbid e).2.1≠(forbid e).2.2))

private theorem chosen (g : Fin 3 → Bool) (ok : ∃! t, g t=true) : ∀ t, g t=decide (hit g=t) := by
  revert ok; revert g; unfold ExistsUnique; decide +kernel
private theorem allowed (a b s : Bool) (ok : ∃! t, (![a,b,s] : Fin 3 → Bool) t=true) :
    ¬(a=true ∧ b=true) ∧ s=decide (a=false ∧ b=false) := by
  revert ok; revert a b s; unfold ExistsUnique; decide +kernel

theorem exact (z : Fin 29 → Bool) : Satisfies rows z ↔ z=bits (z 0) := by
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
    have classify : ∀ f : Vertex → Color, (∀ e, ¬(f (forbid e).1=(forbid e).2.2 ∧
        f (forbid e).2.1=(forbid e).2.2)) → f=coloring (decide (f 0=0)) := by decide +kernel
    have hc := classify color (fun e => by simpa only [vertex,decide_eq_true_eq] using (edge e).1)
    have root : z 0=decide (color 0=0) := vertex 0 0
    rw [←root] at hc
    funext x
    obtain ⟨i|e,rfl⟩ := (@finSumFinEquiv 12 17).surjective x
    · obtain ⟨⟨v,j⟩,rfl⟩ := (@finProdFinEquiv 4 3).surjective i
      exact (vertex v j).trans (by rw [hc]; simp [bits,pack])
    · change z (slack e)=bits (z 0) (slack e)
      simpa only [bits,read_slack,vertex,decide_eq_false_iff_not,hc] using (edge e).2
  · intro eq
    rw [eq]
    have good : ∀ b, Satisfies rows (bits b) := by unfold Satisfies ExistsUnique; decide +kernel
    exact good _

/-- Two slacks at color zero, for vertex pairs (0,2) and (0,3), are the terminals. -/
def reorder := Equiv.swap (0 : Fin 29) 15
def link (c : Fin 21) (s : Fin 3) := reorder (rows c s)
def encode (b : Bool) := bits (!b) ∘ reorder

theorem link_exact (a : Fin 29 → Bool) : Satisfies link a ↔ a=encode (a 0) := by
  change Satisfies rows (a ∘ reorder) ↔ _
  rw [exact]
  have cancel (x) : reorder (reorder x)=x := Equiv.swap_apply_self _ _ _
  have tip : ∀ b, bits b 15=(!b) := by decide +kernel
  constructor
  · intro h
    have root := congrFun h 15
    change a 0=bits (a 15) 15 at root
    rw [tip] at root
    funext x
    simpa [Function.comp_apply,cancel,encode,show reorder 0=15 by rfl,root] using congrFun h (reorder x)
  · intro h
    funext x
    have t := congrFun h (reorder x)
    have b := congrFun h 15
    change a 15=bits (!(a 0)) 0 at b
    have origin : ∀ u, bits u 0=u := by decide +kernel
    rw [origin] at b
    simpa [encode,Function.comp_apply,cancel,show reorder 0=15 by rfl,b] using t

def copier : Link 28 21 := ⟨link,18,encode,by decide +kernel,link_exact⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantPaletteLink
