/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisClosedEdges
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisClosedEdges
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every row of the original axis compiler has two free edges; a hexagonal bipyramid with nonadjacent terminals has exactly two triangles per edge and a unique axis extension for each unequal terminal pair. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisColorReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisClosedEdges
open KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation
open KleinOctantSATAxisTableWords (Table)
open KleinOctantSATAxisColorReduction (compile)
set_option autoImplicit false

def Contains {V : Type} (f : Face V) (u v : V) := (∃ i,f i=u) ∧ (∃ j,f j=v)

def Paired {V F : Type} (f : Faces V F) := ∀ s i j, i≠j →
  ∃! t, t≠s ∧ Contains (f t) (f s i) (f s j)

theorem free_edges (G : Table 2) (s : Fin (compile G).rows) (i : Fin 2) :
    ¬∃ t, t≠s ∧ Contains ((compile G).atIndex t) ((compile G).atIndex s i.castSucc) ((compile G).atIndex s 2) := by
  rintro ⟨t,neq,_,j,h⟩
  exact neq (KleinOctantSATAxisColorReduction.private_corner G s t j h).1

abbrev Corner := Bool ⊕ Fin 6
private def ring : Fin 6 → Corner := ![.inl false,.inr 0,.inr 1,.inl true,.inr 2,.inr 3]

/-- The six upper triangles and the six lower triangles of a hexagonal bipyramid. -/
def panel (s : Fin 12) : Face Corner :=
  let i : Fin 6 := ⟨s.val%6,Nat.mod_lt _ (by decide)⟩
  ![ring i,ring (i+1),Sum.inr (if s.val<6 then 4 else 5)]

def axisClass : Corner → Axis := Sum.elim (fun b => if b then 1 else 0) ![1,0,0,1,2,2]
def label (x y : Axis) (v : Corner) := (![x,y,complete x y] : Fin 3 → Axis) (axisClass v)

instance {V : Type} [DecidableEq V] (f : Face V) (u v : V) : Decidable (Contains f u v) := by
  unfold Contains; infer_instance

set_option maxRecDepth 20000 in
theorem panel_paired : Paired panel := by
  unfold Paired ExistsUnique
  decide +kernel

theorem panel_injective : ∀ s, Function.Injective (panel s) := by
  unfold Function.Injective; decide +kernel

theorem private_on_edge : ∀ s i j, i≠j →
    (∃ a,panel s i=Sum.inr a) ∨ (∃ a,panel s j=Sum.inr a) := by decide +kernel

private theorem classes : ∀ s, Function.Injective (axisClass ∘ panel s) := by
  unfold Function.Injective; decide +kernel
private theorem palette : ∀ x y : Axis, x≠y → Function.Injective (![x,y,complete x y] : Fin 3 → Axis) := by
  unfold Function.Injective; decide +kernel

theorem label_legal {x y : Axis} (h : x≠y) (s : Fin 12) : Legal (panel s) (label x y) :=
  (palette x y h).comp (classes s)

private theorem equal_third : ∀ a b c d : Axis, a≠b → c≠a → c≠b → d≠a → d≠b → c=d := by decide

/-- A legal labelling alternates round the equator. Opposite equatorial
    vertices are unequal and determine both poles and every intermediate vertex. -/
theorem local_iff (a : Corner → Axis) : (∀ s, Legal (panel s) a) ↔
    a (.inl false)≠a (.inl true) ∧ a=label (a (.inl false)) (a (.inl true)) := by
  constructor
  · intro good
    have adj (s : Fin 12) (i j : Fin 3) (h : i≠j) : a (panel s i)≠a (panel s j) :=
      fun eq => h ((good s) eq)
    let A := a (.inl false)
    let B := a (.inr 0)
    let P := a (.inr 4)
    have ab : A≠B := adj 0 0 1 (by decide)
    have ap : A≠P := adj 0 0 2 (by decide)
    have bp : B≠P := adj 0 1 2 (by decide)
    have paletteP : P=complete A B := equal_third A B P (complete A B) ab ap.symm bp.symm
      (fun h => (by decide : (2 : Fin 3)≠0) (palette _ _ ab h))
      (fun h => (by decide : (2 : Fin 3)≠1) (palette _ _ ab h))
    have a2 : a (.inr 1)=A := equal_third B P _ A bp (adj 1 1 0 (by decide)) (adj 1 1 2 (by decide)) ab ap
    have a3 : a (.inl true)=B := equal_third A P _ B ap (a2 ▸ adj 2 1 0 (by decide))
      (adj 2 1 2 (by decide)) ab.symm bp
    have a4 : a (.inr 2)=A := equal_third B P _ A bp (a3 ▸ adj 3 1 0 (by decide))
      (adj 3 1 2 (by decide)) ab ap
    have a5 : a (.inr 3)=B := equal_third A P _ B ap (adj 5 0 1 (by decide)) (adj 5 0 2 (by decide)) ab.symm bp
    have other : a (.inr 5)=P := equal_third A B _ P ab (adj 6 2 0 (by decide)) (adj 6 2 1 (by decide)) ap.symm bp.symm
    refine ⟨a3.symm ▸ ab,?_⟩
    rw [a3]
    funext v
    rcases v with b|j
    · cases b <;> first | rfl | exact a3
    · fin_cases j <;> first | rfl | exact a2 | exact a4 | exact a5 | exact paletteP | exact other.trans paletteP
  · rintro ⟨ne,eq⟩ s
    rw [eq]
    exact label_legal ne s

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisClosedEdges
