/- GID: D5/S3/Geometry/AngularReadouts/ThreeSlotIndexedGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeSlotIndexedGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit numbering of finite vertices and weighted edges preserves the sum over all ternary assignments under the visible projection. -/
import D5.S3.Geometry.AngularReadouts.ThreeSlotDirectedGraph

namespace D5.S3.Geometry.AngularReadouts.ThreeSlotIndexedGraph
open ThreeSlotDirectedGraph ThreeSlotDirectionCopy MvPolynomial FreeSlotPolynomial
set_option autoImplicit false
variable {n e : ℕ} {V E R : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommRing R] [Algebra ℚ R]

def edges (v : V ≃ Fin n) (t : E ≃ Fin e) (ends : E → V × V) : VisibleGraphWalk.Edges n :=
  List.ofFn (fun i => (v ((ends (t.symm i)).1),v ((ends (t.symm i)).2)))

def index (v : V ≃ Fin n) (t : E ≃ Fin e) (ends : E → V × V) :
    Fin (edges v t ends).length ≃ E :=
  (finCongr (List.length_ofFn ..)).trans t.symm

omit [Algebra ℚ R] in
theorem sum_all (es : VisibleGraphWalk.Edges n) (x y : Fin es.length → R) :
    partition es x y = ∑ c : Fin n → Fin 3, weight es x y c := by
  classical
  let ok := Finset.univ.filter (fun c : Fin n → Fin 3 => RawThreeColorPalette.Valid es c)
  have off (c : Fin n → Fin 3) (_ : c∈Finset.univ) (out : c∉ok) : weight es x y c=0 := by
    have fail : ¬ RawThreeColorPalette.Valid es c := by simpa [ok] using out
    obtain ⟨u,hu,h⟩ : ∃ u ∈ es, c u.1=c u.2 := by simpa [RawThreeColorPalette.Valid] using fail
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp hu
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [eq,h]; simp [ternary]
  rw [← Finset.sum_subset ok.subset_univ off]
  exact (Finset.sum_subtype ok (fun _ => by simp [ok]) (weight es x y)).symm

def value (ends : E → V × V) (x y : E → R) :=
  ∑ c : V → Fin 3, ∏ i : E, ternary (x i) (y i) (c (ends i).1) (c (ends i).2)

theorem projection (v : V ≃ Fin n) (t : E ≃ Fin e) (ends : E → V × V) (x y : E → R) :
    let es := edges v t ends
    let id := index v t ends
    aeval (substitution es (x ∘ id) (y ∘ id)) (unrestricted (3*(8*VisibleGraphWalk.period es)) (checks es)) =
      value ends x y := by
  dsimp only
  rw [ThreeSlotDirectedGraph.projection,sum_all]
  let id := index v t ends
  apply Fintype.sum_equiv (v.symm.arrowCongr (Equiv.refl (Fin 3)))
  intro c
  apply Fintype.prod_equiv id
  intro i
  have lookup : (edges v t ends).get i=(v (ends (id i)).1,v (ends (id i)).2) := by
    exact List.get_ofFn (fun j => (v (ends (t.symm j)).1,v (ends (t.symm j)).2)) i
  change ternary (x (id i)) (y (id i)) (c ((edges v t ends).get i).1) (c ((edges v t ends).get i).2)=_
  rw [lookup]
  rfl

end D5.S3.Geometry.AngularReadouts.ThreeSlotIndexedGraph
