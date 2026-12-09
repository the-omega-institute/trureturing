/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCoordinateFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCoordinateFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit division-free rational formula for one selected pair of addresses has at most 800 binary gates and formal degree 257 before the Boolean selection. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateClearing
import D5.S3.Geometry.AngularReadouts.BooleanLookupFormula

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateFormula
set_option autoImplicit false

open TwoSquareTransfer KleinOctantSATCoordinateClearing BooleanLookupFormula
variable {σ K : Type*} [CommRing K]

private def dotF (p r : Fin 3 → σ) : Formula σ :=
  .add (.add (.mul (.var (p 0)) (.var (r 0))) (.mul (.var (p 1)) (.var (r 1))))
    (.mul (.var (p 2)) (.var (r 2)))

private noncomputable def otherF (p : Address → Fin 3 → σ) (i : Address) : Formula σ :=
  Formula.product ((Finset.univ.erase i).toList.map fun t => dotF (p t) (p t))

noncomputable def localEntry (w : σ) (p r : Address → Fin 3 → σ) (i j : Address) : Formula σ :=
  let d := dotF (p i) (r j)
  .mul (.mul (.scalar calibration) (.mul (otherF p i) (otherF r j)))
    (.add (.mul (dotF (p i) (p i)) (dotF (r j) (r j)))
      (.mul (.sub (.var w) (.scalar 1)) (.mul d d)))

private theorem dot_eval (c : ℚ →+* K) (v : σ → K) (p r : Fin 3 → σ) :
    (dotF p r).eval c v=pair (v ∘ p) (v ∘ r) := by
  simp only [dotF,Formula.eval,pair,Fin.sum_univ_three,Function.comp_apply]

private theorem other_eval (c : ℚ →+* K) (v : σ → K) (p : Address → Fin 3 → σ) (i : Address) :
    (otherF p i).eval c v=otherMass (fun t => v ∘ p t) i := by
  simp only [otherF,Formula.eval_product,List.map_map,Finset.prod_map_toList,Function.comp_apply,dot_eval,otherMass]

theorem local_eval (c : ℚ →+* K) (v : σ → K) (w : σ) (p r : Address → Fin 3 → σ) (i j : Address) :
    (localEntry w p r i j).eval c v=entry (c calibration) (v w) (fun t => v ∘ p t) (fun t => v ∘ r t) i j := by
  simp only [localEntry,Formula.eval,other_eval,dot_eval,entry,map_one,pow_two]

private theorem other_bounds (p : Address → Fin 3 → σ) (i : Address) :
    (otherF p i).gates≤378 ∧ (otherF p i).degree≤126 := by
  let s := Finset.univ.erase i
  have h := Formula.product_bounds (s.toList.map fun t => dotF (p t) (p t)) 5 2 (by
    intro f hf
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hf
    exact ⟨by rfl,by rfl⟩)
  have n : s.card=63 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]; rfl
  simpa only [otherF,s,List.length_map,Finset.length_toList,n] using h

theorem local_bounds (w : σ) (p r : Address → Fin 3 → σ) (i j : Address) :
    (localEntry w p r i j).gates≤800 ∧ (localEntry w p r i j).degree≤257 := by
  obtain ⟨a,b⟩ := other_bounds p i
  obtain ⟨c,d⟩ := other_bounds r j
  simp only [localEntry,Formula.gates,Formula.degree,dotF]
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantSATCoordinateFormula
