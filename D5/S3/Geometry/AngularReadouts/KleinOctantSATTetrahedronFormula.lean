/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A selected metric edge weight has a division-free formula in six common squared-length leaves and one scalar, using at most 1800 binary gates and formal degree at most 129. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronPolynomial

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronFormula
set_option autoImplicit false

open TwoSquareTransfer KleinOctantSATPivotCoordinates KleinOctantSATTetrahedronMetric
open KleinOctantSATTetrahedronPolynomial BooleanLookupFormula
variable {σ K : Type*} [CommRing K]

private noncomputable def linear (L : Fin 6 → σ) (i j : Address) : Formula σ :=
  Formula.sum (Finset.univ.toList.map (fun k => Formula.mul (.scalar (coeff (native i) (native j) k)) (.var (L k))))

private noncomputable def rest (L : Fin 6 → σ) (i : Address) : Formula σ :=
  Formula.product ((Finset.univ.erase i).toList.map fun j => linear L j j)

noncomputable def factor (L : Fin 6 → σ) (w : σ) (i j : Address) : Formula σ :=
  let d := linear L i j
  .mul (.mul (.scalar KleinOctantSATCoordinateClearing.calibration) (.mul (rest L i) (rest L j)))
    (.add (.mul (linear L i i) (linear L j j)) (.mul (.sub (.var w) (.scalar 1)) (.mul d d)))

private theorem linear_eval (c : ℚ →+* K) (v : σ → K) (L : Fin 6 → σ) (i j : Address) :
    (linear L i j).eval c v=kernel c (v ∘ L) i j := by
  rw [linear,Formula.eval_sum,List.map_map,Finset.sum_map_toList]
  rfl

private theorem rest_eval (c : ℚ →+* K) (v : σ → K) (L : Fin 6 → σ) (i : Address) :
    (rest L i).eval c v=remaining (kernel c (v ∘ L)) i := by
  simp only [rest,Formula.eval_product,List.map_map,Finset.prod_map_toList,Function.comp_apply,linear_eval,remaining]

theorem eval_factor (c : ℚ →+* K) (v : σ → K) (L : Fin 6 → σ) (w : σ) (i j : Address) :
    (factor L w i j).eval c v=localFactor c (kernel c (v ∘ L)) (v w) i j := by
  simp only [factor,Formula.eval,map_one,rest_eval,linear_eval,localFactor,pow_two]

private theorem linear_bounds (L : Fin 6 → σ) (i j : Address) :
    (linear L i j).gates≤12 ∧ (linear L i j).degree≤1 := by
  let t := fun k => Formula.mul (.scalar (coeff (native i) (native j) k)) (.var (L k))
  have h := Formula.sum_bounds (Finset.univ.toList.map t) 1 1 (by
    intro x hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨by rfl,by rfl⟩)
  simpa only [linear,t,List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_fin] using h

private theorem rest_bounds (L : Fin 6 → σ) (i : Address) :
    (rest L i).gates≤819 ∧ (rest L i).degree≤63 := by
  let s := Finset.univ.erase i
  have h := Formula.product_bounds (s.toList.map fun t => linear L t t) 12 1 (by
    intro f hf
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hf
    exact linear_bounds ..)
  have n : s.card=63 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]; rfl
  simpa only [rest,s,List.length_map,Finset.length_toList,n] using h

theorem bounds (L : Fin 6 → σ) (w : σ) (i j : Address) :
    (factor L w i j).gates≤1800 ∧ (factor L w i j).degree≤129 := by
  have a := rest_bounds L i
  have b := rest_bounds L j
  have c := linear_bounds L i i
  have d := linear_bounds L j j
  have f := linear_bounds L i j
  simp only [factor,Formula.gates,Formula.degree]
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronFormula
