/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATRationalDiagonalIdentity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATRationalDiagonalIdentity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Extend the cleared identity of a rational decoder from a finite nonnegative diagonal grid to all complex diagonal parameters. Only individual degrees enter the grid test. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarGridExtension

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalDiagonalIdentity
open MvPolynomial Finset
open KleinOctantSATScalarGridExtension (grid grid_card substitution_degree)
open KleinOctantSATTwoClauseFixedNodes (fileValue)
set_option autoImplicit false
variable {k r : ℕ}

private noncomputable def productAt (k : ℕ) (z : ℚ) : MvPolynomial (Fin k) ℚ :=
  ∏ i, (C (1+z)+X i)

private theorem individual (z : ℚ) (i : Fin k) : (productAt k z).degreeOf i≤1 := by
  apply (degreeOf_prod_le ..).trans
  calc
    _ ≤ ∑ j : Fin k, if i=j then 1 else 0 := by
      apply sum_le_sum
      intro j _
      apply (degreeOf_add_le ..).trans
      simp only [degreeOf_C,degreeOf_X,zero_le,max_eq_right,le_refl]
    _ = _ := by simp

/-- The denominator is allowed to vanish away from the promised inputs. -/
theorem extend {N : ℕ} (t : Fin r → ℚ) (p q : MvPolynomial (Fin r) ℚ)
    (small : max p.totalDegree (q.totalDegree+1)<N)
    (onGrid : ∀ x : Fin k → ℚ, (∀ i,x i∈grid N) →
      eval (fun j => fileValue (Matrix.diagonal x) (t j)) p=
        (∏ i,x i)*eval (fun j => fileValue (Matrix.diagonal x) (t j)) q)
    (x : Fin k → ℂ) :
    let y := fun j => ∏ i,(1+(t j : ℂ)+x i)
    eval₂ (Rat.castHom ℂ) y p=(∏ i,x i)*eval₂ (Rat.castHom ℂ) y q := by
  let g := fun j => productAt k (t j)
  let f := eval₂ C g p-productAt k (-1)*eval₂ C g q
  have deg (i : Fin k) : f.degreeOf i<(grid N).card := by
    rw [grid_card]
    apply lt_of_le_of_lt (degreeOf_sub_le ..) _
    apply lt_of_le_of_lt _ small
    apply max_le_max (substitution_degree _ _ _ (fun j => individual (t j) i))
    apply (degreeOf_mul_le ..).trans
    simpa only [Nat.add_comm] using Nat.add_le_add (individual (-1) i)
      (substitution_degree q g i (fun j => individual (t j) i))
  have zero : f=0 := by
    apply eq_zero_of_eval_zero_at_prod_finset f (fun _ => grid N) deg
    intro v hv
    have nn (i : Fin k) : 0≤v i := by
      obtain ⟨j,_,eq⟩ := mem_image.mp (hv i)
      exact eq ▸ Nat.cast_nonneg _
    have calcFile : eval v ∘ g=fun j => fileValue (Matrix.diagonal v) (t j) := by
      funext j
      simp only [Function.comp_apply,g,productAt,map_prod,map_add,eval_C,eval_X,fileValue,
        KleinOctantSATTwoClauseNonnegativeQueries.sample,Option.getD_some,KleinOctantSATTwoClauseDiagonalCurve.evaluate v nn]
    simp only [f,map_sub,map_mul,←eval_assoc,calcFile,productAt,add_neg_cancel,map_prod,map_add,eval_C,eval_X,zero_add]
    exact sub_eq_zero.mpr (onGrid v hv)
  let E := eval₂Hom (Rat.castHom ℂ) x
  have coeff : E.comp C=Rat.castHom ℂ := by ext a; exact eval₂_C _ _ _
  have vals (z : ℚ) : E (productAt k z)=∏ i,(1+(z : ℂ)+x i) := by
    simp [productAt,E]
  have subst (a : MvPolynomial (Fin r) ℚ) :
      E (eval₂ C g a)=eval₂ (Rat.castHom ℂ) (fun j => ∏ i,(1+(t j : ℂ)+x i)) a := by
    rw [eval₂_comp_left,coeff]
    congr 1
    funext j
    exact vals (t j)
  have eq : E f=0 := by rw [zero,map_zero]
  simp only [f,map_sub,map_mul,subst,vals,Rat.cast_neg,Rat.cast_one,add_neg_cancel,zero_add] at eq
  exact sub_eq_zero.mp eq

end D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalDiagonalIdentity
