/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMatrixReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMatrixReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Physical numerator-bit weights for rational matrices evaluate to their permanent. Nonnegative entries detect a perfect matching, and Boolean inputs count matchings and have exact Hall failure certificates. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATGridPermanent
import D5.S3.Geometry.AngularReadouts.PermutationTiles

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMatrixReadout
set_option autoImplicit false

open MvPolynomial KleinOctantSATGridPermanent KleinOctantSATProjection KleinOctantSATPermutationFile
open KleinOctantUnrestrictedSum KleinOctantGridReadback KleinOctantClauseLayout
variable {q : ℕ}

abbrev Board (q : ℕ) := Matrix (Fin q) (Fin q) ℚ

/-- Replace a physical bit label by its matrix value or its fixed permission weight. -/
def weight (A : Board q) (v : Address (lengthBits q)) : ℚ :=
  (direct q v).elim (fun ij => A ij.1 ij.2) id

noncomputable def value (A : Board q) : ℚ :=
  aeval (weight A) (gridPoly (lengthBits q))

theorem permanent (A : Board q) : value A=A.permanent := by
  let f : Fin q × Fin q → ℚ := fun ij => A ij.1 ij.2
  have h := congrArg (aeval f) (project_permanent q)
  rw [aeval_bind₁] at h
  have leaf (v : Address (lengthBits q)) :
      aeval f ((OmegaMatching.leaf ∘ direct q) v)=weight A v := by
    rcases eq : direct q v with ij|r <;> simp [weight,OmegaMatching.leaf,eq,f]
  simp only [leaf,Statement.perm,map_sum,map_prod,aeval_X,f] at h
  exact h

theorem weight_nonneg (A : Board q) (pos : ∀ i j, 0≤A i j) (v) : 0≤weight A v := by
  rcases direct_range q v with ⟨ij,h⟩|h|h <;> simp [weight,h,pos]

open scoped Classical in
/-- The weights decorate the numerator bits of a feasible rational grid. -/
theorem physical_sum (A : Board q) :
    let L := lengthBits q
    let m := L+L*2
    let n := L*2+1
    letI : Fintype (Grids m (3*KleinOctantClauseReduction.scale m n)) := Fintype.ofEquiv _ grids
    value A=∑ g : Grids m (3*KleinOctantClauseReduction.scale m n),
      term (n:=n) (fun i j h b => weight A (i,j,h,b)) g.val := by
  classical
  unfold value gridPoly
  rw [expansion,map_sum]
  simp [term,map_prod]

theorem positive_iff (A : Board q) (nonneg : ∀ i j, 0≤A i j) :
    0<value A ↔ ∃ p : Equiv.Perm (Fin q), ∀ j, 0<A (p j) j := by
  rw [permanent,Matrix.permanent,Finset.sum_pos_iff_of_nonneg
    (fun p _ => Finset.prod_nonneg (fun j _ => nonneg (p j) j))]
  simp only [Finset.mem_univ,true_and]
  apply exists_congr
  intro p
  constructor
  · intro h j
    have nz := (Finset.prod_ne_zero_iff.mp h.ne') j (Finset.mem_univ _)
    exact lt_of_le_of_ne (nonneg _ _) (Ne.symm nz)
  · exact fun h => Finset.prod_pos (fun j _ => h j)

def boolean (E : Fin q → Fin q → Bool) : Board q := fun i j => (E i j).toNat

theorem boolean_count (E : Fin q → Fin q → Bool) :
    value (boolean E)=(Finset.univ.filter (fun p : Equiv.Perm (Fin q) => ∀ j, E (p j) j=true)).card := by
  rw [permanent,←PermutationTiles.partition_boolean_eq_card,PermutationTiles.partition_eq_permanent]
  simp [boolean,Matrix.permanent]

theorem hall_zero (E : Fin q → Fin q → Bool) : value (boolean E)=0 ↔
    ∃ S : Finset (Fin q), (S.biUnion (fun j => Finset.univ.filter (fun i => E i j))).card<S.card := by
  rw [boolean_count,←PermutationTiles.partition_boolean_eq_card,Nat.cast_eq_zero]
  exact PermutationTiles.partition_boolean_zero_iff E


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMatrixReadout
