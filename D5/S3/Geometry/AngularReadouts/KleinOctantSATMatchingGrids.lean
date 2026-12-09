/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMatchingGrids
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMatchingGrids
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For arbitrary rational signs, a compatible rational grid with a nonzero individual contribution exists exactly when the nonzero support admits a perfect matching, including when the sum over all grids cancels. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATOneEdgeCancellation

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMatchingGrids
set_option autoImplicit false

open KleinOctantSATMatrixReadout KleinOctantSATOneEdgeCancellation KleinOctantSATPermutationFile
open KleinOctantGridReadback KleinOctantUnrestrictedSum KleinOctantClauseReduction
variable {q : ℕ}

abbrev layers (q : ℕ) := lengthBits q+lengthBits q*2
abbrev precision (q : ℕ) := lengthBits q*2+1
abbrev Grid (q : ℕ) := Grids (layers q) (3*scale (layers q) (precision q))

def contribution (A : Board q) (g : Grid q) : ℚ :=
  term (n:=precision q) (fun i j h b => weight A (i,j,h,b)) g.val

private theorem cell_support (A : Board q) (E : Mask q) (hs : sameSupport E A) (v) :
    weight A v≠0 ↔ weight (boolean E) v≠0 := by
  rcases KleinOctantSATGridPermanent.direct_range q v with ⟨ij,h⟩|h|h
  · simp only [weight,h,Sum.elim_inl]
    rw [hs]
    cases eq : E ij.1 ij.2 <;> simp [boolean,eq]
  · simp [weight,h]
  · simp [weight,h]

theorem contribution_support (A : Board q) (E : Mask q) (hs : sameSupport E A) (g : Grid q) :
    contribution A g≠0 ↔ contribution (boolean E) g≠0 := by
  unfold contribution term
  simp only [Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const,cell_support A E hs]

private theorem prod_binary {ι : Type} [Fintype ι] (f : ι → ℚ)
    (bit : ∀ i, f i=0 ∨ f i=1) : (∏ i, f i)=0 ∨ (∏ i, f i)=1 := by
  classical
  by_cases h : (∏ i, f i)=0
  · exact Or.inl h
  · exact Or.inr (Finset.prod_eq_one (fun i hi => (bit i).resolve_left ((Finset.prod_ne_zero_iff.mp h) i hi)))

private theorem boolean_binary (E : Mask q) (g : Grid q) :
    contribution (boolean E) g=0 ∨ contribution (boolean E) g=1 := by
  have bit (v) : weight (boolean E) v=0 ∨ weight (boolean E) v=1 := by
    rcases KleinOctantSATGridPermanent.direct_range q v with ⟨ij,h⟩|h|h
    · cases eq : E ij.1 ij.2 <;> simp [weight,boolean,h,eq]
    · simp [weight,h]
    · simp [weight,h]
  unfold contribution term
  exact prod_binary _ fun _ => prod_binary _ fun _ => prod_binary _ fun _ => bit _

private theorem indicator_count {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (∑ i, if P i then (1:ℚ) else 0)=(Nat.card {i // P i} : ℚ) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [Finset.sum_boole]

/-- Count rational coordinate arrays once, regardless of how many integral lifts realize them. -/
theorem grid_count (A : Board q) (E : Mask q) (hs : sameSupport E A) :
    Nat.card {g : Grid q // contribution A g≠0}=(matchings E).card := by
  classical
  let : Fintype (Grid q) := Fintype.ofEquiv _ grids
  have total : value (boolean E)=∑ g : Grid q, contribution (boolean E) g := physical_sum _
  have single (g : Grid q) : contribution (boolean E) g=if contribution A g≠0 then 1 else 0 := by
    rcases boolean_binary E g with z|one
    · have no : ¬contribution A g≠0 := fun h => (contribution_support A E hs g).mp h z
      simp [no,z]
    · have yes : contribution A g≠0 := (contribution_support A E hs g).mpr (one ▸ one_ne_zero)
      simp [yes,one]
  apply Nat.cast_injective (R:=ℚ)
  calc
    _ = ∑ g : Grid q, (if contribution A g≠0 then (1:ℚ) else 0) := (indicator_count _).symm
    _ = ∑ g : Grid q, contribution (boolean E) g := Finset.sum_congr rfl fun g _ => (single g).symm
    _ = value (boolean E) := total.symm
    _ = _ := boolean_count E

theorem grid_exists (A : Board q) (E : Mask q) (hs : sameSupport E A) :
    (∃ g : Grid q, contribution A g≠0) ↔ (matchings E).Nonempty := by
  classical
  let : Fintype (Grid q) := Fintype.ofEquiv _ grids
  rw [←Finset.card_pos,←grid_count A E hs,Nat.card_pos_iff]
  exact ⟨fun ⟨g,h⟩ => ⟨⟨⟨g,h⟩⟩,inferInstance⟩,fun ⟨⟨g⟩,_⟩ => ⟨g.val,g.property⟩⟩

theorem two_grid_count :
    Nat.card {g : Grid 2 // contribution (marked (fun _ _ => true) (0,0) (-1)) g≠0}=2 := by
  rw [grid_count _ _ (marked_support _ _ (by norm_num : (-1:ℚ)≠0))]
  decide +kernel


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMatchingGrids
