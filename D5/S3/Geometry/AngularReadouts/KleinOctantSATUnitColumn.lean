/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATUnitColumn
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATUnitColumn
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rescaling one column centers the physical grid readout at the number of matchings avoiding the marked edge minus the chosen threshold. Every rational bit label then lies in the closed unit interval in absolute value. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATThresholdSign

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATUnitColumn
set_option autoImplicit false

open KleinOctantSATMatrixReadout KleinOctantSATOneEdgeCancellation KleinOctantSATRootOracle Finset
variable {q : ℕ}

/-- All edges off the marked column retain their Boolean weights. -/
def column (x : Query q) (s : ℚ) : Board q := fun i j =>
  if x.1 i j then
    if j=x.2.2 then (if i=x.2.1 then -s else 1-s) else 1
  else 0

theorem unit_weights (x : Query q) {s : ℚ} (lo : 0 ≤ s) (hi : s ≤ 1) (i j) :
    -1≤column x s i j ∧ column x s i j≤1 := by
  unfold column
  split_ifs <;> constructor <;> linarith

theorem unit_grid_labels (x : Query q) {s : ℚ} (lo : 0 ≤ s) (hi : s ≤ 1) (v) :
    -1≤weight (column x s) v ∧ weight (column x s) v≤1 := by
  rcases KleinOctantSATGridPermanent.direct_range q v with ⟨ij,h⟩|h|h
  · simpa only [weight,h,Sum.elim_inl] using unit_weights x lo hi ij.1 ij.2
  · simp [weight,h]
  · simp [weight,h]

private theorem term (x : Query q) (s : ℚ) (p : Perm q) :
    (∏ j, column x s (p j) j)=if p∈matchings x.1 then
      (if p x.2.2=x.2.1 then -s else 1-s) else 0 := by
  classical
  by_cases h : ∀ j, x.1 (p j) j=true
  · simp only [matchings,Finset.mem_filter,Finset.mem_univ,true_and,h,ite_true,column]
    rw [prod_eq_single x.2.2]
    · simp
    · intro j _ ne
      simp [ne]
    · simp
  · obtain ⟨j,bad⟩ := not_forall.mp h
    have no : p∉matchings x.1 := by simpa [matchings] using h
    simp only [no,ite_false]
    exact prod_eq_zero (mem_univ j) (by simp [column,bad])

theorem readout (x : Query q) (s : ℚ) :
    value (column x s)=(around x.1 x.2).card-s*(matchings x.1).card := by
  classical
  rw [permanent,Matrix.permanent]
  simp_rw [term]
  rw [←sum_filter,←counts x.1 x.2]
  simp [Finset.sum_ite,through,around]
  ring

/-- The exact centered threshold has absolute output distance at least one half. -/
def center (N k : ℕ) : ℚ := (2*(k:ℚ)+1)/(2*N)

theorem centered (x : Query q) {N : ℕ} (total : (matchings x.1).card=N) (pos : 0<N) (k : ℕ) :
    value (column x (center N k))=(around x.1 x.2).card-k-1/2 := by
  rw [readout,total,center]
  have nz : (N:ℚ)≠0 := Nat.cast_ne_zero.mpr pos.ne'
  field_simp
  ring


end D5.S3.Geometry.AngularReadouts.KleinOctantSATUnitColumn
