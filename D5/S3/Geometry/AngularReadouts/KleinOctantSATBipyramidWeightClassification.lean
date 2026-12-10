/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidWeightClassification
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidWeightClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The cycle product identity completely characterizes single-bipyramid endpoint weights over a field, including zero and signed entries. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidEdgeWeights

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidWeightClassification
open Finset KleinOctantSATSharedAxisFaces KleinOctantSATBipyramidEdgeWeights
set_option autoImplicit false
variable {K : Type*} [Field K]

/-- Each factor lies at the unique intersection of a forward and a reverse axis permutation. -/
private def install (M : Axis → Axis → K) := weights (fun x => M x x)
  (fun y => M (y+2) (y+1)) (fun z => M (z+1) (z+2))

private theorem forward (M : Axis → Axis → K) (i : Axis) :
    edgeWeight (install M) i (i+1)=∏ j,M i j := by
  simp only [install,weights_eval,Fin.prod_univ_three]
  fin_cases i
  · change M 0 0*M 0 2*M 0 1=M 0 0*M 0 1*M 0 2
    ac_rfl
  · change M 1 1*M 1 0*M 1 2=M 1 0*M 1 1*M 1 2
    ac_rfl
  · change M 2 2*M 2 1*M 2 0=M 2 0*M 2 1*M 2 2
    ac_rfl

private theorem backward (M : Axis → Axis → K) (j : Axis) :
    edgeWeight (install M) j (j+2)=∏ i,M i j := by
  simp only [install,weights_eval,Fin.prod_univ_three]
  fin_cases j
  · change M 0 0*M 1 0*M 2 0=M 0 0*M 1 0*M 2 0
    ac_rfl
  · change M 1 1*M 2 1*M 0 1=M 0 1*M 1 1*M 2 1
    ac_rfl
  · change M 2 2*M 0 2*M 1 2=M 0 2*M 1 2*M 2 2
    ac_rfl

private def pivot (p q : Axis → K) (a b : Axis) (z : K) (i j : Axis) :=
  if i=a then (if j=b then z else q j) else if j=b then p i else 1

private theorem zero_matrix (p q : Axis → K) (a b : Axis) (hp : p a=0) (hq : q b=0) :
    (∀ i,∏ j,pivot p q a b 0 i j=p i) ∧ (∀ j,∏ i,pivot p q a b 0 i j=q j) := by
  constructor
  · intro i; by_cases h : i=a
    · subst i; rw [hp]; exact prod_eq_zero (mem_univ b) (by simp [pivot])
    · simp [pivot,h]
  · intro j; by_cases h : j=b
    · subst j; rw [hq]; exact prod_eq_zero (mem_univ a) (by simp [pivot])
    · simp [pivot,h]

private theorem matrix_exists (p q : Axis → K) (bal : (∏ i,p i)=∏ j,q j) :
    ∃ M : Axis → Axis → K,(∀ i,∏ j,M i j=p i) ∧ (∀ j,∏ i,M i j=q j) := by
  classical
  by_cases zero : (∏ i,p i)=0
  · obtain ⟨a,_,ha⟩ := prod_eq_zero_iff.mp zero
    obtain ⟨b,_,hb⟩ := prod_eq_zero_iff.mp (bal ▸ zero : (∏ j,q j)=0)
    exact ⟨_,zero_matrix p q a b ha hb⟩
  · have never (i : Axis) : q i≠0 := fun h => zero (bal.trans (prod_eq_zero (mem_univ i) h))
    have h1 := never 1
    have h2 := never 2
    rw [Fin.prod_univ_three,Fin.prod_univ_three] at bal
    refine ⟨pivot p q 0 0 (p 0/(q 1*q 2)),?_,?_⟩
    · intro i; fin_cases i <;> simp [pivot,Fin.prod_univ_three]; field_simp
    · intro j; fin_cases j <;> simp [pivot,Fin.prod_univ_three]
      field_simp
      linear_combination bal

theorem realizes_iff (H : Axis → Axis → K) : Realizes H ↔ Balanced H := by
  refine ⟨necessary,fun h => ?_⟩
  let p := fun i : Axis => H i (i+1)
  let q := fun j : Axis => H j (j+2)
  have bal : (∏ i,p i)=∏ j,q j := by
    rw [Fin.prod_univ_three,Fin.prod_univ_three]
    change H 0 1*H 1 2*H 2 0=H 0 2*H 1 0*H 2 1
    exact h.trans (by ac_rfl)
  obtain ⟨M,rows,cols⟩ := matrix_exists p q bal
  refine ⟨install M,fun x y ne => ?_⟩
  have cover : ∀ i j : Axis,i≠j → j=i+1 ∨ j=i+2 := by decide
  rcases cover x y ne with rfl|rfl
  · exact (forward M x).trans (rows x)
  · exact (backward M x).trans (cols x)

theorem one_forbidden : ¬Realizes (fun i j : Axis => if i=0 ∧ j=1 then (0:ℚ) else 1) := by
  intro h
  have impossible := necessary h
  norm_num [KleinOctantSATBipyramidEdgeWeights.Balanced] at impossible

theorem two_forbidden : Realizes (fun i j : Axis => if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then (0:ℚ) else 1) := by
  apply (realizes_iff _).mpr
  norm_num [KleinOctantSATBipyramidEdgeWeights.Balanced]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidWeightClassification
