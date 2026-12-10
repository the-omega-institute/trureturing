/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallPaddedQueries
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallPaddedQueries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One evaluation of the actual full Hall polynomial on a doubled matrix gives a binomial-weighted sum of deletion layers. The number of free auxiliary vertices runs from one to twice the original dimension. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPaddedRectangles

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPaddedQueries
set_option autoImplicit false

open Finset Equiv MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallRectangles
open KleinOctantSATHallThreshold KleinOctantSATHallEdgeSieve KleinOctantSATHallSieveInterpolation
open KleinOctantSATHallPaddedRectangles
variable {n : ℕ}

def free (n d : ℕ) : Mask n := univ.filter fun v => (number v).val<d

theorem free_count {d : ℕ} (h : d≤2*n) : (free n d).card=d := by
  let e : ↥(free n d) ≃ Fin d :=
    { toFun u := ⟨(number u.val).val,(mem_filter.mp u.property).2⟩
      invFun j := ⟨number.symm ⟨j.val,by have := j.isLt; omega⟩,
        by simp [free,j.isLt]⟩
      left_inv := by intro u; apply Subtype.ext; apply number.injective; simp
      right_inv := by intro j; apply Fin.ext; simp }
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e

noncomputable def answer (A : Board n) (z : ℚ) (F : Mask n) : ℚ :=
  1-aeval (entry A z F) (polynomial (bank (n+n) n))

private theorem in_bank (r : Rect (n+n)) : r∈bank (n+n) n ↔ Boundary r := by
  rw [bank,mem_filter]
  simp only [mem_univ,true_and,Boundary,radius]
  omega

private theorem multiplicity (D F : Mask n) (v : ℚ) :
    (∑ U : Mask n,if U.card=D.card+1 then (if U⊆F then v else 0) else 0) =
      (F.card.choose (D.card+1):ℚ)*v := by
  classical
  have eq : ∀ U : Mask n,(if U.card=D.card+1 then (if U⊆F then v else 0) else 0)=
      if U∈F.powersetCard (D.card+1) then v else 0 := by
    intro U
    by_cases h : U.card=D.card+1 <;> by_cases sub : U⊆F <;> simp [mem_powersetCard,h,sub]
  simp_rw [eq]
  rw [←sum_filter,show univ.filter (fun U => U∈F.powersetCard (D.card+1))=F.powersetCard (D.card+1) by ext; simp]
  simp [card_powersetCard]

theorem weighted (A : Board n) (z : ℚ) (F : Mask n) :
    answer A z F = ∑ D : Mask n,(F.card.choose (D.card+1):ℚ)*(maskProduct A D).eval z := by
  classical
  simp only [answer,polynomial,map_sub,map_one,map_sum,map_prod,aeval_X,sub_sub_cancel]
  let term (r : Rect (n+n)) := ∏ p ∈ cells r,(1-entry A z F p)
  change (∑ r ∈ bank (n+n) n,term r)=_
  rw [show bank (n+n) n=univ.filter Boundary by ext r; simp [in_bank],sum_filter]
  rw [←pack.sum_comp (fun r => if Boundary r then term r else 0),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro D _
  rw [←multiplicity D F]
  apply sum_congr rfl
  intro U _
  by_cases h : Boundary (pack (D,U))
  · rw [ite_eq_left h,ite_eq_left ((boundary D U).mp h)]
    exact factor A z F D U h
  · simp [h,mt (boundary D U).mpr h]

theorem triangular (A : Board n) (z : ℚ) {d : ℕ} (bound : d≤2*n) :
    answer A z (free n d)=∑ t ∈ range d,(d.choose (t+1):ℚ)*slice A t z := by
  classical
  rw [weighted,free_count bound]
  have lands (D : Mask n) (_ : D∈univ) : D.card∈range (2*n+1) := by
    simpa [Vert,Nat.lt_succ_iff,two_mul] using D.card_le_univ
  rw [←sum_fiberwise_of_maps_to lands (fun D => (d.choose (D.card+1):ℚ)*(maskProduct A D).eval z)]
  have group (t : ℕ) : (∑ D ∈ univ.filter (fun D : Mask n => D.card=t),
      (d.choose (D.card+1):ℚ)*(maskProduct A D).eval z)=(d.choose (t+1):ℚ)*slice A t z := by
    rw [KleinOctantSATHallSieveInterpolation.slice,mul_sum]
    apply sum_congr
    · ext; simp
    · intro D h
      rw [(mem_powersetCard.mp h).2]
  simp_rw [group]
  symm
  apply sum_subset (Finset.range_mono (by omega))
  intro t _ out
  have td : d<t+1 := by simp only [mem_range] at out; omega
  simp [Nat.choose_eq_zero_of_lt td]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPaddedQueries
