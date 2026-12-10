/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFixedQueryComplexity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFixedQueryComplexity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Determine the exact nonadaptive scalar query complexity on the interpreted board files for arbitrary answer-only decoders, including the zero-order boundary. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseFixedNodes
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCollisionCurves

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedQueryComplexity
open Finset
open KleinOctantSATTwoClauseFixedNodes (fileValue)
open KleinOctantSATArrowBoardSum (matrix)
open KleinOctantSATFixedCollisionCurves (positiveRow negativeRow curve_difference)
open KleinOctantSATTwoClauseRookCurve (curve)
set_option autoImplicit false

/-- Nodes depend only on the order. The decoder receives exactly the vector of scalar file answers. -/
def Recovers (k r : ℕ) : Prop := ∃ (nodes : Fin r → ℚ) (read : (Fin r → ℚ) → ℚ),
  (∀ i,0≤nodes i) ∧ ∀ A : Matrix (Fin k) (Fin k) ℚ, read (fun j => fileValue A (nodes j))=A.permanent

theorem collision {k r : ℕ} (hk : 0<k) (hr : r≤k) (t : Fin r → ℚ) (ht : ∀ i,0≤t i) :
    ∃ A B : Matrix (Fin k) (Fin k) ℚ,
      (∀ j,fileValue A (t j)=fileValue B (t j)) ∧ A.permanent≠B.permanent := by
  cases k with
  | zero => omega
  | succ d =>
    let nodes (i : Fin (d+1)) := if h : i.val<r then t ⟨i.val,h⟩ else 0
    have nonnegative (i) : 0≤nodes i := by unfold nodes; split <;> simp [ht]
    let A := matrix (positiveRow nodes)
    let B := matrix (negativeRow nodes)
    have diff (x : ℚ) : (curve A).eval x-(curve B).eval x= -(∏ i,(x-nodes i)) :=
      curve_difference nodes nonnegative x
    refine ⟨A,B,?_,?_⟩
    · intro j
      simp only [fileValue,KleinOctantSATTwoClauseNonnegativeQueries.sample,Option.getD_some]
      apply sub_eq_zero.mp
      rw [diff,prod_eq_zero (mem_univ (Fin.castLE hr j)) (by simp [nodes,j.isLt]),neg_zero]
    · have eq := diff (-1)
      rw [KleinOctantSATTwoClauseRookCurve.at_signed,KleinOctantSATTwoClauseRookCurve.at_signed] at eq
      apply sub_ne_zero.mp
      rw [eq]
      apply neg_ne_zero.mpr
      apply prod_ne_zero_iff.mpr
      intro i _
      have := nonnegative i
      linarith

theorem lower {k r : ℕ} (hk : 0<k) (h : Recovers k r) : k+1≤r := by
  obtain ⟨t,read,ht,decode⟩ := h
  by_contra small
  obtain ⟨A,B,same,ne⟩ := collision hk (show r≤k by omega) t ht
  exact ne ((decode A).symm.trans ((congrArg read (funext same)).trans (decode B)))

theorem upper (k : ℕ) : Recovers k (k+1) := by
  obtain ⟨⟨t,c,ht,decode⟩,_⟩ := KleinOctantSATTwoClauseFixedNodes.file_optimal (k:=k) (r:=0)
  exact ⟨t,fun y => ∑ j, c j*y j,ht,fun A => (decode A).symm⟩

theorem zero : Recovers 0 0 := by
  exact ⟨Fin.elim0,fun _ => 1,fun i => i.elim0,fun A => by simp [Matrix.permanent]⟩

theorem exact_complexity (k : ℕ) :
    let n := if k=0 then 0 else k+1
    Recovers k n ∧ ∀ r, Recovers k r → n≤r := by
  cases k with
  | zero => exact ⟨zero,fun _ _ => Nat.zero_le _⟩
  | succ d => exact ⟨upper _,fun _ => lower (Nat.zero_lt_succ _)⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedQueryComplexity
