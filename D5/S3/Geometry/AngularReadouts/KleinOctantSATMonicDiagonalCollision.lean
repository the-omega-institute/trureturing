/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMonicDiagonalCollision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMonicDiagonalCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Factor a monic interpolant over the complex numbers to reproduce every queried answer of the genuine negative-cell board while changing its value at minus one. Nodes may repeat and only have to avoid minus one. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeDiagonalWitness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMonicDiagonalCollision
open Polynomial Finset
open KleinOctantSATNegativeDiagonalWitness (value)
set_option autoImplicit false

private theorem enumerate_roots {k : ℕ} (H : ℂ[X]) (h : H.IsMonicOfDegree k) :
    ∃ x : Fin k → ℂ, ∀ z : ℂ, (∏ i, (1+z+x i))=H.eval z := by
  let l := H.roots.toList
  have split := IsAlgClosed.splits H
  have len : l.length=k := (Multiset.length_toList _).trans (split.natDegree_eq_card_roots.symm.trans h.natDegree_eq)
  subst k
  refine ⟨fun i => -1-l.get i,fun z => ?_⟩
  rw [split.eval_eq_prod_roots_of_monic h.monic]
  have term (i : Fin l.length) : 1+z+(-1-l.get i)=z-l.get i := by ring
  simp only [term]
  rw [←Fin.prod_ofFn]
  change (List.ofFn (fun i : Fin l.length => z-l[i.val])).prod=_
  rw [List.ofFn_getElem_eq_map l (fun y => z-y)]
  change (l.map (z-·)).prod=_
  rw [←Multiset.prod_coe,←Multiset.map_coe,Multiset.coe_toList]

theorem collision {r d : ℕ} (t : Fin r → ℚ) (hr : r≤d+1) (ht : ∀ i,t i≠ -1) :
    ∃ x : Fin (d+1) → ℂ,
      (∀ i, (∏ j,(1+(t i : ℂ)+x j))=(value d (t i) : ℂ)) ∧
      (∏ j,x j)≠(value d (-1) : ℂ) := by
  let w (j : Fin (d+1)) : ℚ := if h : j.val<r then t ⟨j.val,h⟩ else 0
  let P : ℂ[X] := ∏ j, (X-C (w j : ℂ))
  let B : ℂ[X] := (X+1)^d
  let H : ℂ[X] := (X+1)^(d+1)+(X*B-P)
  have base : IsMonicOfDegree (X+1 : ℂ[X]) 1 := by simpa using isMonicOfDegree_X_add_one (1 : ℂ)
  have first : IsMonicOfDegree ((X+1 : ℂ[X])^(d+1)) (d+1) := by simpa using base.pow (d+1)
  have second : IsMonicOfDegree (X*B) (d+1) := by simpa [B,Nat.add_comm] using (isMonicOfDegree_X ℂ).mul (base.pow d)
  have nodal : IsMonicOfDegree P (d+1) :=
    ⟨by simp [P,natDegree_finsetProd_X_sub_C_eq_card],monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)⟩
  have monic : IsMonicOfDegree H (d+1) := first.add_right (second.natDegree_sub_lt (by omega) nodal)
  obtain ⟨x,hx⟩ := enumerate_roots H monic
  have ev (z : ℚ) : H.eval (z : ℂ)=(value d z : ℂ)-∏ j, ((z : ℂ)-(w j : ℂ)) := by
    simp [H,B,P,value,eval_prod,add_comm]
    ring
  refine ⟨x,?_,?_⟩
  · intro i
    rw [hx,ev,prod_eq_zero (mem_univ (Fin.castLE hr i)) (by simp [w,i.isLt]),sub_zero]
  · have atNeg := hx (-1)
    simp only [add_neg_cancel,zero_add] at atNeg
    rw [atNeg,←show ((-1 : ℚ) : ℂ)=-1 by norm_num,ev]
    have hne (j : Fin (d+1)) : w j≠ -1 := by unfold w; split <;> simp [ht]
    have nz : (∏ j, (((-1 : ℚ) : ℂ)-(w j : ℂ)))≠0 := by
      apply prod_ne_zero_iff.mpr
      intro j _
      exact sub_ne_zero.mpr (by exact_mod_cast (hne j).symm)
    intro eq
    exact nz (sub_eq_self.mp eq)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMonicDiagonalCollision
