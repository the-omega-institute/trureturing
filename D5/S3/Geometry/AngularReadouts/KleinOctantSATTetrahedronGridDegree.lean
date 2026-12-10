/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronGridDegree
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronGridDegree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On a finite Cartesian grid of six squared lengths, a rational function with values in a finite alphabet is constant if every axis has more nodes than the alphabet size times its numerator and denominator degree in that axis. The grid can be chosen inside the realizable tetrahedron box. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallFiniteLengthReadouts
import Mathlib.Combinatorics.Nullstellensatz

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronGridDegree
set_option autoImplicit false

open Finset MvPolynomial KleinOctantSATMetricParameterVP KleinOctantSATTetrahedronLengthBox

theorem constant (S : Fin 6 → Finset ℚ) (alphabet : Finset ℚ) (p q : P) (d : Fin 6 → ℕ)
    (degP : ∀ i,p.degreeOf i≤d i) (degQ : ∀ i,q.degreeOf i≤d i)
    (wide : ∀ i,alphabet.card*d i<(S i).card)
    (den : ∀ x,(∀ i,x i∈S i) → eval x q≠0)
    (finite : ∀ x,(∀ i,x i∈S i) → eval x p/eval x q∈alphabet) :
    ∃ a∈alphabet,p=C a*q := by
  let f := ∏ a ∈ alphabet,(p-C a*q)
  have bound (i : Fin 6) : f.degreeOf i<(S i).card := by

    calc
      f.degreeOf i ≤ ∑ a ∈ alphabet,(p-C a*q).degreeOf i := degreeOf_prod_le i alphabet (fun a => p-C a*q)
      _ ≤ ∑ _a ∈ alphabet,d i := Finset.sum_le_sum (f := fun a : ℚ => (p-C a*q).degreeOf i) fun a _ =>
        (degreeOf_sub_le ..).trans (max_le (degP i) ((degreeOf_C_mul_le q i a).trans (degQ i)))
      _ = alphabet.card*d i := by simp
      _ < (S i).card := wide i
  have zero : f=0 := eq_zero_of_eval_zero_at_prod_finset f S bound (by
    intro x hx
    simp only [f,map_prod,map_sub,map_mul,eval_C]
    exact prod_eq_zero (finite x hx) (sub_eq_zero.mpr (div_mul_cancel₀ _ (den x hx)).symm))
  obtain ⟨a,ha,h⟩ := Finset.prod_eq_zero_iff.mp zero
  exact ⟨a,ha,sub_eq_zero.mp h⟩

theorem varying (S : Fin 6 → Finset ℚ) (alphabet : Finset ℚ) (p q : P) (d : Fin 6 → ℕ)
    (degP : ∀ i,p.degreeOf i≤d i) (degQ : ∀ i,q.degreeOf i≤d i)
    (den : ∀ x,(∀ i,x i∈S i) → eval x q≠0)
    (finite : ∀ x,(∀ i,x i∈S i) → eval x p/eval x q∈alphabet)
    (x y : Fin 6 → ℚ) (hx : ∀ i,x i∈S i) (hy : ∀ i,y i∈S i)
    (different : eval x p/eval x q≠eval y p/eval y q) :
    ∃ i,(S i).card≤alphabet.card*d i := by
  by_contra! wide
  obtain ⟨a,_,h⟩ := constant S alphabet p q d degP degQ wide den finite
  exact different (by simp [h,den x hx,den y hy])

def node (r : ℚ) (N : ℕ) (j : Fin N) : ℚ := 1+r*((j.val:ℚ)/(N+1))

theorem realizable_grid : ∃ r : ℚ,0<r ∧ ∀ N : ℕ,Function.Injective (node r N) ∧
    ∀ j : Fin 6 → Fin N,Realizable (fun i => node r N (j i)) := by
  obtain ⟨r,hr,box_mem⟩ := box
  refine ⟨r,hr,fun N => ?_⟩
  have pos : (0:ℚ)<N+1 := by positivity
  constructor
  · intro i j h
    unfold node at h
    have e : (i.val:ℚ)=(j.val:ℚ) := by
      field_simp at h
      nlinarith
    exact Fin.ext (by exact_mod_cast e)
  · intro j
    apply box_mem
    intro i
    have val : ((j i).val:ℚ)<N+1 := by exact_mod_cast (Nat.lt_succ_of_lt (j i).isLt)
    have lo : 0≤((j i).val:ℚ)/(N+1) := by positivity
    have hi : ((j i).val:ℚ)/(N+1)<1 := (div_lt_one pos).mpr val
    change 1-r<1+r*(((j i).val:ℚ)/(N+1)) ∧ 1+r*(((j i).val:ℚ)/(N+1))<1+r
    constructor <;> nlinarith


end D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronGridDegree
