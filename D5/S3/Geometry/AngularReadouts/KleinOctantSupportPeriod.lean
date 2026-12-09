/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSupportPeriod
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSupportPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every grid block with nonintegral rational root has a periodic set of compatible signed roots. One positive period works simultaneously for every realizable zero pattern. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantEndpointLifts

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSupportPeriod
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantEndpointLifts
abbrev Mask := Finset (Fin 107)
def vanishes (S : Mask) (z : Array107 ℤ) := ∀ j ∈ S, z j=0
def fiber (S : Mask) (T : ℤ) := ∃ z, equations 1 z ∧ vanishes S z ∧ root 1 z=T
def periodic (S : Mask) (p : ℕ) := ∀ T h : ℤ, fiber S T → fiber S (T+h*p)

/-- A grid row and any signed solution give a homogeneous integer direction
on their common zero pattern. It translates *every* signed solution there. -/
theorem translate {S : Mask} {D : ℤ} {u z : Array107 ℤ}
    (eu : equations D u) (uz : vanishes S u) (ez : equations 1 z) (zz : vanishes S z)
    {T : ℤ} (ht : fiber S T) (h : ℤ) :
    fiber S (T+h*(root D u-D*root 1 z)) := by
  obtain ⟨y,ey,yz,hy⟩ := ht
  let v (j : Fin 107) := y j+h*(u j-D*z j)
  refine ⟨v,⟨fun c => ?_,fun e he => ?_⟩,fun j hj => ?_,?_⟩
  · dsimp [v]
    linear_combination ey.1 c+h*eu.1 c-h*D*ez.1 c
  · simp [v,ey.2 e he,eu.2 e he,ez.2 e he]
  · simp [v,yz j hj,uz j hj,zz j hj]
  · unfold root at hy ⊢
    dsimp [v]
    linear_combination hy

theorem grid_period {S : Mask} {D : ℤ} {u : Array107 ℤ}
    (eu : equations D u) (uz : vanishes S u) (frac : ∀ t : ℤ, root D u≠D*t) :
    ∃ p : ℕ, 0<p ∧ periodic S p := by
  by_cases occupied : ∃ t, fiber S t
  · obtain ⟨t,z,ez,zz,hz⟩ := occupied
    let a := root D u-D*root 1 z
    have nz : a≠0 := sub_ne_zero.mpr (frac _)
    refine ⟨a.natAbs,Int.natAbs_pos.mpr nz,fun T h ht => ?_⟩
    by_cases pos : 0≤a
    · rw [Int.natCast_natAbs,abs_of_nonneg pos]
      exact translate eu uz ez zz ht h
    · rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge pos)]
      simpa only [neg_mul,mul_neg] using translate eu uz ez zz ht (-h)
  · exact ⟨1,by decide,fun T _ ht => (occupied ⟨T,ht⟩).elim⟩

/-- The number of zero patterns depends only on the fixed block. The common
period need not be computed to get a bound independent of the chain length. -/
theorem uniform_period : ∃ M : ℕ, 0<M ∧ ∀ (S : Mask), (∃ p, 0<p ∧ periodic S p) → periodic S M := by
  classical
  let good (S : Mask) := ∃ p, 0<p ∧ periodic S p
  let p (S : Mask) := if h : good S then h.choose else 1
  have valid {S} (h : good S) : 0<p S ∧ periodic S (p S) := by
    simpa only [p,dite_eq_left h] using h.choose_spec
  have pos (S) : 0<p S := by
    by_cases h : good S
    · exact (valid h).1
    · simp [p,h]
  refine ⟨∏ S, p S,Finset.prod_pos (fun S _ => pos S),fun S h T a ht => ?_⟩
  obtain ⟨q,hq⟩ := Finset.dvd_prod_of_mem p (Finset.mem_univ S)
  have eq : (↑(∏ s, p s) : ℤ)=(p S:ℤ)*q := by exact_mod_cast hq
  rw [eq]
  convert (valid h).2 T (a*q) ht using 1
  ring


end D5.S3.Geometry.AngularReadouts.KleinOctantSupportPeriod
