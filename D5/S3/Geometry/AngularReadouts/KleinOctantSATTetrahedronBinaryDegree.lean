/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronBinaryDegree
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronBinaryDegree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rational function reading zero and one on two disjoint nonempty sets of rational parameters has optimal maximum numerator and denominator degree equal to the larger class size. Two nodal products give an explicit pole-free-on-the-code construction. -/
import Mathlib.LinearAlgebra.Lagrange

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronBinaryDegree
set_option autoImplicit false

open Polynomial Finset
open scoped Polynomial

def Reads (U V : Finset ℚ) (p q : ℚ[X]) : Prop :=
  (∀ x∈U,q.eval x≠0 ∧ p.eval x/q.eval x=0) ∧
  (∀ x∈V,q.eval x≠0 ∧ p.eval x/q.eval x=1)

private theorem vanish_bound {S : Finset ℚ} {f : ℚ[X]} (ne : f≠0) (h : ∀ x∈S,f.eval x=0) :
    S.card≤f.natDegree :=
  card_le_degree_of_subset_roots (fun x hx => (mem_roots ne).mpr (h x hx))

theorem lower {U V : Finset ℚ} {p q : ℚ[X]} (u : U.Nonempty) (v : V.Nonempty) (h : Reads U V p q) :
    max U.card V.card ≤ max p.natDegree q.natDegree := by
  have off (x) (hx : x∈U) : p.eval x=0 := (div_eq_zero_iff.mp (h.1 x hx).2).resolve_right (h.1 x hx).1
  have on (x) (hx : x∈V) : p.eval x=q.eval x := (div_eq_one_iff_eq (h.2 x hx).1).mp (h.2 x hx).2
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  have pNZ : p≠0 := fun eq => (h.2 b hb).1 (by simpa [eq] using (on b hb).symm)
  have dNZ : p-q≠0 := by
    intro e
    exact (h.1 a ha).1 ((sub_eq_zero.mp e) ▸ off a ha)
  apply max_le
  · exact (vanish_bound pNZ off).trans (le_max_left ..)
  · exact (vanish_bound dNZ (fun x hx => by simp [on x hx])).trans (natDegree_sub_le ..)

theorem attained (U V : Finset ℚ) (apart : Disjoint U V) :
    ∃ p q : ℚ[X],Reads U V p q ∧ max p.natDegree q.natDegree≤max U.card V.card := by
  let a : ℚ[X] := Lagrange.nodal U id
  let b : ℚ[X] := Lagrange.nodal V id
  refine ⟨a,a+b,⟨?_,?_⟩,?_⟩
  · intro x hx
    have h0 : a.eval x=0 := Lagrange.eval_nodal_at_node (v := id) hx
    have nz : b.eval x≠0 := Lagrange.eval_nodal_not_at_node fun j hj e => disjoint_left.mp apart hx (e ▸ hj)
    simp [h0,nz]
  · intro x hx
    have h0 : b.eval x=0 := Lagrange.eval_nodal_at_node (v := id) hx
    have nz : a.eval x≠0 := Lagrange.eval_nodal_not_at_node fun j hj e => disjoint_left.mp apart (e ▸ hj) hx
    simp [h0,nz]
  · apply max_le
    · simp [a]
    · simpa [a,b] using natDegree_add_le a b


end D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronBinaryDegree
