/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOppositeMarkAnchor
   mirror-E: none(waiver:actual-face-transport-topological-obstruction)
   anchors: []
   utility: none
   digest: Every covered opposite-mark component in an actual face-paired carrier has a single-mark anchor. -/

import D5.S3.Geometry.Hyperideal.ActualCornerTransport
import Mathlib.Tactic

set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPOppositeMarkAnchor

open D5.S3.Geometry.Hyperideal.ActualCornerTransport

/-- The opposite physical edge slot in the original six-edge order. -/
private def opposite : Fin 6 → Fin 6 := ![3,4,5,0,1,2]

private theorem every_face_hits_pair : ∀ j : Fin 6, ∀ f : Fin 4,
    ∃ r : Fin 3, faceEdge f r = j ∨ faceEdge f r = opposite j := by decide

private theorem transverse_exists : ∀ j : Fin 6,
    ∃ k : Fin 6, k ≠ j ∧ k ≠ opposite j := by decide

/-- The actual marked graph relation, with multiplicity and loops allowed. -/
def markedPair {T : Type*} (q : Pairing T) (M : GlobalEdge q → Prop)
    (e v : GlobalEdge q) : Prop :=
  ∃ t : T, ∃ j : Fin 6, e = P q (t,j) ∧ v = P q (t,opposite j) ∧ M e ∧ M v

/-- A singly-marked anchor contained in the actual component of a mark.
At most two marked occurrences per cell, if two opposite, is supplied
by the explicit local physical-slot hypothesis. -/
theorem actual_component_has_anchor {T : Type*} (q : Pairing T)
    (M : GlobalEdge q → Prop)
    (hpattern : ∀ t : T, ∀ j k : Fin 6,
      M (P q (t,j)) → M (P q (t,k)) → k = j ∨ k = opposite j)
    (hcoverage : ∀ e : GlobalEdge q, ¬ M e →
      ∃ t : T, (∀ j : Fin 6, ¬ M (P q (t,j))) ∧ ∃ j : Fin 6, P q (t,j) = e)
    (t₀ : T) (j₀ : Fin 6) (hm₀ : M (P q (t₀,j₀))) :
    ∃ t : T, ∃ j : Fin 6, M (P q (t,j)) ∧
      Relation.EqvGen (markedPair q M) (P q (t₀,j₀)) (P q (t,j)) ∧
      ¬ M (P q (t,opposite j)) := by
  classical
  by_contra hn
  let C : T → Prop := fun t => ∃ j : Fin 6, M (P q (t,j)) ∧
    Relation.EqvGen (markedPair q M) (P q (t₀,j₀)) (P q (t,j))
  have cc₀ : C t₀ := ⟨j₀, hm₀, Relation.EqvGen.refl _⟩
  have face_closed : ∀ t : T, ∀ f : Fin 4, C t → C (q.p (t,f)).1 := by
    intro t f ht
    obtain ⟨j,hj,hpath⟩ := ht
    have ho : M (P q (t,opposite j)) := by
      by_contra h
      exact hn ⟨t,j,hj,hpath,h⟩
    have hpatho : Relation.EqvGen (markedPair q M)
        (P q (t₀,j₀)) (P q (t,opposite j)) :=
      Relation.EqvGen.trans _ _ _ hpath (Relation.EqvGen.rel _ _ ⟨t,j,rfl,rfl,hj,ho⟩)
    obtain ⟨r,hr⟩ := every_face_hits_pair j f
    let i : Slot T := ((t,f),r)
    have hface : P q (edge i) = P q (edge (J q i)) :=
      Quotient.sound (Relation.EqvGen.rel _ _ ⟨i,rfl,rfl⟩)
    have hmark : M (P q (edge i)) ∧ Relation.EqvGen (markedPair q M)
        (P q (t₀,j₀)) (P q (edge i)) := by
      change M (P q (t,faceEdge f r)) ∧ Relation.EqvGen (markedPair q M)
        (P q (t₀,j₀)) (P q (t,faceEdge f r))
      rcases hr with h | h
      · rw [h]; exact ⟨hj,hpath⟩
      · rw [h]; exact ⟨ho,hpatho⟩
    rw [hface] at hmark
    exact ⟨(edge (J q i)).2,hmark⟩
  have edge_closed (o z : Occurrence T) (h : edgeRel q o z) : C o.1 ↔ C z.1 := by
    obtain ⟨i,hi,hj⟩ := h
    rw [← hi,← hj]
    rcases i with ⟨⟨t,f⟩,r⟩
    change C t ↔ C (q.p (t,f)).1
    constructor
    · exact face_closed t f
    · intro h'
      have h'' := face_closed (q.p (t,f)).1 (q.p (t,f)).2 h'
      have he : ((q.p (t,f)).1,(q.p (t,f)).2) = q.p (t,f) := Prod.eta _
      rw [he, q.involutive (t,f)] at h''
      exact h''
  have quotient_closed {o z : Occurrence T} (h : P q o = P q z) :
      C o.1 ↔ C z.1 := by
    have h' : Relation.EqvGen (edgeRel q) o z := Quotient.exact h
    clear h
    induction h' with
    | rel a b h => exact edge_closed a b h
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨k,hk,hko⟩ := transverse_exists j₀
  have hnot : ¬ M (P q (t₀,k)) := by
    intro h
    rcases hpattern t₀ j₀ k hm₀ h with he | he
    · exact hk he
    · exact hko he
  obtain ⟨t,ht,j,hj⟩ := hcoverage (P q (t₀,k)) hnot
  have hCt : C t := (quotient_closed hj).mpr cc₀
  obtain ⟨j',hm',_⟩ := hCt
  exact ht j' hm'


open scoped BigOperators

private theorem opposite_ne (j : Fin 6) : j ≠ opposite j := by
  fin_cases j <;> decide

/-- Exact joint-kernel injection on actual covered opposite-mark carriers.
The vector vanishes on the unmarked owners, and its full six-slot row
pairing vanishes on every marked cell. Nonzero coefficients at the marked
slots propagate zero from the actual singly-marked anchors. -/
theorem actual_marked_kernel_zero {T : Type*} (q : Pairing T)
    (M : GlobalEdge q → Prop)
    (hpattern : ∀ t : T, ∀ j k : Fin 6,
      M (P q (t,j)) → M (P q (t,k)) → k = j ∨ k = opposite j)
    (hcoverage : ∀ e : GlobalEdge q, ¬ M e →
      ∃ t : T, (∀ j : Fin 6, ¬ M (P q (t,j))) ∧ ∃ j : Fin 6, P q (t,j) = e)
    (z : GlobalEdge q → ℝ) (a : T → Fin 6 → ℝ)
    (hfixed : ∀ e, ¬ M e → z e = 0)
    (hnonzero : ∀ t j, M (P q (t,j)) → a t j ≠ 0)
    (hrow : ∀ t, (∃ j : Fin 6, M (P q (t,j))) →
      (∑ j : Fin 6, a t j * z (P q (t,j))) = 0) :
    ∀ e, z e = 0 := by
  classical
  have pair_row (t : T) (j : Fin 6) (hj : M (P q (t,j))) :
      a t j * z (P q (t,j)) + a t (opposite j) * z (P q (t,opposite j)) = 0 := by
    have hsum : (∑ k : Fin 6, a t k * z (P q (t,k))) =
        ∑ k ∈ ({j,opposite j} : Finset (Fin 6)), a t k * z (P q (t,k)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hkm : ¬ M (P q (t,k)) := by
        intro hm
        rcases hpattern t j k hj hm with h | h
        · exact hk (by simp [h])
        · exact hk (by simp [h])
      rw [hfixed _ hkm,mul_zero]
    rw [Finset.sum_pair (opposite_ne j)] at hsum
    exact hsum.symm.trans (hrow t ⟨j,hj⟩)
  have pair_zero (e v : GlobalEdge q) (h : markedPair q M e v) :
      z e = 0 ↔ z v = 0 := by
    obtain ⟨t,j,he,hv,hm,hmv⟩ := h
    subst e
    subst v
    have hsum := pair_row t j hm
    constructor
    · intro hz
      rw [hz,mul_zero,zero_add] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left (hnonzero _ _ hmv)
    · intro hz
      rw [hz,mul_zero,add_zero] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left (hnonzero _ _ hm)
  have path_zero {e v : GlobalEdge q}
      (h : Relation.EqvGen (markedPair q M) e v) :
      z e = 0 ↔ z v = 0 := by
    induction h with
    | rel e v h => exact pair_zero e v h
    | refl e => rfl
    | symm e v _ ih => exact ih.symm
    | trans e v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro e
  refine Quotient.inductionOn e ?_
  rintro ⟨t,j⟩
  change z (P q (t,j)) = 0
  by_cases hm : M (P q (t,j))
  · obtain ⟨t',j',hm',hp,hopp⟩ := actual_component_has_anchor q M hpattern hcoverage t j hm
    have hs := pair_row t' j' hm'
    rw [hfixed _ hopp,mul_zero,add_zero] at hs
    have hz : z (P q (t',j')) = 0 :=
      (mul_eq_zero.mp hs).resolve_left (hnonzero _ _ hm')
    exact (path_zero hp).mpr hz
  · exact hfixed _ hm

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPOppositeMarkAnchor
