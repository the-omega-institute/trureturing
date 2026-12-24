/- GID: D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The bipartite ladder cut complex has the homotopy type of two circles. -/

/-
admission_basis: open-problem-resolution
proof_shape: content
Preregistration: https://github.com/the-omega-institute/trureturing/issues/43565
Unfinished escape audit: https://github.com/the-omega-institute/trureturing/issues/43580
Source: https://arxiv.org/html/2612.16996v1#S9.SS2
-/

import D5.S3.Combinatorics.Graph.LadderCut.BipartiteLadderCollapse
import D5.S3.Combinatorics.Graph.LadderCut.BipartiteLadderRows
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalCyclicLinks
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The bipartite codimension-three ladder cut complex

The finite free-pair sequence ends at two cyclic edge complexes. Linear
barycentric coordinates identify each cyclic gluing with the corresponding
part of the geometric realization. This gives the homotopy type asked for in
the bipartite codimension-three branch of Question 9.2.
-/

set_option autoImplicit false

noncomputable section

namespace BipartiteLadder

open Set
open scoped ContinuousMap
open D5.S3.Geometry.FiniteConeCollapse (faceSimplex realization realization_mem_iff)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SphericalDevelopment
  (LinkInterval LinkSectorPoint JoinLinkEnds linkStart linkFinish linkSucc normalize_link_endpoint
    glued_link_circle_homeomorphism)

variable {n : ℕ} [NeZero n]

private theorem linkSucc_eq_next (i : Fin n) : linkSucc i = next i := by
  apply Fin.ext
  have hn : 1 < n ∨ n = 1 := by have := NeZero.pos n; omega
  rcases hn with hn | hn
  · simp [linkSucc, next, Fin.val_add, Nat.mod_eq_of_lt hn]
  · have hi := (linkSucc i).isLt
    have hj := (next i).isLt
    omega

private def edgeCoord (b : Bool) (p : LinkSectorPoint n) (w : Vertex n) : ℝ :=
  if w = (p.1, b) then 1 - p.2.val else if w = (next p.1, b) then p.2.val else 0

private theorem endpoints_ne (hn : 5 ≤ n) (i : Fin n) (b : Bool) :
    (i, b) ≠ (next i, b) := fun h => next_ne (by omega) i (congrArg Prod.fst h).symm

private theorem edgeCoord_left (b : Bool) (p : LinkSectorPoint n) :
    edgeCoord b p (p.1, b) = 1 - p.2.val := by simp [edgeCoord]

private theorem edgeCoord_right (hn : 5 ≤ n) (b : Bool) (p : LinkSectorPoint n) :
    edgeCoord b p (next p.1, b) = p.2.val := by
  simp [edgeCoord, (endpoints_ne hn p.1 b).symm]

private theorem edgeCoord_zero (b : Bool) (p : LinkSectorPoint n) {v : Vertex n}
    (hv : v ∉ cyclePair (p.1, b)) : edgeCoord b p v = 0 := by
  simp only [cyclePair, cycleNext, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  simp [edgeCoord, hv.1, hv.2]

private theorem cyclePair_mem (v : Vertex n) : cyclePair v ∈ cycles n :=
  ⟨⟨v, Finset.mem_insert_self _ _⟩, v, fun _ h => h⟩

private def edgePoint (hn : 5 ≤ n) (b : Bool) (p : LinkSectorPoint n) : Space (cycles n) := by
  refine ⟨edgeCoord b p, (realization_mem_iff _ _).mpr
    ⟨cyclePair (p.1, b), cyclePair_mem _, ?_⟩⟩
  refine ⟨?_, ?_, fun _ h => edgeCoord_zero b p h⟩
  · intro v
    unfold edgeCoord
    split_ifs
    · exact sub_nonneg.mpr p.2.property.2
    · exact p.2.property.1
    · exact le_rfl
  · have hsum : ∑ v ∈ cyclePair (p.1, b), edgeCoord b p v = ∑ v, edgeCoord b p v :=
      Finset.sum_subset (Finset.subset_univ _) (fun _ _ hv => edgeCoord_zero b p hv)
    rw [← hsum]
    change (∑ v ∈ ({(p.1, b), (next p.1, b)} : Finset (Vertex n)), edgeCoord b p v) = 1
    rw [Finset.sum_pair (endpoints_ne hn p.1 b), edgeCoord_left, edgeCoord_right hn]
    exact sub_add_cancel _ _

private theorem continuous_edgePoint (hn : 5 ≤ n) (b : Bool) :
    Continuous (edgePoint hn b) := by
  apply continuous_induced_rng.mpr
  apply continuous_sigma
  intro i
  apply continuous_pi
  intro v
  change Continuous fun t : LinkInterval =>
    if v = (i, b) then 1 - t.val else if v = (next i, b) then t.val else 0
  split_ifs
  · exact continuous_const.sub continuous_subtype_val
  · exact continuous_subtype_val
  · exact continuous_const

private theorem edgePoint_glues (hn : 5 ≤ n) (b : Bool) {p q : LinkSectorPoint n}
    (h : JoinLinkEnds n p q) : edgePoint hn b p = edgePoint hn b q := by
  cases h with
  | next i =>
    apply Subtype.ext
    funext v
    change edgeCoord b ⟨i, linkFinish⟩ v = edgeCoord b ⟨linkSucc i, linkStart⟩ v
    by_cases hv : v = (next i, b)
    · subst v
      rw [edgeCoord_right hn]
      simp [edgeCoord, linkSucc_eq_next, linkStart, linkFinish]
    · have he := endpoints_ne hn i b
      simp [edgeCoord, linkSucc_eq_next, linkStart, linkFinish, hv]

private abbrev GluedCycle (n : ℕ) := Quot (JoinLinkEnds n)

private def gluedPoint (hn : 5 ≤ n) (b : Bool) : GluedCycle n → Space (cycles n) :=
  Quot.lift (edgePoint hn b) (fun _ _ => edgePoint_glues hn b)

private theorem continuous_gluedPoint (hn : 5 ≤ n) (b : Bool) :
    Continuous (gluedPoint hn b) :=
  continuous_quot_lift (fun _ _ h => edgePoint_glues hn b h) (continuous_edgePoint hn b)

private theorem normalized_edgePoint_eq (hn : 5 ≤ n) {b c : Bool} {p q : LinkSectorPoint n}
    (hp : p.2.val < 1) (hq : q.2.val < 1) (h : edgePoint hn b p = edgePoint hn c q) :
    b = c ∧ p = q := by
  obtain ⟨i, t⟩ := p
  obtain ⟨j, u⟩ := q
  have coord (v : Vertex n) : edgeCoord b ⟨i, t⟩ v = edgeCoord c ⟨j, u⟩ v :=
    congrArg (fun (x : Space (cycles n)) => x.val v) h
  have hi : (i, b) ∈ cyclePair (j, c) := by
    by_contra hmiss
    have hh := coord (i, b)
    rw [edgeCoord_left, edgeCoord_zero c ⟨j, u⟩ hmiss] at hh
    exact (ne_of_gt (sub_pos.mpr hp)) hh
  have hj : (j, c) ∈ cyclePair (i, b) := by
    by_contra hmiss
    have hh := (coord (j, c)).symm
    rw [edgeCoord_left, edgeCoord_zero b ⟨i, t⟩ hmiss] at hh
    exact (ne_of_gt (sub_pos.mpr hq)) hh
  simp only [cyclePair, cycleNext, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hi hj
  have hbc : b = c := hi.elim And.right And.right
  subst c
  have hij : i = j := by
    by_contra hne
    have e₁ := (hi.resolve_left fun hh => hne hh.1).1
    have e₂ := (hj.resolve_left fun hh => hne hh.1.symm).1
    have e₃ : prev i = j := by simp [e₁]
    exact prev_ne_next (by omega) i (e₃.trans e₂)
  subst j
  have htu := coord (next i, b)
  rw [edgeCoord_right hn, edgeCoord_right hn] at htu
  exact ⟨rfl, congrArg (fun r : LinkInterval => (⟨i, r⟩ : LinkSectorPoint n)) (Subtype.ext htu)⟩

private theorem gluedPoint_eq (hn : 5 ≤ n) {b c : Bool} (p q : GluedCycle n)
    (h : gluedPoint hn b p = gluedPoint hn c q) : b = c ∧ p = q := by
  induction p using Quot.inductionOn with
  | _ p =>
    induction q using Quot.inductionOn with
    | _ q =>
      obtain ⟨p', hp', hp⟩ := normalize_link_endpoint p
      obtain ⟨q', hq', hq⟩ := normalize_link_endpoint q
      rw [hp, hq] at h ⊢
      obtain ⟨hbc, hpoint⟩ := normalized_edgePoint_eq hn hp' hq' h
      exact ⟨hbc, congrArg (Quot.mk _) hpoint⟩

private def sumPoint (hn : 5 ≤ n) : GluedCycle n ⊕ GluedCycle n → Space (cycles n) :=
  Sum.elim (gluedPoint hn false) (gluedPoint hn true)

private theorem sumPoint_injective (hn : 5 ≤ n) : Function.Injective (sumPoint hn) := by
  intro p q h
  cases p <;> cases q
  · exact congrArg Sum.inl (gluedPoint_eq hn _ _ h).2
  · cases (gluedPoint_eq hn _ _ h).1
  · cases (gluedPoint_eq hn _ _ h).1
  · exact congrArg Sum.inr (gluedPoint_eq hn _ _ h).2

private theorem sumPoint_surjective (hn : 5 ≤ n) : Function.Surjective (sumPoint hn) := by
  intro x
  obtain ⟨s, ⟨_, ⟨i, b⟩, hsub⟩, hx⟩ := (realization_mem_iff _ _).mp x.property
  have zeroOutside (v : Vertex n) (hv : v ∉ cyclePair (i, b)) : x.val v = 0 :=
    hx.2.2 v (fun hm => hv (hsub hm))
  have hsum : x.val (i, b) + x.val (next i, b) = 1 := by
    have hs : (∑ v ∈ cyclePair (i, b), x.val v) = ∑ v, x.val v :=
      Finset.sum_subset (Finset.subset_univ _) (fun _ _ hv => zeroOutside _ hv)
    rw [hx.2.1] at hs
    change (∑ v ∈ ({(i, b), (next i, b)} : Finset (Vertex n)), x.val v) = 1 at hs
    rwa [Finset.sum_pair (endpoints_ne hn i b)] at hs
  let t : LinkInterval := ⟨x.val (next i, b), hx.1 _, by linarith [hx.1 (i, b)]⟩
  have he : edgePoint hn b ⟨i, t⟩ = x := by
    apply Subtype.ext
    funext v
    change edgeCoord b ⟨i, t⟩ v = x.val v
    by_cases hl : v = (i, b)
    · subst v
      rw [edgeCoord_left]
      change 1 - x.val (next i, b) = x.val (i, b)
      linarith
    · by_cases hr : v = (next i, b)
      · subst v
        rw [edgeCoord_right hn]
      · have hm : v ∉ cyclePair (i, b) := by simp [cyclePair, cycleNext, hl, hr]
        rw [edgeCoord_zero b ⟨i, t⟩ hm, zeroOutside _ hm]
  cases b
  · exact ⟨Sum.inl (Quot.mk _ ⟨i, t⟩), he⟩
  · exact ⟨Sum.inr (Quot.mk _ ⟨i, t⟩), he⟩

/-- The two labeled cycle realizations are homeomorphic to the disjoint sum
of the two copies of the unit circle. -/
def cyclesHomeomorph (hn : 5 ≤ n) : Space (cycles n) ≃ₜ (Circle ⊕ Circle) := by
  letI : CompactSpace LinkInterval := compactSpace_Icc (0 : ℝ) 1
  let glue : GluedCycle n ⊕ GluedCycle n ≃ₜ Space (cycles n) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ ⟨sumPoint_injective hn, sumPoint_surjective hn⟩)
      (continuous_sum_dom.mpr ⟨continuous_gluedPoint hn false, continuous_gluedPoint hn true⟩)
  let circle : GluedCycle n ≃ₜ Circle :=
    (glued_link_circle_homeomorphism (by omega : 0 < n)).trans
      (AddCircle.homeomorphCircle (by exact_mod_cast NeZero.ne n))
  exact glue.symm.trans (circle.sumCongr circle)

omit [NeZero n] in
private theorem map_realization {G H : SimpleGraph (Vertex n)} (e : G ≃g H)
    (x : Vertex n → ℝ) (hx : x ∈ realization (tripleCut G)) :
    (fun w => x (e.symm w)) ∈ realization (tripleCut H) := by
  obtain ⟨s, hs, hcoords⟩ := (realization_mem_iff _ _).mp hx
  refine (realization_mem_iff _ _).mpr
    ⟨s.map e.toEquiv.toEmbedding, (map_mem_tripleCut_iff e s).mpr hs, ?_⟩
  refine ⟨fun w => hcoords.1 _, ?_, ?_⟩
  · exact (e.toEquiv.symm.sum_comp x).trans hcoords.2.1
  · intro w hw
    apply hcoords.2.2
    intro hm
    apply hw
    exact Finset.mem_map.mpr ⟨e.symm w, hm, e.apply_symm_apply w⟩

private def cutRelabel {G H : SimpleGraph (Vertex n)} (e : G ≃g H) :
    Space (tripleCut G) ≃ₜ Space (tripleCut H) :=
  (Homeomorph.piCongrLeft (Y := fun _ : Vertex n => ℝ) e.toEquiv).subtype fun x => by
    have hpi : (Homeomorph.piCongrLeft (Y := fun _ : Vertex n => ℝ) e.toEquiv) x =
        fun w => x (e.symm w) := by
      funext w
      calc
        _ = (Homeomorph.piCongrLeft (Y := fun _ : Vertex n => ℝ) e.toEquiv) x
            (e (e.symm w)) := congrArg _ (e.apply_symm_apply w).symm
        _ = _ := Homeomorph.piCongrLeft_apply_apply (Y := fun _ : Vertex n => ℝ)
          e.toEquiv x (e.symm w)
    rw [hpi]
    exact ⟨map_realization e x, fun h => by simpa using map_realization e.symm _ h⟩

/-- At every allowed size, the literal `(2n-3)`-cut complex of the physical
circular or Möbius ladder has the homotopy type of a disjoint union of circles. -/
theorem result (n : ℕ) (hn : 5 ≤ n) (twisted : Bool) (h : Allowed n twisted) :
    Nonempty (Space (sourceCut n hn twisted) ≃ₕ (Circle ⊕ Circle)) := by
  let : NeZero n := ⟨by omega⟩
  let relabel := cutRelabel (rowGraphIso twisted (by omega : 2 ≤ n) h)
  exact ⟨relabel.symm.toHomotopyEquiv.trans
    ((collapseToCycles hn).collapseEquiv.trans (cyclesHomeomorph hn).toHomotopyEquiv)⟩

#print axioms result

end BipartiteLadder
