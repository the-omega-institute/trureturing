/- GID: D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Elementary free pairs reduce the labeled bipartite ladder neighborhoods to two cycles. -/

import D5.S3.Combinatorics.Graph.LadderCut.BipartiteLadder
import D5.S3.Geometry.FiniteRelativeSimplicialCollapse

/-! The neighborhood triangles collapse along their rail-neighbor pairs. -/

set_option autoImplicit false

namespace BipartiteLadder

open Fin.NatCast

open D5.S3.Geometry.FiniteElementaryCollapse (CollapsePair)
open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Sequence)

variable {n : ℕ} [NeZero n]

private theorem center_unique (hn : 5 ≤ n) {i j : Fin n}
    (hL : prev i = j ∨ prev i = next j ∨ prev i = prev j)
    (hR : next i = j ∨ next i = next j ∨ next i = prev j) : i = j := by
  have hpi := prev_index i
  have hni := next_index i
  have hpj := prev_index j
  have hnj := next_index j
  have hi := i.isLt
  have hj := j.isLt
  have hpi' := (prev i).isLt
  have hni' := (next i).isLt
  have hpj' := (prev j).isLt
  have hnj' := (next j).isLt
  simp only [Fin.ext_iff] at hL hR ⊢
  omega

private theorem rung_center_unique (hn : 5 ≤ n) {u v : Vertex n}
    (h : railPair u ⊆ triangle v) : u = v := by
  have hL : (prev u.1, !u.2) ∈ railPair u := Finset.mem_insert_self _ _
  have hR : (next u.1, !u.2) ∈ railPair u := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨hc, hl⟩ := mem_triangle.mp (h hL)
  obtain ⟨_, hr⟩ := mem_triangle.mp (h hR)
  exact Prod.ext (center_unique hn hl hr) (by simpa using congrArg Bool.not hc)

private theorem free_of_mem (hn : 5 ≤ n) {v : Vertex n} {s : Finset (Vertex n)}
    (hs : s ∈ neighborhoodComplex n) (hsub : railPair v ⊂ s) : s = triangle v := by
  obtain ⟨_, w, hsw⟩ := hs
  have hvw : v = w := rung_center_unique hn (hsub.subset.trans hsw)
  subst w
  apply Finset.Subset.antisymm hsw
  obtain ⟨a, ha, hna⟩ := Finset.exists_of_ssubset hsub
  have he : a = (v.1, !v.2) := (Finset.mem_insert.mp (hsw ha)).resolve_right hna
  exact Finset.insert_subset_iff.mpr ⟨he ▸ ha, hsub.subset⟩

private def filtered (n : ℕ) [NeZero n] (seen : Finset (Vertex n)) :
    PreAbstractSimplicialComplex (Vertex n) where
  faces := {s | s ∈ neighborhoodComplex n ∧ ∀ v ∈ seen, ¬ railPair v ⊆ s}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨((neighborhoodComplex n).isRelLowerSet_faces hs.1).1, ?_⟩
    intro t hts ht
    exact ⟨((neighborhoodComplex n).isRelLowerSet_faces hs.1).2 hts ht,
      fun v hv hsub => hs.2 v hv (hsub.trans hts)⟩

private def freePair (hn : 5 ≤ n) (seen : Finset (Vertex n)) (v : Vertex n)
    (hv : v ∉ seen) : CollapsePair (Vertex n) where
  ambient := filtered n seen
  lower := railPair v
  apex := (v.1, !v.2)
  lower_nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  apex_notMem := apex_notMem (by omega) v
  upper_mem := by
    refine ⟨⟨⟨_, Finset.mem_insert_self _ _⟩, v, fun _ h => h⟩, ?_⟩
    exact fun w hw hs => hv (rung_center_unique hn hs ▸ hw)
  free := fun _ hs ht => free_of_mem hn hs.1 ht

private theorem retained_eq (hn : 5 ≤ n) (seen : Finset (Vertex n)) (v : Vertex n)
    (hv : v ∉ seen) : (freePair hn seen v hv).retained = filtered n (insert v seen) := by
  apply SetLike.ext
  intro s
  change (s ∈ neighborhoodComplex n ∧ (∀ w ∈ seen, ¬ railPair w ⊆ s)) ∧ ¬ railPair v ⊆ s ↔
    s ∈ neighborhoodComplex n ∧ ∀ w ∈ insert v seen, ¬ railPair w ⊆ s
  simp only [Finset.forall_mem_insert]
  tauto

private theorem filtered_empty :
    filtered n (∅ : Finset (Vertex n)) = neighborhoodComplex n := by
  apply SetLike.ext
  intro s
  change (s ∈ neighborhoodComplex n ∧ ∀ v ∈ (∅ : Finset (Vertex n)), ¬ railPair v ⊆ s) ↔ _
  simp

private theorem collapseSeen (hn : 5 ≤ n) (seen : Finset (Vertex n)) :
    ∃ S : Sequence (neighborhoodComplex n) (filtered n seen),
      S.pairs.length = seen.card ∧
      (S.pairs.map CollapsePair.lower).toFinset = seen.image railPair := by
  classical
  induction seen using Finset.induction_on with
  | empty =>
    refine ⟨(Sequence.refl _).cast rfl filtered_empty.symm, ?_⟩
    simp [Sequence.pairs]
  | insert v seen hv ih =>
    obtain ⟨S, hlen, hfaces⟩ := ih
    let P := freePair hn seen v hv
    let ha : P.ambient = filtered n seen := rfl
    let step := (Sequence.step P (Sequence.refl P.retained)).cast ha (retained_eq hn seen v hv)
    have hstep : step.pairs = [P] :=
      Sequence.pairs_cast (Sequence.step P (Sequence.refl P.retained)) ha _
    refine ⟨S.append step, ?_, ?_⟩
    · rw [Sequence.pairs_append_length, hstep, hlen, Finset.card_insert_of_notMem hv]
      rfl
    · rw [Sequence.pairs_append, hstep, List.map_append, List.toFinset_append, hfaces]
      change seen.image railPair ∪ ([railPair v] : List (Finset (Vertex n))).toFinset =
        (insert v seen).image railPair
      rw [Finset.image_insert, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
        Finset.union_comm, Finset.singleton_union]

/-- The rail step followed by the rung step, in bipartition coordinates. -/
def cycleNext (v : Vertex n) : Vertex n :=
  (next v.1, v.2)

/-- An edge of a labeled cycle. The two colors distinguish its two copies. -/
def cyclePair (v : Vertex n) : Finset (Vertex n) :=
  {v, cycleNext v}

open scoped Function in
private theorem cycleNext_iterate (v : Vertex n) (k : ℕ) :
    cycleNext^[k] v = (v.1 + (Nat.cast k : Fin n), v.2) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', ih, cycleNext, next, Nat.cast_succ, add_assoc]

open scoped Function in
/-- The first positive return of either labeled cycle is exactly its column count. -/
theorem cycle_return_iff (v : Vertex n) (k : ℕ) :
    cycleNext^[k] v = v ↔ n ∣ k := by
  rw [cycleNext_iterate]
  constructor
  · intro h
    have hcol : v.1 + (Nat.cast k : Fin n) = v.1 := congrArg Prod.fst h
    exact Fin.natCast_eq_zero.mp (add_left_cancel (hcol.trans (add_zero v.1).symm))
  · intro h
    exact Prod.ext (by rw [Fin.natCast_eq_zero.mpr h, add_zero]) rfl

/-- The labels visited by one turn of the cycle are exactly its color class. -/
def orbitLabels (v : Vertex n) : Fin n ≃ {w : Vertex n // w.2 = v.2} where
  toFun j := ⟨(v.1 + j, v.2), rfl⟩
  invFun w := w.val.1 - v.1
  left_inv j := by simp [add_comm v.1 j]
  right_inv w := by
    apply Subtype.ext
    exact Prod.ext (by simp [add_comm v.1]) w.property.symm

open scoped Function in
theorem orbitLabels_eq_iterate (v : Vertex n) (j : Fin n) :
    (orbitLabels v j).val = cycleNext^[j.val] v := by
  rw [cycleNext_iterate]
  have hj : (Nat.cast j.val : Fin n) = j := Fin.cast_val_eq_self j
  rw [hj]
  rfl

/-- Two labeled cycle complexes with no mixed-color faces. -/
def cycles (n : ℕ) [NeZero n] : PreAbstractSimplicialComplex (Vertex n) where
  faces := {s | s.Nonempty ∧ ∃ v : Vertex n, s ⊆ cyclePair v}
  isRelLowerSet_faces := by
    rintro s ⟨hs, v, h⟩
    exact ⟨hs, fun _ hts ht => ⟨ht, v, hts.trans h⟩⟩

private theorem lower_not_subset_right (hn : 5 ≤ n) (v : Vertex n) :
    ¬ railPair v ⊆ cyclePair (v.1, !v.2) := by
  intro h
  have hr := h (Finset.mem_insert_self (prev v.1, !v.2) {(next v.1, !v.2)})
  simp [cyclePair, cycleNext, prev_ne (by omega : 2 ≤ n) v.1,
    prev_ne_next (by omega : 3 ≤ n) v.1] at hr

private theorem final_eq_cycles (hn : 5 ≤ n) :
    filtered n (Finset.univ : Finset (Vertex n)) = cycles n := by
  apply SetLike.ext
  intro s
  constructor
  · rintro ⟨⟨hs, v, hsub⟩, havoids⟩
    have ha := havoids v (Finset.mem_univ v)
    have hmissing : (prev v.1, !v.2) ∉ s ∨ (next v.1, !v.2) ∉ s := by
      by_cases hl : (prev v.1, !v.2) ∈ s
      · exact Or.inr (fun hr => ha (by simp [railPair, Finset.insert_subset_iff, hl, hr]))
      · exact Or.inl hl
    refine ⟨hs, ?_⟩
    rcases hmissing with h | h
    · refine ⟨(v.1, !v.2), fun a ha' => ?_⟩
      have hw := hsub ha'
      simp only [triangle, railPair, Finset.mem_insert, Finset.mem_singleton] at hw
      exact Finset.mem_insert.mpr (hw.elim Or.inl fun hw =>
        Or.inr (Finset.mem_singleton.mpr (hw.resolve_left fun eq => h (eq ▸ ha'))))
    · refine ⟨(prev v.1, !v.2), fun a ha' => ?_⟩
      have hw := hsub ha'
      simp only [triangle, railPair, Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [cyclePair, cycleNext, next_prev, Finset.mem_insert, Finset.mem_singleton]
      exact (hw.elim Or.inl fun hw => Or.inr (hw.resolve_right fun eq => h (eq ▸ ha'))).symm
  · rintro ⟨hs, ⟨i, b⟩, hsub⟩
    let v : Vertex n := (i, !b)
    have htri : cyclePair (i, b) ⊆ triangle v := by
      intro a ha
      simp only [cyclePair, cycleNext, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [triangle, railPair, v]
    refine ⟨⟨hs, v, hsub.trans htri⟩, ?_⟩
    intro w _ h
    have hw := rung_center_unique hn (h.trans (hsub.trans htri))
    subst w
    apply lower_not_subset_right hn v
    simpa [v] using h.trans hsub

private theorem collapse_certificate (hn : 5 ≤ n) :
    ∃ S : Sequence (cutComplex n) (cycles n),
      S.pairs.length = 2 * n ∧
      (S.pairs.map CollapsePair.lower).toFinset = Finset.univ.image railPair := by
  obtain ⟨S, hlen, hfaces⟩ := collapseSeen hn (Finset.univ : Finset (Vertex n))
  refine ⟨S.cast (cut_eq_neighborhood hn).symm (final_eq_cycles hn), ?_, ?_⟩
  · simpa [Fintype.card_prod, Nat.mul_comm] using hlen
  · simpa using hfaces

/-- The elementary collapses delete the rail-neighbor edge of each original
triangle and end at the two cycles on the actual labels. -/
noncomputable def collapseToCycles (hn : 5 ≤ n) : Sequence (cutComplex n) (cycles n) :=
  Classical.choose (collapse_certificate hn)

/-- The sequence removes all the prescribed lower faces in exactly `2n` steps. -/
theorem collapseToCycles_pairs (hn : 5 ≤ n) :
    (collapseToCycles hn).pairs.length = 2 * n ∧
    ((collapseToCycles hn).pairs.map CollapsePair.lower).toFinset =
      Finset.univ.image railPair :=
  Classical.choose_spec (collapse_certificate hn)

end BipartiteLadder
