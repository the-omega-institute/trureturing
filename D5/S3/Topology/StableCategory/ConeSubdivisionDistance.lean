/- GID: D5/S3/Topology/StableCategory/ConeSubdivisionDistance
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/ConeSubdivisionDistance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Subdivided cone bases admit short walks through the apex support. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.TerminalCarrierIteration

/-! # Short walks in subdivisions of a cone

An ambient simplex obtained by adjoining the apex to a base face gives a
predecessor after every subdivision. The walk to that predecessor stays among
vertices whose original support contains the apex.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.ConeSubdivisionDistance

open SimpleGraph
open BarycentricGraphDistance (Face Vertex)
open BarycentricNeighborhoodIteration (iteratedAmbient iteratedSubcomplex subdivision)
open BarycentricBaseRigidity (retainedVertex sd skeleton subdividedVertex vertexOfFace)
open GraphSubdivisionIntervals (originalSupport originalSupport_retained)
open TerminalCarrierIteration (originalSupport_mono)
open private subdivision_adj_of_lt from D5.S3.Topology.BarycentricBaseRigidity
open private flag_has_top from D5.S3.Topology.StableCategory.TerminalCarrierIteration

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

variable {X : Type} {K P : PreAbstractSimplicialComplex X}

private theorem apex_mem_support_of_mem_label {apex : Vertex K} {n : ℕ}
    {p : Vertex (iteratedAmbient K n).2} {f : Face (iteratedAmbient K n).2}
    (hpf : p.val ∈ f.val) (hp : apex.val ∈ originalSupport K n {p.val}) :
    apex.val ∈ originalSupport K (n + 1) {(vertexOfFace (iteratedAmbient K n).2 f).val} := by
  change apex.val ∈ originalSupport K n (({f} : Finset _).biUnion Subtype.val)
  rw [Finset.singleton_biUnion]
  exact originalSupport_mono K n (Finset.singleton_subset_iff.mpr hpf) hp

/-- Bisect each edge at its two-vertex face and carry the apex support through
both retained vertices and inserted midpoints. -/
private theorem bisect_walk_preserving_support (apex : Vertex K) (n : ℕ)
    {x y : Vertex (iteratedAmbient K n).2}
    (w : (skeleton (iteratedAmbient K n).2).Walk x y)
    (hw : ∀ u ∈ w.support, apex.val ∈ originalSupport K n {u.val}) :
    ∃ w' : (skeleton (iteratedAmbient K (n + 1)).2).Walk
        (subdividedVertex x) (subdividedVertex y),
      w'.length = 2 * w.length ∧
        ∀ u ∈ w'.support, apex.val ∈ originalSupport K (n + 1) {u.val} := by
  let J := (iteratedAmbient K n).2
  have retained (u : Vertex J) (hu : apex.val ∈ originalSupport K n {u.val}) :
      apex.val ∈ originalSupport K (n + 1) {(subdividedVertex u).val} :=
    apex_mem_support_of_mem_label (apex := apex) (n := n) (p := u)
      (f := (subdividedVertex u).val) (Finset.mem_singleton_self _) hu
  induction w with
  | nil =>
    refine ⟨.nil, rfl, ?_⟩
    intro u hu
    obtain rfl := Walk.mem_support_nil_iff.mp hu
    exact retained _ (hw _ (by simp))
  | @cons x y z h w ih =>
    obtain ⟨w', hlen, hsupp⟩ := ih (fun u hu => by
      apply hw u
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ hu)
    let f : Face J := ⟨{x.val, y.val}, h.2⟩
    let midpoint := vertexOfFace J f
    have hne : x.val ≠ y.val := fun he => h.1 (Subtype.ext he)
    have hx : (subdividedVertex x).val < f := by
      change ({x.val} : Finset _) ⊂ {x.val, y.val}
      refine Finset.ssubset_iff_subset_ne.mpr ⟨by simp, fun he => hne.symm ?_⟩
      exact Finset.mem_singleton.mp (he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hy : (subdividedVertex y).val < f := by
      change ({y.val} : Finset _) ⊂ {x.val, y.val}
      refine Finset.ssubset_iff_subset_ne.mpr ⟨by simp, fun he => hne ?_⟩
      exact Finset.mem_singleton.mp (he ▸ Finset.mem_insert_self _ _)
    have hfirst : (skeleton (sd J)).Adj (subdividedVertex x) midpoint :=
      subdivision_adj_of_lt (P := J) hx
    have hsecond : (skeleton (sd J)).Adj midpoint (subdividedVertex y) :=
      (subdivision_adj_of_lt (P := J) hy).symm
    refine ⟨.cons hfirst (.cons hsecond w'), ?_, ?_⟩
    · simp only [Walk.length_cons]
      rw [hlen, Nat.mul_succ, Nat.add_assoc]
    · have hxSupp := hw x (Walk.start_mem_support (.cons h w))
      intro u hu
      simp only [Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · exact retained x hxSupp
      · exact apex_mem_support_of_mem_label (apex := apex) (n := n) (p := x)
          (f := f) (Finset.mem_insert_self _ _) hxSupp
      · exact hsupp u hu

/-- Every subdivided base face has an ambient predecessor reached from the
retained apex in at most `2 ^ n - 1` edges. Every vertex of the walk, including
the predecessor, has original support containing the apex. -/
theorem cone_predecessor (apex : Vertex K)
    (hcone : ∀ s ∈ P, insert apex.val s ∈ K) (n : ℕ)
    {s : Finset (iteratedAmbient K n).1} (hs : s ∈ iteratedSubcomplex K P n) :
    ∃ p : Vertex (iteratedAmbient K n).2, insert p.val s ∈ (iteratedAmbient K n).2 ∧
      ∃ w : (skeleton (iteratedAmbient K n).2).Walk (retainedVertex n apex) p,
        w.length ≤ 2 ^ n - 1 ∧
          ∀ u ∈ w.support, apex.val ∈ originalSupport K n {u.val} := by
  induction n with
  | zero =>
    refine ⟨apex, hcone s hs, .nil, by simp, ?_⟩
    intro u hu
    rw [Walk.mem_support_nil_iff] at hu
    subst u
    change apex.val ∈ originalSupport K 0 {(retainedVertex 0 apex).val}
    simpa only [originalSupport_retained] using Finset.mem_singleton_self apex.val
  | succ n ih =>
    let J := (iteratedAmbient K n).2
    change Finset (Face J) at s
    change s ∈ subdivision J (iteratedSubcomplex K P n) at hs
    have hsAmbient : s ∈ sd J := ⟨hs.1, hs.2.1, fun f _ => f.property⟩
    obtain ⟨top, htop, hle⟩ := flag_has_top J hsAmbient
    obtain ⟨p, hp, w, hlen, hsupp⟩ := ih (hs.2.2 top htop)
    let f : Face J := ⟨insert p.val top.val, hp⟩
    let next := vertexOfFace J f
    have hflag : insert next.val s ∈ sd J := by
      change insert f s ∈ sd J
      refine ⟨Finset.insert_nonempty _ _, ?_, fun g _ => g.property⟩
      have below (g : Face J) (hg : g ∈ s) : g ≤ f := by
        change g.val ⊆ insert p.val top.val
        have hsub : g.val ⊆ top.val := hle g hg
        exact hsub.trans (Finset.subset_insert _ _)
      intro g hg k hk hne
      simp only [Finset.mem_coe, Finset.mem_insert] at hg hk
      rcases hg with rfl | hg <;> rcases hk with rfl | hk
      · exact (hne rfl).elim
      · exact Or.inr (lt_of_le_of_ne (below k hk) hne.symm)
      · exact Or.inl (lt_of_le_of_ne (below g hg) hne)
      · exact hs.2.1 hg hk hne
    have hpf : p.val ∈ f.val := Finset.mem_insert_self _ _
    have hnext : apex.val ∈ originalSupport K (n + 1) {next.val} :=
      apex_mem_support_of_mem_label (apex := apex) (n := n) (p := p) (f := f)
        hpf (hsupp p w.end_mem_support)
    obtain ⟨w', hlen', hsupp'⟩ := bisect_walk_preserving_support apex n w hsupp
    have hbudget : w'.length + 1 ≤ 2 ^ (n + 1) - 1 := by
      have hpos : 0 < (2 : ℕ) ^ n := pow_pos (Nat.succ_pos _) _
      have hlenOne : w.length + 1 ≤ 2 ^ n :=
        (Nat.add_le_add_right hlen 1).trans_eq (Nat.sub_add_cancel hpos)
      rw [pow_succ', hlen']
      apply Nat.le_sub_of_add_le
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using
        Nat.mul_le_mul_left 2 hlenOne
    refine ⟨next, hflag, ?_⟩
    have hle : (subdividedVertex p).val ≤ f := Finset.singleton_subset_iff.mpr hpf
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hedge : (skeleton (sd J)).Adj (subdividedVertex p) next :=
        subdivision_adj_of_lt (P := J) hlt
      refine ⟨w'.concat hedge, by simpa only [Walk.length_concat] using hbudget, ?_⟩
      intro u hu
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact hsupp' u hu
      · exact hnext
    · have he : subdividedVertex p = next := Subtype.ext heq
      have hshort : w'.length ≤ 2 ^ (n + 1) - 1 := (Nat.le_succ _).trans hbudget
      exact ⟨w'.copy rfl he,
        by simpa only [Walk.length_copy] using hshort,
        by simpa only [Walk.support_copy] using hsupp'⟩

/-- A subdivided base vertex can be reached from the retained apex in at most
`2 ^ n` edges. Each occurrence before the terminal one has original support
containing the apex. -/
theorem short_walk_to_base_vertex (apex : Vertex K)
    (hcone : ∀ s ∈ P, insert apex.val s ∈ K) (n : ℕ)
    (q : Vertex (iteratedAmbient K n).2) (hq : {q.val} ∈ iteratedSubcomplex K P n) :
    ∃ w : (skeleton (iteratedAmbient K n).2).Walk (retainedVertex n apex) q,
      w.length ≤ 2 ^ n ∧
        ∀ u ∈ w.support.dropLast, apex.val ∈ originalSupport K n {u.val} := by
  obtain ⟨p, hp, w, hlen, hsupp⟩ := cone_predecessor apex hcone n hq
  have hbudget : w.length + 1 ≤ 2 ^ n := by
    have hpos : 0 < (2 : ℕ) ^ n := pow_pos (Nat.succ_pos _) _
    exact (Nat.add_le_add_right hlen 1).trans_eq (Nat.sub_add_cancel hpos)
  by_cases he : p = q
  · subst p
    exact ⟨w, (Nat.le_succ _).trans hbudget, fun u hu => hsupp u (List.mem_of_mem_dropLast hu)⟩
  · have hedge : (skeleton (iteratedAmbient K n).2).Adj p q := ⟨he, hp⟩
    refine ⟨w.concat hedge, by simpa only [Walk.length_concat] using hbudget, ?_⟩
    intro u hu
    apply hsupp u
    simpa only [Walk.support_concat, List.dropLast_concat] using hu

end

end D5.S3.Topology.StableCategory.ConeSubdivisionDistance
