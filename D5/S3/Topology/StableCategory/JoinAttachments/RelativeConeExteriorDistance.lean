/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeExteriorDistance
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeExteriorDistance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: none
   digest: Literal and exterior flags have comparability distance at least four. -/

import D5.S3.Topology.StableCategory.FacetIntersections.ForestCompression
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition
import D5.S3.Topology.StableCategory.RelativeCoverNecessity
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Omega original. An escape from a literal flag to a purely exterior flag
needs four comparisons in the chain poset. A natural pair attains the bound. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeExteriorDistance

open PartialOrder (NonemptyFiniteChains)
open RelativeCoverNecessity (singletonChain adjoinTop le_adjoinTop singletonChain_le_adjoinTop)
open RelativeConeFacePartition (ConeFace old flag)
open FacetIntersections.ForestCompression (comparabilityGraph)

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

variable {P : Type*} [PartialOrder P]

/-- Three comparability steps cannot join a flag entirely in one set to
a flag entirely in a pairwise incomparable set. -/
theorem four_le_flag_edist_of_incomparable {O E : Set P}
    (apart : ∀ x ∈ O, ∀ y ∈ E, ¬ (x ≤ y ∨ y ≤ x))
    {q r : NonemptyFiniteChains P}
    (hq : ∀ x ∈ q.finset, x ∈ O) (hr : ∀ x ∈ r.finset, x ∈ E) :
    4 ≤ (comparabilityGraph (NonemptyFiniteChains P)).edist q r := by
  let G := comparabilityGraph (NonemptyFiniteChains P)
  have collide {x y t : NonemptyFiniteChains P} (hxt : x ≤ t) (hyt : y ≤ t)
      (hx : ∀ a ∈ x.finset, a ∈ O) (hy : ∀ b ∈ y.finset, b ∈ E) : False := by
    obtain ⟨a, ha⟩ := x.nonempty
    obtain ⟨b, hb⟩ := y.nonempty
    exact apart a (hx a ha) b (hy b hb) (t.comparable ⟨a, hxt ha⟩ ⟨b, hyt hb⟩)
  by_contra! hd
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top (G := G) (u := q) (v := r)
    (ne_of_lt (hd.trans_le le_top))
  have hwlen : w.length ≤ 3 := by
    have lt : (w.length : ℕ∞) < (4 : ℕ∞) := hw.trans_lt hd
    exact Nat.le_of_lt_succ (by exact_mod_cast lt)
  have step (i : ℕ) : w.getVert i ≤ w.getVert (i + 1) ∨
      w.getVert (i + 1) ≤ w.getVert i := by
    by_cases h : i < w.length
    · have edge := w.adj_getVert_succ h
      exact edge.2.imp LT.lt.le LT.lt.le
    · have hleft : w.length ≤ i := Nat.le_of_not_gt h
      have hright : w.length ≤ i + 1 := hleft.trans (Nat.le_succ i)
      rw [w.getVert_of_length_le hleft, w.getVert_of_length_le hright]
      exact Or.inl le_rfl
  have ha : q ≤ w.getVert 1 ∨ w.getVert 1 ≤ q := by simpa using step 0
  have hb := step 1
  have hc : w.getVert 2 ≤ r ∨ r ≤ w.getVert 2 := by
    simpa [w.getVert_of_length_le hwlen] using step 2
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact collide (ha.trans (hb.trans hc)) le_rfl hq hr
  · exact collide (ha.trans hb) hc hq hr
  · exact collide ha hb hq (fun x hx => hr x (hc hx))
  · exact collide ha (hc.trans hb) hq hr
  · exact collide (hb.trans hc) le_rfl (fun x hx => hq x (ha hx)) hr
  · exact collide hb hc (fun x hx => hq x (ha hx)) hr
  · exact collide (x := w.getVert 2) (y := w.getVert 2) le_rfl le_rfl
      (fun x hx => hq x ((hb.trans ha) hx)) (fun x hx => hr x (hc hx))
  · exact collide le_rfl (hc.trans (hb.trans ha)) hq hr

variable {A : Type} [PartialOrder A] [OrderBot A]

private theorem literal_exterior_incomparable {x y : ConeFace A}
    (hx : flag x = ∅) (hy : old y = ⊥) : ¬ (x ≤ y ∨ y ≤ x) := by
  rcases x.property.1 with ho | hf
  · rcases y.property.1 with hy' | hf'
    · exact (hy' hy).elim
    · rintro (h | h)
      · have hle : old x ≤ old y := h.1
        rw [hy] at hle
        exact ho (le_bot_iff.mp hle)
      · have he : flag y ⊆ (∅ : Finset A) := hx ▸ h.2
        exact hf'.ne_empty (Finset.subset_empty.mp he)
  · change (flag x).Nonempty at hf
    rw [hx] at hf
    exact (Finset.not_nonempty_empty hf).elim

/-- A fixed literal trace protects points below its coface, and all their
cofaces, from moving into the entirely exterior region. -/
theorem positive_of_fixed_literal_coface {U : Set (NonemptyFiniteChains (ConeFace A))}
    (f : U →o NonemptyFiniteChains (ConeFace A)) {q z r e : U}
    (hzq : z ≤ q) (hzr : z ≤ r) (her : e ≤ r) (fixed : f e = e.val)
    {x : ConeFace A} (hx : x ∈ e.val.finset) (hliteral : flag x = ∅) :
    ∃ y ∈ (f q).finset, old y ≠ ⊥ := by
  obtain ⟨y, hy⟩ := (f z).nonempty
  have hyq : y ∈ (f q).finset := f.monotone hzq hy
  have hyr : y ∈ (f r).finset := f.monotone hzr hy
  have hxe : x ∈ (f e).finset := fixed.symm ▸ hx
  have hxr : x ∈ (f r).finset := f.monotone her hxe
  exact ⟨y, hyq, fun he =>
    literal_exterior_incomparable hliteral he ((f r).comparable ⟨x, hxr⟩ ⟨y, hyr⟩)⟩

/-- The literal base and the purely exterior flags require at least four
steps in the comparability graph of the relative cone's face chains. -/
theorem four_le_literal_exterior_edist {q r : NonemptyFiniteChains (ConeFace A)}
    (hq : ∀ x ∈ q.finset, flag x = ∅) (hr : ∀ x ∈ r.finset, old x = ⊥) :
    4 ≤ (comparabilityGraph (NonemptyFiniteChains (ConeFace A))).edist q r :=
  four_le_flag_edist_of_incomparable (O := {x | flag x = ∅}) (E := {x | old x = ⊥})
    (fun _ hx _ hy => literal_exterior_incomparable hx hy) hq hr

private noncomputable def literal (a : A) (ha : a ≠ ⊥) : ConeFace A :=
  ⟨(a, ∅), Or.inl ha, by simp, by simp⟩

private noncomputable def exterior (a : A) : ConeFace A :=
  ⟨(⊥, {a}), Or.inr (Finset.singleton_nonempty _), by simp, by simp⟩

private noncomputable def contact (a : A) : ConeFace A :=
  ⟨(a, {a}), Or.inr (Finset.singleton_nonempty _), by simp, by simp⟩

private theorem strict_singleton_adjoin {x y : P} (h : x < y) :
    singletonChain x < adjoinTop y (singletonChain x) (by
      intro z hz
      have hz' : z = x := Finset.mem_singleton.mp hz
      exact hz' ▸ h) := by
  let hstrict : RelativeCoverNecessity.StrictLowerChain y (singletonChain x) :=
    fun z hz => (Finset.mem_singleton.mp hz : z = x) ▸ h
  apply lt_of_le_of_ne (le_adjoinTop y (singletonChain x) hstrict)
  intro eq
  have hy : y ∈ (adjoinTop y (singletonChain x) hstrict).finset :=
    Finset.mem_insert_self _ _
  rw [← eq] at hy
  exact h.ne (Finset.mem_singleton.mp hy).symm

private theorem strict_top_adjoin {x y : P} (h : x < y) :
    singletonChain y < adjoinTop y (singletonChain x) (by
      intro z hz
      have hz' : z = x := Finset.mem_singleton.mp hz
      exact hz' ▸ h) := by
  let hstrict : RelativeCoverNecessity.StrictLowerChain y (singletonChain x) :=
    fun z hz => (Finset.mem_singleton.mp hz : z = x) ▸ h
  apply lt_of_le_of_ne (singletonChain_le_adjoinTop y (singletonChain x) hstrict)
  intro eq
  have hx : x ∈ (adjoinTop y (singletonChain x) hstrict).finset :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [← eq] at hx
  exact h.ne (Finset.mem_singleton.mp hx)

/-- The literal support and its exterior label are exactly four steps apart
in the comparability graph on nonempty chains. -/
theorem singleton_literal_exterior_edist (a : A) (ha : a ≠ ⊥) :
    (comparabilityGraph (NonemptyFiniteChains (ConeFace A))).edist
      (singletonChain (literal a ha)) (singletonChain (exterior a)) = 4 := by
  let x := literal a ha
  let y := contact a
  let z := exterior a
  have hxy : x < y := by
    refine lt_of_le_of_ne ⟨le_rfl, Finset.empty_subset _⟩ ?_
    intro h
    simpa [x, y, literal, contact, flag] using congrArg flag h
  have hzy : z < y := by
    refine lt_of_le_of_ne ⟨bot_le, Finset.Subset.rfl⟩ ?_
    intro h
    exact ha (by simpa [z, y, exterior, contact, old] using (congrArg old h).symm)
  have edge {u v : NonemptyFiniteChains (ConeFace A)} (h : u < v) :
      (comparabilityGraph (NonemptyFiniteChains (ConeFace A))).Adj u v :=
    ⟨h.ne, Or.inl h⟩
  let path : (comparabilityGraph (NonemptyFiniteChains (ConeFace A))).Walk
      (singletonChain x) (singletonChain z) :=
    .cons (edge (strict_singleton_adjoin hxy))
      (.cons (edge (strict_top_adjoin hxy)).symm
        (.cons (edge (strict_top_adjoin hzy))
          (.cons (edge (strict_singleton_adjoin hzy)).symm .nil)))
  apply le_antisymm
  · simpa [path] using path.edist_le
  · apply four_le_literal_exterior_edist
    · intro p hp
      have hp' : p = x := Finset.mem_singleton.mp hp
      exact hp' ▸ rfl
    · intro p hp
      have hp' : p = z := Finset.mem_singleton.mp hp
      exact hp' ▸ rfl

run_cmd do
  for decl in [``four_le_flag_edist_of_incomparable, ``positive_of_fixed_literal_coface,
      ``four_le_literal_exterior_edist, ``singleton_literal_exterior_edist] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {decl}: {axioms}"
    Lean.logInfo m!"{decl} depends on axioms: {axioms}"

end

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeExteriorDistance
