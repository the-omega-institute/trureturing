/- GID: D5/S3/Combinatorics/Graph/SeymourSharpness/HereditaryLocation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SeymourSharpness/HereditaryLocation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every root reaches a global Seymour vertex within its original outdegree. -/


module

public import D5.S3.Combinatorics.Graph.SeymourSharpness.Construction.Neighborhoods

/-!
# Locating a Seymour vertex from an arbitrary root

This formalizes Theorem 1.3 and the shrinking-boundary construction of Section 4
of Arpan Sadhukhan and Sagnik Sen, arXiv:2606.30588v2. The authors credit Felix's
argument in a related context and the related construction in Proposition 4 of
Espuny Díaz, Girão, Granet and Kronenberg. This is published mathematics.

Assume every nonempty induced subgraph has a Seymour vertex, with both
neighborhoods computed inside that subgraph. No separate orientation hypothesis
is needed. From every root there is an actual
walk to a Seymour vertex of the full graph, of length at most the root's original
outdegree. The finite carrier is arbitrary, including the empty type.

Start with the singleton root. If a Seymour vertex of the current induced
subgraph is globally bad, adjoining its outside first neighbors strictly reduces
the outgoing boundary. Induced second neighbors inject into global second
neighbors; equality is not needed. Each enlargement increases the available
walk-length bound by one. The sum of that bound and the boundary cardinality
never exceeds the original root's outdegree. Strong induction on the boundary
cardinality terminates this construction, including at empty boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SeymourSharpness

open Omega.Combinatorics.Graph.SeymourSharpness

variable {V : Type*}

private noncomputable def outgoingBoundary [Fintype V] (R : V → V → Prop)
    (T : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => z ∉ T ∧ ∃ x ∈ T, R x z)

private theorem mem_outgoingBoundary [Fintype V] (R : V → V → Prop)
    (T : Finset V) (z : V) :
    z ∈ outgoingBoundary R T ↔ z ∉ T ∧ ∃ x ∈ T, R x z := by
  classical
  simp [outgoingBoundary]

private theorem walk_snoc {R : V → V → Prop} {k : ℕ} {x y : V}
    (h : Walk R k x y) : ∀ {z}, R y z → Walk R (k + 1) x z := by
  induction h with
  | nil y =>
      intro z hyz
      exact Walk.cons hyz (Walk.nil z)
  | cons hxy _ ih =>
      intro z hyz
      exact Walk.cons hxy (ih hyz)

private theorem boundary_decreases [Fintype V] [DecidableEq V] (R : V → V → Prop)
    [DecidableRel R]
    (T : Finset V) (x : {z // z ∈ T})
    (hlocal : Good (fun a b : {z // z ∈ T} => R a.1 b.1) x)
    (hbad : ¬ Good R x.1) :
    (outgoingBoundary R (T ∪ ((Finset.univ.filter (R x.1)) \ T))).card <
      (outgoingBoundary R T).card := by
  classical
  let A := Finset.univ.filter (R x.1)
  let B := Finset.univ.filter (ExactSecond R x.1)
  let P := A \ T
  let Q := B \ T
  have hfirst : outDegree (fun a b : {z // z ∈ T} => R a.1 b.1) x =
      (A ∩ T).card := by
    unfold outDegree
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun z => z ∈ T) (R x.1))]
    apply Nat.subtype_card
    intro z
    simp [A, and_comm]
  have hsecond : secondDegree (fun a b : {z // z ∈ T} => R a.1 b.1) x ≤
      (B ∩ T).card := by
    let f : {z : {z // z ∈ T} //
        ExactSecond (fun a b : {z // z ∈ T} => R a.1 b.1) x z} → ↥(B ∩ T) :=
      fun z => ⟨z.1.1, by
        rcases z.2 with ⟨hne, hnot, y, hxy, hyz⟩
        have hz : ExactSecond R x.1 z.1.1 :=
          ⟨fun he => hne (Subtype.ext he), hnot, y.1, hxy, hyz⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hz⟩, z.1.2⟩⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : ↥(B ∩ T) => z.1) hab
    have hc := Nat.card_le_card_of_injective f hf
    simpa only [secondDegree, Nat.card_eq_finsetCard] using hc
  have hinside : (A ∩ T).card ≤ (B ∩ T).card := by
    rw [← hfirst]
    exact hlocal.trans hsecond
  have hfull : B.card < A.card := by
    have ha : outDegree R x.1 = A.card := Nat.subtype_card A (by simp [A])
    have hb : secondDegree R x.1 = B.card := Nat.subtype_card B (by simp [B])
    unfold Good at hbad
    rw [ha, hb] at hbad
    omega
  have hsplitA := Finset.card_sdiff_add_card_inter A T
  have hsplitB := Finset.card_sdiff_add_card_inter B T
  have hQP : Q.card < P.card := by
    dsimp only [P, Q]
    omega
  have hP : P ⊆ outgoingBoundary R T := by
    intro z hz
    obtain ⟨hza, hzT⟩ := Finset.mem_sdiff.mp hz
    apply (mem_outgoingBoundary R T z).mpr
    exact ⟨hzT, x.1, x.2, (Finset.mem_filter.mp hza).2⟩
  have hboundary : outgoingBoundary R (T ∪ P) ⊆
      (outgoingBoundary R T \ P) ∪ Q := by
    intro z hz
    obtain ⟨hzout, y, hy, hyz⟩ := (mem_outgoingBoundary R (T ∪ P) z).mp hz
    have hzT : z ∉ T := fun hzT => hzout (Finset.mem_union_left P hzT)
    have hzP : z ∉ P := fun hzP => hzout (Finset.mem_union_right T hzP)
    rcases Finset.mem_union.mp hy with hyT | hyP
    · apply Finset.mem_union_left
      apply Finset.mem_sdiff.mpr
      exact ⟨(mem_outgoingBoundary R T z).mpr ⟨hzT, y, hyT, hyz⟩, hzP⟩
    · apply Finset.mem_union_right
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hzT⟩
      refine ⟨?_, ?_, y, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyP).1).2, hyz⟩
      · intro he
        exact hzT (he ▸ x.2)
      · intro hxz
        exact hzP (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩, hzT⟩)
  have hcard := (Finset.card_le_card hboundary).trans
    (Finset.card_union_le (outgoingBoundary R T \ P) Q)
  have hsplit := Finset.card_sdiff_add_card_eq_card hP
  change (outgoingBoundary R (T ∪ P)).card < (outgoingBoundary R T).card
  omega

/-- Sadhukhan–Sen, Theorem 1.3: hereditary induced Seymour existence gives the
original outdegree radius from every root, in the same actual directed graph. -/
theorem hereditary_location [Finite V] (R : V → V → Prop)
    (hereditary : ∀ S : Set V, S.Nonempty →
      ∃ x : S, Good (fun a b : S => R a.1 b.1) x)
    (v : V) :
    ∃ w : V, ∃ k : ℕ, k ≤ outDegree R v ∧ Walk R k v w ∧ Good R w := by
  classical
  let _ := Fintype.ofFinite V
  have search : ∀ b : ℕ, ∀ T : Finset V, ∀ i : ℕ,
      (outgoingBoundary R T).card = b → T.Nonempty →
      (∀ x ∈ T, ∃ k, k ≤ i ∧ Walk R k v x) →
      i + b ≤ outDegree R v →
      ∃ w : V, ∃ k : ℕ, k ≤ outDegree R v ∧ Walk R k v w ∧ Good R w := by
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro T i hb hT hreach hbudget
      obtain ⟨x, hx⟩ := hereditary (↑T) hT
      by_cases hgood : Good R x.1
      · obtain ⟨k, hk, hwalk⟩ := hreach x.1 x.2
        exact ⟨x.1, k, by omega, hwalk, hgood⟩
      · let P := (Finset.univ.filter (R x.1)) \ T
        have hdec : (outgoingBoundary R (T ∪ P)).card < b := by
          rw [← hb]
          exact boundary_decreases R T x hx hgood
        have hreach' : ∀ z ∈ T ∪ P, ∃ k, k ≤ i + 1 ∧ Walk R k v z := by
          intro z hz
          rcases Finset.mem_union.mp hz with hzT | hzP
          · obtain ⟨k, hk, hw⟩ := hreach z hzT
            exact ⟨k, by omega, hw⟩
          · obtain ⟨k, hk, hw⟩ := hreach x.1 x.2
            have hxz : R x.1 z := (Finset.mem_filter.mp
              (Finset.mem_sdiff.mp hzP).1).2
            exact ⟨k + 1, by omega, walk_snoc hw hxz⟩
        exact ih (outgoingBoundary R (T ∪ P)).card hdec (T ∪ P) (i + 1) rfl
          (hT.mono Finset.subset_union_left) hreach' (by omega)
  have hinit : outgoingBoundary R {v} ⊆ Finset.univ.filter (R v) := by
    intro z hz
    obtain ⟨_, y, hy, hyz⟩ := (mem_outgoingBoundary R {v} z).mp hz
    have hyv : y = v := Finset.mem_singleton.mp hy
    subst y
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hyz⟩
  apply search (outgoingBoundary R {v}).card {v} 0 rfl (Finset.singleton_nonempty v)
  · intro x hx
    have h := Finset.mem_singleton.mp hx
    subst x
    exact ⟨0, le_rfl, Walk.nil v⟩
  · have hc : outDegree R v = (Finset.univ.filter (R v)).card :=
      Nat.subtype_card _ (by simp)
    simpa only [Nat.zero_add, hc] using Finset.card_le_card hinit

end D5.S3.Combinatorics.Graph.SeymourSharpness
