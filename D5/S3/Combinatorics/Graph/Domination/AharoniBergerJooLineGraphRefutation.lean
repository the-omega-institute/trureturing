/- GID: D5/S3/Combinatorics/Graph/Domination/AharoniBergerJooLineGraphRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/AharoniBergerJooLineGraphRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [lit/aharonibergerjoo2026matchability, mathlib/module/Mathlib.Data.Finset.Lattice.Fold]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Domination/AharoniBergerJooLineGraphRefutation.claim; result=D5/S3/Combinatorics/Graph/Domination/AharoniBergerJooLineGraphRefutation.result; claim=D5/S3/Combinatorics/Graph/Domination/AharoniBergerJooLineGraphRefutation.claim
   digest: The line graph of K(2,3) has independent dominators of size at most one for every independent target. -/

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
Aharoni–Berger–Joó, arXiv:2609.07161v1, Conjecture 4.8.
Vertices and edge occurrences have separate label types. The endpoint order is
irrelevant to incidence, and distinct occurrences may have the same endpoints.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Domination.AharoniBergerJooLineGraphRefutation

structure OccurrenceGraph (V E : Type*) where
  left : E → V
  right : E → V
  loopless : ∀ e, left e ≠ right e

namespace OccurrenceGraph

variable {V E : Type*} (G : OccurrenceGraph V E)

def Incident (v : V) (e : E) : Prop :=
  v = G.left e ∨ v = G.right e

instance [DecidableEq V] (v : V) (e : E) : Decidable (G.Incident v e) :=
  inferInstanceAs (Decidable (v = G.left e ∨ v = G.right e))

def Meets (e f : E) : Prop :=
  ∃ v, G.Incident v e ∧ G.Incident v f

private theorem meets_self (e : E) : G.Meets e e :=
  ⟨G.left e, Or.inl rfl, Or.inl rfl⟩

def Matching (I : Finset E) : Prop :=
  (I : Set E).Pairwise fun e f => ¬G.Meets e f

def Dominates (S I : Finset E) : Prop :=
  ∀ e ∈ I, ∃ f ∈ S, G.Meets e f

/-- Isomorphism preserves all incidences, including parallel edge occurrences. -/
def Isomorphic {W F : Type*} (H : OccurrenceGraph W F) : Prop :=
  ∃ (vertices : V ≃ W) (edges : E ≃ F),
    ∀ v e, G.Incident v e ↔ H.Incident (vertices v) (edges e)

variable [Fintype E] [DecidableEq V]

def degree (v : V) : ℕ :=
  (Finset.univ.filter fun e => G.Incident v e).card

def delta₂ : ℕ :=
  Finset.univ.sup fun e => G.degree (G.left e) + G.degree (G.right e)

end OccurrenceGraph

def c5 : OccurrenceGraph (Fin 5) (Fin 5) where
  left i := i
  right i := i + 1
  loopless := by decide

/-- The quantified bound on finite loopless multigraphs with an edge.
The positive degree-sum denominator is cleared in the innermost inequality. -/
def claim : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
    (G : OccurrenceGraph V E),
    Nonempty E → ¬G.Isomorphic c5 →
    ∃ I : Finset E, G.Matching I ∧
      ∀ S : Finset E, G.Matching S → G.Dominates S I →
        Fintype.card E ≤ S.card * G.delta₂

private abbrev KVertex := Fin 2 ⊕ Fin 3
private abbrev KEdge := Fin 2 × Fin 3

private def k23 : OccurrenceGraph KVertex KEdge where
  left e := Sum.inl e.1
  right e := Sum.inr e.2
  loopless e := by simp

private theorem k23_card_edges : Fintype.card KEdge = 6 := by decide

private theorem k23_degree_left : ∀ i : Fin 2, k23.degree (.inl i) = 3 := by decide

private theorem k23_degree_right : ∀ j : Fin 3, k23.degree (.inr j) = 2 := by decide

private theorem k23_delta₂ : k23.delta₂ = 5 := by
  have endpointSum (e : KEdge) :
      k23.degree (k23.left e) + k23.degree (k23.right e) = 5 := by
    change k23.degree (.inl e.1) + k23.degree (.inr e.2) = 5
    rw [k23_degree_left, k23_degree_right]
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr fun e _ => (endpointSum e).le
  · rw [← endpointSum (0, 0)]
    exact Finset.le_sup (f := fun e => k23.degree (k23.left e) + k23.degree (k23.right e))
      (Finset.mem_univ ((0, 0) : KEdge))

private theorem k23_not_c5 : ¬k23.Isomorphic c5 := by
  rintro ⟨_, edges, _⟩
  have h := Fintype.card_congr edges
  rw [k23_card_edges] at h
  have hfive : Fintype.card (Fin 5) = 5 := by decide
  omega

private theorem singleton_matching {V E : Type*} (G : OccurrenceGraph V E) (e : E) :
    G.Matching {e} := by
  intro f hf g hg hne
  have hfe : f = e := Finset.mem_singleton.mp hf
  have hge : g = e := Finset.mem_singleton.mp hg
  exact (hne (hfe.trans hge.symm)).elim

private theorem k23_meets_left {e f : KEdge} (h : e.1 = f.1) : k23.Meets e f :=
  ⟨Sum.inl e.1, Or.inl rfl, Or.inl (congrArg Sum.inl h)⟩

private theorem k23_meets_right {e f : KEdge} (h : e.2 = f.2) : k23.Meets e f :=
  ⟨Sum.inr e.2, Or.inr rfl, Or.inr (congrArg Sum.inr h)⟩

/-- For a two-edge target, the edge joining the first edge's left endpoint
to the second edge's right endpoint meets both target edges. -/
private theorem k23_small_dominator (I : Finset KEdge) (hI : k23.Matching I) :
    ∃ S : Finset KEdge, k23.Matching S ∧ k23.Dominates S I ∧ S.card ≤ 1 := by
  classical
  by_cases hne : I.Nonempty
  · obtain ⟨e, he⟩ := hne
    by_cases hsecond : ∃ f ∈ I, e ≠ f
    · obtain ⟨f, hf, hef⟩ := hsecond
      have hleft : e.1 ≠ f.1 := fun h => hI he hf hef (k23_meets_left h)
      let crossing : KEdge := (e.1, f.2)
      refine ⟨{crossing}, singleton_matching k23 crossing, ?_, by simp⟩
      intro g hg
      refine ⟨crossing, Finset.mem_singleton_self _, ?_⟩
      by_cases hsame : g = e
      · apply k23_meets_left
        change g.1 = e.1
        exact congrArg Prod.fst hsame
      · have hge : g.1 ≠ e.1 := fun h => hI hg he hsame (k23_meets_left h)
        have hgf : g = f := by
          by_contra hdiff
          have hgfLeft : g.1 ≠ f.1 := fun h => hI hg hf hdiff (k23_meets_left h)
          have he₀ : e.1.val ≠ f.1.val := fun h => hleft (Fin.ext h)
          have hg₀ : g.1.val ≠ e.1.val := fun h => hge (Fin.ext h)
          have hg₁ : g.1.val ≠ f.1.val := fun h => hgfLeft (Fin.ext h)
          omega
        apply k23_meets_right
        change g.2 = f.2
        exact congrArg Prod.snd hgf
    · refine ⟨{e}, singleton_matching k23 e, ?_, by simp⟩
      intro f hf
      have hfe : f = e := by
        by_contra h
        exact hsecond ⟨f, hf, Ne.symm h⟩
      subst f
      exact ⟨e, Finset.mem_singleton_self e, k23.meets_self e⟩
  · have h : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst I
    exact ⟨∅, hI, by simp [OccurrenceGraph.Dominates], by simp⟩

theorem result : ¬ claim := by
  intro h
  obtain ⟨I, hI, hbound⟩ := h KVertex KEdge k23 ⟨(0, 0)⟩ k23_not_c5
  obtain ⟨S, hS, hdom, hsmall⟩ := k23_small_dominator I hI
  have hlarge := hbound S hS hdom
  rw [k23_card_edges, k23_delta₂] at hlarge
  omega

end D5.S3.Combinatorics.Graph.Domination.AharoniBergerJooLineGraphRefutation
