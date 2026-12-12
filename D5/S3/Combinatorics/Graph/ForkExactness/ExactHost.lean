/- GID: D5/S3/Combinatorics/Graph/ForkExactness/ExactHost
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ForkExactness/ExactHost
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact hosts for the five-vertex fork. -/

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ForkExactness

/-- The fork has a three-edge star at vertex zero with the third arm extended to vertex four. -/
def fork : SimpleGraph (Fin 5) where
  Adj i j :=
    (min i j = 0 ∧ (max i j = 1 ∨ max i j = 2 ∨ max i j = 3)) ∨
      (min i j = 3 ∧ max i j = 4)
  symm.symm := by
    intro i j
    simp only [min_comm j i, max_comm j i]
    exact id
  loopless.irrefl := by decide

instance : DecidableRel fork.Adj := fun i j => by
  unfold fork
  dsimp
  infer_instance

variable {V W : Type*}

/-- Every induced five-set avoids proper spanning containment in either direction,
with the labeling allowed to vary over all embeddings. -/
def Exact (G : SimpleGraph V) : Prop :=
  ∀ e : Fin 5 ↪ V, ¬ fork < G.comap e ∧ ¬ G.comap e < fork

/-- Exactness is inherited by induced restrictions. -/
theorem Exact.comap {G : SimpleGraph V} (h : Exact G) (e : W ↪ V) :
    Exact (G.comap e) := by
  intro f
  exact h (f.trans e)

/-- Spanning subgraph containment after relabeling the vertices of the second graph. -/
def Spans (A B : SimpleGraph (Fin 5)) : Prop :=
  ∃ p : Equiv.Perm (Fin 5), A ≤ B.comap p

/-- On a labeled five-set, the paper's alternatives are isomorphism and incomparability
in both directions. -/
def ExactFive (H : SimpleGraph (Fin 5)) : Prop :=
  Nonempty (fork ≃g H) ∨ (¬ Spans fork H ∧ ¬ Spans H fork)

private theorem reverse_comap_le {A B : SimpleGraph (Fin 5)} (p : Equiv.Perm (Fin 5))
    (h : A ≤ B.comap p) : A.comap p.symm ≤ B := by
  intro i j hij
  have hadj := h hij
  change B.Adj (p (p.symm i)) (p (p.symm j)) at hadj
  simpa only [Equiv.apply_symm_apply] using hadj

/-- The strict-containment formulation agrees with the paper's definition on every
induced five-set. -/
theorem exact_iff_exactFive (G : SimpleGraph V) :
    Exact G ↔ ∀ e : Fin 5 ↪ V, ExactFive (G.comap e) := by
  constructor
  · intro h e
    classical
    by_cases hf : Spans fork (G.comap e)
    · obtain ⟨p, hp⟩ := hf
      have eq : fork = (G.comap e).comap p :=
        eq_of_le_of_not_lt hp (h (p.toEmbedding.trans e)).1
      exact Or.inl ⟨cast (congrArg (fun K => K ≃g G.comap e) eq.symm)
        (SimpleGraph.Iso.comap p (G.comap e))⟩
    · by_cases hb : Spans (G.comap e) fork
      · obtain ⟨p, hp⟩ := hb
        have eq : (G.comap e).comap p.symm = fork :=
          eq_of_le_of_not_lt (reverse_comap_le p hp) (h (p.symm.toEmbedding.trans e)).2
        exact Or.inl ⟨cast (congrArg (fun K => K ≃g G.comap e) eq)
          (SimpleGraph.Iso.comap p.symm (G.comap e))⟩
      · exact Or.inr ⟨hf, hb⟩
  · intro h e
    rcases h e with hiso | ⟨hf, hb⟩
    · obtain ⟨iso⟩ := hiso
      classical
      have eq := iso.card_edgeFinset_eq
      exact ⟨fun lt => (ne_of_lt (Finset.card_lt_card
        (SimpleGraph.edgeFinset_strict_mono lt))) eq,
        fun lt => (ne_of_lt (Finset.card_lt_card
          (SimpleGraph.edgeFinset_strict_mono lt))) eq.symm⟩
    · exact ⟨fun lt => hf ⟨Equiv.refl _, lt.le⟩,
        fun lt => hb ⟨Equiv.refl _, lt.le⟩⟩

/-- Two disjoint cliques, each on four vertices. -/
def twoCliques : SimpleGraph (Bool × Fin 4) where
  Adj x y := x ≠ y ∧ x.1 = y.1
  symm.symm := fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩
  loopless.irrefl := fun _ h => h.1 rfl

private theorem fork_one_block :
    ∀ f : Fin 5 → Bool, (∀ i j, fork.Adj i j → f i = f j) → ∀ i, f i = f 0 := by
  decide

private theorem fork_cannot_contain_blocks :
    ∀ f : Fin 5 → Bool, ¬ (∀ i j, i ≠ j → f i = f j → fork.Adj i j) := by
  decide

/-- Every induced five-set of the two four-cliques is incomparable with the fork. -/
theorem exact_twoCliques : Exact twoCliques := by
  intro e
  constructor
  · intro h
    have same := fork_one_block (fun i => (e i).1)
      (fun i j hij => (h.le hij).2)
    have inj : Function.Injective (fun i => (e i).2) := by
      intro i j hij
      exact e.injective (Prod.ext ((same i).trans (same j).symm) hij)
    have impossible := Fintype.card_le_of_injective _ inj
    simp at impossible
  · intro h
    exact fork_cannot_contain_blocks (fun i => (e i).1)
      (fun i j hij same => h.le ⟨fun he => hij (e.injective he), same⟩)

end D5.S3.Combinatorics.Graph.ForkExactness
