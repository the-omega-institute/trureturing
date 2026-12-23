/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OctagonPendant
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OctagonPendant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The octagon with pendant leaves and its structural copy criteria. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaMatchingRobustness
import Mathlib.Tactic.FinCases

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven

open SimpleGraph Set
open YoshidaTargetRamsey (vertices_in)

/-- The cycle on the first eight vertices with every remaining vertex joined to zero. -/
def octagonPendant (k : ℕ) : SimpleGraph (Fin 8 ⊕ Fin k) where
  Adj
    | .inl i, .inl j => j = i + 1 ∨ i = j + 1
    | .inl i, .inr _ | .inr _, .inl i => i = 0
    | .inr _, .inr _ => False
  symm.symm x y h := by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h
  loopless.irrefl x := by
    cases x with
    | inl i =>
      have h : ∀ i : Fin 8, i ≠ i + 1 := by decide
      exact fun hi => hi.elim (h i) (h i)
    | inr i => exact id

private theorem copy_of_cycle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (cycle : Fin 8 ↪ V) (hcycle : ∀ i : Fin 8, G.Adj (cycle i) (cycle (i + 1)))
    (leaves : Fin k ↪ V) (hleaves : ∀ j, G.Adj (cycle 0) (leaves j))
    (hdis : ∀ i j, cycle i ≠ leaves j) : octagonPendant k ⊑ G := by
  let f : Fin 8 ⊕ Fin k → V := Sum.elim cycle leaves
  have hinj : Function.Injective f := Sum.elim_injective.mpr ⟨cycle.injective, leaves.injective, hdis⟩
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      rcases h with h | h
      · subst j
        exact hcycle i
      · subst i
        exact (hcycle j).symm
    | inr j =>
      change i = 0 at h
      subst i
      exact hleaves j
  | inr i =>
    cases y with
    | inl j =>
      change j = 0 at h
      subst j
      exact (hleaves i).symm
    | inr j => exact h.elim

section Copies

variable {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}

/-- A cyclic embedding and enough external neighbors at one cycle vertex give a pendant copy. -/
theorem copy_of_external_neighbors (f : Fin 8 ↪ V)
    (hf : ∀ i : Fin 8, G.Adj (f i) (f (i + 1))) (i : Fin 8)
    (h : k ≤ (G.neighborSet (f i) \ range f).ncard) : octagonPendant k ⊑ G := by
  obtain ⟨leaves, hleaves⟩ := vertices_in h
  let rotated : Fin 8 ↪ V :=
    ⟨fun j => f (i + j), fun _ _ he => add_left_cancel (f.injective he)⟩
  refine copy_of_cycle rotated (fun j => ?_) leaves (fun j => ?_) ?_
  · change G.Adj (f (i + j)) (f (i + (j + 1)))
    simpa only [add_assoc] using hf (i + j)
  · change G.Adj (f (i + 0)) (leaves j)
    simpa only [add_zero, mem_neighborSet] using (hleaves j).1
  · intro j k he
    exact (hleaves k).2 ⟨i + j, he⟩

/-- A seven-vertex path closes at the root, with unused root neighbors as leaves. -/
theorem copy_of_seven_path {v : V} (p : Fin 7 ↪ V) (hv : v ∉ range p)
    (hp : ∀ i : Fin 6, G.Adj (p i.castSucc) (p i.succ))
    (h₀ : G.Adj v (p 0)) (h₆ : G.Adj v (p 6))
    (hleaves : k ≤ (G.neighborSet v \ range p).ncard) : octagonPendant k ⊑ G := by
  let f : Fin 8 ↪ V := ⟨Fin.cons v p, Fin.cons_injective_of_injective hv p.injective⟩
  have hset : G.neighborSet v \ range f = G.neighborSet v \ range p := by
    change G.neighborSet v \ range (Fin.cons v p) = _
    rw [Fin.range_cons]
    ext x
    by_cases hx : x = v
    · subst x
      simp [mem_neighborSet]
    · simp [hx]
  refine copy_of_external_neighbors f (fun i => ?_) 0 ?_
  · fin_cases i
    exacts [h₀, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5, h₆.symm]
  · change k ≤ (G.neighborSet v \ range f).ncard
    rwa [hset]

end Copies

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
