/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseNormalForm
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseGenerators

namespace Rozman
open SimpleGraph

def negateIndices {n : ℕ} (a s : ZMod n) : rose a s ≃g rose (-a) (-s) where
  toEquiv := {
    toFun := fun x => (x.1, -x.2)
    invFun := fun x => (x.1, -x.2)
    left_inv := by intro x; simp
    right_inv := by intro x; simp }
  map_rel_iff' := by
    let f (x : Vertex n) : Vertex n := (x.1, -x.2)
    have hf : Function.Involutive f := by intro x; simp [f]
    have hp (a s : ZMod n) (x : Vertex n) (i : Fin 4) :
        ∃ j, f (port a s x i) = port (-a) (-s) (f x) j := by
      rcases x with ⟨d, z⟩
      refine ⟨if d then i else (![1, 0, 2, 3] : Fin 4 → Fin 4) i, ?_⟩
      cases d <;> fin_cases i <;> simp [f, port] <;> ring
    have preserves (a s : ZMod n) {x y : Vertex n} (h : (rose a s).Adj x y) :
        (rose (-a) (-s)).Adj (f x) (f y) := by
      obtain ⟨hne, i, rfl⟩ := h
      obtain ⟨j, hj⟩ := hp a s x i
      exact ⟨fun he => hne (hf.injective he), j, hj.symm⟩
    intro x y
    change (rose (-a) (-s)).Adj (f x) (f y) ↔ (rose a s).Adj x y
    exact ⟨fun h => by simpa only [hf x, hf y, neg_neg] using preserves (-a) (-s) h,
      preserves a s⟩

def paperRose (t : ℕ) (ε : ℤ) : SimpleGraph (Vertex (N t)) :=
  rose (6 * (t : ZMod (N t)) + 2 * (ε : ZMod (N t)))
    (6 * (t : ZMod (N t)) - (ε : ZMod (N t)))

def normalizedRose (t : ℕ) (ε : ℤ) : SimpleGraph (Vertex (N t)) := rose (a t ε) (s t ε)

/-- Rozman's graph at m = 2t, in the coordinates used by the packet calculation. -/
def paper_normalization (t : ℕ) {ε : ℤ} (he : ε = 1 ∨ ε = -1) :
    paperRose t ε ≃g normalizedRose t ε := by
  by_cases h : ε = 1
  · subst ε
    convert negateIndices (6 * (t : ZMod (N t)) + 2) (6 * (t : ZMod (N t)) - 1) using 1 <;>
      simp [paperRose, normalizedRose, q, a, s, sub_eq_add_neg, add_comm]
  · have hneg := he.resolve_left h
    subst ε
    have eq : normalizedRose t (-1) = paperRose t (-1) := by
      unfold normalizedRose paperRose a s q
      push_cast
      congr 1 <;> ring
    rw [eq]

end Rozman
