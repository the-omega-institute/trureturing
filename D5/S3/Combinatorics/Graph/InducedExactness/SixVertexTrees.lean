/- GID: D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees
   mirror-E: none(waiver:algebraically-proved)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Copy]
   utility: none
   digest: Three five-cliques give a common exact host for three six-vertex trees. -/

import D5.S3.Combinatorics.Graph.InducedExactness.CaroTuzaZarbRamseyRefutation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees

open SimpleGraph
open scoped SimpleGraph
open CaroTuzaZarbRamseyRefutation (Exact)

/-- The three patterns, with the vertex labels of the threshold statements. -/
inductive Pattern where
  | broom
  | doubleStar
  | spider

/-- The edges in increasing vertex order. -/
def Pattern.edge (p : Pattern) (u v : Nat) : Bool :=
  match p with
  | .broom => (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 4 && v == 5)
  | .doubleStar => (u == 0 && (v == 1 || v == 2 || v == 3)) || (u == 1 && (v == 4 || v == 5))
  | .spider => (u == 0 && (v == 1 || v == 4 || v == 5)) || (u == 1 && v == 2) ||
      (u == 2 && v == 3)

/-- The broom, double star or spider with legs of lengths three, one and one. -/
def Pattern.graph (p : Pattern) : SimpleGraph (Fin 6) where
  Adj i j := (i < j ∧ p.edge i.val j.val = true) ∨ (j < i ∧ p.edge j.val i.val = true)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun i h => (lt_irrefl i) (h.elim And.left And.left)⟩

instance (p : Pattern) : DecidableRel p.graph.Adj := fun i j => by
  unfold Pattern.graph
  dsimp
  infer_instance

private def block (i : Fin 15) : Fin 3 := (finProdFinEquiv.symm i : Fin 3 × Fin 5).1
private def slot (i : Fin 15) : Fin 5 := (finProdFinEquiv.symm i : Fin 3 × Fin 5).2

/-- The union of three disjoint cliques of order five. -/
def host : SimpleGraph (Fin 15) where
  Adj i j := i ≠ j ∧ block i = block j
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private theorem oneBlock {B : Type*} (p : Pattern) (f : Fin 6 → B)
    (same : ∀ i j, p.graph.Adj i j → f i = f j) (i : Fin 6) : f i = f 0 := by
  cases p
  · have h40 := same 4 0 (by decide)
    fin_cases i
    · rfl
    · exact same 1 0 (by decide)
    · exact same 2 0 (by decide)
    · exact same 3 0 (by decide)
    · exact h40
    · exact (same 5 4 (by decide)).trans h40
  · have h10 := same 1 0 (by decide)
    fin_cases i
    · rfl
    · exact h10
    · exact same 2 0 (by decide)
    · exact same 3 0 (by decide)
    · exact (same 4 1 (by decide)).trans h10
    · exact (same 5 1 (by decide)).trans h10
  · have h10 := same 1 0 (by decide)
    have h20 := (same 2 1 (by decide)).trans h10
    fin_cases i
    · rfl
    · exact h10
    · exact h20
    · exact (same 3 2 (by decide)).trans h20
    · exact same 4 0 (by decide)
    · exact same 5 0 (by decide)

/-- Every induced six-set in the same fifteen-vertex host is incomparable with
each of the three patterns under spanning containment up to relabeling. -/
theorem exact_host (p : Pattern) : Exact p.graph host := by
  refine ⟨by decide, fun e => Or.inr ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp h
    have same := oneBlock p (fun i => block (e (f i))) (fun i j h => (hf h).2)
    have inj : Function.Injective (fun i => slot (e (f i))) := by
      intro i j hij
      apply f.injective
      apply e.injective
      apply (finProdFinEquiv (m := 3) (n := 5)).symm.injective
      exact Prod.ext ((same i).trans (same j).symm) hij
    have impossible := Fintype.card_le_of_injective _ inj
    simp at impossible
  · intro h
    obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp h
    let equiv := Equiv.ofBijective f ⟨f.injective, Finite.surjective_of_injective f.injective⟩
    obtain ⟨s, hs⟩ : ∃ s : Fin 4 ↪ Fin 6, ∀ i j, ¬ p.graph.Adj (s i) (s j) := by
      cases p
      · exact ⟨⟨![1, 2, 3, 5], by decide⟩, by decide⟩
      · exact ⟨⟨![2, 3, 4, 5], by decide⟩, by decide⟩
      · exact ⟨⟨![1, 3, 4, 5], by decide⟩, by decide⟩
    let label (i : Fin 4) : Fin 3 := block (e (equiv.symm (s i)))
    have inj : Function.Injective label := by
      intro i j hij
      by_contra hne
      have hadj : (host.comap e).Adj (equiv.symm (s i)) (equiv.symm (s j)) :=
        ⟨fun he => hne (s.injective (equiv.symm.injective (e.injective he))), hij⟩
      have hp := hf hadj
      change p.graph.Adj (equiv (equiv.symm (s i))) (equiv (equiv.symm (s j))) at hp
      exact hs i j (by simpa only [Equiv.apply_symm_apply] using hp)
    have impossible := Fintype.card_le_of_injective label inj
    simp at impossible

end D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees
