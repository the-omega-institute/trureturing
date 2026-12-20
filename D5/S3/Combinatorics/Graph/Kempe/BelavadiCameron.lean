/- GID: D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kempe/BelavadiCameron
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.CycleGraph]
   utility: none
   digest: Belavadi and Cameron's C4-free branch has three-colorable counterexamples for every palette slack at k = 3. -/

import D5.S3.Combinatorics.Graph.Kempe.Swaps
import D5.S3.Combinatorics.Graph.Kempe.VoltageCover
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! The induced-four-cycle-free branch of Belavadi and Cameron, Question 1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Kempe

open SimpleGraph Function

private def base (m : ℕ) : SimpleGraph (Fin m × Fin 3) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def pairSet {m : ℕ} (i j : Fin m) : Set (Fin m × Fin 3) :=
  {v | v.1 = i ∨ v.1 = j}

private def pairVertex {m : ℕ} (i j : Fin m) (t : Fin 6) : pairSet i j :=
  ⟨![ (i, 0), (j, 1), (i, 2), (j, 0), (i, 1), (j, 2) ] t, by
    fin_cases t <;> simp [pairSet]⟩

private def pairHom {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    cycleGraph 6 →g (base m).induce (pairSet i j) where
  toFun := pairVertex i j
  map_rel' := by
    intro a b h
    fin_cases a <;> fin_cases b
    all_goals
      first
      | exact False.elim ((by decide : ¬ (cycleGraph 6).Adj _ _) h)
      | simp [pairVertex, base, hij, Ne.symm hij]

private theorem pairHom_injective {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    Injective (pairHom hij) := by
  intro a b h
  have hv := congrArg Subtype.val h
  fin_cases a <;> fin_cases b <;>
    simp_all [pairHom, pairVertex, Ne.symm hij]

private theorem pairHom_surjective {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    Surjective (pairHom hij) := by
  rintro ⟨⟨a, b⟩, h⟩
  change a = i ∨ a = j at h
  rcases h with rfl | rfl
  · fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨2, rfl⟩
  · fin_cases b
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨5, rfl⟩

private theorem no_cycle_copy {V : Type*} {G : SimpleGraph V} (h : HexFour.NoFourCycle G) :
    ¬ (cycleGraph 4).IsContained G := by
  rintro ⟨f⟩
  exact h (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (f.injective.ne (by decide : (1 : Fin 4) ≠ 3))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 1))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 3))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3))

private theorem separated_for_palette (m : ℕ) (hm : 3 ≤ m) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.Colorable 3 ∧ ¬ (cycleGraph 4).IsContained G ∧
        ∃ C D : G.Coloring (Fin m), ¬ Equivalent C D := by
  obtain ⟨p, hp, G, hcover, hfour, hpre⟩ := exists_prime_cover (base m)
  let : NeZero p := ⟨hp.ne_zero⟩
  have project {x y : (Fin m × Fin 3) × ZMod p} (h : G.Adj x y) :
      (base m).Adj x.1 y.1 := (hcover.2.1 x).1 h
  let C : G.Coloring (Fin m) := Coloring.mk (fun x => x.1.1) (fun h => (project h).1)
  let small : G.Coloring (Fin 3) := Coloring.mk (fun x => x.1.2) (fun h => (project h).2)
  let D := SimpleGraph.recolorOfEmbedding G (Fin.castLEEmb hm) small
  refine ⟨_, inferInstance, G, ⟨small⟩, no_cycle_copy hfour, C, D, ?_⟩
  have hconnected (i j : Fin m) (hij : i ≠ j) : (G.induce (twoColors C i j)).Preconnected := by
    change (G.induce (Prod.fst ⁻¹' pairSet i j)).Preconnected
    let f := pairHom hij
    refine hpre _ ((preconnected_cycleGraph (n := 6)).map f (pairHom_surjective hij)) ?_
    let r := cycleGraph.cycle 3
    refine ⟨f 0, r.map f, (Walk.isTrail_map_iff_of_injective (pairHom_injective hij)).mpr
      (cycleGraph.isCycle_cycle (n := 3)).isTrail, ?_⟩
    rw [Walk.length_map, cycleGraph.length_cycle]
    decide
  intro h
  obtain ⟨σ, hσ⟩ := exists_perm_of_equivalent hconnected h
  let i : Fin m := ⟨0, by omega⟩
  let x : (Fin m × Fin 3) × ZMod p := ((i, 0), 0)
  let y : (Fin m × Fin 3) × ZMod p := ((i, 1), 0)
  have hsame : C x = C y := rfl
  have heq : D x = D y := by rw [hσ, hσ, hsame]
  have hval := congrArg Fin.val heq
  change (0 : ℕ) = 1 at hval
  exact Nat.zero_ne_one hval

/-- For every nonnegative palette slack and k = 3 there is a three-colorable
counterexample with no four-cycle, even as a subgraph. Both colorings have
palette size 3 + c. -/
theorem counterexample (c : ℕ) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.Colorable 3 ∧ ¬ (cycleGraph 4).IsContained G ∧
        ∃ C D : G.Coloring (Fin (3 + c)), ¬ Equivalent C D := by
  exact separated_for_palette (3 + c) (by omega)

/-- The assertion that one palette slack works for every finite induced-C4-free graph. -/
def Claim : Prop :=
  ∃ c : ℕ, ∀ (k : ℕ), 0 < k → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.Colorable k → ¬ (cycleGraph 4).IsIndContained G →
      ∀ C D : G.Coloring (Fin (k + c)), Equivalent C D

/-- Belavadi–Cameron Question 1 has a negative answer for induced-C4-free graphs. -/
theorem result : ¬ Claim := by
  rintro ⟨c, h⟩
  obtain ⟨V, finiteV, G, h3, hfour, C, D, hCD⟩ := counterexample c
  exact hCD (h 3 (by decide) V G h3 (fun he => hfour he.isContained) C D)

end D5.S3.Combinatorics.Graph.Kempe
