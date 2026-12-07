/- GID: D5/S3/Combinatorics/Graph/Polynomials/BeatonCameron
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/BeatonCameron
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The path and balanced complete bipartite comparisons in Beaton–Cameron Conjecture 5.5. -/

import D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialPathBound
import D5.S3.Combinatorics.Graph.Polynomials.BeatonCameronUpper
import D5.S3.Combinatorics.SpectralGraph.MixedPowerExtrema

/-! The two closed independence-polynomial comparisons in Conjecture 5.5. -/

set_option autoImplicit false

open scoped Classical

namespace D5.S3.Combinatorics.Graph.Polynomials.BeatonCameron

open Finset SimpleGraph OmegaMath.TreeGraft
open D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots
  (independenceEval exists_greatest_independence_root)
open D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion
open D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialPathBound
open LowerComposition (TreeTransfer)
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion (closedComplement)

/-- Moving the short arm's tip to the long arm increases the independence
evaluation throughout the source tree's closed greatest-root interval. -/
private theorem terminalArm_transfer {V : Type*} [Fintype V] {T : SimpleGraph V}
    {v : V} {a b : ℕ} (X : PendantArm T v a) (Y : PendantArm T v b)
    (hT : T.IsTree) (hb : 1 ≤ b) (hab : b ≤ a)
    (hfirst : X.first (hb.trans hab) ≠ Y.first hb) {r : ℝ}
    (hroot : IsGreatest {x : ℝ | independenceEval T univ x = 0} r) :
    TreeTransfer r T (X.move Y hb) := by
  have hV : (univ : Finset V).Nonempty := ⟨v, mem_univ v⟩
  obtain ⟨s, _, hs, _, hnonneg, _⟩ := exists_greatest_independence_root T univ hV
  have hsr : s = r := hs.unique hroot
  subst s
  intro x hx
  have hdomains (S : Finset V) : 0 ≤ independenceEval T S x :=
    hnonneg S (subset_univ S) x hx
  let D := PendantDeletionIso.core X Y
  let E := PendantClosedDeletionIso.closedCore X Y
  have deleteAfter : ((pathGraph (a + 1) ⊕g pathGraph (b - 1)) ⊕g T.induce (D : Set V)) ≃g
      (X.move Y hb).induce ((univ.erase v : Finset V) : Set V) := by
    by_cases hb1 : b = 1
    · subst b
      exact MovedSingletonDeletionIso.movedDeleteIso X Y hT hab hfirst
    · exact MovedDeletionIso.movedDeleteIso X Y hT hb hab hfirst (by omega)
  have closedAfter : ((pathGraph a ⊕g pathGraph ((b - 1) - 1)) ⊕g T.induce (E : Set V)) ≃g
      (X.move Y hb).induce (closedComplement (X.move Y hb) univ v : Set V) := by
    by_cases hb1 : b = 1
    · subst b
      exact MovedSingletonDeletionIso.movedClosedDeleteIso X Y hT hab hfirst
    · exact MovedDeletionIso.movedClosedDeleteIso X Y hT hb hab hfirst (by omega)
  obtain ⟨hBefore, hAfter⟩ := ArmFactorization.independenceEval_arm_move
    T (X.move Y hb) T v D E a b
    (PendantDeletionIso.deleteIso X Y hT (hb.trans hab) hb hfirst)
    (PendantClosedDeletionIso.closedDeleteIso X Y hT (hb.trans hab) hb hfirst)
    deleteAfter closedAfter x
  rw [hBefore, hAfter]
  exact PendantArmIdentity.armEval_le_one_tip_move hb hab hx.2
    (PathFactorNonnegative.pathValue_sub_nonneg X hT hab hdomains)
    (PathFactorNonnegative.core_eval_le_closedCore_eval X Y hx.2 hdomains)

open D5.S3.Combinatorics.SpectralGraph.MixedPowerExtrema.LeafTransfer (RootedM1)

/-- Both comparisons of Beaton–Cameron Conjecture 5.5 (arXiv:2006.05511v2, §5),
on their respective greatest-root intervals. -/
theorem beaton_cameron {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hTriangleFree : G.CliqueFree 3) :
    let n := Fintype.card V
    let K := completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))
    (∃ rG, IsGreatest {x : ℝ | independenceEval G univ x = 0} rG ∧
      ∀ x ∈ Set.Icc rG 0, independenceEval (pathGraph n) univ x ≥ independenceEval G univ x) ∧
    (∃ rK, IsGreatest {x : ℝ | independenceEval K univ x = 0} rK ∧
      ∀ x ∈ Set.Icc rK 0, independenceEval G univ x ≥ independenceEval K univ x) := by
  let := hG.nonempty
  let root : V := Classical.choice hG.nonempty
  have reachesPath (T : SimpleGraph V) (hT : T.IsTree) :
      ∃ P, Relation.ReflTransGen (RootedM1 root) T P ∧
        Nonempty (P ≃g pathGraph (Fintype.card V)) := by
    obtain ⟨P, hChain, _, hIso⟩ := RootedM1.reaches_path root hT
    exact ⟨P, hChain, hIso⟩
  have stepTransfer (T U : SimpleGraph V) (hMove : RootedM1 root T U) (r : ℝ)
      (hr : IsGreatest {x : ℝ | independenceEval T univ x = 0} r) :
      TreeTransfer r T U := by
    obtain ⟨hT, _, v, a, b, X, Y, hb, hab, _, hfirst, _, _, rfl⟩ := hMove
    exact terminalArm_transfer X Y hT hb hab hfirst hr
  obtain ⟨rG, _, hRootG, hPath⟩ :=
    SpanningLowerBridge.connected_le_path_of_tree_steps (RootedM1 root) reachesPath
      stepTransfer G hG
  obtain ⟨rK, _, hRootK, _, hBipartite⟩ := BeatonCameronUpper.beaton55_upper (V := V)
  exact ⟨⟨rG, hRootG, hPath⟩, ⟨rK, hRootK, hBipartite G hTriangleFree⟩⟩

end D5.S3.Combinatorics.Graph.Polynomials.BeatonCameron
