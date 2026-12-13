/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/Conjecture1
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CutVertexChains/Conjecture1
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The fixed-cut minimum of connected induced sets and all equality cases. -/

import D5.S3.Combinatorics.Graph.CutVertexChains.BadBlockReplacement
import D5.S3.Combinatorics.Graph.CutVertexChains.TwoCut

/-! # Alghafri–Dossou-Olory Conjecture 1

Strict comparisons of rooted attachment counts force a minimizing graph to
be a chain. Minimization over all finite connected graphs then gives the
least chain score and classifies all equality cases.
-/

namespace D5.S3.Combinatorics.Graph.CutVertexChains

open Finset SimpleGraph
open UnicyclicMinimization
open scoped Sym2

universe u

namespace Implementation

private theorem ordered_chain_admissible {n c p q : ℕ} (hc : 1 ≤ c)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hn : p + q + c = n) :
    (chain p (c - 1) q).Connected ∧ Nat.card (ChainVertex p (c - 1) q) = n ∧
      cutCount (chain p (c - 1) q) = c := by
  obtain ⟨hconn, hcard, hcuts, _⟩ := chain_parameters hp (hp.trans hpq) (c - 1)
  exact ⟨hconn, by omega, by omega⟩

private theorem minimizer_is_ordered_chain {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Nat.card V) (hc : 1 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H) :
    ∃ p q, 1 ≤ p ∧ p ≤ q ∧ p + q + cutCount G = Nat.card V ∧
      Nonempty (G ≃g chain p (cutCount G - 1) q) := by
  rcases (show cutCount G = 1 ∨ cutCount G = 2 ∨ 3 ≤ cutCount G by omega) with
    hc₁ | hc₂ | hc₃
  · let n := Nat.card V
    let p := oneCutLeft n
    let q := oneCutRight n
    obtain ⟨hconn, hcard, hcuts, hscore⟩ := one_cut_chain_parameters hn
    change (chain p 0 q).Connected at hconn
    change Nat.card (ChainVertex p 0 q) = n at hcard
    change cutCount (chain p 0 q) = 1 at hcuts
    change (connectedSetCount (chain p 0 q) : ℚ) = _ at hscore
    let e := SimpleGraph.Iso.comap (Equiv.ulift : ULift.{u} (ChainVertex p 0 q) ≃ _)
      (chain p 0 q)
    have hle := hmin _ _ (e.connected_iff.mpr hconn)
      ((Nat.card_congr e.toEquiv).trans hcard) ((Score.cutCount_iso e).trans (hcuts.trans hc₁.symm))
    rw [connectedSetCount_iso e] at hle
    have hcanonical : connectedSetCount (chain p 0 q) = oneCutMinimumScore n := by
      apply Nat.cast_injective (R := ℚ)
      exact hscore.trans (one_cut_minimum_score hn)
    rw [hcanonical] at hle
    obtain ⟨hlower, heq⟩ := one_cut_classification hG hn hc₁
    obtain ⟨f⟩ := heq.mp (le_antisymm hle hlower)
    have hp : 1 ≤ p := by unfold p oneCutLeft; split <;> decide
    have hpq : p ≤ q := by unfold p q oneCutRight oneCutLeft; split <;> omega
    have hsum := (chain_parameters hp (hp.trans hpq) 0).2.1
    refine ⟨p, q, hp, hpq, by omega, ?_⟩
    rw [show cutCount G - 1 = 0 by omega]
    exact ⟨f⟩
  · obtain ⟨p, q, hp, hpq, hsum, _, hiso⟩ := minimizer_chain_of_two_cuts hG hc₂ hmin
    exact ⟨p, q, hp, hpq, hsum, hiso⟩
  · obtain ⟨D⟩ := BlockIncidence.exists_blockIncidence hG (by omega : 2 ≤ Nat.card V)
    obtain ⟨_, _, _, _, _, hgood, _⟩ := minimizer_core_path_with_endpoint_flowers D hG hc₃ hmin
    obtain ⟨p, q, hp, hpq, hsum, _, hiso⟩ := minimizer_chain_of_no_bad D hG hc₃ hmin hgood
    exact ⟨p, q, hp, hpq, hsum, hiso⟩

end Implementation

open Implementation

/-- Scores of all finite simple connected graphs of order `n` with `c` cuts,
on carriers in universe `u`. -/
def connectedGraphScores (n c : ℕ) : Set ℕ :=
  {m | ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧
    Nat.card V = n ∧ cutCount G = c ∧ connectedSetCount G = m}

/-- Alghafri–Dossou-Olory, arXiv:2612.00029v1, §1.2, Conjecture 1.
The least score of all graphs equals the attained least score of the ordered
chains. Equality holds precisely for graphs isomorphic to a chain attaining
that score. The endpoint orders in the source are `p + 1` and `q + 1`. -/
theorem conjecture_one {n c : ℕ} (hn : 3 ≤ n) (hc : 1 ≤ c) (hcn : c ≤ n - 2) :
    ∃ m, IsLeast (orderedChainScores n c) m ∧ IsLeast (connectedGraphScores.{u} n c) m ∧
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V), G.Connected →
        Nat.card V = n → cutCount G = c →
        (connectedSetCount G = m ↔
          ∃ p q, 1 ≤ p ∧ p ≤ q ∧ p + q + c = n ∧
            connectedSetCount (chain p (c - 1) q) = m ∧
            Nonempty (G ≃g chain p (c - 1) q)) := by
  classical
  have chain_attainable {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hs : p + q + c = n) :
      connectedSetCount (chain p (c - 1) q) ∈ connectedGraphScores.{u} n c := by
    let e := SimpleGraph.Iso.comap (Equiv.ulift : ULift.{u} (ChainVertex p (c - 1) q) ≃ _)
      (chain p (c - 1) q)
    obtain ⟨hconn, hcard, hcuts⟩ := ordered_chain_admissible hc hp hpq hs
    exact ⟨_, inferInstance, _, e.connected_iff.mpr hconn, (Nat.card_congr e.toEquiv).trans hcard,
      (Score.cutCount_iso e).trans hcuts, connectedSetCount_iso e⟩
  have hnonempty : ∃ k, k ∈ connectedGraphScores.{u} n c :=
    ⟨_, chain_attainable (p := 1) (q := n - c - 1) le_rfl (by omega) (by omega)⟩
  let m := Nat.find hnonempty
  have hleast : IsLeast (connectedGraphScores.{u} n c) m :=
    ⟨Nat.find_spec hnonempty, fun _ hk => Nat.find_min' hnonempty hk⟩
  have classify (V : Type u) [Finite V] (G : SimpleGraph V) (hG : G.Connected)
      (horder : Nat.card V = n) (hcuts : cutCount G = c) (hm : connectedSetCount G = m) :
      ∃ p q, 1 ≤ p ∧ p ≤ q ∧ p + q + c = n ∧
        connectedSetCount (chain p (c - 1) q) = m ∧
        Nonempty (G ≃g chain p (c - 1) q) := by
    have hmin (W : Type u) [Finite W] (H : SimpleGraph W) (hH : H.Connected)
        (hW : Nat.card W = Nat.card V) (hK : cutCount H = cutCount G) :
        connectedSetCount G ≤ connectedSetCount H := by
      rw [hm]
      exact hleast.2 ⟨W, inferInstance, H, hH, hW.trans horder, hK.trans hcuts, rfl⟩
    obtain ⟨p, q, hp, hpq, hsum, ⟨e⟩⟩ :=
      minimizer_is_ordered_chain hG (horder ▸ hn) (hcuts ▸ hc) hmin
    rw [hcuts] at hsum e
    exact ⟨p, q, hp, hpq, hsum.trans horder, (connectedSetCount_iso e).symm.trans hm, ⟨e⟩⟩
  refine ⟨m, ⟨?_, ?_⟩, hleast, ?_⟩
  · obtain ⟨V, _, G, hG, horder, hcuts, hm⟩ := hleast.1
    obtain ⟨p, q, hp, hpq, hs, he, _⟩ := classify V G hG horder hcuts hm
    exact ⟨p, q, hp, hpq, hs, he⟩
  · rintro _ ⟨p, q, hp, hpq, hs, rfl⟩
    exact hleast.2 (chain_attainable hp hpq hs)
  · intro V _ G hG horder hcuts
    exact ⟨classify V G hG horder hcuts, fun ⟨_, _, _, _, _, hm, ⟨e⟩⟩ =>
      (connectedSetCount_iso e).trans hm⟩

end D5.S3.Combinatorics.Graph.CutVertexChains
