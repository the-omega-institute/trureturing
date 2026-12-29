/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/ProblemThree
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/ProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Reduce the sharp bicyclic gamma theorem to the finite score certificate. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaCover
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leaves.MostafaLeafGraph
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.LeaflessWitness
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.LeaflessIsomorphism

open SimpleGraph MostafaPerfectReversal MostafaSpearmanGraph
open MostafaLeafless

namespace MostafaProblem3

/-- The denominator of Goodman–Kruskal gamma is positive on every graph in Problem 3. -/
theorem gamma_denominator_pos {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 10 ≤ Fintype.card V) :
    0 < concordant (fun v => G.degree v) (betweenness G) +
      discordant (fun v => G.degree v) (betweenness G) := by
  classical
  by_cases hleaf : ∃ v, G.degree v = 1
  · obtain ⟨v, hv⟩ := hleaf
    have hleaves : 0 < (MostafaUnicyclic.leaves fun v => G.degree v).card :=
      Finset.card_pos.mpr ⟨v, (MostafaUnicyclic.mem_leaves _ _).mpr hv⟩
    obtain ⟨hH, _, _, hC, _⟩ := MostafaLeaf.bicyclic_count_bounds G hG hm
    have hcross := Nat.mul_pos
      (Nat.add_pos_left hleaves (MostafaLeaf.zeroTwos (fun v => G.degree v) (betweenness G)).card)
      (Nat.zero_lt_of_lt hH)
    omega
  · have hleafless : ∀ v, G.degree v ≠ 1 := fun v hv => hleaf ⟨v, hv⟩
    rcases degree_profile G hG hm hleafless with
      ⟨u, hfour, htwo⟩ | ⟨u, v, huv, hu, hv, htwo⟩
    · have hC := (MostafaWedge.degree_four_goodman_kruskal hG hm hfour htwo).2.2.1
      omega
    · rcases MostafaTwoBranches.classify_exclusive hG huv hu hv htwo with ⟨hbar, _⟩ | ⟨hθ, _⟩
      · obtain ⟨c, d, p, hc, hd, hcd, hcp, hdp, _, _, _, hcover⟩ := hbar
        exact (MostafaBarbell.barbell_counts hG hn hu hv htwo p hc hd hcd hcp hdp hcover).1
      · have hC := MostafaTheta.theta_concordant_ge_ten hG huv hu hv htwo hn hθ
        omega

/-- A graph with a leaf lies strictly above the bound once the small-order cover passes. -/
theorem gamma_bicyclic_with_leaf_gt {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcheck : MostafaLeaf.coverCheck = true)
    (hG : G.Connected) (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 10 ≤ Fintype.card V) (hleaf : ∃ v, G.degree v = 1) :
    (10 - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 2) <
      gamma (fun v => G.degree v) (betweenness G) := by
  have hcount :
      4 * discordant (fun v => G.degree v) (betweenness G) <
        (Fintype.card V - 6) * concordant (fun v => G.degree v) (betweenness G) := by
    by_cases hsmall : Fintype.card V ≤ 16
    · exact MostafaLeaf.strict_small_leaves_of_cover G hcheck hG hm hn hsmall hleaf
    · exact MostafaLeaf.strict_bicyclic_with_leaf G hG hm (by omega) hleaf
  obtain ⟨hle, heq⟩ := MostafaBarbell.gamma_count_iff hn (gamma_denominator_pos G hG hm hn)
  exact lt_of_le_of_ne (hle.mpr hcount.le) fun h => hcount.ne (heq.mp h.symm)

/-- The sharp lower bound and equality characterization for each connected bicyclic graph. -/
theorem gamma_bicyclic_of_coverCheck {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcheck : MostafaLeaf.coverCheck = true)
    (hG : G.Connected) (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 10 ≤ Fintype.card V) :
    let d := fun v => G.degree v
    let b := betweenness G
    let bound := (10 - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 2)
    0 < (concordant d b : ℝ) + discordant d b ∧
      bound ≤ gamma d b ∧
      (gamma d b = bound ↔ Nonempty (G ≃g canonicalBarbell (Fintype.card V))) ∧
      ((∃ v, G.degree v = 1) → bound < gamma d b) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · exact_mod_cast gamma_denominator_pos G hG hm hn
  have hstrict := gamma_bicyclic_with_leaf_gt G hcheck hG hm hn
  by_cases hleaf : ∃ v, G.degree v = 1
  · have hlt := hstrict hleaf
    refine ⟨hlt.le, ⟨fun heq => (hlt.ne heq.symm).elim, ?_⟩, hstrict⟩
    rintro ⟨f⟩
    obtain ⟨v, hv⟩ := hleaf
    exact (canonicalBarbell_leafless hn (f v) ((f.degree_eq v).trans hv)).elim
  · have hleafless : ∀ v, G.degree v ≠ 1 := fun v hv => hleaf ⟨v, hv⟩
    exact ⟨(gamma_leafless_bicyclic hG hm hleafless hn).1,
      gamma_leafless_bicyclic_eq_iff_iso hG hm hleafless hn, hstrict⟩

/-- Mostafa Problem 3, including a canonical attaining graph at every order. -/
theorem mostafa_problem_3 (hcheck : MostafaLeaf.coverCheck = true) :
    ∀ n : ℕ, 10 ≤ n →
      let D := canonicalBarbell n
      let bound := (10 - (n : ℝ)) / ((n : ℝ) - 2)
      let dD := fun v => D.degree v
      let bD := betweenness D
      D.Connected ∧ D.edgeFinset.card = n + 1 ∧
        (∃ u v, MostafaBarbell.TriangleBarbell D u v) ∧
        0 < (concordant dD bD : ℝ) + discordant dD bD ∧
        gamma dD bD = bound ∧
        ∀ (V : Type u) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Fintype.card V = n → G.Connected → G.edgeFinset.card = n + 1 →
          let d := fun v => G.degree v
          let b := betweenness G
          0 < (concordant d b : ℝ) + discordant d b ∧
            bound ≤ gamma d b ∧
            (gamma d b = bound ↔ Nonempty (G ≃g D)) ∧
            ((∃ v, G.degree v = 1) → bound < gamma d b) := by
  intro n hn
  dsimp only
  obtain ⟨hD, hmD, _, htriangle, hattain⟩ := canonicalBarbell_attains hn
  have hposD := gamma_denominator_pos (canonicalBarbell n) hD
    (by simpa using hmD) (by simpa using hn)
  refine ⟨hD, hmD, htriangle, ?_, hattain, ?_⟩
  · exact_mod_cast hposD
  · intro V _ _ G _ hcard hG hm
    subst n
    exact gamma_bicyclic_of_coverCheck G hcheck hG hm hn

end MostafaProblem3
