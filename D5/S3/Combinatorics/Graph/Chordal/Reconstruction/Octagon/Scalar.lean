/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Scalar
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Scalar
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Shortest-walk fitting with zero potential on an old clique. -/
import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.ChordalScalarFit
import Mathlib.Tactic

/-! # Pinned scalar potentials on finite chordal graphs -/

compile_only_with_mathlib

namespace OctagonReconstruction

open SimpleGraph

/-- A scalar gain with unit triangle curl and old-edge cap one admits a
unit residual bound while fixing every vertex in the old clique. -/
theorem exists_pinned_scalar_fit {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) {S : Set V} (hS : G.IsClique S)
    (g : V → V → ℝ)
    (hrev : ∀ u v, G.Adj u v → g v u = -g u v)
    (htri : ∀ u v w, G.Adj u v → G.Adj v w → G.Adj u w →
      |g u v + g v w - g u w| ≤ 1)
    (hold : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → |g u v| ≤ 1) :
    ∃ f : V → ℝ, (∀ u ∈ S, f u = 0) ∧
      ∀ u v, G.Adj u v → |g u v + f u - f v| ≤ 1 := by
  classical
  let w (u v : V) := g u v + 1
  have cycleCost {a : V} (p : G.Walk a a) (hp : p.IsCycle) :
      2 ≤ p.scalarWeight w := by
    have h := ScalarCycleReconstruction.cycle_abs_weight_le hG g hrev htri p hp
    have hn := neg_abs_le (p.scalarWeight g)
    change 2 ≤ p.scalarWeight (fun u v => g u v + 1)
    rw [ScalarCycleReconstruction.scalarWeight_shift, mul_one]
    linarith
  have closedCost {a : V} (p : G.Walk a a) : 0 ≤ p.scalarWeight w := by
    refine Walk.scalarWeight_nonneg_of_cycles w ?_ (fun _ p hp => (by norm_num : (0 : ℝ) ≤ 2).trans
      (cycleCost p hp)) p
    intro u v huv
    dsimp [w]
    rw [hrev u v huv]
    linarith
  have pathCost {a b : V} (ha : a ∈ S) (hb : b ∈ S) (p : G.Walk a b) (hp : p.IsPath) :
      0 ≤ p.scalarWeight w := by
    by_cases hab : a = b
    · subst b
      exact closedCost p
    have hba := hS hb ha (fun h => hab h.symm)
    by_cases he : s(b, a) ∈ p.edges
    · have he' : s(a, b) ∈ p.edges := Sym2.eq_swap ▸ he
      rw [hp.eq_adj_toWalk_of_mem_edges he']
      have hh := (abs_le.mp (hold a ha b hb hba.symm)).1
      simp only [Adj.toWalk, Walk.scalarWeight_cons, Walk.scalarWeight_nil, add_zero, w]
      linarith
    · have hh := cycleCost (Walk.cons hba p) ((Walk.cons_isCycle_iff p hba).2 ⟨hp, he⟩)
      have ho := (abs_le.mp (hold b hb a ha hba)).2
      simp only [Walk.scalarWeight_cons, w] at hh
      linarith
  have oldCost (n : ℕ) (a b : V) (ha : a ∈ S) (hb : b ∈ S)
      (p : G.Walk a b) (hlen : p.length = n) : 0 ≤ p.scalarWeight w := by
    induction n using Nat.strong_induction_on generalizing a b with
    | h n ih =>
      by_cases hp : p.IsPath
      · exact pathCost ha hb p hp
      · obtain ⟨x, c, q, hc, hlen', hw⟩ := p.exists_shorter_of_not_isPath w hp
        rw [hw]
        exact add_nonneg (ih q.length (by omega) a b ha hb q rfl) (closedCost c)
  let values (v : V) : Set ℝ :=
    {r | ∃ a ∈ S, ∃ p : G.Walk a v, p.scalarWeight w = r}
  have bounded (v : V) (hv : (values v).Nonempty) : BddBelow (values v) := by
    obtain ⟨_, a, ha, p, _⟩ := hv
    refine ⟨-p.reverse.scalarWeight w, ?_⟩
    rintro _ ⟨b, hb, q, rfl⟩
    have hh := oldCost _ b a hb ha (q.append p.reverse) rfl
    rw [Walk.scalarWeight_append] at hh
    linarith
  have step {u v : V} (huv : G.Adj u v) (r : ℝ) (hr : r ∈ values u) :
      r + w u v ∈ values v := by
    obtain ⟨a, ha, p, hp⟩ := hr
    exact ⟨a, ha, p.append huv.toWalk, by simp [hp, Adj.toWalk]⟩
  have reachable {u v : V} (huv : G.Adj u v) :
      (values u).Nonempty → (values v).Nonempty :=
    fun ⟨r, hr⟩ => ⟨_, step huv r hr⟩
  have inf_step {u v : V} (huv : G.Adj u v) (hu : (values u).Nonempty) :
      sInf (values v) ≤ sInf (values u) + w u v := by
    apply (sub_le_iff_le_add).mp
    apply le_csInf hu
    intro r hr
    have hh := csInf_le (bounded v (reachable huv hu)) (step huv r hr)
    linarith
  obtain ⟨p, hp⟩ := CirclePowerPath.exists_scalar_fit hG g hrev zero_le_one htri
  let f (v : V) := if (values v).Nonempty then sInf (values v) else p v
  refine ⟨f, ?_, ?_⟩
  · intro a ha
    have h0 : 0 ∈ values a := ⟨a, ha, .nil, rfl⟩
    have hne : (values a).Nonempty := ⟨0, h0⟩
    rw [show f a = sInf (values a) by simp [f, hne]]
    apply le_antisymm (csInf_le (bounded a hne) h0)
    apply le_csInf hne
    rintro _ ⟨b, hb, q, rfl⟩
    exact oldCost _ b a hb ha q rfl
  · intro u v huv
    by_cases h : (values u).Nonempty
    · have hv := reachable huv h
      have hf := inf_step huv h
      have hr := inf_step huv.symm hv
      simp only [w, hrev u v huv] at hf hr
      simp only [f, h, hv, ite_true]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hv : ¬(values v).Nonempty := fun hn => h (reachable huv.symm hn)
      simp only [f, h, hv, ite_false]
      convert hp u v huv using 2 <;> ring

end OctagonReconstruction
