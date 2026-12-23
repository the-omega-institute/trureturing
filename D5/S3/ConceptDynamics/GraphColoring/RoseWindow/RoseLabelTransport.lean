/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseLabelTransport
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseEndpoint

namespace Rozman

open SimpleGraph
open scoped BigOperators

def LabelValue (n : ℕ) :=
  {z : ℤ // Odd z ∧ 1 - 2 * (n : ℤ) ≤ z ∧ z ≤ 2 * (n : ℤ) - 1}

def NeighborSumsZero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℤ) : Prop :=
  ∀ x, ∑ y ∈ G.neighborFinset x, f y = 0

def paperGraph (m : ℕ) (ε : ℤ) : SimpleGraph (Vertex (12 * m)) :=
  rose (3 * (m : ZMod (12 * m)) + 2 * (ε : ZMod (12 * m)))
    (3 * (m : ZMod (12 * m)) - (ε : ZMod (12 * m)))

theorem paperGraph_even (t : ℕ) : 12 * (2*t) = N t := by unfold N; omega

/-- With the paper's congruence, the original parameters yield exactly the normalized graph. -/
theorem paperGraph_normalizes {m : ℕ} {ε : ℤ} (he : ε = 1 ∨ ε = -1)
    (hm : (m : ℤ) ≡ 2*ε [ZMOD 8]) :
    ∃ t : ℕ, m = 2*t ∧ Odd t ∧ ε * (t : ℤ) ≡ 1 [ZMOD 4] ∧
      Nonempty (paperGraph m ε ≃g normalizedRose t ε) := by
  obtain ⟨t, rfl, ho, hc⟩ := paper_to_odd_parameter he hm
  refine ⟨t, rfl, ho, hc, ?_⟩
  have h : ∀ (k : ℕ) (hk : 12 * (2*t) = k),
      Nonempty (paperGraph (2*t) ε ≃g
        rose (3 * ((2*t : ℕ) : ZMod k) + 2 * (ε : ZMod k))
          (3 * ((2*t : ℕ) : ZMod k) - (ε : ZMod k))) := by
    intro k hk
    subst k
    exact ⟨RelIso.refl (paperGraph (2*t) ε).Adj⟩
  obtain ⟨e⟩ := h _ (paperGraph_even t)
  refine ⟨e.trans ?_⟩
  have hpaper : rose (3 * ((2*t : ℕ) : ZMod (N t)) + 2 * (ε : ZMod (N t)))
      (3 * ((2*t : ℕ) : ZMod (N t)) - (ε : ZMod (N t))) = paperRose t ε := by
    simp only [paperRose, Nat.cast_mul, Nat.cast_ofNat]
    congr 1 <;> ring
  rw [hpaper]
  exact paper_normalization t he

def autToIso {V : Type*} {G : SimpleGraph V} (g : Aut G) : G ≃g G where
  toEquiv := g.val
  map_rel_iff' := aut_adj g _ _

private theorem sum_neighbor_transport {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (f : W → ℤ) (x : V) :
    (∑ y ∈ G.neighborFinset x, f (e y)) = ∑ y ∈ H.neighborFinset (e x), f y := by
  apply Finset.sum_bij (fun y _ => e y)
  · intro y hy
    exact (H.mem_neighborFinset _ _).mpr ((e.map_adj_iff).mpr ((G.mem_neighborFinset _ _).mp hy))
  · intro y hy z hz h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    apply (G.mem_neighborFinset _ _).mpr
    apply (e.map_adj_iff).mp
    rw [e.apply_symm_apply]
    exact (H.mem_neighborFinset _ _).mp hy
  · intros
    rfl

theorem labeling_transport {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (f : W → ℤ) (hz : NeighborSumsZero H f) :
    NeighborSumsZero G (f ∘ e) :=
  fun x => (sum_neighbor_transport e f x).trans (hz (e x))

theorem reversal_square_and_fixedPointFree {V : Type*} {G : SimpleGraph V}
    (g : Aut G) {l : V → ℤ} (hi : Function.Injective l) (hne : ∀ x, l x ≠ 0)
    (hr : ∀ x, l (g.val x) = -(l x)) :
    g ^ 2 = 1 ∧ ∀ x, g.val x ≠ x := by
  constructor
  · apply Subtype.ext
    apply Equiv.ext
    intro x
    apply hi
    change l (g.val (g.val x)) = l x
    rw [hr, hr, neg_neg]
  · intro x hx
    have he := hr x
    rw [hx] at he
    exact hne x (by omega)

theorem reversal_after_conjugation {V : Type*} {G : SimpleGraph V} {l : V → ℤ}
    {g k r : Aut G} (hr : ∀ x, l (g.val x) = -(l x)) (hk : k * g * k⁻¹ = r) :
    ∀ x, l (k.val.symm (r.val x)) = -(l (k.val.symm x)) := by
  intro x
  rw [← hk]
  change l (k.val.symm (k.val (g.val (k.val.symm x)))) = _
  rw [Equiv.symm_apply_apply, hr]

theorem normalized_neighbor_sum {t : ℕ} [NeZero t] {ε : ℤ}
    (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) (f : Vertex (N t) → ℤ) (x : Vertex (N t)) :
    ∑ y ∈ (rose (a t ε) (s t ε)).neighborFinset x, f y =
      ∑ j : Fin 4, f (port (a t ε) (s t ε) x j) := by
  let G := rose (a t ε) (s t ε)
  have hp (j : Fin 4) : project (port (a t ε) (s t ε) x j) = port 16 19 (project x) j := by
    rw [project_port, a_mod24 hc, s_mod24 hc]
  have hi : ∀ v : QV, Function.Injective (port 16 19 v) := by decide
  have hne : ∀ (v : QV) (j : Fin 4), port 16 19 v j ≠ v := by decide
  symm
  apply Finset.sum_bij (fun j _ => port (a t ε) (s t ε) x j)
  · intro j _
    apply (G.mem_neighborFinset _ _).mpr
    refine ⟨?_, j, rfl⟩
    intro he
    exact hne _ j ((hp j).symm.trans (congrArg project he))
  · intro j _ k _ h
    apply hi (project x)
    rw [← hp j, ← hp k, h]
  · intro y hy
    obtain ⟨_, j, h⟩ := (G.mem_neighborFinset _ _).mp hy
    exact ⟨j, Finset.mem_univ _, h⟩
  · intros
    rfl

end Rozman
