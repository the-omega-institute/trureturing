/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring
   mirror-E: none(waiver:analytical-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: none
   digest: Distance-two mutual-visibility colorings and their equivalent pairwise criterion in a finite simple graph. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.Model
import Mathlib.Combinatorics.SimpleGraph.Metric

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.MutualVisibility.DistanceTwoColoring

open SimpleGraph

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

def colorFiber (color : V → C) (c : C) : Finset V :=
  Finset.univ.filter (fun v => color v = c)

def IsColoring (G : SimpleGraph V) (color : V → C) : Prop :=
  ∀ c, Visible G (colorFiber color c) ∧
    ∀ u ∈ colorFiber color c, ∀ v ∈ colorFiber color c, G.dist u v ≤ 2

def PairCheck (G : SimpleGraph V) (color : V → C) : Prop :=
  ∀ u v, u ≠ v → color u = color v →
    G.Adj u v ∨ ∃ middle, G.Adj u middle ∧ G.Adj middle v ∧ color middle ≠ color u

omit [DecidableEq V] in
theorem mem_colorFiber {color : V → C} {c : C} {v : V} :
    v ∈ colorFiber color c ↔ color v = c := by
  simp [colorFiber]

theorem pairCheck_iff_isColoring (G : SimpleGraph V) (color : V → C) :
    PairCheck G color ↔ IsColoring G color := by
  constructor
  · intro checked c
    have geodesic : ∀ u ∈ colorFiber color c, ∀ v ∈ colorFiber color c, u ≠ v →
        ∃ p : G.Walk u v, p.length = G.dist u v ∧ p.length ≤ 2 ∧
          ∀ z ∈ p.support, z ∈ colorFiber color c → z = u ∨ z = v := by
      intro u hu v hv hne
      have cu := mem_colorFiber.mp hu
      have cv := mem_colorFiber.mp hv
      by_cases adjacent : G.Adj u v
      · refine ⟨.cons adjacent .nil, ?_, by simp, ?_⟩
        · simp [dist_eq_one_iff_adj.mpr adjacent]
        · intro z hz _
          simpa using hz
      · obtain ⟨middle, hum, hmv, hm⟩ :=
          (checked u v hne (cu.trans cv.symm)).resolve_left adjacent
        let walk : G.Walk u v := .cons hum (.cons hmv .nil)
        have len : walk.length = 2 := rfl
        have upper := G.dist_le walk
        have lower := walk.reachable.one_lt_dist_of_ne_of_not_adj hne adjacent
        refine ⟨walk, by omega, by omega, ?_⟩
        intro z hz hzFiber
        simp only [walk, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hm ((mem_colorFiber.mp hzFiber).trans cu.symm)).elim
        · exact Or.inr rfl
    constructor
    · intro u hu v hv hne
      obtain ⟨p, hdist, _, hsupport⟩ := geodesic u hu v hv hne
      exact ⟨p, hdist, hsupport⟩
    · intro u hu v hv
      by_cases hne : u = v
      · simp [hne]
      · obtain ⟨p, hdist, hlen, _⟩ := geodesic u hu v hv hne
        simpa [hdist] using hlen
  · intro valid u v hne hc
    have hu : u ∈ colorFiber color (color u) := mem_colorFiber.mpr rfl
    have hv : v ∈ colorFiber color (color u) := mem_colorFiber.mpr hc.symm
    obtain ⟨p, hdist, hsupport⟩ := (valid (color u)).1 u hu v hv hne
    have hlen : p.length ≤ 2 := hdist.symm ▸ (valid (color u)).2 u hu v hv
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ middle _ hum tail =>
      cases tail with
      | nil => exact Or.inl hum
      | @cons _ next _ hmn tail =>
        cases tail with
        | nil =>
          refine Or.inr ⟨middle, hum, hmn, ?_⟩
          intro hm
          have hmem : middle ∈ (Walk.cons hum (Walk.cons hmn Walk.nil)).support := by simp
          rcases hsupport middle hmem (mem_colorFiber.mpr hm) with heq | heq
          · exact G.irrefl (heq ▸ hum)
          · exact G.irrefl (heq ▸ hmn)
        | cons h tail =>
          simp only [Walk.length_cons] at hlen
          omega

def Colorable (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ color : V → Fin n, IsColoring G color

noncomputable def chi (G : SimpleGraph V) : ℕ :=
  sInf {n | Colorable G n}

end D5.S3.Combinatorics.Graph.MutualVisibility.DistanceTwoColoring
