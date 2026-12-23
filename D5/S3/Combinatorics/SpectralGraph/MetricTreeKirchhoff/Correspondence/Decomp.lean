/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Decomp
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Decomp. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Profiles

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339
namespace LayoutLabels
variable {C : Type*} {len coord : C → ℝ} {xs : List Attachment}

theorem located_gt (L : LayoutLabels C len xs) {start : ℝ}
    (hl : L.located coord start) (hg : ∀ e ∈ xs, 0 < e.1)
    {c : C} (hc : c ∈ L.components) : start < coord c := by
  induction L generalizing start with
  | nil => simp [components] at hc
  | @cons g cs xs tail ih =>
    have hpos := hg (g,cs.map len) (by simp)
    rcases List.mem_append.mp hc with h | h
    · rw [hl.1 c h]; linarith
    · have he := ih hl.2 (fun e he => hg e (by simp [he])) h
      linarith

end LayoutLabels

variable {V : Type*} {G : SimpleGraph V} {a b : V} {s : G.Walk a b}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable (ht : G.IsTree) {w : Sym2 V → ℝ}
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)
variable (ps : ∀ C : OffComponent s, ComponentPath s C)

omit [Fintype V] [DecidableRel G.Adj] in
theorem component_root_index (hs : s.IsPath) (C : OffComponent s) :
    ∃ n ≤ s.length, (ps C).root = s.getVert n ∧ componentCoordinate w ps C = arcPrefix w s n := by
  obtain ⟨n,he,hn⟩ := Walk.mem_support_iff_exists_getVert.mp (ps C).leaves.1
  refine ⟨n,hn,he.symm,?_⟩
  have h := prefix_takeUntil w hs hn
  have eq : (⟨(ps C).root,(ps C).leaves.1⟩ : {v // v ∈ s.support}) =
      ⟨s.getVert n,s.getVert_mem_support n⟩ := Subtype.ext he.symm
  exact (congrArg (fun v : {v // v ∈ s.support} => walkLength w (s.takeUntil v.val v.property)) eq).trans h

omit [Fintype V] [DecidableRel G.Adj] in
include hw in
theorem root_eq_iff_coord_eq (hs : s.IsPath) (C : OffComponent s) {j : ℕ} (hj : j ≤ s.length) :
    (ps C).root = s.getVert j ↔ componentCoordinate w ps C = arcPrefix w s j := by
  obtain ⟨n,hn,hr,hc⟩ := component_root_index ps hs C
  rw [hr,hc]
  exact ⟨fun h => congrArg (arcPrefix w s) (hs.getVert_injOn hn hj h), fun h =>
    congrArg s.getVert (prefix_inj hw s hn hj h)⟩
-- The interval before the first remaining attachment contains no root.
omit [Fintype V] [DecidableRel G.Adj] in
include hw in
theorem next_attachment (hs : s.IsPath)
    {i : ℕ} (_hi : i < s.length) {g : ℝ} (hg : 0 < g)
    {cs : List (OffComponent s)} (hoc : cs ≠ [])
    {xs : List Attachment}
    (L : LayoutLabels (OffComponent s) (componentLength w ps) xs)
    (hl : (LayoutLabels.cons g cs L).located (componentCoordinate w ps) (arcPrefix w s i))
    (hgs : ∀ e ∈ xs, 0 < e.1)
    (hrem : ∀ C, C ∈ (LayoutLabels.cons g cs L).components ↔ arcPrefix w s i < componentCoordinate w ps C)
    (hroot_lt : ∀ C, componentCoordinate w ps C < walkLength w s) :
    ∃ j, i < j ∧ j < s.length ∧ arcPrefix w s j = arcPrefix w s i + g ∧
      (∀ C, C ∈ cs ↔ (ps C).root = s.getVert j) ∧
      (∀ C, C ∈ L.components ↔ arcPrefix w s j < componentCoordinate w ps C) ∧
      (∀ n, i < n → n < j → ∀ C, (ps C).root ≠ s.getVert n) := by
  obtain ⟨c,hc⟩ : ∃ c, c ∈ cs := by
    cases cs with
    | nil => contradiction
    | cons c cs => exact ⟨c,by simp⟩
  obtain ⟨j,hj,hr,he⟩ := component_root_index ps hs c
  have hp : arcPrefix w s j = arcPrefix w s i+g := he.symm.trans (hl.1 c hc)
  have hij : i < j := by
    by_contra hn
    have he' := prefix_mono w hw s (show j ≤ i by omega)
    linarith
  have hj' : j < s.length := by
    by_contra hn
    have he' : j = s.length := by omega
    have hh := hroot_lt c
    rw [he,he',prefix_end] at hh
    exact (lt_irrefl _ hh)
  refine ⟨j,hij,hj',hp,?_,?_,?_⟩
  · intro C
    rw [root_eq_iff_coord_eq hw ps hs C hj]
    constructor
    · intro hc'
      exact (hl.1 C hc').trans hp.symm
    · intro hc'
      have hm := (hrem C).2 (by linarith)
      rcases List.mem_append.mp hm with hm | hm
      · exact hm
      · have hn := L.located_gt hl.2 hgs hm
        linarith
  · intro C
    constructor
    · intro hc'
      have hn := L.located_gt hl.2 hgs hc'
      linarith
    · intro hc'
      have hm := (hrem C).2 (by linarith)
      rcases List.mem_append.mp hm with hm | hm
      · have hn := hl.1 C hm
        linarith
      · exact hm
  · intro n hin hnj C hC
    have hcoord := (root_eq_iff_coord_eq hw ps hs C (by omega : n ≤ s.length)).mp hC
    have h1 := prefix_strict hw s hin (by omega : n ≤ s.length)
    have h2 := prefix_strict hw s hnj hj
    have hm := (hrem C).2 (by linarith)
    rcases List.mem_append.mp hm with hm | hm
    · have hn := hl.1 C hm
      linarith
    · have hn := L.located_gt hl.2 hgs hm
      linarith

end Pineda42339
