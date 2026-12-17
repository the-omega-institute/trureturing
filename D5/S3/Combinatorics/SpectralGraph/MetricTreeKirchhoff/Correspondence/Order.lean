/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Order
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Order. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Layout

noncomputable section
open Set
namespace Pineda42339
namespace LayoutLabels
variable {C : Type*} {len coord : C → ℝ} {last : ℝ} {xs : List Attachment}

theorem exists_tag (A : LayoutLabels C len xs) (hg : ∀ e ∈ xs, 0 ≤ e.1)
    (c : C) (hc : c ∈ A.components) (t : ℝ) (ht : t ∈ Icc 0 (len c)) :
    ∃ p : ModePoint last xs, A.tag p = some c ∧ p.depth = t := by
  induction A with
  | nil => simp [components] at hc
  | @cons g cs xs tail ih =>
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hc
      let j : Fin (cs.map len).length := ⟨i, by simpa using hi⟩
      have hlen : (cs.map len)[j] = len c := by
        simp [j, List.getElem_map, he]
      refine ⟨ModePoint.pendant (rest := xs) (hg (g,cs.map len) (by simp)) j t (hlen.symm ▸ ht), ?_, rfl⟩
      exact congrArg some he
    · obtain ⟨p, hp, hdepth⟩ := ih (fun e he => hg e (by simp [he])) hc
      exact ⟨.later p, hp, hdepth⟩

theorem exists_cut (_hlast : 0 ≤ last) (hg : ∀ e ∈ xs, 0 ≤ e.1)
    (x : ℝ) (hx : x ∈ Icc 0 (totalLength last xs)) :
    ∃ p : SpineCut last xs, p.coordinate = x := by
  induction xs generalizing x with
  | nil => exact ⟨.final x hx, rfl⟩
  | cons e xs ih =>
    rcases e with ⟨g, ls⟩
    by_cases h : x ≤ g
    · exact ⟨.here x ⟨hx.1,h⟩,rfl⟩
    · have h' : x - g ∈ Icc 0 (totalLength last xs) := by
        constructor
        · linarith
        · have he := hx.2
          change x ≤ g + totalLength last xs at he
          linarith
      obtain ⟨p, hp⟩ := ih (fun e he => hg e (by simp [he])) (x-g) h'
      exact ⟨.next p, by change g + p.coordinate = x; rw [hp]; ring⟩

theorem position_bounds (hlast : 0 ≤ last) (hg : ∀ e ∈ xs, 0 ≤ e.1)
    (p : ModePoint last xs) : p.position ∈ Icc 0 (totalLength last xs) := by
  refine ⟨p.cut.coordinate_nonneg ⟨hlast,hg⟩, ?_⟩
  have he := totalLength_nonneg _ _ (p.cut.split_gaps ⟨hlast,hg⟩).2
  change 0 ≤ p.cut.right.length at he
  rw [p.cut.right_length] at he
  change p.cut.coordinate ≤ _
  linarith

/-- Data supplied by strictly ordered, occupied attachment coordinates. -/
structure OrderedLayout (len coord : C → ℝ) (start D : ℝ) where
  last : ℝ
  xs : List Attachment
  labels : LayoutLabels C len xs
  located : labels.located coord start
  last_pos : 0 < last
  gaps_pos : ∀ e ∈ xs, 0 < e.1
  occupied : ∀ e ∈ xs, e.2 ≠ []
  fits : FitsAlong D start xs
  total : totalLength last xs = D - start

/-- The real gaps are differences of consecutive coordinates, ending at D. -/
theorem layout_of_sorted_coords (group : ℝ → List C)
    (sites : List ℝ) (start D : ℝ) (hSD : start < D)
    (horder : sites.Pairwise (· < ·))
    (hbetween : ∀ x ∈ sites, start < x ∧ x < D)
    (hgroup : ∀ x ∈ sites, group x ≠ [])
    (hcoords : ∀ x ∈ sites, ∀ c ∈ group x, coord c = x)
    (hfit : ∀ x ∈ sites, ∀ c ∈ group x, 0 < len c ∧ len c ≤ x ∧ len c ≤ D-x) :
    ∃ A : OrderedLayout len coord start D, A.labels.components = sites.flatMap group := by
  induction sites generalizing start with
  | nil =>
    exact ⟨⟨D-start, [], .nil, trivial, sub_pos.mpr hSD,
      by simp, by simp, trivial, rfl⟩, rfl⟩
  | cons x sites ih =>
    have hx := hbetween x (by simp)
    obtain ⟨A,hA⟩ := ih x hx.2 (List.pairwise_cons.mp horder).2
      (fun y hy => ⟨(List.pairwise_cons.mp horder).1 y hy, (hbetween y (by simp [hy])).2⟩)
      (fun y hy => hgroup y (by simp [hy]))
      (fun y hy => hcoords y (by simp [hy]))
      (fun y hy => hfit y (by simp [hy]))
    have hgap : start + (x-start) = x := by ring
    refine ⟨⟨A.last, (x-start,(group x).map len) :: A.xs, .cons _ _ A.labels,
      ?_, A.last_pos, ?_, ?_, ?_, ?_⟩, ?_⟩
    · change (∀ c ∈ group x, coord c = start + (x-start)) ∧
        A.labels.located coord (start + (x-start))
      rw [hgap]
      exact ⟨hcoords x (by simp), A.located⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact sub_pos.mpr hx.1
      · exact A.gaps_pos e he
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · simpa using hgroup x (by simp)
      · exact A.occupied e he
    · change (∀ l ∈ (group x).map len, 0 < l ∧ l ≤ start+(x-start) ∧
          l ≤ D-(start+(x-start))) ∧ FitsAlong D (start+(x-start)) A.xs
      rw [hgap]
      refine ⟨?_, A.fits⟩
      intro l hl
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hl
      exact hfit x (by simp) c hc
    · change (x-start) + totalLength A.last A.xs = D-start
      rw [A.total]
      ring
    · change group x ++ A.labels.components = group x ++ sites.flatMap group
      rw [hA]

end LayoutLabels
end Pineda42339
