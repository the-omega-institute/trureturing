/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Finite
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Finite. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Order

noncomputable section
open Set
namespace Pineda42339
namespace LayoutLabels

variable {C : Type*} [Fintype C] {len coord : C → ℝ}

theorem finite_ordered_layout (D : ℝ) (hD : 0 < D)
    (hcoords : ∀ c : C, 0 < coord c ∧ coord c < D)
    (hfit : ∀ c : C, 0 < len c ∧ len c ≤ coord c ∧ len c ≤ D - coord c) :
    ∃ A : OrderedLayout len coord 0 D,
      A.labels.components.Nodup ∧ ∀ c : C, c ∈ A.labels.components := by
  classical
  let roots := (Finset.univ : Finset C).image coord
  let sites := roots.sort (· ≤ ·)
  let group (x : ℝ) := ((Finset.univ : Finset C).filter (fun c => coord c = x)).toList
  have hx (x : ℝ) : x ∈ sites ↔ ∃ c : C, coord c = x := by
    simp [sites, roots]
  have hg (x : ℝ) (c : C) : c ∈ group x ↔ coord c = x := by simp [group]
  have horder : sites.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hle := List.pairwise_iff_getElem.mp (roots.pairwise_sort (· ≤ ·)) i j hi hj hij
    exact lt_of_le_of_ne hle (fun he => (Nat.ne_of_lt hij)
      ((roots.sort_nodup (· ≤ ·)).getElem_inj_iff.mp he))
  obtain ⟨A,hA⟩ := layout_of_sorted_coords (len := len) (coord := coord) group sites 0 D hD horder
    (fun x hx' => by obtain ⟨c,rfl⟩ := (hx x).1 hx'; exact hcoords c)
    (fun x hx' => by obtain ⟨c,hc⟩ := (hx x).1 hx'; intro he; have hm := (hg x c).2 hc; simp [he] at hm)
    (fun x _ c hc => (hg x c).1 hc)
    (fun x _ c hc => by simpa only [(hg x c).1 hc] using hfit c)
  refine ⟨A, ?_, ?_⟩
  · rw [hA,List.nodup_flatMap]
    refine ⟨fun x _ => Finset.nodup_toList _, horder.imp (fun h => ?_)⟩
    rename_i x y
    intro c hc hc'
    exact (ne_of_lt h) (((hg x c).1 hc).symm.trans ((hg y c).1 hc'))
  · intro c
    rw [hA,List.mem_flatMap]
    exact ⟨coord c, (hx _).2 ⟨c,rfl⟩, (hg _ _).2 rfl⟩

end LayoutLabels
end Pineda42339
