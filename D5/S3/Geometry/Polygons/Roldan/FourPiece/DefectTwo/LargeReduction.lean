/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/LargeReduction
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Reduction of the two-chord complement to horizontal isolation. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CutRanges

/-! Reduction of the two-chord complement to horizontal isolation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces (Axis)
open D5.S3.Geometry.Polygons.Roldan.Classification (center_interior interior_of_side)
open D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry image_eq_of_mem)
open Set

open private complement_region from D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.YExclusion

private theorem cut_lower_limit {n k h : ℤ} {p : Pieces4} {j : Fin 4}
    (hp : Partitions n p) (a : Axis)
    (hpiece : piece p j ⊆ (capComplement n k).region ∩ a.lower h) :
    -n < h := by
  obtain ⟨c,hc⟩ := hp.nonempty j
  have hi := center_interior hc
  have hz := (hpiece (interior_subset hi)).1
  have hcoord : (-(n : ℝ)) ≤ a.coord c.center := by
    cases a
    · simpa [capComplement,hex,Axis.coord] using hz.1.1
    · simpa [capComplement,hex,Axis.coord] using hz.2.1.1
    · simpa [capComplement,hex,Axis.coord] using hz.2.2.1
  have hcut := interior_of_side (b := false) (hpiece.trans Set.inter_subset_right) hi
  exact_mod_cast hcoord.trans_lt (show a.coord c.center < (h : ℝ) from hcut)

private theorem cut_upper_limit {n k h : ℤ} {p : Pieces4} {j : Fin 4}
    (hp : Partitions n p) (a : Axis)
    (hpiece : piece p j ⊆ (capComplement n k).region ∩ a.upper h) :
    h < (if a = .y then k else n) := by
  obtain ⟨c,hc⟩ := hp.nonempty j
  have hi := center_interior hc
  have hz := (hpiece (interior_subset hi)).1
  have hcoord : a.coord c.center ≤ ((if a = .y then k else n : ℤ) : ℝ) := by
    cases a
    · exact hz.1.2
    · exact hz.2.1.2
    · exact hz.2.2.2
  have hcut := interior_of_side (b := true) (hpiece.trans Set.inter_subset_right) hi
  exact_mod_cast (show (h : ℝ) < a.coord c.center from hcut).trans_le hcoord

private theorem pell_first_x {n k t h : ℤ} {p : Pieces4} {i : Fin 4}
    (hn : 1425 ≤ n) (hk : 0 < k) (hkn : k < n)
    (hp : Partitions n p) (hd : defect p = 2)
    (hcap : piece p i = (top n (n-k)).region)
    (σ : Equiv.Perm (Fin 3)) (b : Axis) (u : Bool)
    (h₀ : piece p (i.succAbove (σ 0)) = (capComplement n k).region ∩
      (if u then Axis.upper else Axis.lower) .x t)
    (h₁ : piece p (i.succAbove (σ 1)) = (capComplement n k).region ∩
      (if u then Axis.lower else Axis.upper) .x t ∩ b.lower h)
    (h₂ : piece p (i.succAbove (σ 2)) = (capComplement n k).region ∩
      (if u then Axis.lower else Axis.upper) .x t ∩ b.upper h) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1 := by
  cases u
  · simp only [Bool.false_eq_true, ↓reduceIte] at h₀ h₁ h₂
    have hlo := cut_lower_limit (j := i.succAbove (σ 0)) hp .x (by rw [h₀])
    have hhi := cut_upper_limit (j := i.succAbove (σ 2)) hp .x (by rw [h₂]; exact Set.inter_subset_left)
    have hu : t < n := hhi
    cases b
    · obtain ⟨c,hc⟩ := hp.nonempty (i.succAbove (σ 1))
      have hc' := center_interior hc
      have hci : c.center ∈ piece p (i.succAbove (σ 1)) := interior_subset hc'
      rw [h₁] at hci
      have hi : (t : ℝ) ≤ c.center.1 := hci.1.2
      have hh := interior_of_side (a := .x) (k := h) (b := false)
        (S := piece p (i.succAbove (σ 1))) (by rw [h₁]; exact Set.inter_subset_right) hc'
      have ht : t ≤ h := by
        have ht' : (t : ℝ) ≤ h := hi.trans (show c.center.1 < (h : ℝ) from hh).le
        exact_mod_cast ht'
      have e : piece p (i.succAbove (σ 2)) = (capComplement n k).region ∩ Axis.upper .x h := by
        rw [h₂]
        ext z
        refine ⟨fun hz => ⟨hz.1.1,hz.2⟩,fun hz => ⟨⟨hz.1,?_⟩,hz.2⟩⟩
        exact (show (t : ℝ) ≤ h by exact_mod_cast ht).trans hz.2
      exact hp.pell_of_right_isolating_cut (by omega) hk hkn (by omega) (by omega) hd hcap e
    · have hh := cut_upper_limit (j := i.succAbove (σ 2)) hp .y (by rw [h₂]; exact fun _ hz => ⟨hz.1.1,hz.2⟩)
      have hh' : h < k := hh
      exact hp.pell_of_left_isolating_twoCuts hn hk hkn ⟨hlo.le,hu.le⟩ hd hcap σ
        h₀ (Or.inl ⟨hh'.le,h₁⟩)
    · have hh := cut_upper_limit (j := i.succAbove (σ 2)) hp .sum (by rw [h₂]; exact fun _ hz => ⟨hz.1.1,hz.2⟩)
      have hh' : h < n := hh
      exact hp.pell_of_left_isolating_twoCuts hn hk hkn ⟨hlo.le,hu.le⟩ hd hcap σ
        h₀ (Or.inr ⟨hh'.le,h₁⟩)
  · simp only [↓reduceIte] at h₀ h₁
    have hlo := cut_lower_limit (j := i.succAbove (σ 1)) hp .x (by rw [h₁]; exact Set.inter_subset_left)
    exact hp.pell_of_right_isolating_cut (by omega) hk hkn (by omega) hlo.le hd hcap h₀

/-- The horizontal direction must isolate one of the three remaining pieces
in any non-Pell partition at side at least 1425 whose complement's first
cut has already been oriented to the x or y axis. -/
theorem Partitions.pell_or_horizontal_first {n k : ℤ} {p : Pieces4} {i : Fin 4}
    (hn : 1425 ≤ n) (hk : 0 < k) (hkn : k < n)
    (hp : Partitions n p) (hd : defect p = 2)
    (hcap : piece p i = (top n (n-k)).region)
    (σ : Equiv.Perm (Fin 3)) (a b : Axis) (t h : ℤ) (u : Bool) (ha : a ≠ .sum)
    (h₀ : piece p (i.succAbove (σ 0)) = (capComplement n k).region ∩
      (if u then Axis.upper else Axis.lower) a t)
    (h₁ : piece p (i.succAbove (σ 1)) = (capComplement n k).region ∩
      (if u then Axis.lower else Axis.upper) a t ∩ b.lower h)
    (h₂ : piece p (i.succAbove (σ 2)) = (capComplement n k).region ∩
      (if u then Axis.lower else Axis.upper) a t ∩ b.upper h) :
    (∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1) ∨ a = .y := by
  cases a
  · exact Or.inl (pell_first_x hn hk hkn hp hd hcap σ b u h₀ h₁ h₂)
  · exact Or.inr rfl
  · exact (ha rfl).elim

end D5.S3.Geometry.Polygons.Roldan.FourPiece
