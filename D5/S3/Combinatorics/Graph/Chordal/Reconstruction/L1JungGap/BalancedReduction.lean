/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/L1JungGap/BalancedReduction
   generality: G
   mirror-B: none(waiver:covered-by-l1-jung-exact-and-cube-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Balanced contact bounds also apply after removing one label outside every small shore. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.ShoreReduction
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.EqualCardinality

/-! # Applying the balanced cut estimate and reducing dimension by projection -/

namespace SimpleGraph.L1JungGap

open LpHullGap (CoordinateSpace coordinate_norm_rpow)
open scoped BigOperators

noncomputable section

private theorem l1_norm {d : ℕ} (x : CoordinateSpace 1 d) : ‖x‖ = ∑ k, |x k| := by
  simpa only [Real.rpow_one] using coordinate_norm_rpow (p := 1) (by norm_num) x

variable {d n h : ℕ} {R : ℝ}

theorem Contacts.radius_le_balanced (C : Contacts d n R)
    (hodd : Odd h) (hd : 0 < d) (hc : 1 + ((h : ℝ)^2 - 1) / d ≤ h)
    (hn : n = 2 * h) (hshore : ∀ k, (C.shore k true).card = h) :
    R ≤ (h : ℝ)^2 / ((h : ℝ)^2 + (1 + ((h : ℝ)^2 - 1) / d)) :=
  equal_cardinality_radius_bound hodd hd hc (by simpa using hn)
    C.site C.sign hshore C.active C.diameter

theorem Contacts.radius_le_balanced_after_erase (C : Contacts d n R)
    (hodd : Odd h) (hd : 0 < d) (hc : 1 + ((h : ℝ)^2 - 1) / d ≤ h)
    (hn : n = 2 * h + 1) (hshore : ∀ k, (C.shore k true).card = h)
    (i : Fin n) (hi : ∀ k, i ∉ C.shore k true) :
    R ≤ (h : ℝ)^2 / ((h : ℝ)^2 + (1 + ((h : ℝ)^2 - 1) / d)) := by
  classical
  let S := (Finset.univ : Finset (Fin n)).erase i
  have hcard : Fintype.card S = 2 * h := by
    rw [Fintype.card_coe]
    dsimp [S]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, hn]
    omega
  let b (j : S) := C.sign j.val
  have hbal (k : Fin d) : (Finset.univ.filter (fun j : S => b j k = true)).card = h := by
    let e : S ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    have he : (Finset.univ.filter (fun j : S => b j k = true)).map e = C.shore k true := by
      ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Contacts.shore]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hj
        have hne : j ≠ i := by
          rintro rfl
          exact hi k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        let a : S := ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
        exact ⟨a, hj, rfl⟩
    rw [← Finset.card_map e, he, hshore]
  exact equal_cardinality_radius_bound hodd hd hc hcard (fun j : S => C.site j.val) b
    hbal (fun i => C.active i.val) (fun i j => C.diameter i.val j.val)

/-- Every diameter-one cloud in nine coordinates has an ambient radius of at most `7/8`. -/
theorem finiteJungBound_nine : FiniteJungBound 9 (7 / 8) := by
  intro s hs hdiam
  obtain ⟨c, n, hn, hcard, ⟨C⟩⟩ := exists_contacts s hs hdiam
  refine ⟨c, (finiteRadius_le_iff s hs c _).mp ?_⟩
  by_contra! hlarge
  let R := finiteRadius s hs c
  have hSh : ∀ k b, 5 ≤ (C.shore k b).card := by
    intro k b
    refine C.shore_card_ge (h := 5) ?_ hn k b
    change (5 - 1 : ℝ) * (1 - R) < 1 / 2
    linarith
  have hn10 : n = 10 := by
    have h := C.shore_card_add 0
    have h1 := hSh 0 true
    have h2 := hSh 0 false
    omega
  have hbal (k : Fin 9) : (C.shore k true).card = 5 := by
    have h := C.shore_card_add k
    have h1 := hSh k true
    have h2 := hSh k false
    omega
  have hb := C.radius_le_balanced (h := 5) (by decide) (by decide) (by norm_num) hn10 hbal
  have hnum : R ≤ 75 / 86 := by norm_num at hb ⊢; exact hb
  linarith

/-- Restricting to the first coordinates preserves ambient Jung upper bounds. -/
theorem FiniteJungBound.of_le {d D : ℕ} {r : ℝ} (hd : d ≤ D) (hD : FiniteJungBound D r) :
    FiniteJungBound d r := by
  classical
  let j := Fin.castLEEmb hd
  let p (z : CoordinateSpace 1 D) : CoordinateSpace 1 d :=
    WithLp.toLp (ENNReal.ofReal (1 : ℝ)) fun k => z (j k)
  let e (z : CoordinateSpace 1 d) : CoordinateSpace 1 D :=
    WithLp.toLp (ENNReal.ofReal (1 : ℝ)) fun k => if hk : k.val < d then z ⟨k.val, hk⟩ else 0
  have hp (x y : CoordinateSpace 1 D) : ‖p x - p y‖ ≤ ‖x - y‖ := by
    let f (i : Fin D) := |x i - y i|
    rw [l1_norm, l1_norm]
    change (∑ k : Fin d, f (j k)) ≤ ∑ k : Fin D, f k
    rw [← Finset.sum_map (f := f)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  have he (x y : CoordinateSpace 1 d) : ‖e x - e y‖ = ‖x - y‖ := by
    let f (k : Fin D) := |e x k - e y k|
    rw [l1_norm, l1_norm]
    change (∑ k : Fin D, f k) = ∑ k : Fin d, |x k - y k|
    calc
      _ = ∑ k ∈ Finset.univ.map j, f k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        have hlt : ¬ k.val < d := fun h =>
          hk (Finset.mem_map.mpr ⟨⟨k.val,h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [f, e, hlt]
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro k _
        simp [f, e, j, k.isLt]
  have hleft (x : CoordinateSpace 1 d) : p (e x) = x := by
    ext k
    change (e x) (j k) = x k
    simp [e, j, k.isLt]
  intro s hs hdiam
  obtain ⟨c, hc⟩ := hD (s.image e) (hs.image e) (by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    rw [he]
    exact hdiam x hx y hy)
  refine ⟨p c, fun y hy => ?_⟩
  have h := (hp (e y) c).trans (hc (e y) (Finset.mem_image_of_mem e hy))
  rwa [hleft] at h

end
end SimpleGraph.L1JungGap
