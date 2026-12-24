/- GID: D5/S3/Topology/Measures/AdjointCantorvalDistance/Cutoff
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/AdjointCantorvalDistance/Cutoff
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Right-isolated cutoff recovery and exact low-ratio Hausdorff continuity. -/

module
public import D5.S3.Topology.Measures.AdjointCantorvalDistance.Continuity
import all D5.S3.Topology.Measures.AdjointCantorvalDistance.Continuity
import all D5.S3.Topology.Measures.AdjointCantorvalDistance.Endpoints
import all D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Metric TopologicalSpace Filter

namespace D5.S3.Topology.Measures.AdjointCantorvalDistance.Cutoff
open AdjointCantorvalDistance Continuity Endpoints

private theorem affine_interior {K : Set ℝ} {a b x : ℝ} (ha : a ≠ 0)
    (h : MapsTo (fun t => b + a * t) K K) (hx : x ∈ interior K) :
    b + a * x ∈ interior K := by
  let e := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addLeft b)
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (e.isOpenMap.image_mem_nhds (mem_interior_iff_mem_nhds.mp hx)) ?_
  exact image_subset_iff.mpr h

private theorem recover_right_edge {q : ℝ} (hq : 0 < q) (hq' : q ≤ 69 / 250) (j : ℕ) :
    q / (1 + q) - 2 * q ^ (2 * j + 3) ∈ interior (missingSums q) := by
  have hthird : q ≤ 1 / 3 := hq'.trans (by norm_num)
  have hk := (Intersection.compact_missing_sums q hq hthird).2.2.1
  let r := q ^ 2
  let L := q / (1 + q)
  let b := q - q ^ 2
  have hL : b + r * L = L := by
    dsimp [b, r, L]
    field_simp [show 1 + q ≠ 0 by positivity]
    ring
  have hL' : 0 < L := by dsimp [L]; positivity
  have hLq : L < q := by
    dsimp [L]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [sq_pos_of_pos hq]
  have hp : q ≤ (7 / 25 : ℝ) := hq'.trans (by norm_num)
  have hproduct : 2 * q * (1 + q) ^ 2 < 1 := calc
    _ ≤ 2 * (7 / 25 : ℝ) * (1 + 7 / 25) ^ 2 := by gcongr
    _ < 1 := by norm_num
  have hlow : 2 * q ^ 2 < L - 2 * q ^ 3 := by
    have hm := mul_lt_mul_of_pos_left hproduct hq
    have hh : (2 * q ^ 2 + 2 * q ^ 3) * (1 + q) < q := by linarith only [hm]
    have he := (lt_div_iff₀ (show 0 < 1 + q by positivity)).mpr hh
    linarith only [show 2 * q ^ 2 + 2 * q ^ 3 < L from he]
  have hhigh : L - 2 * q ^ 3 < b := by
    have hm := mul_lt_mul_of_pos_left hLq (sq_pos_of_pos hq)
    dsimp [r] at hL hm
    linarith only [hL, hm, pow_pos hq 3]
  induction j with
  | zero =>
    apply interior_maximal (t := Ioo (2 * q ^ 2) b) _ isOpen_Ioo ⟨hlow, hhigh⟩
    intro x hx
    exact hk.symm ▸ Or.inl (Or.inr ⟨hx.1.le, hx.2.le⟩)
  | succ j ih =>
    have hmap : MapsTo (fun x => b + r * x) (missingSums q) (missingSums q) :=
      fun x hx => hk.symm ▸ Or.inr ⟨x, hx, rfl⟩
    have hh := affine_interior (sq_pos_of_pos hq).ne' hmap ih
    have hpow : q ^ (2 * (j + 1) + 3) = q ^ 2 * q ^ (2 * j + 3) := by
      rw [← pow_add]
      congr 1
      omega
    change L - 2 * q ^ (2 * (j + 1) + 3) ∈ interior (missingSums q)
    convert hh using 1
    rw [hpow]
    dsimp [r] at hL
    change _ = b + q ^ 2 * (L - 2 * q ^ (2 * j + 3))
    linarith only [hL]

private structure GapWithInterior (q y : ℝ) : Prop where
  witnesses : ∃ l u : ℝ, ∃ m : ℕ, l < y ∧ y < u ∧ l ∈ missingSums q ∧ u ∈ missingSums q ∧
    Ioo l u ⊆ (missingSums q)ᶜ ∧ 3 ≤ m ∧
    ∀ j : ℕ, l - 2 * q ^ (m + 2 * j) ∈ interior (missingSums q) ∧
      u + 2 * q ^ (m + 2 * j) ∈ interior (missingSums q)

private theorem map_gap {q y a b : ℝ} (hq : 0 < q)
    (ha : a = q ^ 2 ∨ a = -(q ^ 2))
    (hmap : MapsTo (fun t => b + a * t) (missingSums q) (missingSums q))
    (hinv : ∀ t ∈ Ioo (0 : ℝ) (q / (1 + q)), b + a * t ∈ missingSums q → t ∈ missingSums q)
    (hbound : ∀ t ∈ missingSums q, t ≤ q / (1 + q))
    (h : GapWithInterior q y) : GapWithInterior q (b + a * y) := by
  obtain ⟨l, u, m, hly, hyu, hl, hu, hgap, hm, hs⟩ := h.witnesses
  have he (j : ℕ) : q ^ (m + 2 + 2 * j) = q ^ 2 * q ^ (m + 2 * j) := by
    rw [← pow_add]
    congr 1
    omega
  have hne : a ≠ 0 := ha.elim (fun h => h ▸ (sq_pos_of_pos hq).ne')
    (fun h => h ▸ neg_ne_zero.mpr (sq_pos_of_pos hq).ne')
  have hpre (x : ℝ) : ∃ t : ℝ, b + a * t = x :=
    ⟨(x - b) / a, by field_simp [hne]; ring⟩
  rcases ha with rfl | rfl
  · refine ⟨⟨b + q ^ 2 * l, b + q ^ 2 * u, m + 2, ?_, ?_, hmap hl, hmap hu, ?_,
      by omega, ?_⟩⟩
    · linarith [mul_lt_mul_of_pos_left hly (sq_pos_of_pos hq)]
    · linarith [mul_lt_mul_of_pos_left hyu (sq_pos_of_pos hq)]
    · intro x hx hxK
      obtain ⟨t, rfl⟩ := hpre x
      have ht : t ∈ Ioo l u := by
        exact ⟨lt_of_mul_lt_mul_left (by linarith [hx.1]) (sq_nonneg q),
          lt_of_mul_lt_mul_left (by linarith [hx.2]) (sq_nonneg q)⟩
      exact hgap ht (hinv t ⟨hl.1.1.trans_lt ht.1, ht.2.trans_le (hbound u hu)⟩ hxK)
    · intro j
      obtain ⟨hl', hu'⟩ := hs j
      constructor
      · convert affine_interior hne hmap hl' using 1
        rw [he]
        ring
      · convert affine_interior hne hmap hu' using 1
        rw [he]
        ring
  · refine ⟨⟨b + -(q ^ 2) * u, b + -(q ^ 2) * l, m + 2, ?_, ?_, hmap hu, hmap hl, ?_,
      by omega, ?_⟩⟩
    · linarith [mul_lt_mul_of_pos_left hyu (sq_pos_of_pos hq)]
    · linarith [mul_lt_mul_of_pos_left hly (sq_pos_of_pos hq)]
    · intro x hx hxK
      obtain ⟨t, rfl⟩ := hpre x
      have ht : t ∈ Ioo l u := by
        exact ⟨lt_of_mul_lt_mul_left (by linarith [hx.2]) (sq_nonneg q),
          lt_of_mul_lt_mul_left (by linarith [hx.1]) (sq_nonneg q)⟩
      exact hgap ht (hinv t ⟨hl.1.1.trans_lt ht.1, ht.2.trans_le (hbound u hu)⟩ hxK)
    · intro j
      obtain ⟨hl', hu'⟩ := hs j
      constructor
      · convert affine_interior hne hmap hu' using 1
        rw [he]
        ring
      · convert affine_interior hne hmap hl' using 1
        rw [he]
        ring

private theorem edge_mem {q : ℝ} (hq : 0 < q) (hq' : q ≤ 69 / 250) :
    q / (1 + q) ∈ missingSums q := by
  have ht : Tendsto (fun j : ℕ => q / (1 + q) - 2 * q ^ (2 * j + 3)) atTop
      (nhds (q / (1 + q))) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q)
      (show q ^ 2 < 1 by nlinarith [Intersection.three_sq_le hq (hq'.trans (by norm_num))])
    simpa [pow_add, pow_mul] using
      tendsto_const_nhds.sub ((h.mul_const (q ^ 3)).const_mul (2 : ℝ))
  refine (Intersection.compact_missing_sums q hq (hq'.trans (by norm_num))).1.isClosed.mem_of_tendsto
    ht (Eventually.of_forall fun j => interior_subset (recover_right_edge hq hq' j))

private theorem gap_cover {q y : ℝ} (hq : 0 < q) (hq' : q ≤ 69 / 250)
    (hy : y ∈ Icc (0 : ℝ) (q / (1 + q))) (hyK : y ∉ missingSums q) :
    GapWithInterior q y := by
  let L := q / (1 + q)
  let r := q ^ 2
  let b := q - q ^ 2
  have hthird : q ≤ 1 / 3 := hq'.trans (by norm_num)
  have hk := (Intersection.compact_missing_sums q hq hthird).2.2.1
  have hzero := Intersection.missing_zero_third hq hthird
  have hm := edge_mem hq hq'
  have hr : 0 < r := sq_pos_of_pos hq
  have hr₁ : r < 1 := by dsimp [r]; nlinarith [Intersection.three_sq_le hq hthird]
  have hL : b + r * L = L := by
    dsimp [L, r, b]
    field_simp [show 1 + q ≠ 0 by positivity]
    ring
  have hL₁ : L < 1 := by dsimp [L]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have hsep : 2 * r < b := by
    have h := mul_pos hq (show 0 < 1 - 3 * q by linarith)
    dsimp [r, b]
    nlinarith
  have hbnd (t : ℝ) (ht : t ∈ missingSums q) : t ≤ L := missing_le hq hthird ht
  let f₀ := fun x : ℝ => (0 : ℝ) + r * x
  let f₁ := fun x : ℝ => 2 * r + (-r) * x
  let f₂ := fun x : ℝ => b + r * x
  have hm₀ : MapsTo f₀ (missingSums q) (missingSums q) := by
    intro x hx
    exact hk.symm ▸ Or.inl (Or.inl (Or.inl ⟨x, hx, by simp [f₀, r]⟩))
  have hm₁ : MapsTo f₁ (missingSums q) (missingSums q) := by
    intro x hx
    exact hk.symm ▸ Or.inl (Or.inl (Or.inr ⟨x, hx, by simp [f₁, r, sub_eq_add_neg]⟩))
  have hm₂ : MapsTo f₂ (missingSums q) (missingSums q) := by
    intro x hx
    exact hk.symm ▸ Or.inr ⟨x, hx, rfl⟩
  have parts {x : ℝ} (hx : x ∈ missingSums q) :
      (∃ s ∈ missingSums q, f₀ s = x) ∨ (∃ s ∈ missingSums q, f₁ s = x) ∨
        x ∈ Icc (2 * r) b ∨ ∃ s ∈ missingSums q, f₂ s = x := by
    conv at hx => rw [hk]
    rcases hx with ((⟨s, hs, he⟩ | ⟨s, hs, he⟩) | h) | ⟨s, hs, he⟩
    · exact Or.inl ⟨s, hs, by simpa [f₀] using he⟩
    · exact Or.inr (Or.inl ⟨s, hs, by simpa [f₁, sub_eq_add_neg] using he⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨s, hs, he⟩))
  have f₀upper {s : ℝ} (hs : s ∈ missingSums q) : f₀ s ≤ r * L := by
    simpa [f₀] using mul_le_mul_of_nonneg_left (hbnd s hs) hr.le
  have f₁range {s : ℝ} (hs : s ∈ missingSums q) : f₁ s ∈ Icc (2 * r - r * L) (2 * r) := by
    dsimp only [f₁]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (hbnd s hs) hr.le],
      by linarith [mul_nonneg hr.le hs.1.1]⟩
  have f₂lower {s : ℝ} (hs : s ∈ missingSums q) : b ≤ f₂ s := by
    dsimp only [f₂]
    linarith [mul_nonneg hr.le hs.1.1]
  have hgapwidth : r * L < 2 * r - r * L := by
    nlinarith [mul_pos hr (sub_pos.mpr hL₁)]
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have gap_open : Ioo (r * L) (2 * r - r * L) ⊆ (missingSums q)ᶜ := by
    intro x hx hxK
    rcases parts hxK with ⟨s, hs, he⟩ | ⟨s, hs, he⟩ | hI | ⟨s, hs, he⟩
    · linarith [f₀upper hs, hx.1]
    · linarith [(f₁range hs).1, hx.2]
    · linarith [hI.1, hx.2, mul_nonneg hr.le hL0]
    · linarith [f₂lower hs, hx.2, mul_nonneg hr.le hL0]
  have inv₀ (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) L) (h : f₀ x ∈ missingSums q) :
      x ∈ missingSums q := by
    have hlt : f₀ x < r * L := by
      simpa [f₀] using mul_lt_mul_of_pos_left hx.2 hr
    rcases parts h with ⟨s, hs, he⟩ | ⟨s, hs, he⟩ | hI | ⟨s, hs, he⟩
    · have hx' : x = s := mul_left_cancel₀ hr.ne' (by simpa [f₀] using he.symm)
      exact hx' ▸ hs
    · exfalso
      linarith [(f₁range hs).1, he, hlt]
    · exfalso
      linarith [hI.1]
    · exfalso
      linarith [f₂lower hs]
  have inv₁ (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) L) (h : f₁ x ∈ missingSums q) :
      x ∈ missingSums q := by
    have hlt : f₁ x < 2 * r := by dsimp [f₁]; linarith [mul_pos hr hx.1]
    have hgt : 2 * r - r * L < f₁ x := by
      dsimp [f₁]
      linarith [mul_lt_mul_of_pos_left hx.2 hr]
    rcases parts h with ⟨s, hs, he⟩ | ⟨s, hs, he⟩ | hI | ⟨s, hs, he⟩
    · exfalso
      linarith [f₀upper hs]
    · have hx' : x = s := mul_left_cancel₀ hr.ne' (by dsimp [f₁] at he; linarith)
      exact hx' ▸ hs
    · exact (not_lt_of_ge hI.1 hlt).elim
    · exfalso
      linarith [f₂lower hs]
  have inv₂ (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) L) (h : f₂ x ∈ missingSums q) :
      x ∈ missingSums q := by
    have hgt : b < f₂ x := by dsimp [f₂]; linarith [mul_pos hr hx.1]
    rcases parts h with ⟨s, hs, he⟩ | ⟨s, hs, he⟩ | hI | ⟨s, hs, he⟩
    · exfalso
      linarith [f₀upper hs]
    · exfalso
      linarith [(f₁range hs).2]
    · exact (not_lt_of_ge hI.2 hgt).elim
    · have hx' : x = s := mul_left_cancel₀ hr.ne' (by dsimp [f₂] at he; linarith)
      exact hx' ▸ hs
  have basic {z : ℝ} (hz : z ∈ Ioo (r * L) (2 * r - r * L)) : GapWithInterior q z := by
    refine ⟨⟨r * L, 2 * r - r * L, 5, hz.1, hz.2,
      by simpa [f₀] using hm₀ hm, by simpa [f₁, sub_eq_add_neg] using hm₁ hm,
      gap_open, by omega, ?_⟩⟩
    intro j
    have h := recover_right_edge hq hq' j
    have he : q ^ (5 + 2 * j) = r * q ^ (2 * j + 3) := by
      dsimp [r]
      rw [← pow_add]
      congr 1
      omega
    constructor
    · convert affine_interior hr.ne' hm₀ h using 1
      rw [he]
      dsimp [f₀, L]
      ring
    · convert affine_interior (neg_ne_zero.mpr hr.ne') hm₁ h using 1
      rw [he]
      dsimp [f₁, L]
      ring
  obtain ⟨ε, hε, hyε⟩ := Metric.mem_nhds_iff.mp
    ((Intersection.compact_missing_sums q hq hthird).1.isClosed.isOpen_compl.mem_nhds hyK)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr₁
  have main : ∀ (n : ℕ) (z : ℝ), z ∈ Icc (0 : ℝ) L →
      (∀ x ∈ missingSums q, r ^ n ≤ |z - x|) → GapWithInterior q z := by
    intro n z hz hfar
    induction n generalizing z with
    | zero =>
      have hh := hfar 0 hzero
      rw [pow_zero, sub_zero, abs_of_nonneg hz.1] at hh
      exact (not_le_of_gt hL₁ (hh.trans hz.2)).elim
    | succ n ih =>
      have hzK : z ∉ missingSums q := by
        intro h
        have := hfar z h
        have hh : r ^ (n + 1) ≤ 0 := by simpa using this
        exact (not_le_of_gt (pow_pos hr (n + 1))) hh
      have descend {a c t : ℝ} (ha : a = r ∨ a = -r)
          (hm' : MapsTo (fun x => c + a * x) (missingSums q) (missingSums q))
          (hi' : ∀ x ∈ Ioo (0 : ℝ) L, c + a * x ∈ missingSums q → x ∈ missingSums q)
          (ht : t ∈ Icc (0 : ℝ) L) (he : c + a * t = z) : GapWithInterior q z := by
        rw [← he]
        apply map_gap hq ha hm' hi' hbnd
        apply ih t ht
        intro x hx
        have h := hfar (c + a * x) (hm' hx)
        rw [← he, affine_dist, pow_succ'] at h
        have ha' : |a| = r := by
          rcases ha with rfl | rfl <;> simp [abs_of_pos hr]
        rw [ha'] at h
        exact le_of_mul_le_mul_left h hr
      by_cases hz₀ : z ≤ r * L
      · apply descend (a := r) (c := 0) (t := z / r) (Or.inl rfl) hm₀ inv₀
        · exact ⟨div_nonneg hz.1 hr.le, (div_le_iff₀ hr).mpr (by linarith)⟩
        · dsimp [r]
          field_simp [hq.ne']
          ring
      by_cases hzg : z < 2 * r - r * L
      · exact basic ⟨lt_of_not_ge hz₀, hzg⟩
      by_cases hz₁ : z ≤ 2 * r
      · apply descend (a := -r) (c := 2 * r) (t := (2 * r - z) / r) (Or.inr rfl) hm₁ inv₁
        · exact ⟨div_nonneg (sub_nonneg.mpr hz₁) hr.le,
            (div_le_iff₀ hr).mpr (by linarith)⟩
        · dsimp [r]
          field_simp [hq.ne']
          ring
      by_cases hz₂ : z ≤ b
      · exact (hzK (hk.symm ▸ Or.inl (Or.inr ⟨le_of_lt (lt_of_not_ge hz₁), hz₂⟩))).elim
      · apply descend (a := r) (c := b) (t := (z - b) / r) (Or.inl rfl) hm₂ inv₂
        · exact ⟨div_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hz₂))) hr.le,
            (div_le_iff₀ hr).mpr (by linarith [hz.2])⟩
        · dsimp [r]
          field_simp [hq.ne']
          ring
  apply main N y hy
  intro x hx
  by_contra! h
  have hm' : x ∈ ball y ε := by
    rw [mem_ball, Real.dist_eq, abs_sub_comm]
    exact h.trans hN
  exact (hyε hm') hx

private theorem right_isolated_tracks {q x : ℝ} (hq : 0 < q) (hq' : q ≤ 69 / 250)
    (hx : x ∈ missingSums q) (hi : x ∉ closure (missingSums q ∩ Ioi x)) :
    ∃ m : ℕ, 3 ≤ m ∧ ∀ j : ℕ, x - 2 * q ^ (m + 2 * j) ∈ interior (missingSums q) := by
  have hL := missing_le hq (hq'.trans (by norm_num)) hx
  rcases eq_or_lt_of_le hL with he | hlt
  · subst x
    exact ⟨3, le_rfl, fun j => by simpa only [Nat.add_comm 3] using recover_right_edge hq hq' j⟩
  · have hn := isClosed_closure.isOpen_compl.mem_nhds (show x ∈
        (closure (missingSums q ∩ Ioi x))ᶜ from hi)
    obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hn
    let y := x + min (δ / 2) ((q / (1 + q) - x) / 2)
    have hxy : x < y := lt_add_of_pos_right _ (lt_min (half_pos hδ) (half_pos (sub_pos.mpr hlt)))
    have hyL : y ≤ q / (1 + q) := by
      have hh : y - x ≤ (q / (1 + q) - x) / 2 := by
        dsimp [y]
        rw [add_sub_cancel_left]
        exact min_le_right _ _
      linarith
    have hball : Ioc x y ⊆ ball x δ := by
      intro z hz
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
      have hh : y - x ≤ δ / 2 := by
        dsimp [y]
        rw [add_sub_cancel_left]
        exact min_le_left _ _
      linarith [hz.2]
    have hgap : Ioc x y ⊆ (missingSums q)ᶜ := by
      intro z hz hzK
      exact hd (hball hz) (subset_closure ⟨hzK, hz.1⟩)
    have hyK : y ∉ missingSums q := hgap ⟨hxy, le_rfl⟩
    obtain ⟨l, u, m, hly, hyu, hl, hu, hmissing, hm, hs⟩ :=
      (gap_cover hq hq' ⟨hx.1.1.trans hxy.le, hyL⟩ hyK).witnesses
    have he : x = l := by
      rcases lt_trichotomy x l with h | h | h
      · exact (hgap ⟨h, hly.le⟩ hl).elim
      · exact h
      · exact (hmissing ⟨h, hxy.trans hyu⟩ hx).elim
    exact ⟨m, hm, fun j => he.symm ▸ (hs j).1⟩

/-- A present upper cutoff is approximated by the full centers at every sufficiently close
ratio, including when the upper slice has no survivors near the cutoff. -/
public theorem upper_cutoff_recovered (q : Ioo (0 : ℝ) (1 / 2))
    (hq : (q : ℝ) ≤ 69 / 250) (ha : 4 - 1 / (q : ℝ) ∈ missingSums q) :
    ∀ ε > 0, ∀ᶠ p : Ioo (0 : ℝ) (1 / 2) in nhds q,
      ∃ d ∈ (normalizedCenter p : Set ℝ), |d - (q : ℝ)| < ε := by
  have hthird : (q : ℝ) < 1 / 3 := hq.trans_lt (by norm_num)
  by_cases h : 4 - 1 / (q : ℝ) ∈ closure (missingSums q ∩ Ioi (4 - 1 / (q : ℝ)))
  · exact upper_cutoff_recovered_of_accumulation q hthird h
  · obtain ⟨m, hm, hs⟩ := right_isolated_tracks q.2.1 hq ha h
    intro ε hε
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (q : ℝ) < 1 by linarith [q.2.2])
    let n : ℕ := m + 2 * j - 1
    have hn : n + 1 = m + 2 * j := by dsimp [n]; omega
    have hpow : (q : ℝ) ^ (n + 2) < ε / 2 :=
      (pow_le_pow_of_le_one q.2.1.le (by linarith [q.2.2])
        (show j ≤ n + 2 by dsimp [n]; omega)).trans_lt hj
    have hin : candidateCoordinate q n ∈ interior (missingSums q) := by
      unfold candidateCoordinate
      rw [hn]
      exact hs j
    have hc : Continuous (fun p : Ioo (0 : ℝ) (1 / 2) => (p : ℝ) - (p : ℝ) ^ (n + 2)) :=
      continuous_subtype_val.sub (continuous_subtype_val.pow _)
    filter_upwards [candidate_persists_of_strict_or_interior q hthird n (Or.inr hin),
      hc.continuousAt.eventually (ball_mem_nhds _ (half_pos hε))] with p hp hd
    rw [Real.dist_eq] at hd
    refine ⟨_, hp, (abs_sub_le_add _ ((q : ℝ) - (q : ℝ) ^ (n + 2)) _).trans_lt ?_⟩
    rw [show (q : ℝ) - (q : ℝ) ^ (n + 2) - q = -(q : ℝ) ^ (n + 2) by ring, abs_neg,
      abs_of_nonneg (pow_nonneg q.2.1.le _)]
    linarith only [hd, hpow]

private def sideBand (q : ℝ) : Set ℝ :=
  {q} ∪ range (discreteDistance q) ∪ Icc q ((1 - q) / 2)

private def middleBand (q : ℝ) : Set ℝ :=
  Icc 0 (1 / 2 - q) ∪ (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q

private theorem side_compact {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    IsCompact (sideBand q) := by
  have h : Tendsto (discreteDistance q) atTop (nhds q) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le (show q < 1 by linarith)
    change Tendsto (fun n : ℕ => q - q ^ (n + 2)) atTop (nhds q)
    simp_rw [pow_add]
    simpa only [zero_mul, sub_zero] using
      ((tendsto_const_nhds (x := q)).sub (hp.mul_const (q ^ 2)))
  exact h.isCompact_insert_range.union isCompact_Icc

private theorem middle_compact {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) :
    IsCompact (middleBand q) :=
  isCompact_Icc.union ((Intersection.compact_missing_sums q hq hq').1.image (by fun_prop))

private theorem side_move {p q : ℝ} (hp : p ∈ Ioc (0 : ℝ) (1 / 3))
    (hq : q ∈ Ioc (0 : ℝ) (1 / 3)) {d : ℝ} (hd : d ∈ sideBand p) :
    infDist d (sideBand q) ≤ 3 * |p - q| := by
  have hδ := abs_nonneg (p - q)
  have match_set (y : ℝ) (hy : y ∈ sideBand q) (hdy : |d - y| ≤ 3 * |p - q|) :
      infDist d (sideBand q) ≤ 3 * |p - q| :=
    (infDist_le_dist_of_mem hy).trans (by rwa [Real.dist_eq])
  rcases hd with (hd | ⟨n, rfl⟩) | hd
  · change d = p at hd
    subst d
    exact match_set q (Or.inl (Or.inl rfl)) (by linarith)
  · exact match_set (discreteDistance q n) (Or.inl (Or.inr ⟨n, rfl⟩))
      (discrete_distance_lip ⟨hp.1.le, hp.2.trans (by norm_num)⟩
        ⟨hq.1.le, hq.2.trans (by norm_num)⟩ n)
  · have h : |(1 - p) / 2 - (1 - q) / 2| ≤ |p - q| := by
      rw [show (1 - p) / 2 - (1 - q) / 2 = (q - p) * (1 / 2) by ring,
        abs_mul, abs_sub_comm q, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    obtain ⟨y, hy, hdy⟩ := interval_transport hd (show q ≤ (1 - q) / 2 by linarith [hq.2])
      le_rfl h
    exact match_set y (Or.inr hy) (by linarith)

private theorem middle_move {p q : ℝ} (hp : p ∈ Ioc (0 : ℝ) (1 / 3))
    (hq : q ∈ Ioc (0 : ℝ) (1 / 3)) {d : ℝ} (hd : d ∈ middleBand p) :
    infDist d (middleBand q) ≤ 3 * |p - q| := by
  have hδ := abs_nonneg (p - q)
  have match_set (y : ℝ) (hy : y ∈ middleBand q) (hdy : |d - y| ≤ 3 * |p - q|) :
      infDist d (middleBand q) ≤ 3 * |p - q| :=
    (infDist_le_dist_of_mem hy).trans (by rwa [Real.dist_eq])
  rcases hd with hd | ⟨t, ht, rfl⟩
  · obtain ⟨y, hy, hdy⟩ := interval_transport (L := |p - q|) hd
      (show 0 ≤ 1 / 2 - q by linarith [hq.2])
      (by simp) (by rw [show 1 / 2 - p - (1 / 2 - q) = q - p by ring, abs_sub_comm])
    exact match_set y (Or.inl hy) (by linarith)
  · let u : Ioc (0 : ℝ) (1 / 3) := ⟨p, hp⟩
    let v : Ioc (0 : ℝ) (1 / 3) := ⟨q, hq⟩
    obtain ⟨s, hs, hts⟩ := exists_dist_le_hausdorff (A := missingCompact u) (B := missingCompact v) ht
    have hLip := missingCompact_lipschitz.dist_le_mul u v
    change dist (missingCompact u) (missingCompact v) ≤ ((9 / 4 : NNReal) : ℝ) * dist p q at hLip
    push_cast at hLip
    rw [Real.dist_eq] at hLip
    apply match_set (1 / 2 - q + q / 2 * s) (Or.inr ⟨s, hs, rfl⟩)
    rw [show 1 / 2 - p + p / 2 * t - (1 / 2 - q + q / 2 * s) =
      (p - q) * (t / 2 - 1) + q / 2 * (t - s) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ q / 2 by linarith [hq.1])]
    have h₁ : |t / 2 - 1| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
    have h₂ := mul_le_mul (show q / 2 ≤ 1 / 6 by linarith [hq.2])
      (hts.trans hLip) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    linarith [mul_le_mul_of_nonneg_left h₁ hδ]

private theorem near_intersection {S M : Set ℝ}
    (hS : IsClosed S) (hSn : S.Nonempty) (hM : IsClosed M) (hMn : M.Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 1, infDist x S < δ → infDist x M < δ →
      ∃ z ∈ S ∩ M, |x - z| < ε := by
  let bad := Icc (0 : ℝ) 1 \ thickening ε (S ∩ M)
  let g := fun x => max (infDist x S) (infDist x M)
  have hg : Continuous g := (continuous_infDist_pt S).max (continuous_infDist_pt M)
  by_cases hbad : bad.Nonempty
  · have hbc : IsCompact bad := isCompact_Icc.diff isOpen_thickening
    obtain ⟨m, hm, hmin⟩ := hbc.exists_isMinOn hbad hg.continuousOn
    have hm' : 0 < g m := by
      by_contra! hn
      have hs : infDist m S = 0 := le_antisymm ((le_max_left _ _).trans hn) infDist_nonneg
      have ht : infDist m M = 0 := le_antisymm ((le_max_right _ _).trans hn) infDist_nonneg
      exact hm.2 (mem_thickening_iff.mpr ⟨m, ⟨(hS.mem_iff_infDist_zero hSn).mpr hs,
        (hM.mem_iff_infDist_zero hMn).mpr ht⟩, by simpa using hε⟩)
    refine ⟨g m, hm', fun x hx hs ht => ?_⟩
    have hx' : x ∈ thickening ε (S ∩ M) := by
      by_contra hn
      exact (not_lt_of_ge (hmin ⟨hx, hn⟩)) (max_lt_iff.mpr ⟨hs, ht⟩)
    simpa only [Real.dist_eq] using mem_thickening_iff.mp hx'
  · refine ⟨1, zero_lt_one, fun x hx _ _ => ?_⟩
    have hx' : x ∈ thickening ε (S ∩ M) := by
      by_contra hn
      exact hbad ⟨x, hx, hn⟩
    simpa only [Real.dist_eq] using mem_thickening_iff.mp hx'

private theorem center_upper (q : Ioo (0 : ℝ) (1 / 2)) (hq : (q : ℝ) < 1 / 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : Ioo (0 : ℝ) (1 / 2) in nhds q,
      ∀ x ∈ (normalizedCenter p : Set ℝ), ∃ y ∈ (normalizedCenter q : Set ℝ), |x - y| < ε := by
  obtain ⟨δ, hδ, hnear⟩ := near_intersection
    (side_compact q.2.1 hq.le).isClosed ⟨q, Or.inl (Or.inl rfl)⟩
    (middle_compact q.2.1 hq.le).isClosed ⟨0, Or.inl ⟨le_rfl, by linarith [q.2.2]⟩⟩
    (ε / 2) (half_pos hε)
  filter_upwards [eventually_in_third hq,
    continuous_subtype_val.continuousAt (x := q).eventually
      (ball_mem_nhds (q : ℝ) (show 0 < min (δ / 3) (ε / 4) by positivity))] with p hp hpq x hx
  change x ∈ distanceCenter (adjoint p) at hx
  rw [Intersection.intersection_formula p hp.1 hp.2.le] at hx
  change x ∈ {0} ∪ ⋃ j : ℕ, (fun d => ((p : ℝ) ^ 2) ^ j * d) '' Intersection.intersectionBand p at hx
  rcases hx with hx | hx
  · rw [mem_singleton_iff] at hx
    subst x
    exact ⟨0, ⟨le_rfl, fun x hx => ⟨x, hx, by simp⟩⟩, by simpa⟩
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hx
    rw [Real.dist_eq, lt_min_iff] at hpq
    have htI := center_mem_unit (q := p) (Intersection.fundamental_subset_third hp.1 hp.2.le ht)
    have hs := side_move ⟨hp.1, hp.2.le⟩ ⟨q.2.1, hq.le⟩ ht.1
    have hm := middle_move ⟨hp.1, hp.2.le⟩ ⟨q.2.1, hq.le⟩ ht.2
    obtain ⟨s, hsm, hts⟩ := hnear t htI (by linarith [hpq.1]) (by linarith [hpq.1])
    refine ⟨((q : ℝ) ^ 2) ^ j * s, ?_, ?_⟩
    · change _ ∈ distanceCenter (adjoint q)
      rw [Intersection.intersection_formula q q.2.1 hq.le]
      exact Or.inr (mem_iUnion.mpr ⟨j, s, hsm, rfl⟩)
    · have hpow := pow_parameter_bound (p := (p : ℝ)) (q := (q : ℝ))
        ⟨p.2.1.le, p.2.2.le⟩ ⟨q.2.1.le, q.2.2.le⟩ (2 * j)
      have hscale : ((q : ℝ) ^ 2) ^ j ≤ 1 :=
        pow_le_one₀ (sq_nonneg _) (pow_le_one₀ q.2.1.le (by linarith [q.2.2]))
      have ht₁ : |t| ≤ 1 := by rw [abs_of_nonneg htI.1]; exact htI.2
      have h₁ := mul_le_mul hpow ht₁ (abs_nonneg _) (by positivity)
      have h₂ := mul_le_mul hscale hts.le (abs_nonneg _) (by positivity)
      rw [show ((p : ℝ) ^ 2) ^ j * t - ((q : ℝ) ^ 2) ^ j * s =
        (((p : ℝ) ^ 2) ^ j - ((q : ℝ) ^ 2) ^ j) * t + ((q : ℝ) ^ 2) ^ j * (t - s) by ring]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg (q : ℝ)) j)]
      rw [← pow_mul, ← pow_mul] at ⊢
      rw [← pow_mul] at h₂
      linarith [hpq.2]

private theorem lowest_coordinate_neg (q : Ioo (0 : ℝ) (1 / 2))
    (hq : (q : ℝ) ≤ 69 / 250) : candidateCoordinate q 0 < 0 := by
  have hI : (69 / 250 : ℝ) ∈ Ioo 0 (1 / 3) := by norm_num
  have hs := candidate_coordinate_speed ⟨q.2.1, hq.trans_lt hI.2⟩ hI hq 0
  have he : candidateCoordinate (69 / 250) 0 < 0 := by norm_num [candidateCoordinate]
  linarith only [hs, he, hq]

private theorem band_lower (q : Ioo (0 : ℝ) (1 / 2))
    (hlo : 1 / 4 < (q : ℝ)) (hhi : (q : ℝ) ≤ 69 / 250)
    (hn : ∀ n : ℕ, 1 ≤ n → candidateCoordinate q n ∉ frontier (missingSums q))
    {t : ℝ} (ht : t ∈ Intersection.intersectionBand q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : Ioo (0 : ℝ) (1 / 2) in nhds q,
      ∃ y ∈ (normalizedCenter p : Set ℝ), |y - t| < ε := by
  have hthird : (q : ℝ) < 1 / 3 := hhi.trans_lt (by norm_num)
  have upper (hq : (q : ℝ) ≤ t) :
      ∀ᶠ p : Ioo (0 : ℝ) (1 / 2) in nhds q,
        ∃ y ∈ (normalizedCenter p : Set ℝ), |y - t| < ε := by
    rcases ht.2 with h | ⟨x, hx, he⟩
    · exfalso
      linarith [h.2]
    · rcases eq_or_lt_of_le hq with he' | hlt
      · have hex : (1 / 2 : ℝ) - q + q / 2 * x = q := he.trans he'.symm
        rw [← he']
        have he'' : x = 4 - 1 / (q : ℝ) := by
          apply (mul_left_cancel₀ (show (q : ℝ) / 2 ≠ 0 by linarith [q.2.1]))
          have hh : (q : ℝ) / 2 * (4 - 1 / (q : ℝ)) = 2 * q - 1 / 2 := by
            field_simp [q.2.1.ne']
            ring
          rw [hh]
          linarith only [hex]
        exact upper_cutoff_recovered q hhi (he'' ▸ hx) ε hε
      · rw [← he]
        exact upper_match hthird hx (by linarith only [he, hlt]) ε hε
  rcases ht.1 with ((htq | ⟨n, rfl⟩) | htq)
  · exact upper (ge_of_eq (show t = (q : ℝ) from htq))
  · have hp : candidateCoordinate q n < 0 ∨ candidateCoordinate q n ∈ interior (missingSums q) := by
      cases n with
      | zero => exact Or.inl (lowest_coordinate_neg q hhi)
      | succ n =>
        have hm := (discrete_center_iff q.2.1 hthird.le (n + 1)).mp
          (Intersection.fundamental_subset_third q.2.1 hthird.le ht)
        by_cases hK : candidateCoordinate q (n + 1) ∈ missingSums q
        · right
          by_contra h
          exact hn (n + 1) (by omega) ⟨subset_closure hK, h⟩
        · left
          have hh := hm.resolve_right hK
          rcases eq_or_lt_of_le hh with he | hl
          · exact (hK (he.symm ▸ Intersection.missing_zero_third q.2.1 hthird.le)).elim
          · exact hl
    have hc : Continuous (fun p : Ioo (0 : ℝ) (1 / 2) => (p : ℝ) - (p : ℝ) ^ (n + 2)) :=
      continuous_subtype_val.sub (continuous_subtype_val.pow _)
    filter_upwards [candidate_persists_of_strict_or_interior q hthird n hp,
      hc.continuousAt.eventually (ball_mem_nhds _ hε)] with p hp' hclose
    exact ⟨_, hp', Real.dist_eq .. ▸ hclose⟩
  · exact upper htq.1

private theorem center_lower (q : Ioo (0 : ℝ) (1 / 2))
    (hlo : 1 / 4 < (q : ℝ)) (hhi : (q : ℝ) ≤ 69 / 250)
    (hn : ∀ n : ℕ, 1 ≤ n → candidateCoordinate q n ∉ frontier (missingSums q))
    {t : ℝ} (ht : t ∈ (normalizedCenter q : Set ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : Ioo (0 : ℝ) (1 / 2) in nhds q,
      ∃ y ∈ (normalizedCenter p : Set ℝ), |y - t| < ε := by
  have hthird : (q : ℝ) < 1 / 3 := hhi.trans_lt (by norm_num)
  change t ∈ distanceCenter (adjoint q) at ht
  rw [Intersection.intersection_formula q q.2.1 hthird.le] at ht
  change t ∈ {0} ∪ ⋃ j : ℕ, (fun d => ((q : ℝ) ^ 2) ^ j * d) '' Intersection.intersectionBand q at ht
  rcases ht with ht | ht
  · rw [mem_singleton_iff] at ht
    subst t
    exact Eventually.of_forall fun _ => ⟨0, ⟨le_rfl, fun x hx => ⟨x, hx, by simp⟩⟩, by simpa⟩
  · obtain ⟨j, d, hd, rfl⟩ := mem_iUnion.mp ht
    clear ht
    filter_upwards [eventually_in_third hthird, band_lower q hlo hhi hn hd (ε / 2) (half_pos hε),
      continuous_subtype_val.continuousAt (x := q).eventually
        (ball_mem_nhds (q : ℝ) (show 0 < ε / 4 by positivity))] with p hp hy hclose
    obtain ⟨y, hy, hyt⟩ := hy
    have hmem : ((p : ℝ) ^ 2) ^ j * y ∈ (normalizedCenter p : Set ℝ) := by
      induction j with
      | zero => simpa using hy
      | succ j ih =>
        rw [pow_succ', mul_assoc]
        exact Intersection.scale_distance_third hp.1 hp.2.le ih
    refine ⟨_, hmem, ?_⟩
    have hb := center_mem_unit (q := q) (Intersection.fundamental_subset_third q.2.1 hthird.le hd)
    have hd₁ : |d| ≤ 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
    have hpow := pow_parameter_bound (p := (p : ℝ)) (q := (q : ℝ))
      ⟨p.2.1.le, p.2.2.le⟩ ⟨q.2.1.le, q.2.2.le⟩ (2 * j)
    have hscale : ((p : ℝ) ^ 2) ^ j ≤ 1 :=
      pow_le_one₀ (sq_nonneg _) (pow_le_one₀ p.2.1.le (by linarith [p.2.2]))
    have h₁ := mul_le_mul hpow hd₁ (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul hscale hyt.le (abs_nonneg _) (by positivity)
    rw [show ((p : ℝ) ^ 2) ^ j * y - ((q : ℝ) ^ 2) ^ j * d =
      (((p : ℝ) ^ 2) ^ j - ((q : ℝ) ^ 2) ^ j) * d + ((p : ℝ) ^ 2) ^ j * (y - d) by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [Real.dist_eq] at hclose
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg (p : ℝ)) j)]
    rw [← pow_mul, ← pow_mul ((q : ℝ))]
    rw [← pow_mul] at h₂
    linarith

/-- Exact Hausdorff continuity criterion in the untreated low range of Problem 10.4.
The Lean index n corresponds to the paper's candidate q−q^(n+2).
The boundary is taken in the real line. -/
public theorem continuousAt_iff_no_candidate_boundary (q : Ioo (0 : ℝ) (1 / 2))
    (hlo : 1 / 4 < (q : ℝ)) (hhi : (q : ℝ) < 69 / 250) :
    (ContinuousAt normalizedCenter q ∧ ContinuousAt literalCenter q) ↔
      ∀ n : ℕ, 1 ≤ n → candidateCoordinate q n ∉ frontier (missingSums q) := by
  have hthird : (q : ℝ) < 1 / 3 := hhi.trans (by norm_num)
  constructor
  · exact fun h n _ hbd => (not_continuousAt_of_candidate_boundary q hthird n hbd).1 h.1
  · intro hn
    suffices h : ContinuousAt normalizedCenter q from ⟨h, (literal_continuousAt_iff q).mpr h⟩
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hlow := lower_match_of_compact (F := normalizedCenter) (q := q) (half_pos hε)
      (fun _ hx => center_lower q hlo hhi.le hn hx (ε / 2 / 2) (by positivity))
    filter_upwards [center_upper q hthird (ε / 2) (half_pos hε), hlow] with p hu hl
    refine (compact_dist_le (A := normalizedCenter p) (B := normalizedCenter q)
      (D := ε / 2) (by positivity) ?_ ?_).trans_lt (by linarith)
    · intro x hx
      obtain ⟨y, hy, hd⟩ := hu x hx
      exact ⟨y, hy, hd.le⟩
    · intro x hx
      obtain ⟨y, hy, hd⟩ := hl x hx
      exact ⟨y, hy, hd.le⟩

end D5.S3.Topology.Measures.AdjointCantorvalDistance.Cutoff
