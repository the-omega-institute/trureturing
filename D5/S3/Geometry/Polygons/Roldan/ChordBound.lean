/- GID: D5/S3/Geometry/Polygons/Roldan/ChordBound
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Lower bounds for two-chord partitions and combination with the Y bound. -/

import D5.S3.Geometry.Polygons.Roldan.ChordSymmetry
import D5.S3.Geometry.Polygons.Roldan.YForms

/-! Lower bounds for two-chord partitions and combination with the Y bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.TwoChord

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Defect

private theorem cell_center_mem (c : Cell) : c.center ∈ c.region := by
  obtain ⟨hx, hx', hy, hy', hs, hs'⟩ := c.center_strict
  exact ⟨⟨hx.le, hx'.le⟩, ⟨hy.le, hy'.le⟩, hs.le, hs'.le⟩

private theorem cell_region_subset {c : Cell} {s : Finset Cell} (hc : c ∈ s) :
    c.region ⊆ realization s :=
  fun _ hz => Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨hc, hz⟩⟩

private theorem center_mem_iff {c : Cell} {s : Finset Cell} :
    c.center ∈ realization s ↔ c ∈ s := by
  constructor
  · simp only [realization, Set.mem_iUnion, exists_prop]
    rintro ⟨d, hd, hz⟩
    have hw := Bounds.whole_of_strict_mem c.bounds d c.center_strict hz
    have hcd : c = d := by
      rcases c with ⟨x,y,_|_⟩ <;> rcases d with ⟨X,Y,_|_⟩ <;>
        simp [Bounds.whole, Cell.bounds, Cell.bit] at hw ⊢ <;> omega
    exact hcd ▸ hd
  · exact fun hc => cell_region_subset hc (cell_center_mem c)

/-- A closed region equality of whole-cell pieces determines the actual cells,
even when the boundary belongs to two pieces. -/
private theorem cells_eq_of_region_eq {s : Finset Cell} {b : Bounds}
    (h : realization s = b.region) : s = b.cells := by
  ext c
  rw [← center_mem_iff, h, Bounds.mem_cells]
  exact ⟨fun hz => b.whole_of_cell_interior c hz c.center_strict,
    fun hw => b.whole_subset c hw (cell_center_mem c)⟩

private theorem card_ge_of_region_subset {s : Finset Cell} {b : Bounds}
    (h : b.region ⊆ realization s) : b.area ≤ (s.card : ℤ) := by
  apply Int.ofNat_le.mpr (Finset.card_le_card ?_)
  intro c hc
  exact center_mem_iff.mp (h (b.whole_subset c ((b.mem_cells c).mp hc) (cell_center_mem c)))

private theorem exists_strict_hex {n : ℤ} {s : Finset Cell} (hs : s.Nonempty)
    (hh : realization s ⊆ (hex n).region) :
    ∃ z ∈ realization s, z ∈ (hex n).strict := by
  obtain ⟨c, hc⟩ := hs
  have hwhole := ((hex n).whole_iff_subset c).2 ((cell_region_subset hc).trans hh)
  exact ⟨c.center, center_mem_iff.mpr hc, ((hex n).whole_iff_center c).mp hwhole⟩

private theorem upper_cap_eq_top {n a : ℤ} (ha : -n ≤ a) :
    (hex n).region ∩ Axis.upper .y a = (top n (n-a)).region := by
  have ha' : (-(n:ℝ)) ≤ a := by exact_mod_cast ha
  ext z
  simp only [hex, Bounds.region, between, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Axis.upper, Axis.coord, top, Int.cast_neg, show n-(n-a) = a by omega]
  constructor
  · rintro ⟨⟨hx, hy, hs⟩, hz⟩
    exact ⟨hx, ⟨hz, hy.2⟩, hs⟩
  · rintro ⟨hx, hy, hs⟩
    exact ⟨⟨hx, ⟨ha'.trans hy.1, hy.2⟩, hs⟩, hy.1⟩

private theorem upper_cap_large {n a : ℤ} {s : Finset Cell} (hn : 0 ≤ n) (ha : a ≤ 0)
    (h : realization s = (hex n).region ∩ Axis.upper .y a) : 3*n^2 ≤ (s.card : ℤ) := by
  have h0 := upper_cap_eq_top (n := n) (a := 0) (by omega)
  rw [sub_zero] at h0
  have hsub : (top n n).region ⊆ realization s := by
    rw [h, ← h0]
    rintro z ⟨hz, hupper⟩
    have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    have hz' : ((0:ℤ) : ℝ) ≤ z.2 := hupper
    refine ⟨hz, ?_⟩
    change (a:ℝ) ≤ z.2
    exact ha'.trans (by simpa only [Int.cast_zero] using hz')
  have hc := card_ge_of_region_subset hsub
  rw [top_area_cells hn le_rfl, Defect.top_area] at hc
  nlinarith

private theorem cap_lt_order {n a : ℤ} {s : Finset Cell} (hs : s.Nonempty)
    (h : realization s = (hex n).region ∩ Axis.upper .y a) : a < n := by
  obtain ⟨z, hz, hz'⟩ := exists_strict_hex hs (h ▸ Set.inter_subset_left)
  rw [h] at hz
  have hzup : (a : ℝ) ≤ z.2 := hz.2
  have hzn : z.2 < n := hz'.2.2.2.1
  exact_mod_cast (hzup.trans_lt hzn)

/-- A full chord piece either has at least half the hexagon's area or has the
area and Euclidean congruence type of the short cap with its chord length. -/
private def CapArea (n : ℤ) (s : Finset Cell) : Prop :=
  3*n^2 ≤ (s.card : ℤ) ∨
  ∃ x : ℤ, n < x ∧ x < 2*n ∧ (s.card : ℤ) = x^2-n^2 ∧
    Congruent (realization s) (top n (x-n)).region

private theorem upper_cap_area {n a : ℤ} {s : Finset Cell} (hn : 0 ≤ n) (hs : s.Nonempty)
    (h : realization s = (hex n).region ∩ Axis.upper .y a) :
    CapArea n s := by
  by_cases ha : 0 < a
  · have han := cap_lt_order hs h
    have he := h.trans (upper_cap_eq_top (show -n ≤ a by omega))
    have hcard : (s.card : ℤ) = (top n (n-a)).area := by
      rw [cells_eq_of_region_eq he, Bounds.area]
    rw [top_area_cells (by omega) (by omega), Defect.top_area] at hcard
    refine Or.inr ⟨2*n-a, by omega, by omega, ?_, ?_⟩
    · rw [hcard, show 2*n-a = n+(n-a) by omega]
    · rw [show 2*n-a-n = n-a by omega, he]
      exact ⟨Equiv.refl _, by simp, fun _ _ => rfl⟩
  · exact Or.inl (upper_cap_large hn (le_of_not_gt ha) h)

private theorem cap_area_map {n k : ℤ} {s : Finset Cell} {a : Axis} {u : Bool}
    (hn : 0 ≤ n) (hs : s.Nonempty)
    (h : realization s = (hex n).region ∩ half a k u)
    (g : Symmetry) (ha : g.axis a = .y) (hu : g.side a u = true) :
    CapArea n s := by
  have hm : realization (s.map g.cell.toEmbedding) =
      (hex n).region ∩ Axis.upper .y (g.level a k) := by
    rw [g.realization_map, h, Set.image_inter g.plane.injective,
      image_eq_of_mem g.plane (g.mem_hex n),
      image_eq_of_mem g.plane (g.mem_half a k u), ha, hu]
    rfl
  rcases upper_cap_area hn hs.map hm with hlarge | ⟨x, hx, hxn, hcard, hcong⟩
  · exact Or.inl (by simpa only [Finset.card_map] using hlarge)
  · refine Or.inr ⟨x, hx, hxn, by simpa only [Finset.card_map] using hcard, ?_⟩
    rw [g.realization_map] at hcong
    exact congruent_trans (g.congruent_image _) hcong

private def Alternatives (n d : ℤ) : Prop :=
  3*n^2 ≤ d ∨
  (∃ x : ℤ, n < x ∧ x < 2*n ∧ tDefect n x ≤ d) ∨
  (∃ x y : ℤ, n < x ∧ x < y ∧ y < 2*n ∧ d = fullDefect n x y)

private theorem large_first {n : ℤ} {p : Pieces} (hp : AreaData n p)
    (ha : 3*n^2 ≤ (p.first.card : ℤ)) : 3*n^2 ≤ doubledDefect p := by
  let a : ℤ := p.first.card
  let b : ℤ := p.second.card
  let c : ℤ := p.third.card
  have ht : a+b+c = 6*n^2 := hp.total
  change 3*n^2 ≤ a at ha
  change 3*n^2 ≤ 2 * spread a b c
  have h := piece_lower_bound (a-2*n^2) (b-2*n^2) (c-2*n^2) (by omega)
  rw [abs_of_nonneg (show 0 ≤ a-2*n^2 by omega)] at h
  unfold spread at h ⊢
  omega

private theorem large_second {n : ℤ} {p : Pieces} (hp : AreaData n p)
    (ha : 3*n^2 ≤ (p.second.card : ℤ)) : 3*n^2 ≤ doubledDefect p := by
  let σ := Equiv.swap (0 : Fin 3) 1
  obtain ⟨hq, hd⟩ := permute_data hp σ
  rw [← hd]
  exact large_first hq ha

private theorem full_of_caps {n : ℤ} {p : Pieces} (hp : AreaData n p)
    (hfirst : CapArea n p.first) (hsecond : CapArea n p.second) :
    Alternatives n (doubledDefect p) := by
  rcases hfirst with ha | ⟨x, hx, hxn, ha, hxc⟩
  · exact Or.inl (large_first hp ha)
  rcases hsecond with hb | ⟨y, hy, hyn, hb, hyc⟩
  · exact Or.inl (large_second hp hb)
  have hxy : x ≠ y := by
    intro he
    subst y
    exact hp.noncongruent.1 (congruent_trans hxc (congruent_symm hyc))
  have hs := hp.total
  rcases lt_or_gt_of_ne hxy with h | h
  · refine Or.inr (Or.inr ⟨x, y, hx, h, hyn, ?_⟩)
    simp only [doubledDefect, fullDefect, deviation, spread]
    omega
  · refine Or.inr (Or.inr ⟨y, x, hy, h, hxn, ?_⟩)
    simp only [doubledDefect, fullDefect, deviation, spread]
    omega

private theorem t_of_transverse {n a w : ℤ} {p : Pieces}
    (hp : AreaData n p) (ha : 0 < a) (han : a < n)
    (hw : -n < w) (hwn : w < n) (hcross : a+w < n)
    (hfirst : realization p.first = (hex n).region ∩ Axis.upper .y a)
    (hright : realization p.third = (hex n).region ∩ Axis.lower .y a ∩ Axis.upper .x w) :
    tDefect n (2*n-a) ≤ doubledDefect p := by
  let m := n-a
  have hm : 0 < m := by dsimp [m]; omega
  have hmn : m < n := by dsimp [m]; omega
  have htop : realization p.first = (top n m).region :=
    hfirst.trans (upper_cap_eq_top (show -n ≤ a by omega))
  have hwedge : realization p.third = (YBound.thirdWedge n w a).region := by
    rw [hright]
    have hw' : (-(n:ℝ)) ≤ w := by exact_mod_cast hw.le
    have ha' : (a:ℝ) ≤ n := by exact_mod_cast han.le
    ext z
    simp only [YBound.thirdWedge, hex, Bounds.region, between, Set.mem_inter_iff,
      Axis.lower, Axis.upper, Axis.coord, Set.mem_ofPred_eq, Int.cast_neg]
    constructor
    · rintro ⟨⟨⟨hx,hy,hs⟩,j⟩,k⟩
      exact ⟨⟨k,hx.2⟩,⟨hy.1,j⟩,hs⟩
    · rintro ⟨hx,hy,hs⟩
      exact ⟨⟨⟨⟨hw'.trans hx.1,hx.2⟩,⟨hy.1,hy.2.trans ha'⟩,hs⟩,hy.2⟩,hx.1⟩
  have hfirstCard : (p.first.card : ℤ) = areaInTriangles (topTrapezoid n m) := by
    rw [cells_eq_of_region_eq htop, ← Bounds.area, top_area_cells hm.le hmn.le]
  have hthirdCard : (p.third.card : ℤ) = areaInTriangles
      (if 0 ≤ w then rightAtNonnegative n m w else rightAtNegative n m w) := by
    rw [cells_eq_of_region_eq hwedge, ← Bounds.area,
      YBound.thirdWedge_area hw.le hwn.le (by omega) han.le (by omega) (by omega)]
    unfold YBound.wedgeArea
    rw [max_eq_left ha.le]
    by_cases hw' : 0 ≤ w
    · rw [ite_eq_left hw', max_eq_right (by omega), right_area_nonnegative]
      dsimp [m]
      ring
    · rw [ite_eq_right hw', max_eq_left (by omega), right_area_negative]
      dsimp [m]
      ring
  have h := short_t_defect_lower hm hmn hw
  dsimp only at h
  rw [← hfirstCard, ← hthirdCard, show n+m = 2*n-a by dsimp [m]; omega] at h
  have ht := hp.total
  simp only [doubledDefect, spread] at h ⊢
  omega

private def swapTail (p : Pieces) : Pieces := ⟨p.first, p.third, p.second⟩

private theorem swapTail_data {n : ℤ} {p : Pieces} (hp : AreaData n p) :
    AreaData n (swapTail p) ∧ doubledDefect (swapTail p) = doubledDefect p :=
  permute_data hp (Equiv.swap (1 : Fin 3) 2)

private theorem normalized_bounds {n a w : ℤ} {p : Pieces} {b : Axis}
    (hn : 0 ≤ n) (hp : AreaData n p) (hc : OrderedCuts n p .y b a w true false)
    (hb : b = .x ∨ b = .y) : Alternatives n (doubledDefect p) := by
  obtain ⟨h₀,h₁,h₂⟩ := hc
  change realization p.first = (hex n).region ∩ Axis.upper .y a at h₀
  change realization p.second = (hex n).region ∩ Axis.lower .y a ∩ b.lower w at h₁
  change realization p.third = (hex n).region ∩ Axis.lower .y a ∩ b.upper w at h₂
  have hcap := upper_cap_area hn hp.first h₀
  rcases le_or_gt a 0 with ha | ha
  · exact Or.inl (large_first hp (upper_cap_large hn ha h₀))
  have han := cap_lt_order hp.first h₀
  rcases hb with rfl | rfl
  · have hw : -n < w := by
      obtain ⟨z, hz, hz'⟩ := exists_strict_hex hp.second
        (h₁ ▸ Set.inter_subset_left.trans Set.inter_subset_left)
      rw [h₁] at hz
      have hzlo : ((hex n).xlo : ℝ) < z.1 := hz'.1
      simp only [hex, Int.cast_neg] at hzlo
      exact_mod_cast (hzlo.trans_le (show z.1 ≤ (w:ℝ) from hz.2))
    have hwn : w < n := by
      obtain ⟨z, hz, hz'⟩ := exists_strict_hex hp.third
        (h₂ ▸ Set.inter_subset_left.trans Set.inter_subset_left)
      rw [h₂] at hz
      exact_mod_cast (show (w:ℝ) < n from (show (w:ℝ) ≤ z.1 from hz.2).trans_lt hz'.2.1)
    by_cases hcross : a+w < n
    · exact Or.inr (Or.inl ⟨2*n-a, by omega, by omega,
        t_of_transverse hp ha han hw hwn hcross h₀ h₂⟩)
    · -- This also includes a second chord ending at the boundary vertex.
      have hfull : realization p.third = (hex n).region ∩ Axis.upper .x w := by
        rw [h₂]
        ext z
        constructor
        · exact fun hz => ⟨hz.1.1,hz.2⟩
        · rintro ⟨hz, hwz⟩
          have hsum : z.1+z.2 ≤ (n : ℝ) := hz.2.2.2
          have hwz' : (w : ℝ) ≤ z.1 := hwz
          have hcross' : (n : ℝ) ≤ (a : ℝ)+w := by
            exact_mod_cast (show n ≤ a+w by omega)
          exact ⟨⟨hz, by change z.2 ≤ (a:ℝ); linarith⟩, hwz⟩
      obtain ⟨hq, hd⟩ := swapTail_data hp
      rw [← hd]
      exact full_of_caps hq hcap (cap_area_map (a := .x) (u := true) hn hp.third hfull .swap rfl rfl)
  · have hwa : (w : ℝ) ≤ a := by
      obtain ⟨c, hc⟩ := hp.third
      have hz := center_mem_iff.mpr hc
      rw [h₂] at hz
      exact (show (w:ℝ) ≤ c.center.2 from hz.2).trans hz.1.2
    have hfull : realization p.second = (hex n).region ∩ Axis.lower .y w := by
      rw [h₁]
      ext z
      exact ⟨fun hz => ⟨hz.1.1,hz.2⟩,
        fun hz => ⟨⟨hz.1,(show z.2 ≤ (w:ℝ) from hz.2).trans hwa⟩,hz.2⟩⟩
    exact full_of_caps hp hcap (cap_area_map (a := .y) (u := false) hn hp.second hfull .negate rfl rfl)

private theorem axis_y_upper_bounds {n a w : ℤ} {p : Pieces} {b : Axis} {v : Bool}
    (hn : 0 ≤ n) (hp : AreaData n p) (hc : OrderedCuts n p .y b a w true v) :
    Alternatives n (doubledDefect p) := by
  have finish {q : Pieces} {c : Axis} {j : ℤ} {u : Bool}
      (hq : AreaData n q) (h : OrderedCuts n q .y c a j true u)
      (hb : c = .x ∨ c = .y) : Alternatives n (doubledDefect q) := by
    cases u
    · exact normalized_bounds hn hq h hb
    · obtain ⟨hq', hd⟩ := swapTail_data hq
      rw [← hd]
      exact normalized_bounds hn hq' ⟨h.1,h.2.2,h.2.1⟩ hb
  cases b
  · exact finish hp hc (Or.inl rfl)
  · exact finish hp hc (Or.inr rfl)
  · let g := Symmetry.mirror
    rw [← g.defect p]
    exact finish (g.areaData hp) (hc.map g) (Or.inl rfl)

private theorem axis_y_bounds {n a w : ℤ} {p : Pieces} {b : Axis} {u v : Bool}
    (hn : 0 ≤ n) (hp : AreaData n p) (hc : OrderedCuts n p .y b a w u v) :
    Alternatives n (doubledDefect p) := by
  cases u
  · let g := Symmetry.negate
    rw [← g.defect p]
    exact axis_y_upper_bounds hn (g.areaData hp) (hc.map g)
  · exact axis_y_upper_bounds hn hp hc

private theorem ordered_bounds {n a w : ℤ} {p : Pieces} {b c : Axis} {u v : Bool}
    (hn : 0 ≤ n) (hp : AreaData n p) (hc : OrderedCuts n p b c a w u v) :
    Alternatives n (doubledDefect p) := by
  cases b
  · let g := Symmetry.swap
    rw [← g.defect p]
    exact axis_y_bounds hn (g.areaData hp) (hc.map g)
  · exact axis_y_bounds hn hp hc
  · let g := Symmetry.mirror
    let f := Symmetry.swap
    rw [← g.defect p, ← f.defect (g.pieces p)]
    exact axis_y_bounds hn (f.areaData (g.areaData hp)) ((hc.map g).map f)

/-- The three geometric alternatives in the exact minimum theorem, on the
original partition and in its doubled defect convention. -/
private theorem twoChord_bounds {n : ℤ} {p : Pieces} (hn : 0 ≤ n)
    (hp : p.Partitions n) (hnc : p.Noncongruent) (hc : TwoChordForm n p) :
    3*n^2 ≤ doubledDefect p ∨
    (∃ x : ℤ, n < x ∧ x < 2*n ∧ tDefect n x ≤ doubledDefect p) ∨
    (∃ x y : ℤ, n < x ∧ x < y ∧ y < 2*n ∧ doubledDefect p = fullDefect n x y) := by
  obtain ⟨σ, a, b, k, l, u, h₀, h₁, h₂⟩ := hc
  obtain ⟨hq, hd⟩ := permute_data (AreaData.of_partitions hn hp hnc) σ
  rw [← hd]
  obtain ⟨e₀,e₁,e₂⟩ := permute_realizations p σ
  apply ordered_bounds (a := k) (w := l) (b := a) (c := b) (u := u) (v := false) hn hq
  unfold OrderedCuts
  rw [e₀,e₁,e₂]
  cases u <;> exact ⟨h₀,h₁,h₂⟩
/-- The exact minimum follows from exhaustive two-chord and Y classification. -/
theorem minimum_at_source_floor (n : ℕ) (hn : 2 ≤ n)
    (exhaustive : ExhaustiveClassification) :
    let k : ℤ := (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℕ)
    Attainable n (candidate n k) ∧ ∀ d, Attainable n d → candidate n k ≤ d :=
  YBound.minimum_at_source_floor_from_chords n hn exhaustive
    (fun _ hp hnc hc => twoChord_bounds (Int.natCast_nonneg n) hp hnc hc)

end D5.S3.Geometry.Polygons.Roldan.TwoChord
